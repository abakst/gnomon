import Examples.LanderSteps.Architecture.Model
import Examples.LanderSteps.Header

/-!
# The Lander with steps: the generator for VeriFast

A person wrote the machine of the program (`Architecture.machine`) and its
form for the printer (`Architecture.Latching.presentation`, `Architecture.Filtering.presentation`). This program prints
what `DarkCorners.ContractVerifier.Presentation` makes from them, for each
design:

- the header `vf/gen_latch.h`, `vf/gen_filter.h`: the contracts of the entry
  functions and of the driver functions, in the trace style
  (`Presentation.traceHeader`);
- the certificate `Generated.lean`, with the output of VeriFast;
- a test of the printed expressions: `vf/check_*.c` and traces for it.

    lake env lean --run Examples/LanderSteps/Gen.lean header latch
    lake env lean --run Examples/LanderSteps/Gen.lean checker latch
    lake env lean --run Examples/LanderSteps/Gen.lean traces latch 7 200
    lake env lean --run Examples/LanderSteps/Gen.lean certificate L.vfmanifest L.json F.vfmanifest F.json

`vf/verify.sh` runs all of it.

This file reads no statement and has no proof. The link from the machine to
the statements of the function part is `Architecture.machineB_iff`, and it
is evidence of the development. The link from the printed expressions to the
machine is in the proofs of the presentation of each design.

## The certificate

The generator reads the manifest of VeriFast: the functions that it proved,
and the functions whose contract it assumed. It stops if they are not the
entry functions and the driver functions of the presentation. The
certificate in `Generated.lean` is `Presentation.certificate` with the
machine statement of the design, the platform statements
`Tool.harness`, `Tool.c_semantics` and `Tool.contracts`, and the result line
of VeriFast.

## What is trusted

No proof connects the text of the header and the machine: that is the
platform statement `Tool.contracts`. That the manifest and the result are
from a run of VeriFast on these files is outside Lean: `vf/verify.sh` does
it.
-/

open DarkCorners

namespace LanderSteps.Gen

open Architecture
open DarkCorners.ContractVerifier

/-- A design for this program: the name in the names of the files, the name
of the definitions in Lean, and the presentation. The machines of the two
designs are different values, so a design has its machine as a field. -/
structure Design where
  name : String
  lean : String
  source : String
  {machine : Machine Driver Unit Bool SoftwareMemory}
  presentation : Presentation machine

def latch : Design := ⟨"latch", "Latching", Header.latchSource, Latching.presentation⟩

def filter : Design := ⟨"filter", "Filtering", Header.filterSource, Filtering.presentation⟩

def Design.ofName : String → Except String Design
  | "latch" => pure latch
  | "filter" => pure filter
  | d => throw s!"no design {d}"

def header (d : Design) : Except String String :=
  d.presentation.traceHeader (Header.about d.name d.source)

/-- A C program with the printed expressions as ordinary code, to compare
with the machine on the lines of `traces`. -/
def checker (d : Design) : Except String String := d.presentation.checker

/-- Random lists of events, with the ghost of the machine before each event
and the value of its guard. -/
def traces (d : Design) (seed count : Nat) : String := d.presentation.traces seed count

/-! ## The certificate -/

/-- The functions that VeriFast assumed: the `.requires` lines of the
manifest that are not of the library of VeriFast. The functions that it
proved: the `.provides` lines. -/
def readManifest (text : String) : List String × List String :=
  let name (line : String) : String :=
    (((line.splitOn "#").getD 1 "").splitOn " ").getD 0 ""
  let lines := text.splitOn "\n"
  let requires := lines.filter fun l => l.startsWith ".requires " && !l.startsWith ".requires CRT/"
  let provides := lines.filter (·.startsWith ".provides ")
  (requires.map name, provides.map name)

/-- The result line of VeriFast, if it is a success. -/
def readResult (text : String) : Except String String := do
  let json ← Lean.Json.parse text
  let result ← (← (← json.getArrVal? 3).getObjVal? "result").getArr?
  match result.toList with
  | [.str "success", .str msg] => return msg
  | _ => throw "VeriFast did not report success"

/-- The certificate of a design, as text for `Generated.lean`. -/
def certificate (d : Design) (manifest result : String) : Except String String := do
  let p := d.presentation
  let msg ← readResult result
  let (assumed, proved) := readManifest manifest
  for e in p.entryNames do
    unless proved.contains e do throw s!"VeriFast did not prove the entry function {e}"
  for e in proved do
    unless p.entryNames.contains e do throw s!"{e} is not an entry function of the header"
  for f in assumed do
    unless p.driverNames.contains f do throw s!"{f} is not a driver function of the header"
  return s!"/-- From the presentation and the result of VeriFast for `{d.name}.c`. -/
def {d.name} : Cert FunctionPart.ctx.K :=
  {d.lean}.presentation.certificate (↑Function.{d.name}_machine)
    [↑Tool.harness, ↑Tool.c_semantics, ↑Tool.contracts]
    \"VeriFast 26.10 on {d.name}.c with gen_{d.name}.h: {msg}\"
"

def certificates (parts : List (Design × String × String)) : Except String String := do
  let defs ← parts.mapM fun (d, m, r) => certificate d m r
  return "module

public import Examples.LanderSteps.Architecture.Model

/-! # The certificates of VeriFast

Generated by `Examples/LanderSteps/Gen.lean` from the presentation of each design
and the result of VeriFast (`vf/verify.sh`). Do not edit. -/

@[expose] public section

open DarkCorners

namespace LanderSteps.Generated

open Architecture

" ++ "\n".intercalate defs ++ "\nend LanderSteps.Generated\n"

end LanderSteps.Gen

open LanderSteps.Gen in
def main (args : List String) : IO UInt32 := do
  let print (r : Except String String) : IO UInt32 :=
    match r with
    | .ok text => do IO.print text; return 0
    | .error e => do IO.eprintln e; return 1
  match args with
  | ["header", d] => print (do header (← Design.ofName d))
  | ["checker", d] => print (do checker (← Design.ofName d))
  | ["traces", d, seed, count] =>
    print (do return traces (← Design.ofName d) seed.toNat! count.toNat!)
  | ["certificate", lm, lj, fm, fj] => do
    let r ← [lm, lj, fm, fj].mapM IO.FS.readFile
    match r with
    | [lm, lj, fm, fj] => print (certificates [(latch, lm, lj), (filter, fm, fj)])
    | _ => return 1
  | _ => do
    IO.eprintln "usage: Gen.lean (header | checker) DESIGN | traces DESIGN SEED COUNT | certificate L.vfmanifest L.json F.vfmanifest F.json"
    return 1

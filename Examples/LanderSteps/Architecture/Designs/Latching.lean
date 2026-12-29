module

public import Examples.LanderSteps.Architecture.Software

/-!
# lander with steps: the latching design

The definitions of the latching design that a statement or a header has. No
definition here has a parameter for the design: a reviewer reads this file
with no other design in mind. `Architecture/Designs/Filtering.lean` has the
same definitions for the other design. The two files differ in `nextPass`,
and in the expression `enter` of `presentation`.

The last part of the file has, for each definition, a proof that it is equal
to the definition of `Architecture/Software.lean` for this design. The shared
proofs use those.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Architecture.Latching

/-! ## The definitions -/

/-- The ghost at the start of the next pass. `sawContact` and `sawLow` stay from one pass to the next. -/
def nextPass (g : SoftwareMemory) : SoftwareMemory :=
  ⟨g.sawContact, g.sawLow, false, false, false⟩

/-- The ghost after the step of a call. At the return of an entry function
(`endPass`) the next pass starts. -/
def afterCall (g : SoftwareMemory) : SoftwareAction → SoftwareMemory
  | .endPass => nextPass g
  | .call .read_sensor => g
  | .call .below_40m => g
  | .call .engine_cutoff => { g with cutThisPass := true }

/-- The history of the function part after a state with these values of the
wires. -/
def functionNext (g : FunctionHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    FunctionHistory :=
  let fn := if g.softwareActed cbit then call else g.lastAction
  let st := if g.softwareActed cbit then afterCall g.memory call else g.memory
  { hasPrev := true
    prevCbit := cbit
    prevRbit := rbit
    lastAction := fn
    memory := if g.driverReturned rbit then st.afterReturn fn result else st }

set_option linter.unusedVariables false in
open DarkCorners.ContractVerifier in
/-- **The machine of the program.** The program has one entry function after
`init`, so the type of the entry functions is `Unit`.

- The ghost of the machine is the ghost of the function part:
  `SoftwareMemory`.
- At the return of an entry function, the pass ends (`leave`) and the next
  pass starts (`nextPass`). The context has no phenomenon for the call of
  `step`, so the machine has this update at the return, and no update at the
  call (`enter`).
- A call of `engine_cutoff` needs `sawContact` and `sawLow`. A call of a
  read function needs nothing: the machine does not count the calls of a
  pass.
- The return of an entry function needs a complete pass. -/
def machine : Machine Driver Unit Bool SoftwareMemory where
  first := {}
  leave g := nextPass g
  call d g := afterCall g (.call d)
  ret d r g := g.afterReturn (.call d) r
  pre driver g :=
    match driver with
    | .read_sensor => true
    | .below_40m => true
    | .engine_cutoff => g.sawContact && g.sawLow
  done entry g := g.readSensor && g.readRadar && (!(g.sawContact && g.sawLow) || g.cutThisPass)

/-- The history of the machine statement after a state with these values of
the wires. -/
def machineNext (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    MachineHistory :=
  { hasPrev := true
    prevCbit := cbit
    prevRbit := rbit
    lastAction := if g.softwareActed cbit then call else g.lastAction
    entry := if g.softwareActed cbit && decide (call = .endPass) then .step else g.entry
    state := machine.steps g.state (g.events call cbit result rbit) }

open DarkCorners.ContractVerifier in
/-- **The machine for the printer.** The header has the five fields of
`SoftwareMemory` as properties of a pass: functions of the list of the events
of the pass. Each expression has a proof that it has the value of the
function of `machine`. The header `vf/gen_latch.h` is printed from this
value (`Presentation.traceHeader`), and the certificate of VeriFast is made
from it. -/
def presentation : Presentation machine where
  module := "latch"
  fields := [("sawContact", .bool), ("sawLow", .bool), ("readSensor", .bool), ("readRadar", .bool),
    ("cutThisPass", .bool)]
  fieldSource
    | "sawContact" => "A call of read_sensor returned true."
    | "sawLow" => "The last call of below_40m returned true."
    | "readSensor" => "The pass has a return of read_sensor."
    | "readRadar" => "The pass has a return of below_40m."
    | "cutThisPass" => "The pass has a call of engine_cutoff."
    | _ => ""
  values g := [g.sawContact, g.sawLow, g.readSensor, g.readRadar, g.cutThisPass]
  result r := .bool r
  entries := [()]
  drivers := [.read_sensor, .below_40m, .engine_cutoff]
  entry _ := "step"
  driver
    | .read_sensor => {
        name := "read_sensor"
        returns := some .bool
        after := [.or (.var 0) .result, .var 1, .tt, .var 3, .var 4] }
    | .below_40m => {
        name := "below_40m"
        returns := some .bool
        after := [.var 0, .result, .var 2, .tt, .var 4] }
    | .engine_cutoff => {
        name := "engine_cutoff"
        pre := .and (.var 0) (.var 1)
        after := [.var 0, .var 1, .var 2, .var 3, .tt]
        source := "sawContact and sawLow" }
  done _ := .and (.var 2) (.and (.var 3) (.imp (.and (.var 0) (.var 1)) (.var 4)))
  doneSource _ := "the pass has the two reads, and it has a call of engine_cutoff if sawContact and sawLow"
  enter _ := [.var 0, .var 1, .ff, .ff, .ff]
  results := [true, false]
  pre_agrees := by
    rintro (_ | _ | _) ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> rfl
  after_agrees := by
    rintro (_ | _ | _) (_ | _) ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> rfl
  done_agrees := by
    rintro (_ | _) ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> rfl
  enter_agrees := by
    rintro _ ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> rfl

/-! ## The link to the shared definitions -/

/-- This design, for the shared proofs. -/
def design : Design := ⟨nextPass, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem afterCall_eq (g : SoftwareMemory) (a : SoftwareAction) :
    afterCall g a = g.afterCall design a := by
  rcases a with _ | (_ | _ | _) <;> rfl

theorem functionNext_eq (g : FunctionHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    functionNext g call cbit result rbit = FunctionHistory.next design g call cbit result rbit := by
  simp only [functionNext, FunctionHistory.next, afterCall_eq]

theorem machine_eq : machine = Architecture.machine design := by
  simp only [machine, Architecture.machine, afterCall_eq]
  rfl

theorem machineNext_eq (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    machineNext g call cbit result rbit = MachineHistory.next design g call cbit result rbit := by
  simp only [machineNext, MachineHistory.next, machine_eq]

end LanderSteps.Architecture.Latching

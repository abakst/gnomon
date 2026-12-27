module

public import DarkCorners.Core
public import DarkCorners.Problems
public import DarkCorners.Evidence
public import DarkCorners.ContractVerifier.Machine

@[expose] public section

/-- The reading of the contract of one function: the statements at the call
and after the call, by their keys. -/
structure FunctionReading (K : Type) where
  function : String
  atCall : List K
  afterCall : List K
  deriving DecidableEq

/-- The certificate of a verifier of function contracts. A person writes the
readings. Each statement is a key of the table of the development.

`given` is for statements that need no tool: the platform gives them. Each
one is assumed and proved, so the result says nothing about it. Use it for a
statement of a specification that is a fact about how the platform runs a
program. The statement is then a platform statement of the implementation,
and a hypothesis of the end-to-end claim in that place. -/
structure VerifierCertificate (K : Type) where
  entry_proved : List (FunctionReading K)
  extern_assumed : List (FunctionReading K)
  other : List (String × K)
  context : List K
  description : String
  given : List K := []
  deriving DecidableEq

def VerifierCertificate.assumed {K : Type} (c: VerifierCertificate K) : List K :=
  c.context ++
  c.entry_proved.flatMap (·.atCall) ++
  c.extern_assumed.flatMap (·.afterCall) ++
  c.other.map (·.2) ++
  c.given

def VerifierCertificate.proved {K : Type} (c : VerifierCertificate K) : List K :=
  c.entry_proved.flatMap (·.afterCall) ++
  c.extern_assumed.flatMap (·.atCall) ++
  c.given

/-- The same reading, with each key replaced. -/
def FunctionReading.map {K K' : Type} (f : K → K') (r : FunctionReading K) : FunctionReading K' where
  function := r.function
  atCall := r.atCall.map f
  afterCall := r.afterCall.map f

/-- The same certificate, with each key replaced. -/
def VerifierCertificate.map {K K' : Type} (f : K → K') (c : VerifierCertificate K) :
    VerifierCertificate K' where
  entry_proved := c.entry_proved.map (·.map f)
  extern_assumed := c.extern_assumed.map (·.map f)
  other := c.other.map fun (label, k) => (label, f k)
  context := c.context.map f
  description := c.description
  given := c.given.map f

theorem VerifierCertificate.assumed_map {K K' : Type} (f : K → K') (c : VerifierCertificate K) :
    (c.map f).assumed = c.assumed.map f := by
  simp [assumed, map, FunctionReading.map, List.flatMap_map, List.map_flatMap]

theorem VerifierCertificate.proved_map {K K' : Type} (f : K → K') (c : VerifierCertificate K) :
    (c.map f).proved = c.proved.map f := by
  simp [proved, map, FunctionReading.map, List.flatMap_map, List.map_flatMap]

/-- A statement is in the lists of the certificate one time: more than one
function can have the same statement in its reading. -/
instance : Certificate VerifierCertificate where
  assumed := fun c => c.assumed.dedup
  proved := fun c => c.proved.dedup
  complete := fun _ => true
  describe := fun c => c.description
  map := fun e c => c.map e
  assumed_map := fun e c => by
    rw [VerifierCertificate.assumed_map]
    exact List.dedup_map_of_injective e.injective _
  proved_map := fun e c => by
    rw [VerifierCertificate.proved_map]
    exact List.dedup_map_of_injective e.injective _
  complete_map := fun _ _ => rfl

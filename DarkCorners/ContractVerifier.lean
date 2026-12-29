module

public import DarkCorners.Core
public import DarkCorners.Problems
public import DarkCorners.Evidence
public import DarkCorners.ContractVerifier.Machine

@[expose] public section

/-- The certificate of a verifier of function contracts. A person writes it.
Each statement is a key of the table of the development.

- `verified`: the functions that have a body. The tool proved each body
  against its contract.
- `assumed_functions`: the functions that have no body. The tool used the
  contract of each one and did not prove it.
- `proves`: the statements that the result of the tool gives.
- `context`: the statements that the result of the tool needs. They are
  platform statements.

The certificate does not say which contract has which statement. That is a
property of the style of the contracts, and the contracts show it.

`given` is for statements that need no tool: the platform gives them. Each
one is assumed and proved, so the result says nothing about it. Use it for a
statement of a specification that is a fact about how the platform runs a
program. The statement is then a platform statement of the implementation,
and a hypothesis of the end-to-end claim in that place. -/
structure VerifierCertificate (K : Type) where
  verified : List String
  assumed_functions : List String
  proves : List K
  other : List (String × K) := []
  context : List K
  description : String
  given : List K := []
  deriving DecidableEq

def VerifierCertificate.assumed {K : Type} (c: VerifierCertificate K) : List K :=
  c.context ++
  c.other.map (·.2) ++
  c.given

def VerifierCertificate.proved {K : Type} (c : VerifierCertificate K) : List K :=
  c.proves ++
  c.given

/-- The same certificate, with each key replaced. -/
def VerifierCertificate.map {K K' : Type} (f : K → K') (c : VerifierCertificate K) :
    VerifierCertificate K' where
  verified := c.verified
  assumed_functions := c.assumed_functions
  proves := c.proves.map f
  other := c.other.map fun (label, k) => (label, f k)
  context := c.context.map f
  description := c.description
  given := c.given.map f

theorem VerifierCertificate.assumed_map {K K' : Type} (f : K → K') (c : VerifierCertificate K) :
    (c.map f).assumed = c.assumed.map f := by
  simp [assumed, map]

theorem VerifierCertificate.proved_map {K K' : Type} (f : K → K') (c : VerifierCertificate K) :
    (c.map f).proved = c.proved.map f := by
  simp [proved, map]

/-- A statement is in the lists of the certificate one time. -/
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

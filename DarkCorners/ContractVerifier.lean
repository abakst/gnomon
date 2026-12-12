import DarkCorners.Core
import DarkCorners.Problems
import DarkCorners.Evidence

/-- The reading of the contract of one function: the statements at the call
and after the call, by their keys. -/
structure FunctionReading (K : Type) where
  function : String
  atCall : List K
  afterCall : List K
  deriving DecidableEq

/-- The certificate of a verifier of function contracts. A person writes the
readings. Each statement is a key of the table of the development. -/
structure VerifierCertificate (K : Type) where
  entry_proved : List (FunctionReading K)
  extern_assumed : List (FunctionReading K)
  other : List (String × K)
  context : List K
  description : String
  deriving DecidableEq

def VerifierCertificate.assumed {K : Type} (c: VerifierCertificate K) : List K :=
  c.context ++
  c.entry_proved.flatMap (·.atCall) ++
  c.extern_assumed.flatMap (·.afterCall) ++
  c.other.map (·.2)

def VerifierCertificate.proved {K : Type} (c : VerifierCertificate K) : List K :=
  c.entry_proved.flatMap (·.afterCall) ++
  c.extern_assumed.flatMap (·.atCall)

instance {K : Type} [DecidableEq K] : Certificate K (VerifierCertificate K) where
  assumed := fun c => c.assumed.toFinset
  proved := fun c => c.proved.toFinset
  complete := fun _ => true
  describe := fun c => c.description

import DarkCorners.Core
import DarkCorners.Problems
import DarkCorners.Evidence

structure FunctionReading (Sig : Signature) (A : Type) where
  function : String
  atCall : List (Stmt Sig A)
  afterCall : List (Stmt Sig A)

structure VerifierCertificate (Sig : Signature) (A : Type) where
  entry_proved : List (FunctionReading Sig A)
  extern_assumed : List (FunctionReading Sig A)
  other : List (String × Stmt Sig A)
  context : List (Stmt Sig A)
  description : String

def VerifierCertificate.assumed (c: VerifierCertificate Sig A) : List (Stmt Sig A) :=
  c.context ++
  c.entry_proved.flatMap (·.atCall) ++
  c.extern_assumed.flatMap (·.afterCall) ++
  c.other.map (·.2)

def VerifierCertificate.proved (c : VerifierCertificate Sig A) : List (Stmt Sig A) :=
  c.entry_proved.flatMap (·.afterCall) ++
  c.extern_assumed.flatMap (·.atCall)

instance {Sig : Signature} {A : Type}: Certificate (Formula (Statement Sig A)) (VerifierCertificate Sig A) where
  assumed := fun c => (VerifierCertificate.assumed c).map (·.statement)
  proved := fun c => (VerifierCertificate.proved c).map (·.statement)
  complete := fun _ => true
  describe := fun c => c.description

import DarkCorners.Problems.Soundness
import Examples.HelloWorld.Model
import Examples.HelloWorld.Proofs

/-!
# hello_world

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal.

Read in this order:

1. `Model.lean`: the phenomena, the statements of each level, and the two
   problems, `system` and `program`.
2. This file: the development and the end-to-end claim.

`Proofs.lean` has the proofs only.
-/

namespace HelloWorld

/-- From `system` to `program`, the environment keeps what it controls and
what it reads, and the machine reads nothing new. The program counter moves
from the machine to the environment: the platform controls it. -/
theorem inward : Problem.Subproblem Sig (Ltl Sig) Justification system program := by
  intro p
  cases p <;> decide

/-- The development has two levels. The cut is on the specifications of
`system`: they are the requirements of `program`. -/
def development :
    Development Sig (Ltl Sig) Justification (Problem.cut Sig (Ltl Sig) Justification system program inward) :=
  .expand system program rfl inward
    (.claim system system_nonVacuous system_consistent system_adequate)
    (.claim program program_nonVacuous program_consistent program_adequate)

/-- The end-to-end claim: the terminal, `putchar`, the platform, and the
statements of the program give the requirements on the terminal. -/
theorem adequate :
    Problem.Adequate Sig (Ltl Sig) Justification
      (Problem.cut Sig (Ltl Sig) Justification system program inward) :=
  development.sound

/-- info: 'HelloWorld.adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adequate

end HelloWorld

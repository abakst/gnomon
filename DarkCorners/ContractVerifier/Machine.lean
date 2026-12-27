module

/-!
# The machine of a program with entry functions and driver functions

A program of this form has entry functions, which its platform calls, and it
calls driver functions, which have no body in the program.

- The platform calls `init` one time. After the return of `init`, it calls
  an entry function again and again. It selects the entry function. It makes
  a call only after the return of the call before: no call is inside
  another. A call that comes while an entry function is open (an interrupt)
  is not in this model.
- An entry function calls driver functions, one at a time, and returns.

This is the usual form of control software. With one entry function it is
`init(); while(1) loop()` of Erbsen, Gruetter, Choi, Wood and Chlipala,
"Integration verification across software and hardware for a simple embedded
system" (PLDI 2021), section 5.2, and `reset` and `step` of Bourke, Brun,
Dagand, Leroy, Pouzet and Rieg, "A formally verified compiler for Lustre"
(PLDI 2017), section 2.2. **Difference:** those sources have one entry
function after the first one. Here the platform selects one of a type `E`.

## The machine

A `Machine D E R G` is the specification of such a program: an automaton on
its calls and returns. `D` is the type of the driver functions, `E` of the
entry functions that the platform calls after `init`, `R` of the results of
the driver functions, and `G` of the ghost, the state of the automaton. `G` is
any type. The updates and the guards are ordinary functions.

| Event | Made by | Update | Guard |
|---|---|---|---|
| `enter e`: call of the entry function `e` | the platform | `Machine.enter` | none |
| `leave e`: return of the entry function `e`, or of `init` (`none`) | the program | `Machine.leave` | `Machine.done`: the program must show it |
| `call d`: call of the driver function `d` | the program | `Machine.call` | `Machine.pre`: the program must show it |
| `ret d r`: return of `d` with the result `r` | the drivers | `Machine.ret` | none |

This is the form of the Aoraï plug-in of Frama-C (Stouls and Prevosto,
"Aoraï plugin tutorial", Frama-C 33.0, sections 3.1 and 5.1): an automaton on
the `CALL` and `RETURN` events of C functions, with variables. That tool
checks the safety part only (section 2.3), and so does this one.
**Differences:**

1. Aoraï has events only for functions with a body, and one `main`. Here the
   events are also the calls of functions with no body, and the platform
   calls the entry functions.
2. Aoraï has control states, and a transition can be absent. Here the machine
   has no control state: it has a ghost, and each event is possible in each
   ghost. A person who needs a control state puts it in the ghost.
3. The machine does not say in which order the platform and the program make
   their events (no call inside another, a return only for a pending call).
   Reason: that order is a fact about how the platform runs a sequential
   program. A development states it as a platform statement, and a context
   can be without the wire of the entry calls.

## The machine in a development

The library does not fix how an event is seen in the phenomena of a context.
A person writes two definitions for a context:

- a ghost (`GStep`, with `gstep%`) that has what is needed to see the events
  of a step, and the ghost `G` with `Machine.steps`;
- the **machine statement** (with `atom%`): at each event of the program,
  `Machine.allows` is true.

The machine statement is then a statement of the context. A leaf of the
development can have it as its specification. The proof that the machine
statement gives the statements of a person is the adequacy claim of that
leaf.

`DarkCorners.ContractVerifier.Presentation` prints the contracts of a
machine for VeriFast.
-/

@[expose] public section

namespace DarkCorners.ContractVerifier

/-- An event of a program with entry functions `E` and driver functions `D`
with results `R`. -/
inductive Event (D E R : Type) where
  /-- The platform calls the entry function `e`. -/
  | enter (e : E)
  /-- The entry function `e` returns. `none` is `init`. -/
  | leave (e : Option E)
  /-- The program calls the driver function `d`. -/
  | call (d : D)
  /-- The driver function `d` returns the result `r`. -/
  | ret (d : D) (r : R)
  deriving DecidableEq, Repr

/-- The specification of a program: an automaton on its calls and returns.
See the text of the module. -/
structure Machine (D E R G : Type) where
  /-- The ghost at the call of `init`. -/
  first : G
  /-- The ghost after the call of an entry function. -/
  enter : E → G → G := fun _ g => g
  /-- The ghost after the return of an entry function or of `init`. -/
  leave : G → G := id
  /-- The ghost after the call of a driver function. -/
  call : D → G → G := fun _ g => g
  /-- The ghost after the return of a driver function with a result. -/
  ret : D → R → G → G := fun _ _ g => g
  /-- What a call of a driver function needs. The program must show it. -/
  pre : D → G → Bool := fun _ _ => true
  /-- What the return of an entry function needs (`none`: of `init`). The
  program must show it. -/
  done : Option E → G → Bool := fun _ _ => true

namespace Machine

variable {D E R G : Type}

/-- The ghost after an event. -/
def step (m : Machine D E R G) (g : G) : Event D E R → G
  | .enter e => m.enter e g
  | .leave _ => m.leave g
  | .call d => m.call d g
  | .ret d r => m.ret d r g

/-- The ghost after a list of events. A step of a behavior can have more
than one event: an event of the program and an event of its environment. -/
def steps (m : Machine D E R G) (g : G) (es : List (Event D E R)) : G :=
  es.foldl m.step g

/-- The guard of an event, in the ghost before the event. An event that the
program does not make has no guard. -/
def allows (m : Machine D E R G) (g : G) : Event D E R → Bool
  | .leave e => m.done e g
  | .call d => m.pre d g
  | .enter _ | .ret _ _ => true

/-- Each event of the list has its guard, from the ghost `g`. -/
def accepts (m : Machine D E R G) (g : G) : List (Event D E R) → Bool
  | [] => true
  | e :: es => m.allows g e && m.accepts (m.step g e) es

@[simp] theorem steps_nil (m : Machine D E R G) (g : G) : m.steps g [] = g := rfl

@[simp] theorem steps_cons (m : Machine D E R G) (g : G) (e : Event D E R)
    (es : List (Event D E R)) : m.steps g (e :: es) = m.steps (m.step g e) es := rfl

theorem steps_append (m : Machine D E R G) (g : G) (es es' : List (Event D E R)) :
    m.steps g (es ++ es') = m.steps (m.steps g es) es' := by
  simp [steps, List.foldl_append]

/-- A list of events with a guard for each is two such lists. -/
theorem accepts_append (m : Machine D E R G) (g : G) (es es' : List (Event D E R)) :
    m.accepts g (es ++ es') = (m.accepts g es && m.accepts (m.steps g es) es') := by
  induction es generalizing g with
  | nil => simp [accepts]
  | cons e es ih => simp [accepts, ih, Bool.and_assoc]

end Machine

end DarkCorners.ContractVerifier

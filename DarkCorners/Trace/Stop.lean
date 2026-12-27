module

public import DarkCorners.Trace.StutterClosed
public import DarkCorners.Trace.GameProgram

/-!
# The world stops: a general proof that the machine cannot make `W` false

The game form of "consistent" asks that the domain knowledge `W` is receptive
for the environment: from each prefix of a behavior of `W`, the environment
can keep `W` true, whatever the machine does. For many `W` one strategy does
it: the environment stops. It changes nothing that it controls. This file has
the theorem for that case, so an example does not prove it by hand.

- `t.stop k`: the trace `t` to the instant `k`, with the state at `k` at each
  later instant.
- `Ltl.Stops true φ`: a condition on the form of `φ`. Each trace of `φ` that
  stops is a trace of `φ` (`Ltl.sat_stop`). `□`, `∧`, weak until and
  implication from a formula of the other form are of this form. `◇` is not:
  a trace that stops can lose the instant that `◇` needs. `Ltl.Stops false φ`
  is the other direction, for the left side of an implication.
- `Stmt.Frozen X s`: the statement `s` stays true, if the player `X` stops and
  the other side goes on. Two cases give it:
  - the statement reads only what `X` controls, and its formula has the form
    `Ltl.Stops true` (`Stmt.Frozen.of_stops`);
  - the statement reads the first state only (`Stmt.Frozen.of_first`).
- `Problem.knowledge_receptive_of_frozen`: if each statement of `W` is
  frozen for the environment, `W` is receptive for the environment.

The condition on the form is sufficient, not necessary. A statement with a
ghost is not in it: this file has no theorem for the history of a ghost on a
trace that stops.
-/

@[expose] public section

open DarkCorners

section
variable {Sig : Signature} {G : Type}

/-! ## A trace that stops -/

/-- The trace `t` to the instant `k`, and the state at `k` at each later
instant. -/
def Trace.stop (t : Trace Sig) (k : Nat) : Trace Sig :=
  fun n => t (min n k)

/-- The history of a ghost, stopped in the same way. -/
def hstop (h : Nat → G) (k : Nat) : Nat → G :=
  fun n => h (min n k)

theorem Trace.drop_stop (t : Trace Sig) (k n : Nat) :
    (t.stop k).drop n = (t.drop (min n k)).stop (k - min n k) := by
  funext i
  show t (min (n + i) k) = t (min n k + min i (k - min n k))
  congr 1
  omega

theorem hdrop_hstop (h : Nat → G) (k n : Nat) :
    hdrop (hstop h k) n = hstop (hdrop h (min n k)) (k - min n k) := by
  funext i
  show h (min (n + i) k) = h (min n k + min i (k - min n k))
  congr 1
  omega

/-! ## The form of a formula -/

/-- The form of a formula. With `true`: a trace of the formula that stops is
a trace of the formula. With `false`: the other direction. Each action reads
one state. -/
def Ltl.Stops : Bool → Ltl Sig G → Prop
  | _, .action a => a.OneState
  | b, .not φ => φ.Stops (!b)
  | b, .and φ ψ => φ.Stops b ∧ ψ.Stops b
  | _, .next _ => False
  | true, .always φ => φ.Stops true
  | false, .always _ => False
  | true, .eventually _ => False
  | false, .eventually φ => φ.Stops false
  | true, .weakUntil φ ψ => φ.Stops true ∧ ψ.Stops true
  | false, .weakUntil _ _ => False

/-- A formula of the form `Stops true` stays true when the trace stops. A
formula of the form `Stops false` that is true on the stopped trace is true
on the trace. -/
theorem Ltl.sat_stop (φ : Ltl Sig G) : ∀ (b : Bool), φ.Stops b →
    ∀ (h : Nat → G) (t : Trace Sig) (k : Nat),
      (b = true → φ.sat h t → φ.sat (hstop h k) (t.stop k)) ∧
        (b = false → φ.sat (hstop h k) (t.stop k) → φ.sat h t) := by
  induction φ with
  | action a =>
    intro b one h t k
    have e : (Ltl.action a).sat (hstop h k) (t.stop k) ↔ (Ltl.action a).sat h t := by
      show a.holds (h (min 0 k)) (t (min 0 k)) (t (min 1 k)) ↔ a.holds (h 0) (t 0) (t 1)
      rw [Nat.zero_min]
      exact one _ _ _ _
    exact ⟨fun _ => e.mpr, fun _ => e.mp⟩
  | not φ ih =>
    intro b hs h t k
    cases b with
    | true => exact ⟨fun _ hn hp => hn ((ih false hs h t k).2 rfl hp), nofun⟩
    | false => exact ⟨nofun, fun _ hn hp => hn ((ih true hs h t k).1 rfl hp)⟩
  | and φ ψ ihφ ihψ =>
    intro b hs h t k
    exact ⟨fun hb hp => ⟨(ihφ b hs.1 h t k).1 hb hp.1, (ihψ b hs.2 h t k).1 hb hp.2⟩,
      fun hb hp => ⟨(ihφ b hs.1 h t k).2 hb hp.1, (ihψ b hs.2 h t k).2 hb hp.2⟩⟩
  | next φ _ => exact fun b hs => by cases b <;> exact hs.elim
  | always φ ih =>
    intro b hs h t k
    cases b with
    | false => exact hs.elim
    | true =>
      refine ⟨fun _ hp n => ?_, nofun⟩
      show φ.sat (hdrop (hstop h k) n) ((t.stop k).drop n)
      rw [hdrop_hstop, Trace.drop_stop]
      exact (ih true hs _ _ _).1 rfl (hp (min n k))
  | eventually φ ih =>
    intro b hs h t k
    cases b with
    | true => exact hs.elim
    | false =>
      refine ⟨nofun, fun _ ⟨n, hn⟩ => ⟨min n k, ?_⟩⟩
      have hn : φ.sat (hdrop (hstop h k) n) ((t.stop k).drop n) := hn
      rw [hdrop_hstop, Trace.drop_stop] at hn
      exact (ih false hs _ _ _).2 rfl hn
  | weakUntil φ ψ ihφ ihψ =>
    intro b hs h t k
    cases b with
    | false => exact hs.elim
    | true =>
      refine ⟨fun _ hp n no => ?_, nofun⟩
      show φ.sat (hdrop (hstop h k) n) ((t.stop k).drop n)
      rw [hdrop_hstop, Trace.drop_stop]
      refine (ihφ true hs.1 _ _ _).1 rfl (hp (min n k) fun j hj hψ => ?_)
      have hjk : min j k = j := by omega
      refine no j (by omega) ?_
      show ψ.sat (hdrop (hstop h k) j) ((t.stop k).drop j)
      rw [hdrop_hstop, Trace.drop_stop, hjk]
      exact (ihψ true hs.2 _ _ _).1 rfl hψ

end

/-! ## Statements -/

section
variable {Sig : Signature} {A : Type}

/-- The statement stays true, if the player `X` stops at the instant `k` and
the other side goes on: `u` is `t` to the instant `k` in what `X` sees, and
from `k` no step of `u` changes what `X` controls. -/
def Stmt.Frozen (X : Game.Player Sig A) (s : Stmt Sig (Temporal Sig)) : Prop :=
  ∀ (i : Interpretation Sig (Trace Sig)) (t u : Trace Sig) (k : Nat),
    satisfies_formula (⟨i, t⟩ : Structure Sig (Trace Sig)) s.statement →
    (∀ n, n ≤ k → ∀ p ∈ X.sees, u n p = t n p) →
    (∀ n, k ≤ n → ∀ p ∈ X.controls, u (n + 1) p = u n p) →
    satisfies_formula (⟨i, u⟩ : Structure Sig (Trace Sig)) s.statement

/-- A statement that reads only what the player controls, with a formula of
the form `Ltl.Stops true`, is frozen. -/
theorem Stmt.Frozen.of_stops {X : Game.Player Sig A} {s : Stmt Sig (Temporal Sig)}
    {φ : Ltl Sig} (hs : s.statement = .atom (.formal (Temporal.ofLtl φ)))
    (stops : φ.Stops true) (scope : ∀ p ∈ φ.scope, p ∈ X.controls) : s.Frozen X := by
  intro i t u k ht view still
  rw [hs] at ht ⊢
  have at_k : ∀ n, k ≤ n → ∀ p ∈ φ.scope, u n p = t k p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun p hp => view k (Nat.le_refl k) p (X.controls_sees (scope p hp))
    | succ n hn ih => exact fun p hp => (still n hn p (scope p hp)).trans (ih p hp)
  have agree : Trace.agree φ.scope (t.stop k) u := by
    intro n p hp
    show t (min n k) p = u n p
    rcases Nat.le_total n k with h | h
    · rw [Nat.min_eq_left h]
      exact (view n h p (X.controls_sees (scope p hp))).symm
    · rw [Nat.min_eq_right h]
      exact (at_k n h p hp).symm
  exact ((Temporal.ofLtl φ).depends _ _ agree).mp
    ((φ.sat_stop true stops (fun _ => ()) t k).1 rfl ht)

/-- A statement that is one action on the first state, which the player
sees, is frozen. -/
theorem Stmt.Frozen.of_first {X : Game.Player Sig A} {s : Stmt Sig (Temporal Sig)}
    {a : Action Sig} (hs : s.statement = .atom (.formal (Temporal.ofLtl (.action a))))
    (one : a.OneState) (scope : ∀ p ∈ a.scope, p ∈ X.sees) : s.Frozen X := by
  intro i t u k ht view _
  rw [hs] at ht ⊢
  have ht : a.holds () (t 0) (t 1) := ht
  show a.holds () (u 0) (u 1)
  have first : ∀ p ∈ a.scope, u 0 p = t 0 p := fun p hp => view 0 (Nat.zero_le k) p (scope p hp)
  exact (one _ _ _ _).mp ((a.depends () (u 0) (u 0) (t 0) (t 0) first first).mpr
    ((one _ _ _ _).mp ht))

/-- A list of frozen statements stays true, if the player stops and the
other side goes on. -/
theorem holds_of_frozen {K : Type} {X : Game.Player Sig A}
    {stmts : Table K (Stmt Sig (Temporal Sig))} {ks : List K}
    (frozen : ∀ k ∈ ks, (stmts k).Frozen X) (i : Interpretation Sig (Trace Sig))
    {t u : Trace Sig} {k : Nat} (ht : Holds (⟨i, t⟩ : Structure Sig (Trace Sig)) stmts ks)
    (view : ∀ n, n ≤ k → ∀ p ∈ X.sees, u n p = t n p)
    (still : ∀ n, k ≤ n → ∀ p ∈ X.controls, u (n + 1) p = u n p) :
    Holds (⟨i, u⟩ : Structure Sig (Trace Sig)) stmts ks :=
  fun s hs => frozen s hs i t u k (ht s hs) view still

end

/-! ## The domain knowledge of a problem -/

section
variable {Γ : Context Temporal}

/-- `Stmt.Frozen.of_stops` for the environment of a problem. The condition on
the scope is about the classes of the phenomena: Lean can calculate it. -/
theorem Problem.frozen_of_stops (P : Problem Γ) {k : Γ.K} {φ : Ltl Γ.signature}
    (hs : (Γ.stmts k).statement = .atom (.formal (Temporal.ofLtl φ))) (stops : φ.Stops true)
    (scope : ∀ p ∈ φ.scope, Γ.diagram.classOf P.machine p ∈ envControls) :
    (Γ.stmts k).Frozen P.envPlayer :=
  .of_stops hs stops scope

/-- `Stmt.Frozen.of_first` for the environment of a problem. -/
theorem Problem.frozen_of_first (P : Problem Γ) {k : Γ.K} {a : Action Γ.signature}
    (hs : (Γ.stmts k).statement = .atom (.formal (Temporal.ofLtl (.action a))))
    (one : a.OneState) (scope : ∀ p ∈ a.scope, Γ.diagram.classOf P.machine p ∈ envReads) :
    (Γ.stmts k).Frozen P.envPlayer :=
  .of_first hs one scope

/-- **The machine cannot make `W` false, if `W` stays true when the
environment stops.** Each statement of `W` is frozen for the environment:
then `W` is receptive for the environment. The strategy of the environment
changes nothing. -/
theorem Problem.knowledge_receptive_of_frozen (P : Problem Γ) (i : Γ.Interp Trace)
    (frozen : ∀ k ∈ P.W, (Γ.stmts k).Frozen P.envPlayer) :
    P.envPlayer.Receptive (Game.fromInit (P.knowledge i)) :=
  Game.Player.receptive_fromInit_of_program _ (P.knowledge_viewClosed i)
    (Game.Program.idle _ false rfl) fun _ _ _ _ ht view run =>
      holds_of_frozen frozen i ht view (Game.Program.idle_runFrom run)

end

/-- Proves `Ltl.Stops true φ` for a formula whose actions are made with
`atom%`. -/
macro "stops" : tactic =>
  `(tactic| repeat' (first
    | exact fun _ _ _ _ => Iff.rfl
    | refine ⟨?_, ?_⟩))

module

public import Mathlib.Data.Fin.VecNotation
public import DarkCorners.Problems.Development

/-!
# Join

`join` splits a problem into parts for one machine. Each part is a problem
with the same machine, a part of the domain knowledge, and its own
requirements. The requirements of a part are statements about what the machine
does: a designed behavior. The parts are side by side: no part is below
another part.

    W, B₁ ∪ … ∪ Bₙ ⊢ R        Wⱼ, Sⱼ ⊢ Bⱼ  for each part j        Wⱼ ⊆ W
    ──────────────────────────────────────────────────────────────────
                         W, S₁ ∪ … ∪ Sₙ ⊢ R

The rule has two obligations:

1. the domain knowledge of the goal and the requirements of all parts give
   the requirements of the goal;
2. the union of the specifications is consistent for the goal, for the
   consistency notion of the development.

The second does not follow from the parts. With relative consistency, the
machine can satisfy each specification alone when it cannot satisfy the
union: see `Examples/Join.lean`.

The requirements of a part have the scope of requirements: they can read what
the environment of the machine reads. A statement of the domain knowledge can
be in more than one part.
-/

@[expose] public section

open DarkCorners

variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] {N : ConsistencyNotion F B} {Γ : Context F}

/-- The requirements of all parts, as one list with a name. -/
def Problem.designed {n : Nat} (name : String) (parts : Fin n → Problem Γ) : Solution Γ.K :=
  ⟨name, Keys.unionFin fun j => (parts j).R⟩

/-- The union of the specifications of the parts. -/
def Solution.union {K : Type} [DecidableEq K] {n : Nat} (name : String)
    (S : Fin n → Solution K) : Solution K :=
  ⟨name, Keys.unionFin fun j => (S j).S⟩

section
variable {M K X : Type} [Models M X] [DecidableEq K] (m : M) (t : Table K X)

/-- A union of lists holds exactly when each list holds. -/
theorem holds_biUnion {n : Nat} (f : Fin n → List K) :
    Holds m t (Keys.unionFin f) ↔ ∀ j, Holds m t (f j) :=
  ⟨fun h j k hk => h k (Keys.mem_unionFin.mpr ⟨j, hk⟩),
    fun h k hk => by
      obtain ⟨j, hj⟩ := Keys.mem_unionFin.mp hk
      exact h j k hj⟩

end

/-- Join: split the goal `G` into `parts` for the same machine. `name` is the
name of the combined specification. See the header of this file. -/
def Rule.join (G : Problem Γ) {n : Nat} (parts : Fin n → Problem Γ) (name : String)
    (machine : ∀ j, (parts j).machine = G.machine := by decide)
    (knowledge : ∀ j, (parts j).W ⊆ G.W := by decide) : Rule N Γ := .within {
  name := "join"
  goal := G
  arity := n
  subproblem := parts
  combine := fun S => Solution.union name S
  obligations := fun S =>
    [.adequate G (Problem.designed name parts), .consistent N G (Solution.union name S)]
  solvesAt := fun i S side hsub => by
    refine ⟨?_, ?_, side (.consistent N G (Solution.union name S)) (by simp)⟩
    -- Each specification is in scope: the machine is the same.
    · intro k hk p hp
      obtain ⟨j, hj⟩ := Keys.mem_unionFin.mp hk
      have h := (hsub j).1 k hj p hp
      unfold Problem.phenomenonClass at h ⊢
      rw [machine j] at h
      exact h
    -- Each part gives its requirements, and these give the requirements of `G`.
    · intro r hr b hWS
      rw [holds_union] at hWS
      refine (Claim.satisfies_adequate i G (Problem.designed name parts)).mp
        (side (.adequate G (Problem.designed name parts)) (by simp)) r hr b
        ((holds_union _ _ _ _).mpr ⟨hWS.1, ?_⟩)
      intro k hk
      obtain ⟨j, hj⟩ := Keys.mem_unionFin.mp hk
      exact (hsub j).2.1 k hj b ((holds_union _ _ _ _).mpr
        ⟨hWS.1.mono (knowledge j), fun k' hk' =>
          hWS.2 k' (Keys.mem_unionFin.mpr ⟨j, hk'⟩)⟩)
  introduced := ∅
  knows := fun _ _ _ _ h j => h.mono (List.Subset.trans (knowledge j) Keys.subset_union_left)
  refines := fun _ _ _ _ _ _ hS k hk => by
    obtain ⟨j, hj⟩ := Keys.mem_unionFin.mp hk
    exact hS j k hj }

/-- A value for each of two positions. -/
def Fin.both {α : Fin 2 → Sort*} (a : α 0) (b : α 1) : ∀ j, α j
  | 0 => a
  | 1 => b

/-- `G` as a join of `parts`, with a development of each part. -/
def Development.join (G : Problem Γ) {n : Nat} (parts : Fin n → Problem Γ) (name : String)
    (subs : ∀ j, Development N (parts j))
    (machine : ∀ j, (parts j).machine = G.machine := by decide)
    (knowledge : ∀ j, (parts j).W ⊆ G.W := by decide) : Development N G :=
  .apply (Rule.join G parts name machine knowledge) subs

/-- Evidence for a use of `join`: for its two obligations, and for the
development of each part. -/
def Development.Evidence.join {J : ∀ Γ : Context F, Justification (Claim B Γ)}
    {G : Problem Γ} {n : Nat} {parts : Fin n → Problem Γ} {name : String}
    {subs : ∀ j, Development N (parts j)} {s : ∀ j, (subs j).Solutions}
    {machine : ∀ j, (parts j).machine = G.machine} {knowledge : ∀ j, (parts j).W ⊆ G.W}
    (adequate : J Γ (.adequate G (Problem.designed name parts)))
    (consistent : J Γ (.consistent N G
      (Solution.union name fun j => (subs j).solution (s j))))
    (below : ∀ j, (subs j).Evidence J (s j)) :
    (Development.join G parts name subs machine knowledge).Evidence J s :=
  (.cons adequate (.cons consistent .nil), fun j => (.nil, below j))

import Examples.LanderSteps.Programs

/-!
# lander with steps: the obligations of the development

A reviewer does not need to read this file. It has the proof of each
obligation of the development in `Examples/LanderSteps.lean`.

| Rule | Obligation | Theorem |
|---|---|---|
| `refineNarrow` | the design is adequate | `LanderSteps.design_adequate` |
| | the descent control cannot make the domain knowledge false, some play satisfies it, and the domain knowledge and the design are closed under stuttering | `LanderSteps.knowledge_side` |
| | the drivers, the clock and the engines have a strategy for the statements about them | `inside_realizable` |
| `join` | the two designed behaviors give the design | `join_adequate` |
| | one software has a strategy for the two specifications, and the environment of the software can keep its domain knowledge true | `join_consistent` |
| leaf, function part | adequate, consistent, not vacuous | `function_part_adequate`, `function_part_consistent`, `function_part_nonVacuous` |
| leaf, timing part | adequate, consistent, not vacuous | `timing_part_adequate`, `timing_part_consistent`, `timing_part_nonVacuous` |

`Descent.lean` has a behavior that satisfies each hypothesis of the
end-to-end claim.
-/

open DarkCorners

namespace LanderSteps.Architecture

/-! ## The three players -/

/-- The flight software. -/
abbrev softPlayer : Game.Player Sig Bool := ctx.machinePlayer ({.software} : Finset Dom)

/-- The drivers, the clock and the engines. -/
abbrev servePlayer : Game.Player Sig Bool :=
  ctx.machinePlayer ({.engine, .drivers, .clock} : Finset Dom)

/-- The environment of the flight software: the lander, the legs, the radar,
the drivers, the clock and the engines. -/
abbrev worldPlayer : Game.Player Sig Bool := ctx.envPlayer ({.software} : Finset Dom)

theorem soft_sees : ∀ p ∈ softSees, p ∈ softPlayer.sees := by
  show ∀ p ∈ softSees, diagram.classOf ({.software} : Finset Dom) p ∈ machineReads
  decide

theorem serve_sees : ∀ p ∈ serveSees, p ∈ servePlayer.sees := by
  show ∀ p ∈ serveSees,
    diagram.classOf ({.engine, .drivers, .clock} : Finset Dom) p ∈ machineReads
  decide

theorem world_sees : ∀ p : Phen, p ∈ worldPlayer.sees := by
  show ∀ p : Phen, diagram.classOf ({.software} : Finset Dom) p ∈ envReads
  decide

theorem soft_controls : call ∈ softPlayer.controls ∧ cbit ∈ softPlayer.controls ∧
    rbit ∉ softPlayer.controls := by
  show diagram.classOf ({.software} : Finset Dom) call ∈ machineControls ∧
    diagram.classOf ({.software} : Finset Dom) cbit ∈ machineControls ∧
    diagram.classOf ({.software} : Finset Dom) rbit ∉ machineControls
  decide

theorem serve_controls : cutoff ∈ servePlayer.controls ∧ result ∈ servePlayer.controls ∧
    rbit ∈ servePlayer.controls ∧ period ∈ servePlayer.controls := by
  show diagram.classOf ({.engine, .drivers, .clock} : Finset Dom) cutoff ∈ machineControls ∧
    diagram.classOf ({.engine, .drivers, .clock} : Finset Dom) result ∈ machineControls ∧
    diagram.classOf ({.engine, .drivers, .clock} : Finset Dom) rbit ∈ machineControls ∧
    diagram.classOf ({.engine, .drivers, .clock} : Finset Dom) period ∈ machineControls
  decide

theorem world_controls : cutoff ∈ worldPlayer.controls ∧ result ∈ worldPlayer.controls ∧
    rbit ∈ worldPlayer.controls ∧ period ∈ worldPlayer.controls ∧
    landed ∈ worldPlayer.controls ∧ deploying ∈ worldPlayer.controls ∧
    sensor ∈ worldPlayer.controls ∧ low ∈ worldPlayer.controls := by
  show diagram.classOf ({.software} : Finset Dom) cutoff ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) result ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) rbit ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) period ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) landed ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) deploying ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) sensor ∈ envControls ∧
    diagram.classOf ({.software} : Finset Dom) low ∈ envControls
  decide

/-! ## What the programs win -/

/-- The software has a strategy for the function part of each design, and
for the specification of the timing part if each call returns. `keep` is
true for the latching design. -/
theorem soft_wins (keep : Bool) :
    softPlayer.Realizable {t | FunctionB keep t ∧ PassShort t ∧ (ReplyW t → TimingP t)} :=
  (softProgram keep softPlayer (Set.mem_singleton _) soft_sees).realizable (e := false)
    (by simp [Context.machinePlayer]) fun _ _ run =>
      have r := softRun_of_run soft_controls.1 soft_controls.2.1 soft_controls.2.2 run
      ⟨r.function, r.short, r.timingP⟩

/-- The drivers, the clock and the engines have a strategy for the statements
about them. -/
theorem serve_wins :
    servePlayer.Realizable {t | DriversW t ∧ EngineW t ∧ ClockW t ∧ ReplyW t} :=
  (serveProgram servePlayer true (Set.mem_singleton _) serve_sees).realizable (e := false)
    (by simp [Context.machinePlayer]) fun t _ run => by
      have sv := served_of_run serve_controls.1 serve_controls.2.1 serve_controls.2.2.1
        serve_controls.2.2.2 run
      have zero : ∀ {n : Nat}, n ≤ 0 → n = 0 := fun h => by omega
      exact ⟨sv.drivers fun n hn => zero hn ▸ driversAt_zero t,
        sv.engine fun n hn => zero hn ▸ engineAt_zero t,
        ⟨sv.inPass fun n hn => zero hn ▸ inPassAt_zero t, sv.runs⟩, sv.reply⟩

/-! ## The environment of the software keeps its domain knowledge true -/

theorem histRun_congr {t u : Trace Sig} {n : Nat} (h : ∀ j, j < n → u j = t j) :
    histRun u n = histRun t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Hist.next (histRun u n) (u n call) (u n cbit) (u n rbit) (u n period) = _
    rw [ih fun j hj => h j (by omega), h n (Nat.lt_succ_self n)]
    rfl

theorem cutRun_congr {t u : Trace Sig} {n : Nat} (h : ∀ j, j < n → u j = t j) :
    cutRun u n = cutRun t n := by
  cases n with
  | zero => rfl
  | succ n =>
    show u n cutoff = t n cutoff
    rw [h n (Nat.lt_succ_self n)]

/-- What the program of the drivers, the clock and the engines keeps: `u` is
`t` to an instant, and from that instant it is a fair run of the program, in
which the lander, the legs and the radar do not change. -/
def Rescued (t u : Trace Sig) : Prop :=
  (DriversW t → DriversW u) ∧ (EngineW t → EngineW u) ∧ (ClockW t → ClockW u) ∧ ReplyW u ∧
    (WorldW (system t) → WorldW (system u)) ∧ (NaiveW (system t) → NaiveW (system u))

theorem rescued {t u : Trace Sig} {k : Nat} {own : Nat → Prop} (same : ∀ n, n ≤ k → u n = t n)
    (run : (serveProgram worldPlayer false (Set.mem_singleton _)
      fun p _ => world_sees p).RunFrom k u own) : Rescued t u := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := world_controls
  have sv := served_of_run c₁ c₂ c₃ c₄ run
  have hist : ∀ n, n ≤ k → histRun u n = histRun t n := fun n hn =>
    histRun_congr fun j hj => same j (by omega)
  have cut : ∀ n, n ≤ k → cutRun u n = cutRun t n := fun n hn =>
    cutRun_congr fun j hj => same j (by omega)
  refine ⟨fun d => sv.drivers fun n hn => ?_, fun e => sv.engine fun n hn => ?_,
    fun c => ⟨sv.inPass fun n hn => ?_, sv.runs⟩, sv.reply, fun w => ?_, fun w => ?_⟩
  · have := driversW_iff.mp d n
    unfold DriversAt Returned at this ⊢
    rw [hist n hn, same n hn]
    exact this
  · have := e n
    unfold EngineAt
    rw [hist n hn, cut n hn, same n hn]
    exact this
  · have := c.inPass n
    unfold InPassAt Ticked
    rw [hist n hn, same n hn]
    exact this
  · refine w.frozen (k := k)
      (fun n hn => congrArg (State.restrict diagramRefinement.hom) (same n hn))
      fun n hn => ⟨?_, ?_, ?_, ?_⟩
    · exact serve_keeps run (p := landed) (fun _ _ => rfl) c₅ n hn
    · exact serve_keeps run (p := deploying) (fun _ _ => rfl) c₆ n hn
    · exact serve_keeps run (p := sensor) (fun _ _ => rfl) c₇ n hn
    · exact serve_keeps run (p := low) (fun _ _ => rfl) c₈ n hn
  · refine w.frozen (k := k)
      (fun n hn => congrArg (State.restrict diagramRefinement.hom) (same n hn))
      fun n hn => ⟨?_, ?_, ?_, ?_⟩
    · exact serve_keeps run (p := landed) (fun _ _ => rfl) c₅ n hn
    · exact serve_keeps run (p := deploying) (fun _ _ => rfl) c₆ n hn
    · exact serve_keeps run (p := sensor) (fun _ _ => rfl) c₇ n hn
    · exact serve_keeps run (p := low) (fun _ _ => rfl) c₈ n hn

/-- A list of statements of this level with no informal statement is closed
under stuttering, for each reading: each formal statement is
(`stutterClosed`). The game form asks this of the domain knowledge and of
the specification. -/
theorem closed (ks : List ctx.K)
    (formal : ∀ k ∈ ks, (ctx.stmts k).statement.formalOnly = true)
    (i : Interpretation Sig (Trace Sig)) :
    StutterClosed {t : Trace Sig | Holds (⟨i, t⟩ : ctx.Model Trace) ctx.stmts ks} :=
  holds_stutterClosed_formal ctx.stmts ks (fun k _ => stutterClosed k) formal i

/-- The domain knowledge of a problem of the software is receptive for its
environment, apart from the first state, if the rescue keeps it. -/
theorem env_receptive {P : Problem ctx} (hm : P.machine = {.software})
    (i : Interpretation Sig (Trace Sig))
    (keep : ∀ t u : Trace Sig, t ∈ P.knowledge i → Rescued t u → u ∈ P.knowledge i) :
    P.envPlayer.Receptive (Game.fromInit (P.knowledge i)) := by
  have closed : (ctx.envPlayer P.machine).ViewClosed (P.knowledge i) := P.knowledge_viewClosed i
  show (ctx.envPlayer P.machine).Receptive _
  rw [hm] at closed ⊢
  exact Game.Player.receptive_fromInit_of_program _ closed
    (serveProgram worldPlayer false (Set.mem_singleton _) fun p _ => world_sees p)
    fun t u k own ht view run =>
      keep t u ht (rescued (fun n hn => funext fun p => view n hn p (world_sees p)) run)

/-! ## A play in which nothing changes

The game form asks that some play that respects control satisfies the domain
knowledge. In `still` the lander is on the surface and nothing changes. A
trace in which nothing changes is a play for each machine. -/

/-- A state with the lander on the surface, and the engines not shut
down. -/
def start : State Sig := fun p =>
  match p with
  | ⟨.body, _⟩ => true
  | ⟨.legs, .sensor⟩ => true
  | ⟨.legs, .deploying⟩ => false
  | ⟨.radar, _⟩ => true
  | ⟨.engine, _⟩ => false
  | ⟨.drivers, _⟩ => false
  | ⟨.clock, _⟩ => false
  | ⟨.software, .call⟩ => Fn.finish
  | ⟨.software, .cbit⟩ => false

/-- The behavior in which nothing changes. -/
def still : Trace Sig := fun _ => start

theorem still_no_call (n : Nat) : ¬Called still n := by
  cases n with
  | zero => exact not_called_zero still
  | succ n => exact fun h => (called_iff still n).mp h rfl

theorem still_not_pending (n : Nat) : (histRun still n).pending = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨c, -, hc, -⟩ := called_of_pending n h
  exact still_no_call c hc

/-- In `still` the domain knowledge of the software is true, and the software
issues no call. -/
theorem still_spec : WorldW (system still) ∧ DriversW still ∧ EngineW still ∧ ClockW still ∧
    ReplyW still ∧ FunctionB false still ∧ PassShort still := by
  have nr : ∀ n, ¬Returned still n := fun n => by
    cases n with
    | zero => simp [Returned, histRun, Hist.returned]
    | succ n => simp [Returned, histRun, Hist.returned, Hist.next, still]
  have nc : ∀ n, ¬(callsRun false still n).called (still n cbit) = true := fun n h =>
    still_no_call n (by rw [called_eq] at h; exact h)
  refine ⟨⟨⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun n h => ?_, fun n h => ?_⟩, fun n h => ?_, rfl⟩,
    ⟨fun n h => absurd h (nr n), fun n h => absurd h.1 (nr n), fun n h => absurd h.1 (nr n),
      fun n h => absurd h.1 (nr n)⟩,
    fun n h => Bool.noConfusion (show false = true from h.2.2),
    ⟨fun n h => ?_, fun n => ⟨0, by simp [Hist.waiting, still_not_pending]⟩⟩,
    fun n => ⟨0, by simp [Hist.busy, still_not_pending]⟩,
    ⟨fun n h => absurd h.1 (nc n), fun n h => absurd h.1 (nc n)⟩,
    (passShort_iff _).mpr fun n h => absurd h (still_no_call n)⟩
  · exact Bool.noConfusion (show true = false from h.2)
  · exact Bool.noConfusion (show false = true from h)
  · exact Bool.noConfusion (show false = true from h)
  · cases n with
    | zero => exact absurd h (by simp [histRun, Hist.ticked])
    | succ n => exact absurd rfl ((ticked_iff still n).mp h)

/-- `still` is a play for the domain knowledge of a problem. -/
theorem still_play {P : Problem ctx} {i : Interpretation Sig (Trace Sig)}
    (h : still ∈ P.knowledge i) : P.envPlayer.HasPlay (P.knowledge i) :=
  Game.Player.hasPlay_const _ false start h

/-! ## The obligations -/


/-- The domain knowledge of the software, in ordinary Lean. -/
theorem software_iff (m : M) : Holds m ctx.stmts software.W ↔
    WorldW (system m.behavior) ∧ DriversW m.behavior ∧ EngineW m.behavior ∧
      ClockW m.behavior ∧ ReplyW m.behavior := by
  show Holds m ctx.stmts (endToEnd.W.map refinement.key ∪ insideControl) ↔ _
  rw [holds_union, world_iff, inside_iff]

/-- **The obligation of `refineNarrow` about the parts that left the
machine.** The drivers, the clock and the engines have a strategy that makes
the statements about them true. -/
theorem inside_realizable (i : Interpretation Sig (Trace Sig)) :
    (ctx.machinePlayer ((endToEnd.lift refinement).machine \ software.machine)).Realizable
      {t | t ∈ (endToEnd.lift refinement).knowledge i →
        t ∈ (⟨software.name, software.W⟩ : Solution ctx.K).traces i} := by
  have e : (endToEnd.lift refinement).machine \ software.machine =
      ({.engine, .drivers, .clock} : Finset Dom) := by
    decide
  rw [e]
  refine serve_wins.mono fun t ⟨d, en, c, r⟩ hW => ?_
  show Holds ⟨i, t⟩ ctx.stmts (endToEnd.W.map refinement.key ∪ insideControl)
  exact (holds_union _ _ _ _).mpr ⟨hW, (inside_iff ⟨i, t⟩).mpr ⟨d, en, c, r⟩⟩

/-- **Obligation 1 of the join.** The proof uses `World.slow_descent`, the
statements about the drivers, the clock and the engines, and the two designed
behaviors. `Schedule.pass_fits` and `Function.pass_short` give that no entry
function is open at each tick (`timing_design`). -/
theorem join_adequate :
    (Problem.designed "software" parts).Adequate (B := Trace Sig) software :=
  adequate_of_holds fun m h => by
    obtain ⟨hW, hB⟩ := (holds_union _ _ _ _).mp h
    have hB' := (holds_biUnion m ctx.stmts fun j => (parts j).R).mp hB
    obtain ⟨w, d, e, c, r⟩ := (software_iff m).mp hW
    obtain ⟨f, ps⟩ := (filter_iff m).mp (hB' 0)
    have tm : TimingS m.behavior := (timingS_iff_parts _).mpr ⟨(timingP_iff m).mp (hB' 1), ps⟩
    exact (design_iff m).mpr (filter_design w d e c r f (timing_design c tm))

/-- The specifications of the two parts, as one list. -/
abbrev joined : Solution ctx.K := Solution.union "software" ![function.solution, timing.solution]

theorem joined_holds (m : M) :
    Holds m ctx.stmts joined.S ↔
      Holds m ctx.stmts function.solution.S ∧ Holds m ctx.stmts timing.solution.S := by
  unfold joined Solution.union
  rw [holds_biUnion]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.both h.1 h.2⟩

/-- **Obligation 2 of the join, in the game form.** One software has a
strategy for the two specifications. The environment of the software can keep
its domain knowledge true. -/
theorem join_consistent (i : Interpretation Sig (Trace Sig)) :
    joined.GameConsistentAt software i where
  machine := by
    show (ctx.machinePlayer software.machine).Realizable _
    rw [show software.machine = ({.software} : Finset Dom) by decide]
    refine (soft_wins false).mono fun t ⟨f, ps, tm⟩ hW => ?_
    obtain ⟨-, -, -, -, r⟩ := (software_iff ⟨i, t⟩).mp hW
    exact (joined_holds ⟨i, t⟩).mpr
      ⟨(filter_iff ⟨i, t⟩).mpr ⟨f, ps⟩, (timingP_iff ⟨i, t⟩).mpr (tm r)⟩
  environment := env_receptive (by decide) i fun t u ht ⟨d, e, c, r, w, _⟩ => by
    obtain ⟨w₀, d₀, e₀, c₀, -⟩ := (software_iff ⟨i, t⟩).mp ht
    exact (software_iff ⟨i, u⟩).mpr ⟨w w₀, d d₀, e e₀, c c₀, r⟩
  play := by
    obtain ⟨w, d, e, c, r, -⟩ := still_spec
    exact still_play ((software_iff ⟨i, still⟩).mpr ⟨w, d, e, c, r⟩)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The function part at this level, in the game form. Its domain knowledge
is empty. -/
theorem function_consistent (i : Interpretation Sig (Trace Sig)) :
    function.solution.GameConsistentAt function i where
  machine := by
    show (ctx.machinePlayer function.machine).Realizable _
    rw [show function.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins false).mono fun t ⟨f, ps, _⟩ _ => (filter_iff ⟨i, t⟩).mpr ⟨f, ps⟩
  environment := env_receptive (by decide) i fun t u _ _ => by
    show Holds ⟨i, u⟩ ctx.stmts function.W
    rw [show function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  play := still_play (by
    show Holds ⟨i, still⟩ ctx.stmts function.W
    rw [show function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The timing part at this level, in the game form. The software wins its
specification if each call returns. The clock and the drivers can keep the
statements about them true. -/
theorem timing_consistent (i : Interpretation Sig (Trace Sig)) :
    timing.solution.GameConsistentAt timing i where
  machine := by
    show (ctx.machinePlayer timing.machine).Realizable _
    rw [show timing.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins false).mono fun t ⟨_, _, tm⟩ hW =>
      (timingP_iff ⟨i, t⟩).mpr (tm ((timingW_iff ⟨i, t⟩).mp hW).2)
  environment := env_receptive (by decide) i fun t u ht ⟨_, _, c, r, _⟩ =>
    (timingW_iff ⟨i, u⟩).mpr ⟨c ((timingW_iff ⟨i, t⟩).mp ht).1, r⟩
  play := by
    obtain ⟨-, -, -, c, r, -⟩ := still_spec
    exact still_play ((timingW_iff ⟨i, still⟩).mpr ⟨c, r⟩)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The timing part at this level: its specification is its designed
behavior. -/
theorem timing_adequate : timing.solution.Adequate (B := Trace Sig) timing :=
  adequate_of_holds fun _ h => ((holds_union _ _ _ _).mp h).2

/-! ### Behaviors -/

/-- The timing part is not vacuous: in `still` the clock statements are true,
and an entry function is always open. -/
theorem timing_nonVacuous : timing.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, still⟩, (timingW_iff _).mpr ⟨⟨fun n h => ?_, fun n => ?_⟩, fun n => ?_⟩,
    fun h => ?_⟩
  · cases n with
    | zero => exact absurd h (by simp [histRun, Hist.ticked])
    | succ n => exact absurd rfl ((ticked_iff still n).mp h)
  · exact ⟨0, by simp [Hist.waiting, still_not_pending]⟩
  · exact ⟨0, by simp [Hist.busy, still_not_pending]⟩
  · obtain ⟨k, hk⟩ := ((timingP_iff _).mp h).recur 0
    have hp := ((Hist.waiting_iff _).mp hk).1
    rw [still_not_pending] at hp
    exact Bool.noConfusion hp

/-- A behavior with a call of `engine_cutoff` in the first step. -/
def rash : Trace Sig := fun n p =>
  match p with
  | call => Fn.engine_cutoff
  | cbit => decide (1 ≤ n)
  | p => start p

/-- The function part is not vacuous: `rash` has a call of `engine_cutoff`
before a read. -/
theorem function_nonVacuous : function.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, rash⟩, ?_, fun h => ?_⟩
  · show Holds _ ctx.stmts function.W
    rw [show function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  · have := (((filter_iff ⟨noInformal, rash⟩).mp h).1.cutNeeds 1 ⟨by decide, rfl⟩).1
    revert this
    decide


/-! ### The machine problem

The rule `narrow` goes from the function part to the machine problem, with
no domain removed. The specification of the machine problem is the machine
statement. Its adequacy claim is that the machine implements the
specification (`machineB_iff`). -/

/-- **The machine implements the specification**, at this level: the
machine statement gives the statements of the function part. -/
theorem functionMachine_adequate : functionMachine.solution.Adequate (B := Trace Sig) functionMachine :=
  adequate_of_holds fun m h =>
    (filter_iff m).mpr ((machineB_iff false _).mp ((filterMachine_iff m).mp ((holds_union _ _ _ _).mp h).2))

/-- The software has a strategy for the machine statement: the program
`softProgram`. Each of its runs satisfies the function part, so it follows
the machine. -/
theorem functionMachine_consistent (i : Interpretation Sig (Trace Sig)) :
    functionMachine.solution.GameConsistentAt functionMachine i where
  machine := by
    show (ctx.machinePlayer functionMachine.machine).Realizable _
    rw [show functionMachine.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins false).mono fun t ⟨f, ps, _⟩ _ =>
      (filterMachine_iff ⟨i, t⟩).mpr ((machineB_iff false t).mpr ⟨f, ps⟩)
  environment := env_receptive (by decide) i fun t u _ _ => by
    show Holds ⟨i, u⟩ ctx.stmts functionMachine.W
    rw [show functionMachine.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  play := still_play (by
    show Holds ⟨i, still⟩ ctx.stmts functionMachine.W
    rw [show functionMachine.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The machine problem is not vacuous: its requirements are those of the
function part. -/
theorem functionMachine_nonVacuous : functionMachine.NonVacuous (B := Trace Sig) := function_nonVacuous

/-! ### The naive development

The same obligations for the naive problem and the latching design. The
software program is the same, with the ghost of the latching design. The
timing part is that of the reviewed development. -/

/-- The domain knowledge of the software in the naive development. -/
theorem naive_software_iff (m : M) : Holds m ctx.stmts Naive.software.W ↔
    NaiveW (system m.behavior) ∧ DriversW m.behavior ∧ EngineW m.behavior ∧
      ClockW m.behavior ∧ ReplyW m.behavior := by
  show Holds m ctx.stmts (Naive.endToEnd.W.map refinement.key ∪ insideControl) ↔ _
  rw [holds_union, naive_iff, inside_iff]

/-- The obligation of `refineNarrow` about the parts that left the machine,
for the naive problem. -/
theorem naive_inside_realizable (i : Interpretation Sig (Trace Sig)) :
    (ctx.machinePlayer
        ((Naive.endToEnd.lift refinement).machine \ Naive.software.machine)).Realizable
      {t | t ∈ (Naive.endToEnd.lift refinement).knowledge i →
        t ∈ (⟨Naive.software.name, Naive.software.W⟩ : Solution ctx.K).traces i} := by
  have e : (Naive.endToEnd.lift refinement).machine \ Naive.software.machine =
      ({.engine, .drivers, .clock} : Finset Dom) := by
    decide
  rw [e]
  refine serve_wins.mono fun t ⟨d, en, c, r⟩ hW => ?_
  show Holds ⟨i, t⟩ ctx.stmts (Naive.endToEnd.W.map refinement.key ∪ insideControl)
  exact (holds_union _ _ _ _).mpr ⟨hW, (inside_iff ⟨i, t⟩).mpr ⟨d, en, c, r⟩⟩

/-- **Obligation 1 of the join, for the latching design.** With the naive
domain knowledge, the two designed behaviors give the latching design. -/
theorem naive_join_adequate :
    (Problem.designed "software" Naive.parts).Adequate (B := Trace Sig) Naive.software :=
  adequate_of_holds fun m h => by
    obtain ⟨hW, hB⟩ := (holds_union _ _ _ _).mp h
    have hB' := (holds_biUnion m ctx.stmts fun j => (Naive.parts j).R).mp hB
    obtain ⟨w, d, e, c, r⟩ := (naive_software_iff m).mp hW
    obtain ⟨f, ps⟩ := (latch_iff m).mp (hB' 0)
    have tm : TimingS m.behavior := (timingS_iff_parts _).mpr ⟨(timingP_iff m).mp (hB' 1), ps⟩
    exact (latchDesign_iff m).mpr (latch_design w d e c r f (timing_design c tm))

/-- The specifications of the two parts of the naive development, as one
list. -/
abbrev naiveJoined : Solution ctx.K :=
  Solution.union "software" ![Naive.function.solution, timing.solution]

theorem naiveJoined_holds (m : M) :
    Holds m ctx.stmts naiveJoined.S ↔
      Holds m ctx.stmts Naive.function.solution.S ∧ Holds m ctx.stmts timing.solution.S := by
  unfold naiveJoined Solution.union
  rw [holds_biUnion]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.both h.1 h.2⟩

/-- Obligation 2 of the join, for the latching design. -/
theorem naive_join_consistent (i : Interpretation Sig (Trace Sig)) :
    naiveJoined.GameConsistentAt Naive.software i where
  machine := by
    show (ctx.machinePlayer Naive.software.machine).Realizable _
    rw [show Naive.software.machine = ({.software} : Finset Dom) by decide]
    refine (soft_wins true).mono fun t ⟨f, ps, tm⟩ hW => ?_
    obtain ⟨-, -, -, -, r⟩ := (naive_software_iff ⟨i, t⟩).mp hW
    exact (naiveJoined_holds ⟨i, t⟩).mpr
      ⟨(latch_iff ⟨i, t⟩).mpr ⟨f, ps⟩, (timingP_iff ⟨i, t⟩).mpr (tm r)⟩
  environment := env_receptive (by decide) i fun t u ht ⟨d, e, c, r, _, w⟩ => by
    obtain ⟨w₀, d₀, e₀, c₀, -⟩ := (naive_software_iff ⟨i, t⟩).mp ht
    exact (naive_software_iff ⟨i, u⟩).mpr ⟨w w₀, d d₀, e e₀, c c₀, r⟩
  play := by
    obtain ⟨w, d, e, c, r, -⟩ := still_spec
    exact still_play ((naive_software_iff ⟨i, still⟩).mpr
      ⟨⟨w.reviewed.surface, fun _ _ => rfl, w.run⟩, d, e, c, r⟩)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The function part of the latching design at this level, in the game
form. -/
theorem latch_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.function.solution.GameConsistentAt Naive.function i where
  machine := by
    show (ctx.machinePlayer Naive.function.machine).Realizable _
    rw [show Naive.function.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins true).mono fun t ⟨f, ps, _⟩ _ => (latch_iff ⟨i, t⟩).mpr ⟨f, ps⟩
  environment := env_receptive (by decide) i fun t u _ _ => by
    show Holds ⟨i, u⟩ ctx.stmts Naive.function.W
    rw [show Naive.function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  play := still_play (by
    show Holds ⟨i, still⟩ ctx.stmts Naive.function.W
    rw [show Naive.function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The function part of the latching design is not vacuous: `rash` has a
call of `engine_cutoff` before a read. -/
theorem latch_nonVacuous : Naive.function.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, rash⟩, ?_, fun h => ?_⟩
  · show Holds _ ctx.stmts Naive.function.W
    rw [show Naive.function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  · have := (((latch_iff ⟨noInformal, rash⟩).mp h).1.cutNeeds 1 ⟨by decide, rfl⟩).1
    revert this
    decide


/-! ### The machine problem of the latching design

The rule `narrow` goes from the function part to the machine problem, with
no domain removed. The specification of the machine problem is the machine
statement. Its adequacy claim is that the machine implements the
specification (`machineB_iff`). -/

/-- **The machine implements the specification**, at this level: the
machine statement gives the statements of the function part. -/
theorem latchMachine_adequate : Naive.functionMachine.solution.Adequate (B := Trace Sig) Naive.functionMachine :=
  adequate_of_holds fun m h =>
    (latch_iff m).mpr ((machineB_iff true _).mp ((latchMachine_iff m).mp ((holds_union _ _ _ _).mp h).2))

/-- The software has a strategy for the machine statement: the program
`softProgram`. Each of its runs satisfies the function part, so it follows
the machine. -/
theorem latchMachine_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.functionMachine.solution.GameConsistentAt Naive.functionMachine i where
  machine := by
    show (ctx.machinePlayer Naive.functionMachine.machine).Realizable _
    rw [show Naive.functionMachine.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins true).mono fun t ⟨f, ps, _⟩ _ =>
      (latchMachine_iff ⟨i, t⟩).mpr ((machineB_iff true t).mpr ⟨f, ps⟩)
  environment := env_receptive (by decide) i fun t u _ _ => by
    show Holds ⟨i, u⟩ ctx.stmts Naive.functionMachine.W
    rw [show Naive.functionMachine.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  play := still_play (by
    show Holds ⟨i, still⟩ ctx.stmts Naive.functionMachine.W
    rw [show Naive.functionMachine.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The machine problem is not vacuous: its requirements are those of the
function part. -/
theorem latchMachine_nonVacuous : Naive.functionMachine.NonVacuous (B := Trace Sig) := latch_nonVacuous

/-! ### The leaves, each in its context -/

theorem latch_part_adequate :
    FunctionPart.latch.solution.Adequate (B := Trace FunctionPart.Sig) FunctionPart.latch :=
  fun _ r hr _ hm => ((holds_union _ _ _ _).mp hm).2 r hr

theorem latch_part_consistent (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.latch.solution.GameConsistentAt FunctionPart.latch i :=
  .of_lift FunctionPart.refinement
    (Interpretation.extend_along _ FunctionPart.refinement.diagram.phenomenon_inj i)
    (latch_consistent _)

theorem latch_part_nonVacuous :
    FunctionPart.latch.NonVacuous (B := Trace FunctionPart.Sig) :=
  .of_lift FunctionPart.refinement latch_nonVacuous


/-! The machine problem of the latching design, in its context. -/

theorem latchMachine_part_adequate :
    FunctionPart.latchMachine.solution.Adequate (B := Trace FunctionPart.Sig)
      FunctionPart.latchMachine :=
  fun i => .of_lift FunctionPart.refinement
    (Interpretation.extend_along _ FunctionPart.refinement.diagram.phenomenon_inj i)
    (latchMachine_adequate _)

theorem latchMachine_part_consistent (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.latchMachine.solution.GameConsistentAt FunctionPart.latchMachine i :=
  .of_lift FunctionPart.refinement
    (Interpretation.extend_along _ FunctionPart.refinement.diagram.phenomenon_inj i)
    (latchMachine_consistent _)

theorem latchMachine_part_nonVacuous :
    FunctionPart.latchMachine.NonVacuous (B := Trace FunctionPart.Sig) :=
  .of_lift FunctionPart.refinement latchMachine_nonVacuous

/-- The side claim of `narrow` about the part that moved. No domain moved,
and the machine problem has no domain knowledge: each strategy wins. -/
theorem latchMachine_part_side (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    (FunctionPart.ctx.machinePlayer
        (FunctionPart.latch.machine \ FunctionPart.latchMachine.machine)).Realizable
      {t | t ∈ FunctionPart.latch.knowledge i →
        t ∈ (⟨FunctionPart.latchMachine.name, FunctionPart.latchMachine.W⟩ :
          Solution FunctionPart.ctx.K).traces i} :=
  (Game.Program.idle _ true (Set.mem_singleton _)).realizable (e := false)
    (by simp [Context.machinePlayer]) fun t _ _ _ => by
      show Holds ⟨i, t⟩ FunctionPart.ctx.stmts ∅
      exact (holds_empty _ _).mpr trivial

/-- The side claim of `narrow` about the goal: the domain knowledge of the
function part is receptive for its environment, and it has a play. -/
theorem latchMachine_goal_side (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.latch.envPlayer.Receptive (Game.fromInit (FunctionPart.latch.knowledge i)) ∧
      FunctionPart.latch.envPlayer.HasPlay (FunctionPart.latch.knowledge i) ∧
      StutterClosed (FunctionPart.latch.knowledge i) ∧
      StutterClosed (FunctionPart.latch.solution.traces (Γ := FunctionPart.ctx) i) :=
  ⟨(latch_part_consistent i).environment, (latch_part_consistent i).play,
    (latch_part_consistent i).knowledgeClosed, (latch_part_consistent i).solutionClosed⟩

theorem function_part_adequate :
    FunctionPart.reviewed.solution.Adequate (B := Trace FunctionPart.Sig) FunctionPart.reviewed :=
  fun _ r hr _ hm => ((holds_union _ _ _ _).mp hm).2 r hr

theorem function_part_consistent (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.reviewed.solution.GameConsistentAt FunctionPart.reviewed i :=
  .of_lift FunctionPart.refinement
    (Interpretation.extend_along _ FunctionPart.refinement.diagram.phenomenon_inj i)
    (function_consistent _)

theorem function_part_nonVacuous :
    FunctionPart.reviewed.NonVacuous (B := Trace FunctionPart.Sig) :=
  .of_lift FunctionPart.refinement function_nonVacuous


/-! The machine problem, in its context. -/

theorem functionMachine_part_adequate :
    FunctionPart.reviewedMachine.solution.Adequate (B := Trace FunctionPart.Sig)
      FunctionPart.reviewedMachine :=
  fun i => .of_lift FunctionPart.refinement
    (Interpretation.extend_along _ FunctionPart.refinement.diagram.phenomenon_inj i)
    (functionMachine_adequate _)

theorem functionMachine_part_consistent (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.reviewedMachine.solution.GameConsistentAt FunctionPart.reviewedMachine i :=
  .of_lift FunctionPart.refinement
    (Interpretation.extend_along _ FunctionPart.refinement.diagram.phenomenon_inj i)
    (functionMachine_consistent _)

theorem functionMachine_part_nonVacuous :
    FunctionPart.reviewedMachine.NonVacuous (B := Trace FunctionPart.Sig) :=
  .of_lift FunctionPart.refinement functionMachine_nonVacuous

/-- The side claim of `narrow` about the part that moved. No domain moved,
and the machine problem has no domain knowledge: each strategy wins. -/
theorem functionMachine_part_side (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    (FunctionPart.ctx.machinePlayer
        (FunctionPart.reviewed.machine \ FunctionPart.reviewedMachine.machine)).Realizable
      {t | t ∈ FunctionPart.reviewed.knowledge i →
        t ∈ (⟨FunctionPart.reviewedMachine.name, FunctionPart.reviewedMachine.W⟩ :
          Solution FunctionPart.ctx.K).traces i} :=
  (Game.Program.idle _ true (Set.mem_singleton _)).realizable (e := false)
    (by simp [Context.machinePlayer]) fun t _ _ _ => by
      show Holds ⟨i, t⟩ FunctionPart.ctx.stmts ∅
      exact (holds_empty _ _).mpr trivial

/-- The side claim of `narrow` about the goal: the domain knowledge of the
function part is receptive for its environment, and it has a play. -/
theorem functionMachine_goal_side (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.reviewed.envPlayer.Receptive (Game.fromInit (FunctionPart.reviewed.knowledge i)) ∧
      FunctionPart.reviewed.envPlayer.HasPlay (FunctionPart.reviewed.knowledge i) ∧
      StutterClosed (FunctionPart.reviewed.knowledge i) ∧
      StutterClosed (FunctionPart.reviewed.solution.traces (Γ := FunctionPart.ctx) i) :=
  ⟨(function_part_consistent i).environment, (function_part_consistent i).play,
    (function_part_consistent i).knowledgeClosed, (function_part_consistent i).solutionClosed⟩

theorem timing_part_adequate :
    TimingPart.timing.solution.Adequate (B := Trace TimingPart.Sig) TimingPart.timing :=
  fun i => .of_lift TimingPart.refinement
    (Interpretation.extend_along _ TimingPart.refinement.diagram.phenomenon_inj i)
    (timing_adequate _)

theorem timing_part_consistent (i : Interpretation TimingPart.Sig (Trace TimingPart.Sig)) :
    TimingPart.timing.solution.GameConsistentAt TimingPart.timing i :=
  .of_lift TimingPart.refinement
    (Interpretation.extend_along _ TimingPart.refinement.diagram.phenomenon_inj i)
    (timing_consistent _)

theorem timing_part_nonVacuous : TimingPart.timing.NonVacuous (B := Trace TimingPart.Sig) :=
  .of_lift TimingPart.refinement timing_nonVacuous

end LanderSteps.Architecture

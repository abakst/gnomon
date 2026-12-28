module

public import Examples.LanderSteps.System.Consistency
public import Examples.LanderSteps.Architecture.Common
public import Examples.LanderSteps.Architecture.Consistency.Programs

/-!
# lander with steps: the claims of the game form for the architecture level

A reviewer does not need to read this file.

The programs of `Architecture/Consistency/Programs.lean` are the strategies.

- `soft_wins`, `serve_wins`: what the two programs win.
- `env_receptive`: the environment of the software keeps its domain knowledge
  true, with the program of the drivers, the clock and the engines.
- `inside_realizable`: the obligation of `refineNarrow` about the parts that
  left the machine.
- `join_consistent`: obligation 2 of the join.
- `timing_consistent`, `functionMachine_consistent`: the claims of the
  leaves.
- `naive_inside_realizable`, `naive_join_consistent`,
  `latchMachine_consistent`: the same for the naive development.
-/

open DarkCorners

namespace LanderSteps.Architecture

/-! ## The three players -/

/-- The flight software. -/
public abbrev softPlayer : Game.Player Sig Bool := ctx.machinePlayer ({.software} : Finset Dom)

/-- The drivers, the clock and the engines. -/
public abbrev servePlayer : Game.Player Sig Bool :=
  ctx.machinePlayer ({.engine, .drivers, .clock} : Finset Dom)

/-- The environment of the flight software: the lander, the legs, the radar,
the drivers, the clock and the engines. -/
public abbrev worldPlayer : Game.Player Sig Bool := ctx.envPlayer ({.software} : Finset Dom)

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
for the specification of the timing part if each call returns. -/
theorem soft_wins (kind : DesignKind) :
    softPlayer.Realizable {t | FunctionB kind t ∧ PassShort t ∧ (ReplyW t → TimingP t)} :=
  (softProgram kind softPlayer (Set.mem_singleton _) soft_sees).realizable (e := false)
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
  | succ n ih => grind [histRun]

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
@[expose] public def Rescued (t u : Trace Sig) : Prop :=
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
  · grind [driversW_iff.mp d n, DriversAt, Returned, hist n hn, same n hn]
  · grind [e n, EngineAt, hist n hn, cut n hn, same n hn]
  · grind [cases ClockW, InPassAt, Ticked, hist n hn, same n hn]
  all_goals
    exact w.frozen (k := k)
      (fun n hn => congrArg (State.restrict diagramRefinement.hom) (same n hn))
      fun n hn => ⟨serve_keeps run (p := landed) (fun _ _ => rfl) c₅ n hn,
        serve_keeps run (p := deploying) (fun _ _ => rfl) c₆ n hn,
        serve_keeps run (p := sensor) (fun _ _ => rfl) c₇ n hn,
        serve_keeps run (p := low) (fun _ _ => rfl) c₈ n hn⟩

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
    (kind : ∀ t u : Trace Sig, t ∈ P.knowledge i → Rescued t u → u ∈ P.knowledge i) :
    P.envPlayer.Receptive (Game.fromInit (P.knowledge i)) := by
  have closed : (ctx.envPlayer P.machine).ViewClosed (P.knowledge i) := P.knowledge_viewClosed i
  show (ctx.envPlayer P.machine).Receptive _
  rw [hm] at closed ⊢
  exact Game.Player.receptive_fromInit_of_program _ closed
    (serveProgram worldPlayer false (Set.mem_singleton _) fun p _ => world_sees p)
    fun t u k own ht view run =>
      kind t u ht (rescued (fun n hn => funext fun p => view n hn p (world_sees p)) run)

/-- `still` is a play for the domain knowledge of a problem. -/
theorem still_play {P : Problem ctx} {i : Interpretation Sig (Trace Sig)}
    (h : still ∈ P.knowledge i) : P.envPlayer.HasPlay (P.knowledge i) :=
  Game.Player.hasPlay_const _ false start h

/-! ## The obligations -/

/-- **The obligation of `refineNarrow` about the parts that left the
machine.** The drivers, the clock and the engines have a strategy that makes
the statements about them true. -/
public theorem inside_realizable (i : Interpretation Sig (Trace Sig)) :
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

/-- The specifications of the two parts, as one list. -/
public abbrev joined : Solution ctx.K := Solution.union "software" ![function.solution, timing.solution]

theorem joined_holds (m : M) :
    Holds m ctx.stmts joined.S ↔
      Holds m ctx.stmts function.solution.S ∧ Holds m ctx.stmts timing.solution.S := by
  unfold joined Solution.union
  rw [holds_biUnion]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.both h.1 h.2⟩

/-- **Obligation 2 of the join, in the game form.** One software has a
strategy for the two specifications. The environment of the software can keep
its domain knowledge true. -/
public theorem join_consistent (i : Interpretation Sig (Trace Sig)) :
    joined.GameConsistentAt software i where
  machine := by
    show (ctx.machinePlayer software.machine).Realizable _
    rw [show software.machine = ({.software} : Finset Dom) by decide]
    refine (soft_wins .filtering).mono fun t ⟨f, ps, tm⟩ hW => ?_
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
public theorem function_consistent (i : Interpretation Sig (Trace Sig)) :
    function.solution.GameConsistentAt function i where
  machine := by
    show (ctx.machinePlayer function.machine).Realizable _
    rw [show function.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins .filtering).mono fun t ⟨f, ps, _⟩ _ => (filter_iff ⟨i, t⟩).mpr ⟨f, ps⟩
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
specification if each call returns. The clock and the drivers can kind the
statements about them true. -/
public theorem timing_consistent (i : Interpretation Sig (Trace Sig)) :
    timing.solution.GameConsistentAt timing i where
  machine := by
    show (ctx.machinePlayer timing.machine).Realizable _
    rw [show timing.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins .filtering).mono fun t ⟨_, _, tm⟩ hW =>
      (timingP_iff ⟨i, t⟩).mpr (tm ((timingW_iff ⟨i, t⟩).mp hW).2)
  environment := env_receptive (by decide) i fun t u ht ⟨_, _, c, r, _⟩ =>
    (timingW_iff ⟨i, u⟩).mpr ⟨c ((timingW_iff ⟨i, t⟩).mp ht).1, r⟩
  play := by
    obtain ⟨-, -, -, c, r, -⟩ := still_spec
    exact still_play ((timingW_iff ⟨i, still⟩).mpr ⟨c, r⟩)
  knowledgeClosed := closed _ (by decide) i
  solutionClosed := closed _ (by decide) i

/-- The software has a strategy for the machine statement: the program
`softProgram`. Each of its runs satisfies the function part, so it follows
the machine. -/
public theorem functionMachine_consistent (i : Interpretation Sig (Trace Sig)) :
    functionMachine.solution.GameConsistentAt functionMachine i where
  machine := by
    show (ctx.machinePlayer functionMachine.machine).Realizable _
    rw [show functionMachine.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins .filtering).mono fun t ⟨f, ps, _⟩ _ =>
      (filterMachine_iff ⟨i, t⟩).mpr ((machineB_iff .filtering t).mpr ⟨f, ps⟩)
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

/-! ### The naive development

The same obligations for the naive problem and the latching design. The
software program is the same, with the ghost of the latching design. The
timing part is that of the reviewed development. -/

/-- The obligation of `refineNarrow` about the parts that left the machine,
for the naive problem. -/
public theorem naive_inside_realizable (i : Interpretation Sig (Trace Sig)) :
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

/-- The specifications of the two parts of the naive development, as one
list. -/
public abbrev naiveJoined : Solution ctx.K :=
  Solution.union "software" ![Naive.function.solution, timing.solution]

theorem naiveJoined_holds (m : M) :
    Holds m ctx.stmts naiveJoined.S ↔
      Holds m ctx.stmts Naive.function.solution.S ∧ Holds m ctx.stmts timing.solution.S := by
  unfold naiveJoined Solution.union
  rw [holds_biUnion]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.both h.1 h.2⟩

/-- Obligation 2 of the join, for the latching design. -/
public theorem naive_join_consistent (i : Interpretation Sig (Trace Sig)) :
    naiveJoined.GameConsistentAt Naive.software i where
  machine := by
    show (ctx.machinePlayer Naive.software.machine).Realizable _
    rw [show Naive.software.machine = ({.software} : Finset Dom) by decide]
    refine (soft_wins .latching).mono fun t ⟨f, ps, tm⟩ hW => ?_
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
public theorem latch_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.function.solution.GameConsistentAt Naive.function i where
  machine := by
    show (ctx.machinePlayer Naive.function.machine).Realizable _
    rw [show Naive.function.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins .latching).mono fun t ⟨f, ps, _⟩ _ => (latch_iff ⟨i, t⟩).mpr ⟨f, ps⟩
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

/-- The software has a strategy for the machine statement: the program
`softProgram`. Each of its runs satisfies the function part, so it follows
the machine. -/
public theorem latchMachine_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.functionMachine.solution.GameConsistentAt Naive.functionMachine i where
  machine := by
    show (ctx.machinePlayer Naive.functionMachine.machine).Realizable _
    rw [show Naive.functionMachine.machine = ({.software} : Finset Dom) by decide]
    exact (soft_wins .latching).mono fun t ⟨f, ps, _⟩ _ =>
      (latchMachine_iff ⟨i, t⟩).mpr ((machineB_iff .latching t).mpr ⟨f, ps⟩)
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

end LanderSteps.Architecture

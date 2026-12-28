# Material the user asked to include in the Landau formalization report (2026-11-16)

User request: "I want all these discussions to be included in the report." Include each section below
(plus LOC/time per part and per agent from KineticTheory/Equations/Landau/Implosion/EFFORT.md).

## 1. Provenance of the Euler profile (user asked: "is this the Wei group's work?")
- BCGJVY Thm 1.1 uses "the imploding profile ... constructed in [74]" = Shao, Wang, Wei, Zhang,
  *Blow-up of the 3-D compressible Navier–Stokes equations for monatomic gas*, arXiv 2501.15701.
  Smooth radial isentropic self-similar implosion profiles for the monatomic exponent 5/3, speeds
  r_n ↑ 3 − √3 (hence γ > √3); also the profile properties used for stability (BCGJVY Lemma 3.1).
- Part B formalizes BCGJVY's OWN Euler analysis (§2–4, App. A) on top of that profile; the profile
  existence is the hypothesis `ImplodingProfile` (monatomic built in: ρ̄ = C̄³, Θ̄ = (3/5)C̄²).
  Formalizing [74] itself would be a separate project.

## 2. What A, B, C are and their reuse (user: "Any of A, B, C framework specific that can be used for others? What is B about?")
- A: generic (Maxwellian calculus, hydrodynamic fields, P_M; Landau scaling/flux/Q(M,M)=0, linearized
  operator, Guo transfer, §5.1 bounds, trilinear, conservation, Schwartz preservation, KernelHessian,
  CollisionLeibniz) — any Landau/kinetic work.
- B: compressible Euler implosion: Profile hypothesis; SelfSimilar/Linearized (self-similar reformulation,
  L_E, remainders, cut-off profile & errors); LinearStability (§4: coercivity Thm 4.2, compact
  perturbation Prop 4.6, generation Prop 4.7, unstable modes (4.27)–(4.33), far field 4.9, 4.10).
  Reusable by any implosion result on this profile; radial, 3-D, isentropic, BCGJVY conventions.
- C: kinetic implosion framework against abstract `CollisionOperator`; rule-of-two: interface satisfiable
  by cutoff Boltzmann but `TransportAdmissible` (gain > 3) fails there (cubic velocity difficulty);
  covers Landau and plausibly non-cutoff Boltzmann with γ + 2s > 3.
- Generic pieces inside B/C to extract to Toolkit: WeightedEnergy, Bracket symbol calculus,
  LaplacianLeibniz, Lemmas B.2/B.3, corrected abstract Lemma 4.8 (`chain_mem_range`), abstract
  Ehrling, closability/range lemmas (RangeLE), PhaseCalc/BDn/LapAux (Spaces), Ważewski/Grönwall
  lemmas, PointwiseBound + PhaseEmbedding.

## 3. Reuse for cutoff Boltzmann (user: "part B will be useful for cutoff Boltzmann?") — YES
- Jiang–Shao–Wei–Zhang–Zhou, arXiv 2611.02970, §2.4: "Most of the linear Euler analysis in this
  subsection is based on the results of [BCGJVY] ... We do not repeat the proofs":
  Prop 2.7 = BCGJVY Thm 4.2 (4.5a)–(4.5c) (Coercivity.lean); Prop 2.8 = Props 4.6, 4.7
  (Compact.lean, Semigroup.lean); Prop 2.9 = §4.3.3 (4.27)–(4.31) + Lemma 4.8 (Semigroup.lean).
  Same Shao–Wang–Wei–Zhang profile (their [35], Thm 2.1).
- Our corrections matter for them: they cite BCGJVY Lemma 4.8 (false as stated; our corrected
  `chain_mem_range`), and the (4.5c) extra error term.
- New for them: localization of unstable coordinates (§5.2), localized Euler energy (§5.3), bridge
  from their variables (2.53) to our L_E. Part C does NOT carry over (transport condition fails; they
  use a new velocity weight Gaussian-on-ball + polynomial tail).

## 4. Spaces.lean reuse (user: "Do you expect it to be reused?")
- 5,500 lines: PhaseCalc 980 + BDn 206 + LapAux 126 ≈ 1.3k fully generic (→ Toolkit);
  Background 1,645 + SpAux 1,342 + FMAux 1,002 + rest ≈ 4.2k framework-level (reused by papers fitting
  the framework; SpAux/d_M closed forms collision-independent, plausibly reusable for cutoff Boltzmann;
  Y-norm/commutator parts need rework there).

## 5. Errors found and fixability (user: "are they fixable?") — all fixable; one changes a claim
Paper errata (12): Thm 1.1 energy → 0 (false; corrected to e∞ > 0 — the only change to a stated claim);
(6.4)/(6.7a) −2d_M; Lemma 4.8 false; (4.11a)/(4.16) missing R_s^{1−r}⟨X⟩⁻¹; Lemma A.1 C̄_s→C̄; Prop 4.9
range-vs-kernel gap; Thm 4.2 "ϖ small"→"large"; (4.2a) c̄_x ξ; Lemma B.1 j ≤ 2m−1; (9.39b) input/output;
(6.11) constant exactly tight (δ); minor: (2.18a) c̄_x/c̄_v, Cor 6.7 sign, N ⊥ Φᵢ only symmetrized,
radial symmetry unstated in Thm 9.2.
Unstated hypotheses: r < 3 − √3 (⇒ r ≤ 2, r < 3/2); (4.4b) weight property.
Blueprint (formalization) errors ~15, fixed: vacuous hsolve in Thm 9.2; IsSystem input vs output;
ϖ > 0 in three §7 lemmas; Lemma 7.2 binder precedence; (7.1a) at k = 0; (3.14) domination; (C.15)
measurability; range condition quasi-dissipativity; gain ≤ 6 for (6.8b); ϖ > 0 in MacroStability;
(C.10) needs (4.4b); Lmic erratum propagation. Queued: R₀ ≥ 0; Schwartz-only triangle inequality;
K linear in MacroStability (also fixes LandauLocalWellPosed caveat); parameter conditions for 9.5/9.6.
Fixable but unverified: comparison principle for Prop 10.2 in the classical class (may need the paper's
L²Y_Λ integrability); `kinetic_outgoing` (optional Ważewski route; interface insufficient, a real
mathematical gap of that route — drop or restate with the cutoff paper's barrier).

## 6. Lean pitfalls (user: "what are Lean pitfalls?")
Table: binder scope (∫ V, f + E); Bochner integral of non-integrable = 0; x/0 = 0; rpow of negative
base; fderiv/gradient = 0 at non-differentiable points; ∫⁻ additive only for measurable functions;
LinearPMap.closure of non-closable operator returns the operator; `open scoped ContDiff` makes ω a
notation; ContDiff ℝ ⊤ = analytic (write ((⊤ : ℕ∞) : WithTop ℕ∞)). Common thread: Lean seldom rejects
such statements — it gives them another meaning; the proof attempt exposes it; hence audit statements as
Lean reads them.

## 7. Definition of done (user: "If all the 56 sorry's are filled, is this formalization done?") — No
Also needed: B→C bridge (SpatialWeight from Phi1Weight + (4.4b), Parameters, MacroStability from §4,
MacroInitialSupport, K linear) ~1.5–3k; derive Statement.lean `landau_implosion` with stated assumptions
(Euler profile, GuoCoercive, LandauLocalWellPosed, r_lt); queued statement fixes; Ważewski lemmas optional;
full build + axiom check; independent statement-fidelity audit. Done = `landau_implosion` builds with no
sorry in its cone, standard axioms only, assumptions = profile, Guo coercivity, §10 LWP.

## 8. Assumed results (user decisions)
Euler profile existence (Shao–Wang–Wei–Zhang); Guo coercivity at µ (Guo, published); §10 local
well-posedness Thm 10.1 incl. continuation (user, ≈ 14:50: "hypothesize the local well-posedness in sec
10 for now"; "hold off on formalizing the local well-posedness for now") — deferred, not out of scope.
Prop 10.2 (Gaussian lower bound) NOT assumed.

## 9. LOC estimates over the day (user asked repeatedly)
- ~13:? : 38.1k written, remaining ~25k bottom-up / 35–45k calibrated (total ~75–80k).
- ~14:35: 44.5k written, remaining ~23k / 35–40k (total ~80–85k).
- ~15:00: 49.3k written (56 sorry); with §10 assumed remaining ~18–20k / 27–38k.
- "Over 80k?" — probably yes: ~80–88k total (bottom-up literal ~70k; estimates drifted upward because
  of statement repairs and unplanned infrastructure: pointwise embedding, Leibniz rules; proving §10
  would add ~6–8k). Calibration memory: bottom-up 1.5–1.9× low.

## 10. Process notes
- Agents: count launches/resumes from EFFORT.md; parallelism 4–8.
- Two 5-hour API-limit pauses (≈02:35–08:32, ≈10:50–13:37), excluded from times.
- Build practice discussion: user asked why C6's `lake build` was blocked (permission classifier,
  likely because the brief said "do not lake build" and rebuilding Spaces mid-run would disturb other
  agents); asked which folders I can access; worried about granting `lake build`; I scanned all 167
  changed .lean files for compile-time code execution (#eval/run_cmd/initialize/IO/extern/unsafe) —
  clean; user first chose "build at the end", then "follow your previous practice" (agents build own
  modules; coordinator refreshes oleans/integration builds when dependents idle).
- Coordinator interventions (statement fixes) listed in EFFORT.md "coord" rows and integration_todo.md.

## 11. File organization (user, ≈ 17:40)
- Spaces.lean (5,500 lines) and other long files (CollisionEnergy ~7.8k, Coercivity ~3.4k, MicroLinear ~3.4k,
  Construction ~2.8k) to be split by section after wave 8 (mechanical, no statement changes; umbrella files keep imports).
- The phase-space calculus (PhaseCalc: multi-index partials on ℝ³×ℝ³, commuting partials, Leibniz, rescaling,
  scaling fields, time families; BDn: derivative bounds closed under algebra/composition/Faà di Bruno) goes to
  KineticTheory/Calculus/ (user decision: kinetic-specific, not Toolkit), generalized to phase space
  ℝ^{dx}×ℝ^{dv} (user: "still make it general but keep it in Kinetic/Calculus"), with a d = 3 specialization.

## 12. Milestone (19:21): the headline theorem builds
`landau_implosion` (Statement.lean) = Theorem 1.1 with exactly three assumptions (Shao–Wang–Wei–Zhang
profile incl. r < 3−√3; Guo coercivity; BCGJVY Thm 10.1 for the bridge package) builds in the full project
build. Axioms: standard + sorryAx. Its dependency cone (60,891 constants) currently reaches 24 sorry'd
lemmas; note the cone grows as sorries are closed (a sorry'd lemma hides its own would-be dependencies),
so "24" is a lower bound on the remaining work feeding the theorem, not the total.

## 13. The assumed local well-posedness (precise form after I2, 20:19)
`LandauLocalWellPosed` = BCGJVY Thm 10.1 (existence, uniqueness in the small class, continuation (10.7)) PLUS
two consequences of its proof stated explicitly: persistence of regularity (Remark 10.3, §10.2.4–10.2.6) and
bounds uniform over the input ball (§10.2.5, (10.77)). Still an assumption by user decision; documented as
"BCGJVY §10 and its proof's conclusions".
Integration round 4 (≈ 23:00): the uniform clause is now uniform over data bounded in some `Y^N_{η̄}` (the
datum of the reformulation depends on the input `Ŵ₁`, so a per-datum constant was useless) and bounds all time
derivatives `∂_s^j F̃` for inputs with bounded `∂_s^i W₁`, `i < j` (needed so the fixed-point limit is `C^∞` in
time; bounds on `∂_s^j`, `j ≥ 2`, cannot be uniform over the whole ball since they see `∂_s^{j−1}Ŵ₁` through `K`).

## 14. Optimization discussion (user, ≈ 21:30)
- User asked whether the whole formalization can be scanned and optimized at the end: planned final phase =
  dedup (suffixed copies `_ml/_bs/_mc/cstr_/se_`), dead code, placement (KineticTheory/Calculus vs Toolkit),
  golfing, performance (maxHeartbeats bumps, slow files), consistency; expected ~10–20% fewer lines (guess).
- Proof-step optimizations keeping the paper's structure: (1) a weighted symbol calculus for D_{α,β}
  (biggest win: (C.9)–(C.16), macro forcing, (6.11), Lemma 5.5 bookkeeping); (2) a scaling-transfer
  principle µ → local Maxwellian; (3) one abstract energy identity for weighted Hilbert norms; radial-variable
  generation in part B instead of O(3) averaging; structural proof of Lemma 6.2.
- Function-space design (pointwise C^∞ classes vs the paper's Hilbert-valued L^∞Yᵏ ∩ L²Y_Λ): root of many
  interface corrections; USER DECISION: do NOT redo the function space. Record as a lesson for future projects.

## 15. Placement of the two abstractions (user, ≈ 21:45)
- Weighted symbol calculus: generic layer in `KineticTheory/Calculus/PhaseSpace/Symbols.lean` (abstract layer).
- Scaling transfer µ → local Maxwellian (both its velocity-scaling layer and the framework instance) and the
  implosion instance of the symbol calculus: `KineticTheory/Implosion/Calculus/` (user: "only put 1 into the
  abstract layer; put 2 into Implosion/Calculus").

## 16. Attribution of generic files (user question, ≈ 22:35)
LOC per part is by location: generic Landau files in `KineticTheory/Equations/Landau/` (Conservation, KernelHessian,
CollisionLeibniz, SchwartzContinuity, CoercivityDensity, NonDivergence) count as part A although part-D agents
wrote them while proving D statements. The report should show both views: LOC by part (location) and LOC by
agent/phase (who wrote it, for which target).

## 17. Abstraction demonstrations (22:42) — evidence for the optimization phase
Weighted symbol calculus (Symbols.lean + SymbolCalculus.lean): re-proofs with identical statements:
(C.19) 184 → 5 lines; (C.21) 268 → 13 (+75 reusable); basis-derivative bound 140 → 16 (+13 reusable);
(6.8e) 129 → 34 (+55 reusable). Scaling transfer: Lemma 6.4 generalized to every CollisionOperator,
theorem 34 → 7 lines (≈ even including new reusable helpers). Suggests the estimate-heavy files
(Spaces/*, MicroLinear/*, CollisionEnergy/L55*) can shrink substantially when refactored onto the tools.

## 18. After integration round 4 (23:12)
Cone of `landau_implosion`: 10 open lemmas (from 23). Assumed LWP now explicitly uniform over bounded data and over
all time derivatives (BCGJVY (10.77), Remark 10.3) — still "§10 and its proof's conclusions". All files ≤ 1,500 lines.
The fixed point needs a Seeley extension lemma (classical; not in Mathlib) — Toolkit candidate.

## 19. Second abstraction round (user, ≈ 23:24): "build new files and later on we clean up"
Recurring hand-proved arguments packaged as tools in NEW files (no edits to existing files; refactor at cleanup):
parametric moments (differentiation of ∫ g φ dV), cutoff density extension, abstract energy bootstrap. Also
identified for cleanup: order-indexed bounds package (SolutionBounds/InputBounds/A2_uniform/LWP clauses) and an
integrability/measurability simp set.

## 20. (8.4b): a transcription error in our blueprint, not a paper erratum (2026-11-17 ≈ 00:30)
- C14 found Prop 9.5's η̄ estimate (9.66)–(9.68) underivable: `CollisionYEstimates.nonlinear_macro'`
  put f, g, h at the same η. The rendered PDF (p. 67) has f, g in Y_{η_} (underlined), h in Y_{Λ,η};
  the proof needs η₁ + η₂ ≥ η + η̄ − r(1+ω), i.e. (8.1) at η₁ = η₂ = η_. I first called it a paper
  erratum; the rendered page showed it was ours. Restored as printed (user approved; D12 re-proved
  the Landau instance in `T81Macro.lean`).
- Cause: pdftotext drops underlines (η_ → η). Lesson: transcribe statements from the rendered PDF
  (PDFKit script), never from text extraction; audit every η_/η̄ statement (still to do).

## 21. Assumed Theorem 10.1 corrected: quantifier order (2026-11-17 ≈ 00:38, user approved)
- `LWPHolds` uniform clause read `∀ n j T M Min, ∃ N C`: the data order N could depend on the data
  bound M, which made it unusable (D11: `system_of_augmented` underivable). Changed to
  `∀ n j T Min, ∃ N, ∀ M, ∃ C`, matching (10.77)/Remark 10.3. Still exactly three assumptions.
- 5-hour usage limit hit ≈ 00:40; automatic resume 03:47 (scheduled); pause excluded from times.

## 22. Agent policy and cost (user, 2026-11-17 morning)
- User rule: at most 8 agents at once, no sub-agents of sub-agents (token budget). Observed before
  the rule: ≈ 14 agents with nested sub-agents ≈ $185/h at API rates (cache reads ≈ 45%), so $100
  ≈ 30–35 min. Rounds 10–13 then ran 5–7 agents; round 14 ran 7–8.
- Round 14 (07:21–10:28): 15 agent runs, ≈ 6.6 M sub-agent tokens in total (per run 0.15–0.61 M;
  largest: C21 0.61 M, BR4 0.61 M, C24 0.61 M, BR5 0.54 M, C23 0.53 M).

## 23. Round 14 decisions and interface changes (2026-11-17, all user-approved)
| Time | Change | Cause |
|---|---|---|
| 07:10 | `MacroStability.A2_uniform` (+ bridge): ball hypothesis gets the decay e^{(2/3)ωs}, matching (9.36) (BR3: unprovable without it, eigenvalues of L_E with −λ_s < Re z ≤ 0) | our design |
| 07:10 | joint smoothness of N(f, g) for abstract Q derived (no interface change), placed framework-generic (KineticTheory/Implosion), not Toolkit | — |
| 08:20 | (6.8d) `macro_transport_term_le`: RHS widened to √Σ_{q ∈ miPairs(\|α\|+\|β\|)}‖D_q g‖²_{Y_Λ} | **paper**: the proof at \|α\| = k, β = 0 treats D_{α,0}g as micro |
| 08:20 | new `CollisionOperator.gamma_continuous` (Γ = µ^{−1/2}Q(µ^{1/2}·, µ^{1/2}·) continuous on 𝓢 × 𝓢); proved for Landau (D14) | our design (abstract interface lacked it) |
| 08:20 | `LWPHolds` persistence clause gives `IsSmoothFamily` (all time derivatives, Remark 10.3); `rf_FE_family`, `rf_projMicro_family` take it | our design (class bounded only ∂_s^{≤1}) |
| 08:20 | new `MacroStability.A2_regular` (∂_s^j A₂ macro-regular) | our design (truncated norms) |
Coordinator also split `Prop95.lean` into Base/Low/Bar/main so (9.58a) and (9.66)–(9.68) could run in
parallel. Earlier the same day: (8.4b) restored (§20), `LWPHolds` quantifiers (§21). Of all
statement changes made on 2026-11-17, only (6.8d) traces to the paper.

## 24. Round 14 results (details and times per agent in EFFORT.md, rows W14-*)
Proved (standard axioms unless noted):
- Prop 9.5: all three differential inequalities — (9.58a) `boot_low_deriv_bs` (C25), (9.61a) (C19,
  round 13), (9.66)–(9.68) `boot_bar_deriv_bs` (C23); now free of open dependencies.
- Prop 7.1: `top_cross_ibp` (7.8)–(7.11) (C21, route differs from the paper's phase-space (7.8));
  (7.1a) complete with (6.8d) (C26).
- Theorem 6.3: `top_terms_le` (C22a), `Lmic_pairing_split` (C24 + C22b), (6.8d) (C26).
- Collision terms for abstract Q: joint smoothness (C20) and finite weighted norms of N(f, g),
  L_M g from `gamma_continuous` (C24); Landau instance of `gamma_continuous` (D14, generic
  `KineticTheory/Equations/Landau/GammaContinuity.lean`, any dimension).
- §10.1 reformulation: `rf_FE_family`, `rf_projMicro_family` (D15a), `rf_projMicro_residual_exact`
  (Lemma 6.2 exactly, D15b), all time derivatives of the basis Φᵢ (D16), and
  `system_of_augmented` (D13 + D15a/b + D16).
- Bridge: `exists_bridgeA2` proved except its `A2_uniform` conjunct (BR4 + BR5): representation
  theorem for part B's completions, smooth orbits, compact support by finite speed, Borel extension.

## 25. False or unprovable statements found in round 14
- `A2_uniform` without decay (BR3, §23).
- `rf_FE_family`, `rf_projMicro_family` with `IsRegularFamily` (D13): G = h(X) Σₖ aₖ(s) b(|V| − k)
  with time spikes of width exp(−eᵏ): in the class, but the moments F_E(G) are not C² in s.
- `Lmic_pairing_split`: not derivable from the interface (C22b; Gaussian factor M₁^{−1/2} vs Schwartz
  decay of Q) — closed by `gamma_continuous`.
- (6.8d): paper proof gap (C22b), §23.
- `A2_uniform` for time order j ≥ 2 (BR5): its hypothesis bounds ‖∂_s^iW₁(s)‖_{X⁰} by a Bochner
  integral that is 0 when not integrable; escaping-shell counterexample. OPEN (needs user decision).
- `micro_equation` (C22a): hypotheses lack locally uniform V-decay; unused by the main proof.
- Helper `aug_FE_projMicro_dt_bound` needs ν > 0 (D16); hypothesis added by the coordinator.
- Finite Y-norm of N(f, g) with all weights η_ is false for η_ < −3 (C24); not used.
- Coordinator error: I proposed the weight condition η ≤ η₁ + η₂ to C24, impossible since the
  weights are negative (η̄ < −1.39); C25 caught it; corrected to η ≤ η₁ + η₂ + 3.

## 26. Coordinator interventions in round 14 (no statement changes unless listed)
Applied the approved interface changes (§23) and rebuilt the cone (3 cycles; ≈ 3,460 modules);
split `Prop95.lean`; moved `top_terms_le` and its user into `TopTerms.lean` (import order); new
framework file `Spaces/SmoothFamily.lean`; Bridge imports (`MacroBase` imports `Bootstrap` instead of
`Fields`: two different types named `Background` clashed); renamed a clashing `local instance`
(`idxBEq'` in C20's and AB2's files); `maxHeartbeats 400000` on one theorem in `Theorem11.lean`
(timed out after the interface grew); added `0 < ν` to a same-day helper (§25); closed
`yfin_nonlinColl_bs` and `rf_projMicro_residual_exact` by one-line calls; docstring updates.
D16 now imports AB2's unfinished but sorry-free `Calculus/Density.lean`.

## 27. Lines of code (2026-11-17 ≈ 10:30; raw `wc -l`, comments included)
| Part | before round 14 (07:00) | after | change |
|---|---|---|---|
| B `FluidEquations/Euler/Compressible/Implosion` | 19,863 | 19,863 | 0 |
| C `KineticTheory/Implosion` | 36,911 | 51,385 | +14,474 |
| D `KineticTheory/Equations/Landau/Implosion` (Bridge 5,173 → 9,677) | 29,242 | 37,746 | +8,504 |
| B + C + D | 86,016 | 108,994 | +22,978 |
Plus generic: `KineticTheory/Calculus` 2,476, `Equations/Landau/GammaContinuity.lean` 346, Toolkit ≈ 207.
Morning estimate of the finished size: ≈ 110k bottom-up, 120–125k calibrated; the remaining
≈ 17k bottom-up was already exceeded by this round (+23k), and items remain. Expected final
≈ 115–120k. Avoidable share of round 14 estimated at 5–7k lines (§29, §30); ≈ 1k+ lines are
copies forced by import order (C26 ≈ 400, plus D15b, C25, C23, D13, C22b).

## 28. Open items after round 14 (main proof of `landau_implosion`)
- `A2_uniform` for j ≥ 2 (§25) — fix proposed: finiteness of the input's time derivatives in its
  hypothesis and in `InputBounds`/`SolutionBounds` (same truncated-norm flaw). Needs user decision.
- `fixedPoint_contraction`, `exists_fixedPoint_bs` (Prop 9.6, fixed point): need `A2` and `LE`
  linear in `MacroStability` (part B's A₂ and BR5's construction are linear). Needs user decision.
- Deferred: `micro_equation` (unused), `fixedPoint_apriori` (unused), Ważewski route (unused) —
  all three deleted 2026-11-17 (cleanup step 2);
  `deltaW_inner_k_pos` (§10, on hold per user), AB2/Density restart (stopped by user).
- Cleanup: register new files, remove copies, statement audit against the rendered PDF, full build,
  `#print axioms landau_implosion`.
Both open questions come from our interface design, not from the paper (§30).

## 29. User: "This is getting out of control" (≈ 10:30) — coordinator self-assessment
Asked what was not done properly ("It shouldn't have been this long"):
1. One design flaw (truncated real-valued norms, §30.1) surfaced four times and was patched each
   time instead of being fixed once.
2. Target statements were not audited before launch: five agents spent 50–90 min before finding
   their statement false or unprovable, and built partial infrastructure around it.
3. Two wrong diagnoses by the coordinator: C19's blocker framed as smoothness only (it was
   finiteness); the weight condition η ≤ η₁ + η₂ (§25).
4. Dependent tasks run in parallel (four agents needed the same finiteness fact; three the same
   moment/Gaussian helpers): forced copies, re-derivations, glue against hypotheses.
5. No line/time budgets per agent and no early review of approaches (several 2–2.6k-line files).
6. Coordinator mistakes costing rebuild cycles: instance-name clash, a proof using a nonexistent
   lemma name, concurrent builds deleting oleans.
7. Several statement/structure edits made without asking the user (helper hypothesis, moved
   declarations, imports, heartbeats).
Proposed going forward: fix the norm flaw once (with approval); audit targets before assigning;
foundations before consumers; 2–3 agents with line budgets and early check-ins; no statement or
structure edits without asking; cleanup pass. Work paused (no agents running) pending the user.

## 30. Design issues that caused unnecessary patches (user question, ≈ 10:40)
1. **Truncated real-valued norms and pairings** (`√(toReal …)`, Bochner integrals): infinite norms
   and non-integrable pairings read as 0. Caused finiteness side-hypotheses on every pairing split,
   `A2_regular`, the open `A2_uniform`/`InputBounds` issue, D13's `SolutionBounds` gap, three false
   CrossTerms statements and `ϖ_nonneg` (earlier round). The most expensive issue.
2. **Regularity classes on all of ℝ in time** (C^∞ for s < 0, the paper only has s ≥ 0): Borel/gluing
   machinery for A₂ at s < 0 (≈ 600 lines), the Seeley extension for the fixed point, gluing of
   families on (−∞, 1).
3. **Fixed time order in `IsRegularFamily`** (∂_s^{≤1}): D13's false helpers, `IsSmoothFamily` as a
   near-copy instead of a parameter, stronger persistence clause.
4. **Interface operators as arbitrary maps** (`A2`, `LE`, earlier `K`): `MacroKAdditive`, `LEs_add_bs`,
   the open linearity question for Prop 9.6.
5. **Interfaces grown on demand** rather than designed from all uses in the paper: fields added one at
   a time (`schwartz_continuous`, `gamma_continuous`, (8.4a/b), `coercive_low`, `R01`, even-order
   `error`, `IsMacroFamilyLoc` in `IsSystem`, three revisions of `LWPHolds`); a vacuous solvability
   hypothesis (δ₁ = 0) and `IsSystem` using the output W₁ where the paper uses the input.
6. **Layout/namespaces**: two types named `Background`; operator-independent lemmas in the Landau
   folder; shared helpers downstream of users (≈ 1k+ lines of copies).
7. **Transcription from text extraction**: (8.4b), `LWPHolds` quantifiers, unparenthesized integrals.
Not a mistake (user decision): part B on abstract completions `XC p n` (“don't redo the function
space”), which is why the bridge needed a representation theorem (BR4, 2.4k) and is 9.7k lines.
Estimate: groups 1–4 account for most patch work, ≈ 5–7k lines in round 14 alone.

## 31. State at the pause (2026-11-17 ≈ 10:45)
No agents running. Round-14 new files not yet registered in umbrellas/READMEs. All modules of
`KineticTheory.Landau.Implosion.All` and `KineticTheory.Implosion.All` built at 09:50 (before C26's
`MacroForcing` change; downstream of it not rebuilt since).

## 32. Cleanup (user: "let's clean up first … remove the redundancies and correct design issues", ≈ 11:00–16:20)
Run with 1 agent at a time (plus one read-only checker), each with a written plan approved by the
coordinator (and by the user for any statement change) before editing; full build after each step.
| Step | Agent time | Lines | Notes |
|---|---|---|---|
| 1a dedupe framework helpers (Spaces, Calculus, MicroLinear, CrossTerms) | ≈ 47 min | −1,167 | 25 files; general versions kept, special ones derived |
| 1b dedupe Bootstrap + Landau (incl. Density merge, BarrierAux/ComparisonCoeff) | ≈ 34 min | −1,142 | |
| 2 dead code (65 unused helpers, Ważewski route, LowAux, `fixedPoint_apriori`, `micro_equation`; user-approved) | ≈ 34 min | −1,279 | 36 listed "unused" items were in fact used (dot notation) and kept |
| fixes 1+3: finiteness of all time derivatives in `IsMacroFamily` / `IsRegularFamily` | ≈ 60 min | −112 | deletes `A2_regular`, `IsSmoothFamily`, six helper hypotheses (Option B); `P_m G` proved for all time orders; `A2_uniform` now consistent (BR5's counterexample excluded) |
| A2_sub read-only check | ≈ 5 min | — | BR5's A₂ used `Classical.choose` for the unstable correction (not linear) → canonical integral |
| fix 4: `LE_sub`, `A2_sub` in `MacroStability`, proved for the bridge | ≈ 25 min | +106 | closes the linearity gap of Prop 9.6 |
Totals since the cleanup baseline: C 51,385 → 48,948 (−2,437), D 37,746 → 36,636 (−1,110),
`KineticTheory/Calculus` −16; B + C + D 108,994 → 105,447 (**−3,547**). Estimate given before the
cleanup: 3.5–6.5k (design fixes turned out mostly correctness, not size). Open sorries 6 → 4:
`A2_uniform` part of `exists_bridgeA2`, `fixedPoint_contraction`, `exists_fixedPoint_bs` (all now
stated against correct interfaces), `deltaW_inner_k_pos` (§10, on hold). Process slip: the fix-1/3
agent deleted the build outputs of the module it removed (`SmoothFamily`); harmless.
- Fix 2 trial (read-only, ≈ 20 min): restricting the time classes to s ≥ 0 is NOT worth it. It would
  delete ≈ 600 working lines (A₂ Borel/gluing) + 400–700 future (Seeley-type extension of the
  fixed-point limit) but add ≈ 1.2–2.3k bottom-up (≈ 1.8–4.4k calibrated): within-derivative
  versions of the time calculus, half-space differentiation under the integral (missing in Mathlib),
  edits in ≈ 45 files; net +0.5 to +3.4k with high breakage risk; only fidelity gain is the LWP
  persistence clause. Macro-only middle ground ≈ a wash. Kept global `ContDiff`.

## 33. Time on all of ℝ: a Lean artifact, kept (user, 2026-11-17 evening)

User asked how negative `s` is handled for a forward (parabolic) equation. Answer recorded:
- No equation is ever solved backward. `IsSystem`, `IsAugmentedSolutionOn`, data and all bounds are
  imposed only for `s ≥ 0` / `s > 0`; the headline theorem concerns forward time only.
- The classes `IsRegularFamily`, `IsMacroFamily` ask for joint smoothness on `ℝ × phase space`;
  values at `s < 0` are a smooth (Borel/Whitney-type) extension of the jet at `0⁺`
  (`Toolkit/Calculus/Borel`, `Toolkit/Calculus/SmoothGluing`), satisfying no equation. The jet exists because smooth data
  give solutions `C^∞` up to `t = 0` (Remark 10.3); no backward solvability is used.
- This is **not from the paper** (which works on `[0, T)`): it is our design choice to use
  Mathlib's two-sided differentiation-under-the-integral lemmas
  (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), which have no one-sided versions.
- Costs: the Borel/gluing files (≈ 370 lines); the extension of the fixed-point limit in
  `exists_fixedPoint_bs`; the `LWPHolds` persistence clause reads "restriction of a regular family
  on ℝ" instead of the paper's "smooth up to `t = 0`" (equivalent by Borel's lemma).
- Audit rule: any "∀ s" (rather than "∀ s ≥ 0") clause also constrains the extension; currently only
  smoothness, the weighted bounds on `[−T, T]` and radial symmetry, all preserved by the extension.
- **Decision (user): keep `s ∈ ℝ`.** To be stated as a Lean artifact in the report's discussion of
  assumption wording.
- **Moved (user, same evening):** `Bridge/A2Borel.lean` → `Toolkit/Calculus/Borel.lean`,
  `Bridge/A2Extend.lean` → `Toolkit/Calculus/SmoothGluing.lean` (namespace `Toolkit.Calculus`; no
  statement changes; module docstrings made generic). Users `A2Orbit`, `A2OrbitFun` (`open
  Toolkit.Calculus`) and `A2Assembly` (one qualified `Toolkit.Calculus.borel`, ambiguous with
  Mathlib's `borel` under `open MeasureTheory`). `exists_fixedPoint_bs` will import them from
  Toolkit. Build green (3,481 jobs).

## 34. Round 15, step 1: `A2_uniform` (2026-11-17 evening)
Process per §29 rules: coordinator audit of the statement (consistent since fix 1), read-only plan
by one agent (route A: explicit formula, no semigroup, no η_→η̄ switch; route B rejected as needing
missing facts), shown to the user, budget chosen by the user (≤ 950 lines / 120 min). Result: proved
in ≈ 18 min with ≈ 647 lines (bottom-up plan estimate 510, calibrated 750–950: actual ×1.27 of
bottom-up). No statement changed: new theorem `A2.exists_A2_full` carries all six conjuncts.
`exists_bridgeA2`, `bridgeMacro`: standard axioms only. Open sorries 4 → 3 (`fixedPoint_contraction`,
`exists_fixedPoint_bs`, `deltaW_inner_k_pos` (§10, on hold)). Build 3,482 jobs green.
Note: the earlier "semigroup bound at η̄ needed" concern was unfounded — compact support on bounded
time intervals (finite speed, `A2Speed`) makes weights irrelevant.

## 35. Round 15, step 2: Proposition 9.6 — plan and sequential execution (2026-11-17 evening)
Statement audit (coordinator): Lean `fixedPoint_contraction` ≡ paper Prop 9.6 (pointwise ball,
any outputs with equal data, `≤ M/2` instead of strict `< 1/2`, enough for Banach). Read-only plan
(W15-C27, ≈ 6 min agent time): no statement change; Prop 9.5's linear estimates are mostly generic,
three solution-specific lemmas (`low_macro_core_lw`, `mix_deriv_core_bs`, `low_micro_bound_lw`)
get generic cores by proof-only extraction; `N_Δ` as 8 bilinear pieces (no triangle inequality in
truncated norms). **Design flaw #1 again:** the paper's (9.70d) `∫₀ˢ ε⁻¹‖F_m‖²_{Λ,η̄} ≲ δ^{2ℓ}` is
in Lean a Bochner integral without proved integrability (reads 0 if not integrable), so it is
unusable as an input; replaced by a Lyapunov-function argument using only the pointwise
(9.66)–(9.68). Estimate ≈ 2,150 bottom-up (2.8–4.1k calibrated). User chose **sequential**
execution (one agent at a time; plan option b): step 1 DiffAux + DiffSystem (≤ 600), step 2
generic cores (≤ 500), step 3 the 8 nonlinear bounds + Lyapunov scalar lemmas (≤ 1,000), step 4
DiffEnergy + main proof (≤ 1,500); ≤ 120 min per step. Also: stale `Prop95.lean` docstring
("sorry" for `boot_low_deriv_bs`, `boot_bar_deriv_bs`) corrected (user-approved).
- **Prop 9.6 done (21:54)**: 2,668 new lines in 7 files (`Bootstrap/Diff{Aux, System, Core, Nonlin,
  Lyapunov, Energy}`, `Prop96`) + 51 in existing files (proof-only), ≈ 75 min agent time in four
  sequential steps, all within caps; ×1.26 of the bottom-up plan. `fixedPoint_contraction`:
  standard axioms. Open sorries 3 → 2 (`exists_fixedPoint_bs`; `deltaW_inner_k_pos`, §10, on hold).

## 36. Why the project is ≈ 2–2.7× the pre-project estimate (user question, 2026-11-17 ≈ 22:00)
Pre-project (2026-11-14): whole paper 35–45k bottom-up, 50–70k calibrated (×1.3–1.5); only two
subtotals (shared layers ~85 pp 20–28k; Landau-specific ~40 pp 10–14k incl. §10). Without §10:
≈ 30–38k / 40–55k. Actual ≈ 111k (≈ 107k excluding §10 work). Per part (estimate pro-rated by pages):
| Paper part | pp | est. | actual | × |
|---|---|---|---|---|
| §4 macro stability (B) + B→C bridge | 11 | 2.6–3.6k | 29.6k (19.9 + 9.8) | 8–11 |
| §2, §3, App. A–B phase-space framework | 23 | 5.5–7.6k | 24.1k | 3–4 |
| §9 + Theorem 1.1 assembly (Bootstrap + Construction) | 24 | 5.8–7.9k | 21.6k | ≈ 3 |
| §6.3–6.6, §7, App. C.1–3 (MicroLinear + CrossTerms) | 25 | 6–8k | 17.6k | 2.2–2.9 |
| §5, §6.2, §8 Landau collision | 14 | 3.5–4.9k | 14.1k | 3–4 |
| §10 (assumed) | 26 | 6.5–9k | 4.1k partial | — |
Causes: (1) §4's cited/compressed theory proved in full + abstract completions ⇒ bridge (≈ +26k);
(2) phase-space calculus assumed from not-yet-existing generic tools (≈ +17k); (3) "similarly" and
implicit time regularity in §6–§9 (≈ +24k); (4) collision technicalities (≈ +10k); (5) own design
flaws ≈ 8–10k, 3.5k recovered by the cleanup; (6) calibration ×1.3–1.5 too low for this material
(≈ ×2.5–3 over bottom-up). Note: plan-level bottom-up estimates made after reading the code
(A2_uniform ×1.27, Prop 9.6 ×1.26) are accurate; the miss is in page-rate estimates made before
reading the paper and the code base.

## 37. Round 15, step 3: `exists_fixedPoint_bs` — plan (2026-11-17 ≈ 22:30, user-approved)
Docs made current first (user-approved): `fixedPoint_contraction` docstring, `Bootstrap.lean`
overview, `KineticTheory/Implosion/README.md` (1 sorry left in the folder). Plan (W15-C28, read-only,
≈ 14 min): coordinator's sketch kept for iteration, solvability at the limit and the final
input switch via `A2_sub`; the limit itself is NOT built by one-sided limits (Mathlib's limit
theorems need open sets; Toolkit Borel is 1-D): instead W∞ := Σₙ Ẽₙ, Ẽₙ = Dₙ (s ≥ 0) glued to a
joint Borel series of the s-jets of Dₙ = Ŵⁿ⁺¹ − Ŵⁿ (s < 0), same scales for all n. Expensive:
local decay of all mixed derivatives of Dₙ by forward interpolation; joint Borel/gluing; regularity
of W∞ (Fatou; Borel side for s < 0). ≈ 2,850 bottom-up (≈ 3.6k at our plan accuracy, 4.3–5.4k at
×1.5–1.9). **Cost of s ∈ ℝ, measured:** ≈ 35% of this plan (≈ 1k bottom-up) vs the 400–700 assumed
in the fix-2 trial; switching to s ≥ 0 would still not pay (saves ≈ 1.6k, costs 1.2–2.3k bottom-up
over ≈ 45 files). User approved: six sequential steps (≤ 1,000 lines, ≤ 120 min each, total cap
5,000) and four new generic files in `Toolkit/Calculus` (`LocalSmoothSeries`, `JointGluing`,
`JointBorel`, `ForwardInterpolation`).

## 38. Milestone: the main theorem is proved (2026-11-17 ≈ 23:45)
`#print axioms` on `landau_implosion` (Statement.lean), `landau_implosion_of_assumptions`,
`landau_implosion_of_framework`, `exists_fixedPoint_bs`, `nonlinear_stability`:
`[propext, Classical.choice, Quot.sound]`. Theorem 1.1 of BCGJVY is proved from exactly three
hypotheses: the Euler profile `P : ImplodingProfile` (with `(γ+3)/(γ+2) < r`), Guo's coercivity
`hguo`, and Theorem 10.1 `hlwp : BridgeLocalWellPosed γ P` (local well-posedness, §10, assumed by
user decision). Only remaining `sorry` in the repo's project folders: `deltaW_inner_k_pos`
(`LocalExistence/Lemma104.lean`, §10, on hold, not on the main theorem's path). Round 15 (this
evening): `A2_uniform` (≈ 650), Prop 9.6 (≈ 2.7k), fixed point (≈ 3.6k), all sequential with
read-only plans, user-set budgets, and coordinator verification after each step; every plan-level
bottom-up estimate landed at ×1.26–1.27.
Size at the milestone (raw `wc -l` / code lines without comments and blank lines): B 19,863 /
16,335; C 54,226 / 45,268; D 36,890 / 30,643 (incl. §10 partial `LocalExistence` 4.1k / 3.5k);
generic (KineticTheory/Calculus, GammaContinuity, CollisionLeibniz, 6 Toolkit/Calculus files)
4,769 / 3,638. Total ≈ 115.7k raw / ≈ 95.9k code (§36: estimate post-mortem).

## 39. Final statement audit against the rendered PDF (2026-11-18 ≈ 00:15; independent read-only agent)
Rendered pp. 3, 4, 14, 15, 52, 72–75, 79, 80, 94, 95, 114. Verdicts:
- **OK**: γ range and r range; kernel normalization (paper's 1/(8π) absorbed: ε_s = 8π ε*); data
  class and moments (1.4); (a) L∞ bound, Hölder blowup for α ∈ (0, 1] (implies the paper's α > 0),
  gradient blowup, (1.5) with |α| + |β| ≤ 16; (b) (1.6); (c) (1.7a–c); `ImplodingProfile` vs
  Lemma 3.1, (2.9), (3.2), (2.10); `GuoCoercive` vs Guo Lemma 5 (scaling to μ = M_{1,0,1} proved);
  continuation (10.7); uniform higher-order bounds vs (10.77c); all ∀ s clauses (only on inputs or
  on existential outputs whose s < 0 extension exists and is disclosed); η_ / η̄ in (9.10), (9.36),
  Props 9.5–9.6, Thm 9.2, Thm 10.1.
- **DIFFERS, justified**: energy conjunct e_in → e∞ > 0 (paper: e_in → 0, impossible with f_in ≤ c
  and ϱ_in ≥ c₁: bathtub principle gives e_in ≥ const > 0); W₁ ball of Thm 10.1 larger than the
  paper's (only boundedness used).
- **DIFFERS, headline weaker than the paper (fidelity issue, most important)**: `IsLandauSolution`
  (`KineticTheory/Equations/Landau/Equation.lean`) has no integrability/decay of f(t, x, ·) in v; the
  collision term is built from Bochner integrals (`diffMatrix`, `drift`), which read 0 for
  non-integrable integrands, so the predicate alone does not certify that the collision integrals
  converge (design flaw #1 again, now in the headline). The constructed solution has Gaussian decay,
  so a decay clause should be provable.
- **DIFFERS, assumption stronger than §10 proves**: (i) `LWPHolds` local existence on
  [0, c·min(ε₀, 1)); the paper's proof (10.73a, p. 114, confirmed by the coordinator) gives
  T^{2/(2+γ)} = min{C̄₃²ε₀ζ₁², 1}, i.e. T ≍ min{ε₀, 1}^{1+γ/2} — the paper's stated T ≍ min{ε₀, 1}
  is an erratum; c is not used downstream (agent's grep), so the clause can be weakened to ∃ T > 0;
  (ii) the solution class `IsAugmentedSolutionOn` / `IsRegularFamily` (via `IsPhaseRegular`)
  asserts all polynomial velocity moments ⟨V⟩^m, which §10 does not prove (standard for hard
  potentials, but beyond §10; undisclosed); (iii) uniqueness/persistence for every classical
  class-ζ₁ solution and uniformity over all R₀ ≥ 1 need short standard arguments (undisclosed).
- **Minor**: `ImplodingProfile.asymptotics` (3.4) is derivable (paper proves it in §3.1); (9.12) and
  ‖W₂(0)‖_{Xⁿ_{η̄}} omitted from the Lean statements (Lean weaker, unused); README §3 item 2 stale.
Decisions for the user: (1) add a velocity-decay clause to `IsLandauSolution` (statement change of
the headline, needs a proof plan) or disclose only; (2) weaken the existence-time clause of the
assumption to ∃ T > 0; (3) disclose (or remove) the velocity moments in the assumed class; (4)
docstring disclosures.

## 40. Audit follow-up (2026-11-18 ≈ 00:30, user-approved: "proceed as you recommended", then S1–S3)
- (2) Done: `LWPHolds` local existence weakened to `∃ T > 0` (was `T = c·min(ε₀, 1)`; only
  `augmented_global` used it, one-line proof change; `c` kept, now unused, to keep helper
  signatures). Headline axioms unchanged (standard only).
- (3), (4) Done (disclosures): `LocalExistence.lean` "Further deviations" (velocity moments in the
  assumed class; weak–strong uniqueness and uniform constants; existence time and the paper's
  erratum T ≍ min{ε₀,1}^{1+γ/2}); `Statement.lean` energy argument (bathtub) and known-limitation
  note; README stale item; `ImplodingProfile.asymptotics` marked redundant.
- (1) Plan (W15-DECAY, read-only, ≈ 5 min): the clause "every velocity slice f(t, x, ·) is
  Schwartz" makes both collision integrals absolutely convergent and the flux Schwartz; it is
  already proved for the constructed solution (dropped by an `obtain ⟨-, …⟩`). S1 new field of
  `IsLandauSolution` + patch (≈ 10–15 lines), S2 `CollisionIntegrable.lean` (≈ 30–60), S3 optional
  Gaussian conjunct f ≤ c e^{−K|v|²} uniform on [0, T], T < 1, in the three headline theorems
  (≈ 200–380, from existing pointwise bounds). User approved S1–S3 (sequential).
- S1 + S2 done (≈ 00:43): `IsLandauSolution` has Schwartz velocity slices (user-approved statement
  change of the solution notion: the headline is stronger and no longer vacuous in the collision
  term); `IsLandauSolution.collision_integrable`. S3 (Gaussian conjunct) was finished by the agent
  before the HOLD arrived and then reverted from the three headline files; the user asked why it is
  wanted — coordinator recommends dropping it from the headline (it is not in Theorem 1.1; can be a
  separate corollary). `Construction/Gaussian.lean` (219 lines, proved, unimported) awaits the
  user's decision. Full build `KineticTheory.All` 3,513 jobs; headline: standard axioms.
- Decision (user, 2026-11-18): option (a) — the Gaussian bound stays a standalone corollary
  (`Construction/Gaussian.lean`, `solf_gaussian_of_two_le`, now imported by
  `KineticTheory.Landau.Implosion.All`; standard axioms); the headline keeps matching Theorem 1.1.
  Build `KineticTheory.All` 3,514 jobs.

## 41. Optimization phase: plan and Phase 0 (2026-11-18, user: "write a plan to optimize"; "start with Phase 0")
Corrected size (part A had been left out of §38's table): A 17 files 6,879 raw / 5,221 code;
KineticTheory/Calculus 2,460 / 1,834; Toolkit/Calculus (6 project files) 1,440 / 1,100; B 19,865 /
16,335; C 54,224 / 45,268; D 37,138 / 30,822 → total 256 files, ≈ 122.0k raw / ≈ 100.6k code,
≈ 5,740 declarations (without the §10 partial work ≈ 117.9k / 97.1k).
Baseline for optimization: 4,975 theorems; top-100 longest declarations ≈ 19.8k lines, 35 proofs
> 200 lines (≈ 9.6k); 27 `maxHeartbeats` bumps; 44 exact-statement groups (≈ 1.1k lines, mostly
intentional verbatim wrappers, real ≈ 0.5k); 322 suffixed name families; ≈ 90 unreferenced
declarations (≈ 0.55k, heuristic); symbol calculus used by 2 + 12 files, scaling transfer by 2.
Plan (workstreams, expected raw savings): W1 dead code/demos 1–1.5k; W2 duplicates/near-copies
1.5–3k; W3 tool refactor (Spaces, MicroLinear, CrossTerms, CollisionEnergy, Implosion/Calculus)
6–13k, pilot first; W4 golf (proofs > ~50 lines, readability kept) 2–5k; W5 performance (heartbeats,
slow files); W6 consolidation needing approval (bounds package, simp set, `Background` rename, drop
`c` from `LWPHolds`, move `MacroLimit`, derive `asymptotics`) 0.5–1.5k; W7 placement. Total ≈ 11–23k
(10–19%). Not targeted: the bridge (function-space decision), part B radialization, Lemma 6.2.
Order: P0 measure → P1 W1+W2 → P2 W3 pilot → P3 W3 scale-up → P4 W4+W5 → P5 W6+W7 (approved items)
→ close. ≈ 12–20 agent-hours. Phase 0 launched (one read-only agent, ≤ 90 min).
- **Phase 0 result (≈ 18 min agent time; exact reference graph from a constant dump, profiler on all
  files, heartbeat bumps tested in scratch).** Savings are much smaller than planned: ≈ 4.8k (3.9%)
  to ≈ 10.7k (8.6%) raw, vs the 10–19% of the plan. W1 dead code 1.0–3.2k (224 unreferenced decls,
  2.75k lines, cascade +2.17k; 95 of them unused generic API); W2 duplicates 0.9–1.5k (112
  identical-statement groups, 94 copies deletable now); W3 tool refactor only 1.2–3.5k (pointwise
  bounds shrink 33–85%, but integral/energy estimates only 5–15%; measured on 2 new + 5 existing
  re-proofs); W4 golf 1.0–2.8k (unvalidated); W5: 10 of 27 heartbeat bumps obsolete; build critical
  path ≈ 22 of 41 min (111 modules deep, mostly serial). Tools built but never adopted (Density
  cutoff principles, MomentsBridge moments, 24 VelocityScaling lemmas); `jbr_pos`-type helper copied
  ≈ 13 times (coordinator confirmed). 8,956 declaration lines lie outside the cone of
  `landau_implosion`. Files: `scratchpad/opt/p0/{summary, dead_code, duplicates, tool_map, perf}.md`.
  Correction to §14 and §17: the §17 demonstrations were the best cases; the estimate-heavy files are
  mostly integral/energy estimates, where the tools save little.

## 42. Report: results the paper cites, and what the formalization did (2026-11-18, user request)
Read-only agent (≈ 14 min) + coordinator spot checks (cone membership of `compact_perturbation`,
`exists_c0Semigroup_LE`, `exists_phi1Weight`, `landau_comparison`, `sigmaLocSq_comparable`,
`exists_unstable_correction`, `interp_B2`, `collision_maxwellian_self`; `chain_mem_range` off path,
Lemma 4.8 false as stated per `LinearStability/Semigroup/Main.lean`). 38 results used without proof:
17 proved in this project, 6 by pre-existing pde_ai libraries, 2 Mathlib, 6 assumed (profile 1,
Guo 1, §10 LWP 4), 4 avoided by a different route, 3 not needed. Cone of `landau_implosion`: 73,329
constants, no sorry. PDF: `~/Downloads/landau-cited-results.pdf` (6 pp.); source
`scratchpad/cited/cited_results.md`. Stale docstrings found: `LocalExistence.lean` (calls
`landau_comparison_barrier` an open sorry), `Construction/Solution.lean:428` ("(BCGJVY, `sorry`)").

## 43. Optimization execution (user, 2026-11-18): "skip golfing; perform the other 3; make W3 easy to revert"
Scope: P1 cleanup (W1 dead code incl. demos, keeping all generic API; W2 duplicates; shared helper
file for the `jbr`-type copies; 10 obsolete heartbeat bumps; two stale docstrings), then the W3
pilot (10 pointwise-bound files), then build speed (precise imports, slow `nlinarith` on the
critical path). Golfing skipped. Revert mechanism (no git commits): full snapshots of all project
files before each phase (`scratchpad/opt/snap/<name>.tgz` + file list; `restore.sh <name>` restores
and deletes files created since) and a statement checker (`check_statements.py <name>`: every
surviving declaration's docstring + statement must equal the snapshot's). Snapshot S0_before_P1:
310 files, 6,032 declarations.

**P1 result (2026-11-18, 01:26–03:03, one agent; coordinator-verified).** Build of
`KineticTheory.All FluidEquations.All` passes (3,730 jobs); `landau_implosion`,
`landau_implosion_of_assumptions`, `landau_implosion_of_framework`, `exists_fixedPoint_bs` depend
only on `[propext, Classical.choice, Quot.sound]`. Statement check against S0: 149 declarations
removed; every surviving declaration has the same statement; the only docstring changes are the two
stale status lines in `Construction/Solution.lean` (`system_of_augmented`,
`isSystemOn_of_augmented`: "`sorry`" → "proved"). Net: raw 123,773 → 122,308 (−1,465), code
102,072 → 100,776 (−1,296), 163 files touched. Parts now: B 19,794 raw / 16,275 code (incl. new
`JbrFacts.lean`, 49 lines), C 53,285 / 44,430, D 36,683 / 30,424.
- Dead code: 40 + 15 (cascade) declarations, 644 lines; `SymbolCalculusDemo.lean` and 6 demo
  copies deleted; `deriv_sqrtM1_le` (81 → 14) and `Dab_basis_le` (41 → 18) now use the symbol tool.
- Duplicates: 66 identical-statement copies deleted (373 lines), ≈330 references redirected; 19
  skipped (the kept copy is not upstream; no files were moved).
- `jbr` facts: new shared file upstream of B, C, D replaces 42 copies; net +99 lines because of
  the added `open` lines (merging them into existing `open` lines would recover ≈200).
- Heartbeats: 9 of 27 bumps removed; `ProjMacro:26` and `TopIBPAlpha:144` had to stay (they time
  out after the new `Commutators → SymbolCalculus` import). 18 remain.
- Kept on purpose: 24 helpers used only through `simp`/`rw` (invisible in the dependency data),
  unused `@[simp]` lemmas, `pairV_transport_micro` (tool proof would create an import cycle).
- Lesson: the saving (−1.2%) is at the low end of the Phase 0 range (4.8–10.7k); most of the
  estimate was in duplicates blocked by import order and in kept generic API.

**W3 pilot result (2026-11-18, ≈ 03:10–04:10, one agent; coordinator-verified).** 10 pointwise-layer
files plus `Symbols.lean` / `SymbolCalculus.lean`. Build passes; headline axioms standard; statement
check vs S1: 5 unreferenced declarations removed (`ddMicro_BD`, `errorForcing_BD_ml`, `coef_BD`,
`coef_bounds_1`, `norm_Lr_le_one_ml`), 0 statements or docstrings changed. Net −169 raw / −205 code
lines, **below the agreed bar of 400 code lines**; no heartbeat bumps; elaboration times within machine
drift (+≈9 % on unchanged files too). Only 4 of the 10 files shrank. Reason: most of what Phase 0
classed as "pointwise" bounds an arbitrary field `W` by energy norms, or is a commutator identity
for an arbitrary function — not a symbol bound — so the calculus does not apply; the gains came from
deleting `*_BD` cores whose consumers were all in the pilot. Measured rate ≈ 15–25 % of the Phase 0
estimate; extrapolated remaining W3 ≈ 0.1–0.2k. Lesson: classify "pointwise" candidates by whether
the bounded function is a fixed symbol, not by the shape of the statement. Decision on keep/revert
(user, 2026-11-18): kept ("not too bad"); a second pilot was requested.

**W3 pilot 2 result (2026-11-18, ≈ 30 min, one agent; coordinator-verified).** Targets: the remaining
rescaled-derivative cores and their consumers (DerivDM, ProfileBounds, ProjTerms, Helpers,
CollisionWeightedFrame, Landau DerivAux, L55Coords). Build passes; headline axioms standard;
statement check vs S2: 16 declarations removed, 0 statements or docstrings changed. Net −578 raw /
−540 code (bar 200); no heartbeat bumps; elaboration times within drift (worst +12 %, a file that
only lost lines). Key re-proofs: `FmPos_resc_le` 96 → 27 (with `GaussSym`), `deriv_Vk_le` 15 → 6,
`deriv_cinv_le` 23 → 6; deleted cores `M1_BD` 157, `resc_BD` 122, `refPoly_BD` 38, `dM_BD`/`dMt_BD`,
plus 6 DerivAux helpers. The duplicate `sym_dM`/`sym_dMtilde` were resolved by renaming DerivDM's
private copies to the public names (same statements/docstrings) and deleting the ProjTerms copies, so
no visibility change was needed. All 4 targeted CrossTerms/Leibniz candidates failed the screen
(arbitrary `W`, L² quantities, explicit `‖V‖` order, generic rescaling). No `*_BD` core except the
still-used `jbrRatio_BD` remains; further W3 ≈ ≤ 0.1k. **W3 total: −745 code lines; W3 stopped.**
Parts now: B 19,794 / 16,275; C 52,707 / 43,840; D 36,490 / 30,249 (raw / code).
Stale docstrings still naming deleted cores (docstring-only pass pending approval): DerivDM,
ProfileBounds, CollisionWeightedFrame, Landau Construction.lean, DerivAux, L55Local; and the
`SymbolCalculus.lean` module header (demo file). The agent's attempt to write its report file was
refused by the permission system ("subagents should return findings as text"); it did not work around it.

**Method-level survey (2026-11-18, read-only agent, user: "at first I thought this round would simplify
or unify proofs").** Finding: the paper's parallel arguments are already mostly shared (macro cores
`low_macro_core_gen_lw`/`mix_deriv_core_gen_bs` reused by `DiffCore`; Grönwall/Lyapunov/continuity
lemmas abstract; the generic "weighted norm of a regular family is differentiable" lemmas exist and are
reused; only 5 uses of dominated differentiation in the project). No single "weighted energy core" fits
low/bar/top/difference: the scalar endgames differ. Remaining re-proofs (raw lines saved, confidence):
P1 slice regularity of `F_M` as a corollary of `isRegularFamily_FM_rf` (280–330, high); P2 one generic
micro bound for `low_micro_bound_lw`/`bar_micro_bound_bs` (247 of ≈ 360 lines identical after
renaming; 250–380, medium-high; new file); P3 `YNormSq_Dab_FM_lt_top` from Lemma C.13 (110–135);
P4 Theorem 6.3 proved twice (70–100); P5 one "bootstrap ⇒ norm bounds" lemma (50–160); P6 cross-term
bundles (60–100, low); P7 coefficient × Gaussian Leibniz/Cauchy–Schwarz estimate re-proved 5× (100–250,
low; pilot first); P8 leftovers of the j ≤ 1 → all-j fix (100–250, low; needs moves); P9 small items.
Total ≈ 0.8–1.0k for P1–P5, ≈ 1.2–2.1k for all (1–2 % of the code). The ≈ 24k lines of time-regularity
bookkeeping are mostly distinct facts each proved once.

**Build-speed result (2026-11-18, one agent, ≈ 81 min; coordinator-verified).** Imports of 81 files
narrowed from folder umbrellas to the modules actually used (computed from constant usage; one
`variable`-only dependency had to be restored by hand); the import critical path fell from 114 to 51
modules. Biggest single win: `sibling_atScale B _ hR` made Lean infer an argument through `rpow`, which
unfolded to `Complex.cpow` (8–12 s per call); passing the argument explicitly halved seven
Construction files. Slow `nlinarith` calls replaced by `linarith` with explicit products. Heartbeat
bumps removed: `prop96_bs` (1.6M), `constructed_gaussian_of_two_le`, `constructed_Yn_le`,
`constructed_bounded_of_two_le` (14 remain). Clean rebuild of all project modules: 678–739 s. Lesson:
a bump that passes under `lake env lean` can still time out under `lake build` (ProjMacro:26,
TopIBPAlpha:145), so test bumps with the real build. Remaining ideas: hunt the same failed-unification
pattern in ≈ 40 more files on the chain; split the 8–12 s declarations (needs new declarations).

**Method-level steps approved (user, 2026-11-18): "Let's do P1-P4 instead"** (not P6–P9). Approvals
covered: P1 deletes 6–7 local helper declarations of the old slice-regularity proof and adds the
import `Bootstrap/Setup/RegularFM` to `Construction/Norms.lean`; P2 adds one new file for the generic micro
bound. No statement changes. Order: P1, P3, P4 (one agent), then P2 (one agent); snapshots S5, S6.

**P1/P3/P4 result (2026-11-18, one agent, ≈ 23 min; coordinator-verified).** All three kept: −551 raw /
−533 code (survey estimate for these three: 460–565 raw). P1: the hypotheses matched exactly
(`IsMacroRegular η W` only), so the Landau slice-regularity proof (and its 7 helpers, incl.
`FM_Dab_pt_le`) became one line; Norms.lean compiles in 7 s instead of 17 s. P3: from Lemma C.13's
upper bound plus `integrand_facts`, 159 → 13 lines. P4: smaller than estimated (−53 code vs 70–100),
because each shared core must restate a 10–14-line conclusion. The survey's claims were accurate.

**P2 result (2026-11-18; coordinator-verified).** Kept: `micro_bound_mg` in the new file
`Bootstrap/Prop95/MicroBoundGen.lean` carries the micro bound for any weight `E.etaLow ≤ η ≤ η̄`;
`low_micro_bound_lw` (η = ηl) and `bar_micro_bound_bs` (η = η̄, then λ_{η̄} = 0 and ε ≤ ε^{1/2}) are
≈ 45-line wrappers. −238 raw / −276 code (survey: 250–380); one heartbeat bump fewer; the two files
compile in ≈ 18–21 s together instead of 26 s. Survey corrections: `YLin.mono_df` is downstream (inlined),
and η-monotonicity of `YkNorm` was missing in C (8-line lemma added).

**Optimization round, totals (2026-11-18).** Raw −3,179 / code −2,937 over the steps (P1 cleanup,
W3 pilots 1–2, `open` merge + docstrings, method steps P1–P4); no statement changed; heartbeat bumps
27 → 13; clean rebuild of the project modules 678–739 s. Parts now (raw / code): B 19,799 / 16,280,
C 52,165 / 43,313, D 36,118 / 29,935.

## 44. Survey: what can move to generic folders (user, 2026-11-18: "over 20k lines went into one-line statements or cited results; can many go into framework generic folders or Toolkit?")
Three read-only agents (B, C, D, ≈7 min each) + coordinator spot checks (`jbr` ≡ Toolkit
`Sobolev/Euclidean/Bracket.bracket`; `bootstrap_bs` vs `PDE/…/ContinuityBootstrap`; B's
`norm_le_of_re_inner_le` / `forall_closure_graph` = private Toolkit `lp_lower` /
`forall_closure_of_forall`; D's `exists_sigmaRef_equiv`, `Nloc_le` parallel the off-path generic
`Trilinear/SigmaNorm`, `Trilinear/Lemma54` (C²_c vs 𝓢)). Code lines:
- Toolkit: B 1.35k as-is + 2.63k after generalization (dims/weights); C 1.3k + 2.6k; D 1.05k + 0.55k
  ⇒ ≈ 3.7k as-is + 5.8k after generalization.
- Generic kinetic/Landau/Euler/hyperbolic: B 1.4k (SelfSimilar, Radialize, RadStr, wSys products);
  C 1.9k + 1.2k (phase-space regularity stack, Schwartz families, VelocityScaling, Maxwellian basis);
  D 4.1k + 0.25k (§5 local-Maxwellian chain, Schwartz-level Instance API, GaussAux) ⇒ ≈ 8.8k.
- D → C (collision-agnostic code sitting in D): ≈ 6.3k as-is + 5.5k after generalizing over `Q`
  (Augmented*, Bridge/*) ⇒ ≈ 11.9k.
- Stays: B ≈ 10.9k, C ≈ 36.3k, D ≈ 12.1k.
- Deletable duplicates: ≈ 0.7k direct (jbr/JbrFacts, private-Toolkit copies, ParamIntegral, LDX/Iv,
  bootstrap_bs, dirDL copies, psiFP, contDiff_refPoly×2, lintegral_affine) + ≈ 0.8k by merging the
  §5 chain with Trilinear (needs C²_c → 𝓢 density) + ≈ 0.3–0.45k by unifying B's symbol frameworks.
Of the ≈ 20k cited/one-line code, roughly half is generic (semigroup/spectral, B.1–B.3 + ladder,
Guo Cor. 1/Lemma 5.4 at local Maxwellians, moment/V-decay calculus, Golse); the rest (fixed-point
instance, comparison barrier, φ₁, K construction) is tied to paper objects. Prerequisite for most
moves: replace `jbr` by Toolkit `bracket`. No moves made; awaiting user approval (file-structure /
namespace changes).

## 45. Generic-folder cleanup, stage 1 (user, 2026-11-18: "We can clean up by doing 1")
`jbr` replaced by Toolkit `EuclideanSobolev.bracket` (identical definition); generic bracket facts
consolidated in `Toolkit/Sobolev/Euclidean/{Bracket, BracketCalculus}` (general normed /
inner-product space). 61 project duplicates deleted, 52 project lemmas renamed (map:
`scratchpad/jbrclean/renamemap.txt`). Net code +68 lines (Toolkit versions are general with full
proofs; project −220). Verified by the coordinator: build, axioms, normalized statement check
(only change: a type ascription in `YNormSq_Dab_FmPos_le`). The profile hypothesis now reads
`bracket X`. Snapshot before: S7_before_bracket. Left: `PMReg.bracketWeight` = `bracketWt`
(duplicate `SpatialWeight`), ℝ³-specific integrability lemmas stay in the project.

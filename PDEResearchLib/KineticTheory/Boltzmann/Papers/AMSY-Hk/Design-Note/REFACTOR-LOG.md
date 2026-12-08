# AMSY-Hk refactor log

Specification: `REFACTOR-ROADMAP.md` (this folder). Run by Claude (Opus 5.5) for Kevin Wang,
starting 2026-12-05, from branch `add-galerkin` at `cf247b79` ("AMSY-Hk Handover").

## Standing decisions

- **Approval (Weiran, 2026-12-05 00:49):** the Phase 4A change of weak formulation is approved.
  Nothing in the roadmap needs further approval. Fallbacks are allowed if no argument or definition
  becomes circular. So the run does not stop at the 4A gate; each decision is recorded here.
- **Supplementary:** Weiran: "Don't touch the Supplementary folder." `Supplementary/` is not edited,
  not even for the mechanical renames of §5.1. Supplementary files that stop compiling because a main
  declaration was renamed or moved are listed here (section "Supplementary files broken by the
  refactor"), not repaired. Main code never imported Supplementary, so the main build is unaffected.
- **Build target:** no committed lakefile defines `PDEResLib` as a library. The run builds with a
  local, uncommitted `lean_lib «PDEResLib»` entry (globs `PDEResLib.*`). It is not part of the
  hand-off.
- **No git:** per the roadmap (§1), nothing is committed. The result is handed over as files.
- **SPLIT DONE:** the work log never records the literal "SPLIT DONE", but commit `96197e85` ("AMSY-Hk
  Ready for Refactoring") and `Supplementary/README.md` ("Declaration-level pass (2026-12-04)") show
  the split is complete. Treated as done.

## Phase 0: baseline (2026-12-05)

- Build of `Existence.GlobalFramework` (imports `LocalTheorem`): OK, 3980 jobs.
- Statements: `refactor-baseline/statements-2026-12-05.txt` (scratch `tmp_snapshot.lean`). Identical to
  `statements-2026-12-04.txt`. Axioms of `localWellPosedness` and `globalStabilityDecay`:
  `[propext, Classical.choice, Quot.sound]`.
- Closure: `refactor-baseline/decls-2026-12-05.tsv` (scratch `tmp_closure2.lean`, the fixed version
  of the roadmap sketch). Main folders: 5388 used, 2636 unused constants (incl. compiler-generated).
  Unused declaration blocks: 877 blocks, 3445 lines, `refactor-baseline/unused-2026-12-05.tsv`
  (module, first line, last line, name). No main file is entirely unused (the split moved those).
  Caveat (roadmap §2.3): names used only in tactics and instances are not seen by the closure.

Line counts (main 70,419 lines in 305 files; `set_option maxHeartbeats` lines in parentheses):

| Folder | Files | Lines | maxHeartbeats |
|---|---|---|---|
| Coercivity | 6 | 1957 | 3 |
| Energy | 10 | 2034 | 7 |
| Existence | 156 | 28858 | 276 |
| LinearInstance | 51 | 9712 | 250 |
| Preliminaries | 18 | 3716 | 0 |
| Spaces | 13 | 3047 | 15 |
| Spectral | 32 | 12975 | 0 |
| UpperBounds | 19 | 8120 | 22 |
| *Supplementary* | *99* | *20562* | *131* |

Other baseline counts (main): 573 `maxHeartbeats` options, 568 above 400k, 47 above 1M; 614
`synthInstance.maxHeartbeats`; 162 `respectTransparency`; 55 scoped/local instance lines; 1612
lines containing "jet" (156 files); 270 occurrences of `IsForwardSupported K`.

## Phase 2.1: renames (2026-12-05)

Scripted pass over the main folders (comments: prose "jet(s)" → "phase Sobolev field(s)"/"space";
code: whole identifier segments only, restricted to names declared in AMSY-Hk main). 77 names, 160
files. Rows in `statements/REFACTOR.tsv` (action `renamed`, 153 declarations; 5 file moves).

- `WeightedJet` → `PhaseSobolev` (and `weightedJet*` → `phaseSobolev*`, `instCompleteWeightedJet` →
  `instCompletePhaseSobolev`, …).
- `WeightedJet.component` → `PhaseSobolev.derivative`; every snake-case name segment `component` →
  `derivative` (`component_none_injective` → `derivative_none_injective`, …). **Decision:**
  `GaussianSpatialSpace.component` is renamed to `GaussianSpatialSpace.derivative` too, for the same
  meaning (component of one spatial derivative) and because the dot-notation pass cannot tell the two
  apart. Phase 6 unifies the Gaussian spaces anyway.
- `SameTopCoeffs` → `SameFunction`, `sameTopCoeffs` → `sameFunction`.
- **Decision:** `PhaseJet` (the product of the derivative `L²` spaces before the compatibility
  constraint) → `PhaseDerivativeProduct`. Local notations `RJet` → `RealPhaseSobolev`; `GJet[…]`
  replaced by `PhaseSobolev …`.
- `interpolatedJetWeight` → `interpolatedDerivativeWeight`, `spatialCollisionJetModes` →
  `spatialCollisionModes`, `adjointTimeTestJet` → `adjointTimeTest`, `realViscousJetToEnergyPhase` →
  `realViscousToEnergyPhase`, `exists_inviscid_jet_limit` → `exists_inviscid_limit`,
  `*_interpolated_jet_triple_*` → `*_interpolated_triple_*`, `jetCoeff` → `derivativeCoeff`,
  `hasDerivAt_half_jetEnergy` → `hasDerivAt_half_phaseSobolevEnergy`.
- **Collision:** `exists_real_viscous_jet_adjoint_riesz` would become the existing
  `exists_real_viscous_adjoint_riesz`; renamed to `exists_real_viscous_energy_riesz` instead.
- Files: `Spaces/RealJet` → `Spaces/RealPhaseSobolev`, `Spaces/JetEmbedding` →
  `Spaces/PhaseSobolevEmbedding`, `Spaces/JetProduct` → `Spaces/PhaseSobolevProduct`,
  `Energy/JetEnergy` → `Energy/PhaseSobolevEnergy`. **Decision:** `UpperBounds/SpatialCollisionJetExtension`
  → `UpperBounds/SpatialCollisionPhaseSobolev`, not `SpatialCollisionExtension`: that file exists and
  covers a different topic (the velocity collision pairing on completed spaces, imported by this one),
  so merging would make one incoherent file. `KineticTheory/All.lean` imports updated.
- `grep -rni jet` in the main folders: nothing.
- Build: all 305 main modules OK. Statements: identical to the baseline up to the renames (and one
  line break in the pretty-printer output). Axioms unchanged (three standard axioms).

## Phase 2.2: kernel bundle (2026-12-05)

New file `Preliminaries/Kernel.lean`: `structure AMSYKernel (K : CollisionKernel 3) (s γ : ℝ) : Prop`
with fields `tail : ∃ B, HasAngularTailBound K s B`, `forward`, `measurable_kin`, `kin_eq`, `s_pos`,
`s_lt_one`, `γ_pos`, `γ_le_one`, `grazing : ∃ a c C, a ∈ Ioc 0 (π/2) ∧ 0 < c ∧ 0 < C ∧ …`. The fields
are exactly the former hypotheses of the main theorems (§3.2): none added, none strengthened.

- **Decision: existential constants** `B`, `a`, `c`, `C`. No statement of a bundled theorem depends on
  them, and the main theorems already quantified them away; existential is simpler for users.
- 26 theorems that took the full 12-hypothesis block now take `(hK : AMSYKernel K s γ)` (scripted
  pass; proofs destructure with `obtain ⟨⟨B, hKt⟩, hfwd, …⟩ := id hK`, unused names `_`; statements
  that mentioned a range hypothesis use the projection, e.g. `hK.s_pos.le`). Among them
  `localWellPosedness`, `globalStabilityDecay` and their conditional versions.
- Lemmas with only part of the block (one-sided grazing bound, no tail bound, …) keep their own
  hypotheses, as §5.2 asks. Measured: only 26 declarations carry the full block (the roadmap's
  "about 300" counted the older code); about 130 files use subsets of the first eight hypotheses.
- **Fallback (recorded):** `exists_amsy_lower_triple_of_local` (`LinearInstance/LowerProfile.lean`)
  stays unbundled. Bundled, its last step (`exact hlower …`) exceeds the 980k heartbeat cap: the
  statement then carries `hK.s_pos.le` where the proof carries the destructured `hs.le`, and unifying
  the huge forward-record types with different proof terms is slow (the typed-space problem of
  Phase 4). Its caller passes the projections. Revisit after Phase 4.
- Not done: deriving the shared consequences (`hasFiniteMomentumTransfer`, DMS grazing lower bound)
  once as lemmas on `AMSYKernel`; the bundled theorems use them only through the existing lemmas.
- Lines over 100 characters introduced by the renames (`PhaseSobolev`/`derivative` are one
  character longer) wrapped: 16 files.
- Build: all main modules OK. Main statements now:
  `localWellPosedness : AMSYKernel K s γ → max (4 * s) 1 < ↑m₀ → LocalWellPosedness K s γ m₀`, and the
  same for `globalStabilityDecay`. The definitions `LocalWellPosedness`, `GlobalStabilityDecay`,
  `IsLocalSolution`, `IsWeakSolution`, … are unchanged up to the Phase 2.1 renames
  (`refactor-baseline/statements-after-phase2.txt`). Axioms: the three standard ones.


## Phase 2.3: statement `let`s and weight predicates — deferred (2026-12-05)

**Fallback (recorded):** not done in this run. Measured: 1217 `let`s inside statements and 69 copies
of the weight condition `3/2 + max (4+γ) (3+γ+2s) < w`. Lifting them changes the elaborated form of
hundreds of statements and their callers (every `show`/`change`/defeq step that relies on the `let`
being unfolded in place), with no change to what is proved. Done by script it is high-risk; done by
hand it needs more time than one run. Better done together with Phase 4 (typed spaces), which
rewrites most of these statements anyway.

## Order of work in this run

**Decision:** after Phase 2, do the mechanical, fully checkable cleanups first — §9.2 option pruning,
removal of declarations the main theorems do not use (closure), §9.3 duplicates — and only then the
redesign phases (4, 4A, 5, 5A). The cleanups reduce the code those phases must touch, and each is
verified by a full build plus an unchanged statement/axiom snapshot.

## §9.2: options (2026-12-05)

Scripted, per file (`lake env lean` on the file):

1. **Declaration options.** Drop every `set_option maxHeartbeats|synthInstance.maxHeartbeats|
   backward.isDefEq.respectTransparency … in`; restore the options of each declaration that then
   fails; then try dropping each restored option alone. 181 files, 1312 options: **800 removed,
   512 kept**, no file left failing.
2. **File-level options** (13 files): try dropping each; 5 removed
   (`GlobalBackgroundSmallness`: maxHeartbeats 950000 and synthInstance 150000; `LocalRestriction`:
   750000; `GlobalAssembly`: 900000; `GlobalGaussianSemigroup`: respectTransparency false).
3. **Values.** Each remaining `maxHeartbeats N in` is measured with Mathlib's `#count_heartbeats`
   (synchronous elaboration) and reset to 1.25 × use, rounded up to 50000, or dropped when that is at
   most the default. (Results below.)

Full build after step 1: OK; statements and axioms unchanged
(`refactor-baseline/statements-after-hb.txt`).

## §9.3: duplicates (2026-12-05)

- `measurable_angularTruncation_ang` (Spectral/GaussianSpectrum/CutoffDissipation): deleted, the three
  uses repointed to `CollisionKernel.measurable_angularTruncation_ang`.
- `exists_weak_subseq_of_bounded_span` (Existence/InviscidCompactness): same statement and proof as
  `PDEResLib.exists_weakTendsto_subseq_of_norm_le`; deleted, uses repointed.
- `symbol_neg`: the private copy in `Spaces/RealStructure` and `spatialDerivative_symbol_neg` in
  `Existence/RealAdjointModes` replaced by one public `SpatialDerivative.symbol_neg` next to the
  definition of `SpatialDerivative.symbol` (`Spaces/YSpace`).
- `phaseFourierCoeff_mode` (YSpace) made public; its private copy
  `phaseFourierCoeff_mFourierModeLp` in RealStructure deleted.
- Not done: the integrability lemma (`integrable_mFourier_smul` in RealStructure has no named
  counterpart in YSpace, only an inline proof); `mem_collisionDifferenceDomain_of_ne_top` /
  `exists_mem_domain_of_complexDirichletForm_le`: the general versions in
  `FormDomain` are now only in `Supplementary/Spectral/FormDomain` (main code may not use
  Supplementary), so the private lemmas of `DMS/CutoffStability` stay. Conjugation lemmas of
  `AdjointConjugation`: wait for Phase 4. `torusModeCoeff`/`phaseFourierCoeff`,
  `GaussianPhaseSpace`/`GaussianSpatialSpace`, velocity cutoffs: not done (see the end of this log).

### §9.2 results (step 3, values)

239 `maxHeartbeats N in` options measured: 178 lowered, 61 already at about 1.25 × use, none could
be dropped (every one of them uses more than the default 200000). Full build OK; statements and
axioms unchanged.

Options left in main code (after all three steps):

| option | before (Phase 0) | now |
|---|---|---|
| `maxHeartbeats` | 573 | 241 |
| … above 400k | 568 | 163 |
| … above 1M | 47 | 17 |
| `synthInstance.maxHeartbeats` | 614 | 213 |
| `backward.isDefEq.respectTransparency false` | 162 | 81 |

**Fallback (recorded): the remaining options are not fixed by proof changes in this run.** Reason
for all of them: elaboration of the large typed-space terms (the cause the roadmap assigns to
Phase 4, §9.2: huge `PiLp`/`Lp` subspace types unified against each other, instance search through
`PiLp` of `L²` spaces). Each was measured; none can be dropped without editing the proof. The 17
above 1M, by declaration (file:line of the option, value):

- `Existence/ProjectedEvolution.lean`:140 (4.2M), :69 `memLp_projectedEvolutionRHS` (2.5M), :55 (2.2M),
  :84 (1.4M) — the frozen Galerkin right-hand side; Phase 5 deletes this chain.
- `Existence/IterationLimit.lean`:248 (3.7M) — separated residual of the iteration limit.
- `Existence/ProjectedCollisionEnergy.lean`:23 (3.6M) — Galerkin chain (Phase 5).
- `Existence/PhaseEnergyEquation.lean`:77 (3.3M) — energy identity in the pivot space.
- `Existence/IterationEstimate.lean`:78 (2.45M) — contraction for consecutive iterates.
- `Existence/IterationDiagonalCollision.lean`:98 (2.0M) — spatial integration of the source bound.
- `Existence/FrozenDensityPositivity.lean`:40 (1.8M) — Galerkin chain (Phase 5).
- `Existence/ProjectedEnergySpace.lean`:118 `denseRange_projectedSchwartzTest` (1.75M) — Galerkin chain.
- `Existence/IterationDifferenceEquation.lean`:36 (1.6M) — difference of two frozen problems.
- `Energy/PhaseSobolevEnergy.lean`:32 `exists_norm_sq_first_le` (1.25M).
- `Existence/InviscidUniformBounds.lean`:100, `Existence/InviscidExistence.lean`:75 (1.2M each) —
  Galerkin chain (Phase 5).
- `Existence/AdjointSourceModes.lean`:262 `exists_forward_source_derivative_le` (1.2M).
- `Existence/ProjectedDiagonalEnergy.lean`:26 `projected_collision_energy_core_le` (1.1M) — Galerkin chain.

The 146 options between 400k and 1M have the same reason (measured use is in the file; the
measurement log is `~/hbc_results.jsonl` on the build machine, not in the repository).

## Removal of unused declarations (closure; 2026-12-05)

The closure of `localWellPosedness` and `globalStabilityDecay` was recomputed after §9.2/§9.3
(`refactor-baseline/decls-after-*.tsv`). Every main file is in the import closure of the two
theorems. A declaration was deleted only if all of these hold:

- no constant it generates is in the closure;
- it is a plain `theorem`/`lemma`/`def` (no instance, structure, class, abbrev, notation);
- it has no attribute through which a tactic could use it unnamed (`simp`, `fun_prop`, `ext`, …);
- its name does not appear anywhere else in AMSY-Hk, Supplementary included.

Three rounds (each deletion can free others): **66 declarations, 1336 lines** deleted, each logged
in `statements/REFACTOR.tsv` as `deleted`. Full build after each round OK; statements and axioms
unchanged.

Not deleted (recorded): unused declarations still named in Supplementary or by other kept code
(about 60 blocks), unused instances/structures/abbrevs/notations, and declarations with tactic
attributes. These are the "documented API" candidates the roadmap allows; a reviewer should decide
on the Supplementary-named ones, since moving them would mean editing Supplementary.

## Supplementary after this run (2026-12-05)

Not edited (user instruction: "Don't touch the Supplementary folder"). Building every Supplementary
module: 61 build, **38 fail**, all because of Phase 2 changes: 33 import a renamed file
(`Spaces/JetProduct`, `UpperBounds/SpatialCollisionJetExtension`, …) and 5 fail on a renamed or re-bundled
declaration (`Spaces/RealStructure`, `Energy/WeakTimeEnergy`, `Coercivity/WeightedSobolev`,
`Energy/Regularization`, `Existence/GlobalGaussianDampedSpatial`). None of the 38 is imported by
`KineticTheory/All.lean`, so that file needs no change; no main file imports Supplementary.
The 33 import failures: `Supplementary/UpperBounds/SpatialCollisionJetExtension`,
`Energy/SpatialCommutator`, `Existence/{AdjointCollisionForm, AdjointTestSpace, ViscousExistence,
GlobalCutoffComparison, GlobalSmallness, GlobalWeightedLimit}`, `LinearInstance/ProfileIdentification`,
and 24 files of `ProjectedPolynomial/`.

The roadmap's Supplementary policy allows the mechanical fix (apply the Phase 2.1 renames and
import moves to Supplementary too). That is a one-step scripted pass if the user wants it; it was
not run because of the instruction above.

## Line counts after this run

| Folder | Files | Lines (baseline) | Lines (now) |
|---|---|---|---|
| Coercivity | 6 | 1957 | 1947 |
| Energy | 10 | 2034 | 1828 |
| Existence | 156 | 28858 | 27644 |
| LinearInstance | 51 | 9712 | 9149 |
| Preliminaries | 19 (18) | 3716 | 3710 |
| Spaces | 13 | 3047 | 2947 |
| Spectral | 32 | 12975 | 12947 |
| UpperBounds | 19 | 8120 | 7919 |
| **main** | **306** (305) | **70419** | **68091** (−2328) |
| *Supplementary* | *99* | *20562* | *20562* |

## Status at the end of this run: what is done, what is not

Done and verified (full build of all main modules, statements compared, axioms
`[propext, Classical.choice, Quot.sound]` for both main theorems):

- Phase 0 baseline; Phase 2.1 renames (no "jet" left in main); Phase 2.2 kernel bundle `AMSYKernel`
  (one fallback: `exists_amsy_lower_triple_of_local`).
- §9.2 options: 800 + 5 removed, 178 lowered to measured need (table above).
- §9.3 duplicates: four of the known items (above).
- Unused declarations: 66 deleted (1336 lines).

Not done (each is a recorded fallback or deferral; nothing here is circular):

- **Phase 2.3** (statement `let`s, named weight thresholds): deferred, see above.
- **Phase 4** (real typed spaces), **4A** (paper weak formulation; approved by the user),
  **5** (switch to the framework solver, delete the Galerkin chain), **5A** (unifications): not
  started. These are the design phases (roadmap estimate 18–32 hours) and need a working session
  each; most of the remaining heartbeat options, all `respectTransparency` options and most of the
  remaining length are in the code these phases replace.
- **Phase 6.1** folders (`LocalExistence/`, `GlobalExistence/`, …): not done. The roadmap places it
  after Phase 5, which deletes most of the `Existence/Projected*`/`Frozen*`/`Inviscid*` files that
  would be moved; moving 156 files first would only add churn.
- **Phase 7** promotions and Toolkit cleanup: not done.
- **Phase 8**: only the parts above (build, axioms, statements, closure, line counts). README theorem
  map and the design acceptance tests wait for Phases 4–6.

Acceptance tests (§11 item 7) now: names/statements — "jet" passes, kernel bundle passes, weight
thresholds not named; performance — fails (163 options above 400k with the reason recorded above,
17 above 1M, 81 `respectTransparency`); solution notion, no Galerkin, real typed spaces, one
collision operator, one solution notion for f₂, one conjugation/Fourier coefficient/Gaussian
space/cutoff, layout — not started; closure — main still has unused declarations that are named in
Supplementary or are instances/notations (see above).

## Phase 4: real spaces (started 2026-12-05, after the overnight run)

User instruction (Kevin, relaying Weiran Sun): keep going through the roadmap; nothing in it needs
further approval; fallbacks are allowed if not circular. So the Phase 4 time box (§7: "stop and
report") is not a stopping point in this run; fallbacks are recorded here instead.

**Step 1: named instances for the complex space (cause of the heartbeat blow-up).** Measured on
`PhaseSobolev s m₀ k` (an `abbrev` for a submodule of a `PiLp` of `Lp` spaces): with structurally
found instances, synthesizing `Norm` cost 30k heartbeats, `NormedSpace ℂ` 62k, and the one-line
`‖f - g‖ ≤ ‖f‖ + ‖g‖` 190k (of the default 200k). `Spaces/YSpace.lean` now declares the instances
of `PhaseSobolev` once, by name (`PhaseSobolev.instNormedAddCommGroup`, `instInnerProductSpace`,
`instNormedSpace`, `instModule`, `instAddCommGroup`, `instNorm`, `instSeminormedAddCommGroup`,
`instAddCommMonoid`, `instSub`, `instNeg`, `instSMul`, `instInner`). After: `Norm` 19 heartbeats,
the inequality 139. They are definitionally the structural instances, so no statement changes.
Two declarations needed a local fix: `continuous_reconstructFiniteField` (`ProjectedDensity`, now
257k, option 300k; Galerkin chain, deleted in Phase 5) and one `rw [map_add]` replaced by
`ContinuousLinearMap.map_add` (`FullDensityWeakEquation`). Fresh `Add`/`Zero` shortcuts were tried
and removed (they made a `ContinuousAdd` unification time out).

**Step 2: the real space as a type.** New file `Spaces/PhaseSobolevReal.lean`: the closedness
lemmas moved from `Spaces/RealPhaseSobolev.lean` (`isClosed_ae_mem_Lp`, `isReal_zero`,
`IsReal.add`, `IsReal.real_smul`, `realSubmodule`, `isClosed_isReal`, the two instances) and the
type `RealPhaseSobolev s m₀ k` (a `def`, so instance search does not see through it) with
`NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace` declared once; `toComplex`,
`toComplexL`, `ofReal`, `norm_toComplex`, `inner_eq_re_inner`, `isometry_toComplex`,
`exists_ae_eq_toComplex` (a path real a.e. has a real representative).

**Step 3: main statements on the real space (§3.3).** `LocalWellPosedness` and
`GlobalStabilityDecay` now quantify over `f₀ : RealPhaseSobolev 0 m₀ k` and real solution paths;
`f₀.IsReal` is gone. New: `RealPhaseSobolev.HasNonnegativeDensity`, `.HasZeroHydroMoments`,
`IsRealLocalSolution` (the solution class of the complex fields `toComplex ∘ f`). The previous
complex statement of Thm 1.2 is kept, renamed `ComplexGlobalStabilityDecay`, and
`globalStabilityDecay_of_complex` derives the real statement (the complex solution is real a.e. in
time by its weak-solution clause; a real representative is a solution of the same class by
`IsLocalSolution.congr_ae`; uniqueness transfers through `toComplex_injective`). Thm 1.1 likewise.
Full build OK; axioms of both theorems `[propext, Classical.choice, Quot.sound]`.

Statement comparison with the baseline: the only differences are the Phase 2 renames and bundle,
and the real type of `f₀`, `f`, `g` with `f₀.IsReal` removed (§3.3).

**Fallback (recorded, not circular):** the internal proofs still run on the complex space and its
real submodule; only the statements are on the real type. Converting the internals bottom-up
(roadmap §7 procedure) continues below; what is not converted at the end of the run is listed
there.

## Parallel work (2026-12-05 evening)

Kevin allowed two helper agents (Weiran agreed: "go for it"). Each worked in its own copy of the
repository (`~/pde_ai_A`, `~/pde_ai_B`) on disjoint files; `~/pde_ai` was edited only by the
coordinator, who merged each result after checking the file set, a full build, the axioms and
the printed main statements. Helper B could not change the statement of any declaration used
outside its files (list of what `LinearInstance/` uses from elsewhere: 222 declarations).

### Phase 5A U1 and U2 (helper B), merged

**U2: fallback (recorded, not circular): the bridge is kept as the single interface, moved to
`Spectral/PhysicalCollisionForm.lean`.** The spectral operator is `T†T` with `T` the closed
collision-difference operator into `L²(collisionMeasure)`; the DMS and Gaussian-spectrum code uses
`T` itself (closedness, form domain, dissipation `‖T u‖²`). Deriving the spectral operator from
`weakCollision` would still need the identity `-⟪T(√µ φ̄), T u⟫ = Q(µ,√µu)(φ) + Q(√µu,µ)(φ)` to
obtain a closed nonnegative form and its square root, which is exactly what the bridge proves; so
the bridge cannot be removed, only made the one documented interface. Deleted
`Existence/GlobalGaussianCollisionBridge.lean` (685 lines); new `Spectral/PhysicalCollisionForm.lean`
(697 lines; four inline copies of a Maxwellian moment bound replaced by one lemma, one duplicated
integrability proof merged). Note for Phase 6: it still imports `Existence.MaxwellianEquilibrium`
and `Existence.GlobalGaussianTest`.

**U1: done.** `Spaces/RealStructure.lean` (656 → 732): public `lpConjugation p μ e` (pointwise lift
of a conjugate-linear isometry to `Lp`, any `p`, any measure), `lpConj p μ` on `Lp ℂ p μ` (pointwise
form, involution, fixed points = a.e. real, inner product, composition), `conjRealCLM`, Fourier
coefficients of the conjugate (`n ↦ -n`), `lpConjugation_commute_of_modes` (mode-wise operators
commute, through `IsConjSymmetricFamily`); `phaseConjugation` and `temperedConjugation_lp` are
special cases. `Existence/GlobalGaussianReal.lean` (491 → 399): `gaussianLpConj` and its general
lemmas deleted; `gaussianPhaseConj` defined from `lpConjugation`; commutation lemmas through the
general transfer lemmas; only operator-specific facts kept. Heartbeat options removed: 4 (850k,
700k, 850k, 300k). Net: −16 lines (roadmap estimate 200–300; most of the Gaussian commutation
proofs were already operator-specific).

Declarations: `statements/REFACTOR-B.tsv` (52 rows). Full build of the merged tree OK; axioms of
both main theorems `[propext, Classical.choice, Quot.sound]`; statements identical.

### Phase 5A U3 (helper B), merged: fallback U3′ (recorded, not circular)

The check of U3 step 2 holds (the DMS auxiliary operators `macroDynamics`, `microTransportOp`,
`densityCompensator` have finite Schwartz range; their `|n|` growth is offset by the `ε₀/|n|²`
scaling of the entropy). Steps 1, 2, 5 (weak-only f₂) were not done because (a) they change the
statements of mild-based declarations used outside the Gaussian files (`gaussianSpatialSemigroup`,
`exp_mul_norm_gaussianPart_le`, `gaussianSpatialVolterra_real_top`,
`exists_gaussian_splitting_energy` in `LinearInstance/GaussianProfile`;
`exists_gaussianSpatialVolterra` in `GlobalSplittingWeakEquation`; the weak-equation lemmas in
`GlobalPolynomialIdentification`), which had to stay fixed while `LinearInstance/` was converted
in parallel; (b) the Toolkit framework is on real Hilbert spaces, the Gaussian spaces are complex.
So U3′: new `Toolkit/PDE/LinearEvolution/MildEnergy.lean` (832 lines): `C0Semigroup.HasDissipation`,
`HasDissipation.exists_mild_dissipation` (L¹ forcing: `D u ∈ L²`, energy identity, weak equation),
`C0Semigroup.exp_smul_mild`, `HasDissipation.exists_weighted_dissipation`.
`Existence/GlobalGaussianForcedEnergy.lean` 625 → 100 (now an instance; outside-used statements
unchanged); `Existence/GlobalGaussianModeEnergy.lean` (282) deleted. AMSY-Hk −807 lines; with the
Toolkit lemma +25 overall (the saving is a reusable library lemma). Heartbeat options removed:
850k, 400k. Weak-only f₂ remains possible later (after `LinearInstance/` is settled), together
with complex scalars in the framework.

**Supplementary:** `Supplementary/Existence/GlobalGaussianDamping.lean` imports the deleted
`GlobalGaussianModeEnergy` and no longer builds; not edited (owner's instruction: do not touch
Supplementary). Fix if wanted: change that import to `Existence.GlobalGaussianForcedEnergy`.

Merged-tree build OK; axioms standard; statements identical.

### §9.3 Gaussian duplicates (helper B), merged

- `GaussianPhaseSpace` vs `GaussianSpatialSpace`: not duplicates (the second is the closed Fourier
  graph of spatial derivatives of order ≤ 2 inside a `PiLp` of the first); kept.
- `torusModeCoeff` vs `phaseFourierCoeff`: same body (`phaseFourierCoeff s w n` is `torusModeCoeff`
  for `H = WeightedBesselPotentialSpace s w`, `ι = Fin 3`). Merging needs `Spaces/YSpace.lean` to
  import `Spaces/GaussianSpace` (or `torusModeCoeff` moved to the Toolkit): open, for the
  coordinator after the parallel work (about 25 lines).
- Velocity cutoffs: `cutoffL2` (multiplication by χₙ), `gaussianCutoffSymbol` (symbol χ_R µ^{-1/2},
  change of variables), `weightedVelocityCutoff` (already `cutoffL2` conjugated by `weightedL2Equiv`):
  different objects; kept. Rows `kept` in REFACTOR-B.tsv.
- Named instances for `GaussianSpatialSpace` (17, `Existence/GlobalGaussianSpace.lean`): instance
  search went from up to 16k heartbeats to at most 2.4k; 5 options removed in four GlobalGaussian
  files. `MildEnergy.lean` linter warnings cleaned.

### Phase 4A steps 1–2 (in progress; helpers B, then C)

New files, merged (additive; not yet used by the main theorems): `Spaces/PaperWeakForm.lean`
(`PaperTestFunction T`: smooth, ℤ³-periodic in x, compactly supported in [−R, T′] × ℝ³ × B_R with
T′ < T; `IsPaperWeakSolution`, the integrated weak identity against real smooth tests),
`Existence/PaperWeakEquivalence.lean` (statement of the equivalence on the solution class,
unproved), and proved lemmas `Spaces/PaperProductTest.lean` (product tests give the mode tests),
`Spaces/PaperWeakMoment.lean` (moments as integrals of the perturbation),
`Spaces/PaperCollisionLinear.lean` (real part and scalars through `weakCollision`). The definition
was written from (1.4) and the docstrings (the paper's PDF is not in the repository); it reduces
exactly to the mode identity on product tests. Remaining: integrability hypotheses and the
collision bound on the solution class, then both directions (helper C working).

**Phase 4A step 2, direction paper ⇒ mode: proved (helper C), merged.**
`isWeakSolution_of_isPaperWeakSolution : AMSYKernel K s γ → 9 / 2 < k → f₀.IsReal →
IsPaperWeakSolution K T f₀ f → IsWeakSolution K T f₀ f` (`Existence/PaperWeakToMode.lean`; no
hypothesis beyond the kernel class and the weight; axioms standard). Supporting files:
`Existence/PaperCollisionBound.lean` (integrability of the cancellation integrand and the collision
bound by moments on the solution class), `Existence/PaperWeakCompact.lean` (compactly supported
velocity tests), `Existence/PaperWeakCutoff.lean` (cutoff `χ_j φ` with uniform C² bounds and
convergence of the collision term). 1143 lines. Three private lemmas the helper had copied were made
public under the copies' names instead (`remainderWeight_le_bracket` and
`aemeasurable_of_memLp_bracket` in `UpperBounds/MaxwellianWeakTest.lean`,
`memLp_bracket_stdMaxwellian` in `Existence/FrozenCollisionTest.lean`) and the copies deleted (no
duplicates). Direction mode ⇒ paper: open (next helper).

### Phase 4 in `LinearInstance/` (helper A), merged

`LinearInstance/` now uses `RealPhaseSobolev` instead of `PhaseSobolev.realSubmodule`. Every
instance override there is gone: all `attribute [local instance 4000]` lines, the scoped namespaces
`ForwardFormInstances` and `ForwardProfileInstances`, `open scoped ProjectedSpace`, the local
ambient instances in `Spaces`, and the priorities on the `forwardTrial*`/`forwardEnergySubmodule*`
instances. They are replaced by global named instances (`ForwardTrialSpace`,
`forwardEnergySubmodule`, the new `ForwardLowerTrialSpace`, `weightedEnergyRange` are `abbrev`s with
named shortcut instances; fallback from `def` types, recorded). New API in
`Spaces/PhaseSobolevReal.lean`: `toComplex_neg`, `ext`, `continuous_toComplex`, `continuous_iff`,
`toSubmodule`/`ofSubmodule`, `mkCLM`, `restrictL`, `compL`. Heartbeat options in `LinearInstance/`
(`maxHeartbeats`/`synthInstance`/`respectTransparency`): 77/63/22 → 43/54/17; none added.
Re-measurement asked by §7: `exists_mixed_force_clause` 231,149 → 117,493 heartbeats (its
`maxHeartbeats 450000` option removed). Lines 9350 → 9345. Declarations: `REFACTOR-A.tsv` (104 rows).

Open (recorded): file-level `synthInstance.maxHeartbeats 150000` still needed in seven files
(`Norm`/`TopologicalSpace` search on `ForwardTrialAmbient`, `ForwardTrialSpace`,
`forwardEnergySubmodule`; more shortcut instances would remove it); options above 400k remain,
four above 800k: `exists_frameworkProfileIdentification_radius` (990k, ProfileLowerTests),
ProfileMixedSource line 131 (950k), `ae_gaussianEmbedding_norm_le_polynomial_sup` (920k,
GaussianProfile), `exists_mixedCollision_zeroth_derivative_bound` (850k, MixedZeroth); reason as in
§9.2 (large typed-space terms), now in the projection-free forward record. `WeightedBesselPotentialSpace.realSubmodule`
at velocity level is unchanged. Combined tree (A and B merged): full build OK, axioms standard,
statements identical.

### Phase 4A completed (helpers B, C, D; switch by the coordinator)

**Step 2, mode ⇒ paper (helper D), merged:** `isPaperWeakSolution_of_isWeakSolution`;
`isWeakSolution_iff_isPaperWeakSolution : AMSYKernel K s γ → 9 / 2 < k → f₀.IsReal →
(IsWeakSolution K T f₀ f ↔ IsPaperWeakSolution K T f₀ f)`; `paperWeakEquivalence : AMSYKernel K s γ →
max (4 * s) 1 < m₀ → PaperWeakEquivalence K s γ m₀` (k₀ = 5). Route: every paper test is an
absolutely convergent series of product tests η(t)·Re(e_{−n}(x)φ(v)) (smooth cutoff in t, v;
periodization on ℝ⁷; Fourier expansion with Σ⟨K⟩⁴|c_K| < ∞; `exists_productSeries`), each with zero
paper functional by the mode identity; the three terms pass to the series by termwise
differentiation and dominated convergence. Files `Existence/PaperWeakSeries.lean` (242),
`PaperWeakFromMode.lean` (707), `PaperTestExpansion.lean` (896), `PaperWeakEquivalenceProof.lean` (49).
No fallback; axioms standard.

**Step 4, switch (approved by the owner, §3.4):** the solution class of both main statements,
`IsRealLocalSolution`, is now a structure whose weak clause is `IsPaperWeakSolution` (the integrated
weak identity of [11] against real smooth tests in (t, x, v)), with nonnegativity, the bound (1.8)
on the real path and the dissipation (1.9). New `Existence/RealLocalSolution.lean`:
`isRealLocalSolution_iff` (real class ⇔ complex mode-wise class, above weight 9/2, by the
equivalence) and `globalStabilityDecay_of_complex` (moved from `GlobalStatement`, now with the
kernel hypothesis). Both main theorems re-proved through it (`k₀` replaced by `max k₀ 5`). Full
build OK; axioms `[propext, Classical.choice, Quot.sound]`.

Statement comparison with the baseline: differences are the Phase 2 renames and bundle, the real
type of `f₀`, `f`, `g` with `f₀.IsReal` removed (§3.3), and the paper weak formulation in the
solution class (§3.4). Not yet done from step 4: rewriting the consumers in `LinearInstance/` against
the paper form and deleting the mode-moment translations (part of Phase 5 work).

### Phase 5 (helper A), merged

Lemma 7.1 now comes from the linear evolution framework: `exists_frozen_linear_solution_of_framework`
(new `Existence/FrozenFramework.lean`, with `LinearInstance/CoerciveFormSpace.lean`: a coercive
bounded form as an inner product on the same space). `LinearEvolutionData` plus
`exists_weak_solution`; no Fourier truncation in x; no Galerkin fallback. `FrozenIterationBall`
repointed (dissipation bound ≤ 2M, and M ≤ R/2 gives ≤ R); the J-bound and nonnegativity keep
their proofs. Deleted 10 files (1390 lines): `FrozenGalerkinLimit`, `InviscidUniformBounds`,
`InviscidEnergy`, `ProjectedViscousBounds`, `ProjectedCollisionEnergy`, `ProjectedEvolution`,
`ProjectedForwardForms`, `ProjectedViscousExistence`, `ViscousExistence`,
`ProjectedForwardCollision`; four importers repointed. Main AMSY-Hk 70894 lines / 320 files →
70805 / 312. Fallbacks: item 3 (uniqueness through framework Theorem 5) not done (it needs a second
`LinearEvolutionData` and a Gårding bound on Y_{l−2}; the source depends on the difference); 47
older `Adjoint*`/`Projected*`/`Phase*`/`Inviscid*` files still supply declarations to kept files.
New option 3950000 on `exists_frozen_source` (measured 3.16M). Supplementary files newly broken (23,
not edited): `Existence/GlobalWeightedLimit`, `ViscousExistence`, `GlobalCutoffComparison`;
`LinearInstance/ProfileIdentification`; `ProjectedPolynomial/GlobalPolynomial{Equation, Trace,
Viscous, Derivative, Forward, ForwardBound, ForwardTime, Compactness, ComplexTests, Difference,
DualForce, LowerEnergy, LowerTrace, MixedTest, RHSIntegrable, SeparatedTrace, Uniqueness,
ViscousTrace, WeakForm}`. Full build EXIT 0 in the main tree; axioms and statements unchanged.

### Phase 5, round 3 (helper A), merged: the old chain dissolved

198 unreachable declarations removed (a block is kept if its name occurs anywhere in remaining main
text, iterated; 25 blocks used by Supplementary restored in non-Existence folders). Old chain: 5
files deleted, 10 merged into their only importer, 38 renamed by content (e.g.
`SmoothTestDiagonalCoercivity`, `CollisionEnergyBound`, `MaxwellianSourceModes`,
`LowerWeightDualEquation`, `SignedTransport`, `Energy/IntegratedEnergyInequality`); no
`Adjoint*`/`Projected*`/`Viscous*`/`Phase*`/`Galerkin*` file with content remains. Five
re-export stubs remain only because helper E was working in their importers at the time
(`AdjointCollisionEnergy`, `AdjointProfileNorms`, `InviscidExistence`, `InviscidWeakForm`,
`PhaseEnergyTests`): remove in Phase 6. Main AMSY-Hk 70805 lines / 312 files → 67064 / 302.
Heartbeat options 250 → 226 (removed with deleted code). Uniqueness through framework Theorem 5:
not done (not shorter; needs a second `LinearEvolutionData` and a triple on Y_{l−2}). Newly broken
Supplementary (7): `Energy.ViscousDuality`, `Energy.WeakTimeEnergy`, `Existence.AdjointTestModes`,
`Existence.GlobalWeightedEnergy`, `Existence.PhaseSignPivot`, `Existence.RealOperators`,
`ProjectedPolynomial.GlobalPolynomialForceForm`. Main tree full build EXIT 0; axioms and statements
unchanged.

### Phase 7 (helper C), merged

Toolkit cleanup: `FourierCharacter` moved next to its user (`NonCutoff/BobylevFormula/`);
`LpTensorProduct` (not in Mathlib) merged into `TimeDependent/JointLp`; `WindowSums` into
`LittlewoodPaley/Dyadic`; `FourierL2CompLp` into `Fourier/FourierL2Integrable`;
`Compactness/Coercivity` into `Compactness/SequentialCompactOperator` (which now imports
`Sobolev/Compactness/Dual`; moving `IsCompactOperator.tendsto_of_tendsto_inner` would remove that
import: open); dyadic group kept (its importer is domain-independent Besov material); README for the
unused Cordes cluster; [11] wording removed from the enlargement docstrings. Promotions:
`Spaces/TorusEmbedding`, `Spaces/TorusProduct` merged into `Toolkit/.../Sobolev/Torus/{Embedding,
Product}` (namespace `PDEResLib`); `Spectral/DMS/Hypocoercivity` (abstract throughout) moved whole to
`Toolkit/FunctionalAnalysis/Semigroup/Stability/Hypocoercivity.lean`; new
`Toolkit/FunctionalAnalysis/ClosableOperator.lean` (`LinearPMap.isClosable_of_re_inner_le`,
`forall_closure_of_forall`; Supplementary not edited, Thm 4.4 / Cor 4.2 keep premise (C)).
Deferred: the Gaussian Volterra / projected Duhamel promotion (files then under heartbeat work), the
macro projection move. Builds: AMSY-Hk main EXIT 0, `KineticTheory.All` and all importers EXIT 0.

### §9.3 and the conjugation promotion (helper A, round 4; coordinator edits), merged

`torusModeCoeff` is the canonical Fourier coefficient: `phaseFourierCoeff := torusModeCoeff _ n`
(after `PaperWeakToMode` was changed to use `norm_torusModeCoeff_le`). Velocity cutoff facts
collected in `Preliminaries/VelocityCutoff.lean`; the two copies in `PaperWeakCutoff` deleted.
`temperedConjugation`, `weightedConjugation` and the `Lᵖ` conjugation moved to
`Toolkit/.../Bessel/Weighted/Real.lean`; `temperedConjugation_smul` deleted (= `map_smulₛₗ`).
FormDomain/CutoffStability: the private CutoffStability lemma generalized to the FormDomain
statement; kept private, because `Supplementary/Spectral/FormDomain` (imported by
`KineticTheory/All.lean`) declares the same names (left for the owner: delete the two copies there
and make these public). Not done, with reasons: old conjugation lemmas (still used; replacements are
in Supplementary); `GaussianPhaseSpace` vs G₂ (not duplicates: G₂ is built on it); phase
conjugation and mode symmetry (stated on AMSY's own spaces). Mathlib scan: 105 short lemmas, one
duplicate. Main AMSY-Hk 67064 → 66748 lines. Builds: main EXIT 0, `KineticTheory.All` EXIT 0;
axioms and statements unchanged.

### Heartbeats (helper E), merged

All 23 large options in the files assigned reduced or removed; total 23.41M → 3.2M; the 3.95M
option on `exists_frozen_source` is now 450k. No option raised or added. Remaining above 400k with
reasons: `FrozenFramework` (900k; the 21-argument application of `exists_renormed_weak_solution`),
`ProfileMixedSource` (650k; unification of a large anonymous constructor). Prop-valued local
`CompleteSpace` shortcuts added in `FrozenFramework` and `ProfileLowerTests` (diamond between the
subtype and norm uniformities of `ForwardTrialSpace`/the forward energy space; follow-up: make
those spaces types with named instances). Coordinator: `GlobalGaussianReal` opens `PDEResLib`; the
temporary `export` block in `RealStructure` removed. Full build EXIT 0, `KineticTheory.All` EXIT 0.

### Phase 6.1: folder layout (§9.1), applied

`tools/apply_layout.py` with `LAYOUT-PLAN.tsv` (helper A; tested on a scratch copy, then run by
the coordinator): 199 files moved, the five re-export stubs deleted and their importers repointed,
imports rewritten in 187 files; idempotent (second run: no change). Folders: `Main/` (5),
`Spaces/` (+ `PaperWeakForm/`), `Preliminaries/`, `UpperBounds/`, `Coercivity/`, `Energy/`,
`Spectral/` (+ `DMS/`, `GaussianSpectrum/`, `WeightedDissipation/`),
`LocalExistence/{Linear (+ Tests, CollisionEstimates, Instance, Instance/Collision), NonNegativity,
Iteration (+ LowerWeight)}`, `GlobalExistence/{Conservation, Gaussian (+ Dissipation), Polynomial
(+ Forward, Mixed, Profiles), Bootstrap}`; no folder above 20 files. `Existence/` and
`LinearInstance/` are gone. `GlobalFramework` is now `Main/GlobalTheorem`. Supplementary files whose
imports now point to moved modules (25, not edited, listed by the script) fail to build, with their
dependents (49 of 99 Supplementary files). Full build EXIT 0; `KineticTheory.All` EXIT 0; axioms
and statements unchanged.

### Phase 8: acceptance tests, last rounds, merged (2026-12-06)

Round 9/10 work (helpers A, C, E), merged: scoped/local instances in main made global or removed
(0 remain in the grep); `Gaussian/Mild.lean` (abstract) promoted to
`Toolkit/FunctionalAnalysis/Semigroup/CauchyProblem/BoundedFeedback.lean` with the deferred
Volterra and projected Duhamel lemmas (`C0Semigroup.*`); `galerkinModes` → `spatialModeBox` and
"Galerkin" removed from main docstrings; options above 1M: none (the 3.7M, 3.3M, 2.45M, 2M, 1.8M,
1.6M, 1.2M, 1M options removed or brought to 350k–450k); `forwardTrialComplete`,
`forwardEnergySubmoduleComplete` restated for the norm uniformity, which removed the local
completeness shortcuts in `FrozenFramework` and `Profiles/LowerTests`; 30 unused declarations
deleted (closure analysis: no Supplementary declaration is used by the main theorems; 14 kept as
documented API, 59 kept because Supplementary uses them, a few kept for elaboration; list in
`REFACTOR-C.tsv`). `README.md` of AMSY-Hk replaced by the theorem map (the previous README is
`Design-Note/AMSY-Hk/README-before-refactor.md`).

Final state: main AMSY-Hk 294 files, 65945 lines (baseline about 70.9k in 320 files before Phase 5;
Supplementary 20562 lines). Full build EXIT 0; `KineticTheory.All` EXIT 0; axioms of both theorems
`[propext, Classical.choice, Quot.sound]`; statements identical to the Phase 4A state.

Acceptance tests (`tools/accept.sh`, output in `ACCEPTANCE-2026-12-06.txt`): PASS 2 (no Galerkin),
5 (one collision operator), 6 (no mild files in main), 8 (names), 9 (layout), 10 (imports; closure
recomputed by hand, above). Not passing, with the fallback taken:
- 1 (solution notion): the main statements use the paper form; the mode-wise `IsWeakSolution`
  stays as the internal working form of the proofs (17 files; restating each consumer would mean
  re-proving it on paper tests, 20–100 lines each). Fallback: documented internal form, related to
  the paper form by `isWeakSolution_iff_isPaperWeakSolution`.
- 3 (typed spaces): no scoped/local instances; the remaining `IsReal` lines are in the auxiliary
  complex/uniform statements, not in `LocalWellPosedness`/`GlobalStabilityDecay`.
- 4 (performance): no option above 1M; 36 options in (400k, 1M] and 31 `respectTransparency`
  lines remain (98 `synthInstance` options). Common cause, measured by helpers A and E: `PhaseSobolev`
  is an `abbrev` over a submodule subtype, so instance search for `Module ℝ`, `AddGroup`,
  `ESeminormedAddMonoid` on it times out without the option. Removing each remaining option was
  tried file by file and failed. Fix (not done): make `PhaseSobolev` a `def` with named instances,
  as `RealPhaseSobolev`; this touches nearly every main file.
- 7 (one API each): one Fourier coefficient (`phaseFourierCoeff := torusModeCoeff`), one cutoff
  (`Preliminaries/VelocityCutoff`); `GaussianPhaseSpace` and G₂ are not duplicates (G₂ is built on
  it); old conjugation lemmas stay (their replacements are in Supplementary).

Open for the owner: Prop 4.6 is not proved (Thm 4.3 in Supplementary takes it as a premise; only
the commutator step (4.24) is proved); the two Supplementary `Spectral/FormDomain` copies of the
now-general CutoffStability lemmas (delete them there, then make the main ones public); the
Supplementary files that no longer build (imports of moved or deleted modules; listed by
`tools/apply_layout.py --dry-run`).

## Port to the current library layout (2026-12-06, coordinator's port fork)

Source: the handoff package `/Users/weiran/pde_ai/AMSY-Hk-refactored/` (base `cf247b79`, old
paths). Backup of the pre-port folder: `/Users/weiran/pde_ai/Archive/AMSY-Hk-original-2026-12-06/`;
originals of the shared files edited by the port: `Archive/AMSY-port-shared-originals-2026-12-06/`.

- **14:00 — AMSY folder swapped in.** Current folder minus the 219 AMSY deletions of
  `DELETED-FILES.txt`, plus the package's AMSY files; the package's
  `KineticTheory/Design-Note/AMSY-Hk/*` placed in this `Design-Note/`. 294 main files, 65,945
  lines; Supplementary 99 files (frozen, not repaired). 678 import lines translated
  (`KineticTheory/Boltzmann/` → `KineticTheory/Equations/Boltzmann/`; `KineticTheory/{Basic,
  Maxwellian,TimeSpace,PhaseSpace,Hydrodynamics}` → `KineticTheory/Foundations/…`; moved Toolkit
  modules resolved by file). The old `.build/` scratch folder was not carried over (it is in the
  backup).
- **Shared files (25 in the package).** Rule: no edits to files under JFA, AA, ARMA, `NonCutoff/`,
  `MacroMicro/`, `PhaseSobolev/` or in their import closure (1,024 files).
  - Applied (not in that closure): `Toolkit/FunctionSpaces/Sobolev/Torus/{Embedding,Product}`,
    `Toolkit/FunctionalAnalysis/Semigroup/Stability/{DissipativeCore,Enlargement}`,
    `Toolkit/FunctionalAnalysis/SpectralTheory/{Enlargement,RelativeCompact}`,
    `FluidEquations/.../LinearStability/RangeLE`, `Toolkit/FunctionalAnalysis/Semigroup/All`
    (two new imports), `KineticTheory/All` (old AMSY imports replaced by the package's 50).
  - New files: `Toolkit/FunctionalAnalysis/Operators/ClosableOperator` (package:
    `FunctionalAnalysis/ClosableOperator`), `Toolkit/FunctionalAnalysis/Semigroup/CauchyProblem/
    BoundedFeedback`, `Toolkit/FunctionalAnalysis/Semigroup/Stability/Hypocoercivity` (AMSY's
    abstract DMS theorem; duplicate of the Toolkit hypocoercivity folder, see Step 2a),
    `Toolkit/PDE/LinearEvolution/MildEnergy`, and
    `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Conjugation` = the package's additions to the
    protected `Weighted/Real.lean` (conjugation API), imported by AMSY instead of `Real`.
  - Deferred (protected; AMSY does not need them): moving `FourierCharacter` to
    `NonCutoff/BobylevFormula/`; the import-only changes in `KineticFactor`, `WeightedCoercivity`,
    `VelocityRates`, `DyadicWindows`, `SchwartzFrequencyNorm`; merging `WindowSums` into
    `Besov/LittlewoodPaley/Dyadic`, `Compactness/Coercivity` into `SequentialCompactOperator`,
    `FourierL2CompLp` into `FourierL2Integrable`, `LpTensorProduct` (`MemLp.mul_prod`) into
    `TimeDependent/JointLp`, and deleting the five merged files.
    `KineticTheory/AveragingLemma/TensorTransport`: import-only change caused by those merges, not
    applied.
- **14:20 — build in progress** (first attempts interrupted by session restarts at 4,227/4,347
  jobs with no errors).
- **14:45 — build and axioms.** `lake build` of all 294 main AMSY modules plus importers
  (`KineticTheory.All`, `Toolkit.FunctionalAnalysis.Semigroup.All`, the new Toolkit files,
  `FluidEquations/.../LinearStability.{All, Semigroup.Generation}`, `Sobolev/Torus/{Periodic,
  Commutator}`, `HyperbolicEquations/.../Hk/Weighted`): 4,347 jobs, EXIT 0, no errors
  (56 warnings in AMSY files: unused simp arguments, deprecations, unused variables).
  `#print axioms`: `localWellPosedness` and `globalStabilityDecay` use only `propext`,
  `Classical.choice`, `Quot.sound`.
- **14:50 — lint.** `#lint* in PDEResLib` (fast linters) after importing both main theorems:
  127 findings in 8,125 declarations; 47 in AMSY: `docBlame` 39, `defsWithUnderscore` 3
  (`weightedEnergyRange_complex_inner`, `weightedEnergyRange_real_inner`,
  `productSeries_of_hasSum`), `simpNF` 1 (`RealPhaseSobolev.norm_toComplex`), `unusedArguments` 4.
  Fixed: the 39 missing docstrings (comment-only, verified against the staged copy) and the two
  code lines over 100 characters (`Gaussian/Space.lean`, `UpperBounds/MaxwellianWeakTest.lean`).
  Not fixed (renames or statement changes): the underscore names, the `simpNF` finding, the
  unused arguments. Remaining long lines are `import` lines (long module paths).
- **15:35 — rebuild after the lint fixes.** 4,347 jobs, EXIT 0; axioms of both theorems unchanged
  (`propext`, `Classical.choice`, `Quot.sound`). Main: 294 files, 65,987 lines (+42: docstrings and
  two wrapped lines). Closures: Thm 1.1 228 files / 53,623 lines (44,787 code); Thm 1.2 294 files /
  65,987 lines (55,289 code; code = no comments, blank or import lines). Options unchanged: 99
  `maxHeartbeats`, 98 `synthInstance.maxHeartbeats`, 31 `respectTransparency` (none added).
- **Stage 1 refactor items (Step 2): not applied; reasons.**
  - (a) Own DMS theorem → the Toolkit generalized DMS: not a substitution. AMSY's
    `modeOperator` is the weak (maximal) realization `-(T, Aₙ)†(T f, f)`, not `L − T` on a core
    with `C ⊆ D(L) ∩ D(T)`, which `C0Semigroup.norm_apply_le_of_hypocoercive_compensator` needs; the
    Toolkit theorem would require a new core theorem for the mode operator (new mathematics) or a
    generator-form variant of the Toolkit theorem (a design change in the shared folder).
    `Toolkit/FunctionalAnalysis/Semigroup/Stability/Hypocoercivity.lean` (442 lines) therefore
    stays as AMSY's generator-form DMS theorem; it is the candidate for that variant.
  - (b) Gaussian part → `EntropyDecay`: AMSY's f₂ is a complex, mild (semigroup) solution with the
    `BoundedFeedback`/`MildEnergy` route; `MemW.entropy_le_exp_of_absorb` needs a real weak
    solution in a Gelfand triple. Using it means changing the solution notion (Stage 2).
  - (c) Continuation → `Toolkit/PDE/Continuation`: the framework proves existence only (no
    uniqueness), while `exists_allHorizons_of_splitting` proves existence and uniqueness together
    on each horizon, as `GlobalStabilityDecay` needs. A retrofit keeps the uniqueness induction and
    replaces little (JFA's analogous retrofit: −47 lines). Not done.

## S2.1: Toolkit theorems of the Stage 2 design note (2026-12-06, coordinator's S2.1 fork)

Design note `STAGE2-DESIGN-2026-12-06.md` §3 and §4. New Toolkit files only; no existing
statement changed; AMSY not yet switched (that is S2.4).

- `Toolkit/FunctionalAnalysis/Hypocoercivity/GeneratorForm.lean` (438 lines):
  `C0Semigroup.norm_apply_le_of_generator_compensator` — hypocoercive decay from hypotheses on
  the generator only (dissipation, `λm m² ≤ D`, and the compensator inequality
  `re ⟪(A+K) G x, x⟫ + re ⟪(A+K) x, G x⟫ ≤ -λM ‖Px‖² + β m² + (C₁ √D + C₂ m) ‖Px‖` on a core;
  `RCLike`, abstract `A`, `K`, seminorm `m` with `‖f - Pf‖ ≤ m f`), same constants as the core
  theorem. Bridge (i): `LinearPMap.IsHypocoerciveCompensator.re_inner_compensator_add_le` and
  `C0Semigroup.re_inner_generator_compensator_le_of_hasCore` — the core setting gives the
  compensator inequality with `C₂ = C_M + γ`. Bridge (ii): `LinearPMap.re_inner_bounded_compensator_le`
  — AMSY's bounded setting (`B = (1-P)BP`, `P G = N`, `A = PAP`, compensator `B† + A`) gives it
  with `β = bν`, `C₂ = K₂ + (b+2a)ν`; decay corollary
  `C0Semigroup.norm_apply_le_of_bounded_compensator` (constants `k = b + a`; AMSY's own theorem
  has the rate `min λm (ελM)/3` and prefactor 2 instead). Over any `RCLike 𝕜` (AMSY's file is
  complex-only).
- `Toolkit/PDE/Continuation/SegmentUniqueness.lean` (113 lines): `PDEResLib.ae_eq_of_uniqueStep`
  (restriction to subintervals + uniqueness on segments of length `τ` + admissible states stay
  admissible ⇒ global trajectories from the same admissible state agree a.e. on `(0, ∞)`),
  the induction lemma `ae_eq_and_eq_of_uniqueStep_natCast`, and
  `IsSegmentFamily.exists_ae_unique_of_uniformStep` (Theorem A + uniqueness).
- Both registered in their folders' `All.lean`; READMEs updated. Axioms of all seven new
  theorems: `[propext, Classical.choice, Quot.sound]`.
- `Toolkit/FunctionalAnalysis/Semigroup/Stability/Hypocoercivity.lean` (AMSY's promoted DMS) is
  now superseded by `GeneratorForm.lean` + bridge (ii); delete it when AMSY is switched (S2.4).
- Build: new modules, both `All.lean`, the Guo instance and every importer of the two folders — 4,235 jobs, EXIT 0 (log: session scratchpad `s21/build.log`; axioms: `s21/axioms.log`).

## S2.4 (2026-12-06 16:29, S2.4 fork)

Backups: `/Users/weiran/pde_ai/Archive/AMSY-S2.4-originals-2026-12-06/` (HypocoercivityModes,
the promoted `Semigroup/Stability/Hypocoercivity.lean`, `Semigroup/All.lean`, Bootstrap `Assembly`).

- **(a) DMS → generator-form generalized DMS: done.** `Spectral/DMS/HypocoercivityModes.lean`
  now uses `C0Semigroup.norm_apply_le_of_bounded_compensator` (GeneratorForm.lean) through a
  private lemma in abstract constants (`norm_apply_le_of_mode_constants`): `ε = ε₀/|n|²`,
  `δ = π²/(2(c₂+1))`, `δ₁ = π²/(2(k₁+1))/|n|`, `κ = min (λₘ/4) (ε₀π²/2)`; prefactor and rate are
  bounded by `2` and `(2/3)κ` (`prefactor_le`), so `exists_modeSemigroup_decay` keeps its statement
  (`2 e^{-κt}`, new `κ`). The zero mode uses the Toolkit Lyapunov lemma
  (`re_inner_apply_le_of_lyapunov_of_hasCore`) via `norm_sub_starProjection_apply_le_of_conservation`
  (generic, kept in AMSY; promotion candidate). Deleted
  `Toolkit/FunctionalAnalysis/Semigroup/Stability/Hypocoercivity.lean` (442 lines) and its import in
  `Semigroup/All.lean`; nothing else imported it. HypocoercivityModes 923 → 1,092 lines.
- **(b) Bootstrap: partial.** `Assembly.lean`'s interval lemma now uses the Toolkit
  `PDEResLib.ae_restrict_Ioi_of_forall_exists_le` (−1 line). The combined existence/uniqueness
  induction of `Continuation.lean` (`exists_allHorizons_of_splitting`) is kept: the restart
  smallness comes from the global estimate from time 0 (`C ‖f₀‖ ≤ min δ₀ (δ/2)`), a property of the
  whole trajectory, not of the restart state, so F1's `hstay` cannot be stated on states; restart
  traces exist only through `exists_restartTrace` with bounds on the past segment; and encoding
  `IsLocalSolution` as a segment family would add more lines than the ~100-line induction it
  replaces.
- **(c) f₂ → EntropyDecay: not started.** `GlobalExistence/Gaussian/` (3.19k lines, 11 files with
  mild/semigroup arguments) works mode by mode with complex mild solutions. Using
  `MemW.entropy_le_exp_of_absorb` needs a real Gelfand triple on `𝕋³ × ℝ³`, the full-space
  compensator `⊕ₙ (ε₀/|n|²)(Bₙ† + Aₙ)` and the weak equation of f₂ on that triple: estimated
  1.5–3k new lines, and it needs the real phase space and the weak equation on `𝕋³` (D1/D2, S2.2).
- **(d) Mode-wise solution notion: not started (net change would be positive).** `Spaces/PaperWeakForm/`
  (3,514 lines incl. `WeakForm.lean`) is itself the proof of the Fourier characterization in both
  directions (`ToMode`: paper ⇒ mode, 294; `FromMode` + `TestExpansion` + `Series` + `ProductTest`:
  mode ⇒ paper via product-test series, 2,006; `Compact`, `Cutoff`, `CollisionBound`,
  `CollisionLinear`, `Moment`: the estimates both directions use). Keeping the characterization keeps
  almost all of it; only `Equivalence.lean` (32) and `EquivalenceProof.lean` (49) would go. Restating
  the 17 consumers on the paper form adds a call to the characterization in each (they all work
  mode by mode), and `IsLocalSolution.weak` feeds the auxiliary statement defs in
  `Main/LocalStatement.lean`. Net positive; stopped per the instruction.

Verification: all main AMSY modules + `Semigroup.All` + `KineticTheory.All`, 4,352 jobs, EXIT 0
(`scratchpad/amsyport/s24b-build.log`); axioms of `localWellPosedness`, `globalStabilityDecay`,
`exists_modeSemigroup_decay`: `[propext, Classical.choice, Quot.sound]`
(`scratchpad/amsyport/s24-axioms.log`). Main AMSY 65,987 → 66,155 (+168); Toolkit −442; net −274.
Options unchanged: 99 `maxHeartbeats`, 98 `synthInstance`, 31 `respectTransparency`; no new ones.


## S2.3' (B) (2026-12-06, AMSY (B) fork)

Decisions D1 = (B), built A-ready, and D2 = real (Stage 2 note, status paragraph).

**Design chosen: the complex space stays internal as a typed `def`; the public real type is
`RealPhaseSobolev`.** `PhaseSobolev` (`Spaces/YSpace.lean`) was an `abbrev` for
`↥(phaseSobolevSubmodule s m₀ k)`, and `PhaseDerivativeProduct` was an `abbrev` for a `PiLp` of
`L²` spaces. Instance search saw through both. Both are now `def`s with every instance declared
by name via `inferInstanceAs`, the pattern `RealPhaseSobolev` already uses.
- Why not a real structure directly? The Fourier characterization, the conjugation and every
  mode-wise statement are complex, and there are 579 `.val` uses in 73 files. Making the
  complex type a `def` needed fixes in 6 files (below). A real structure would have meant
  rewriting all of them. Of the two options, this one removes the most options with the least
  churn.
- New API in `YSpace.lean`:
  - `PhaseSobolev.val`/`property`/`mk`/`ext`/`val_injective`/`valL`;
  - simp lemmas `val_zero`/`add`/`sub`/`neg`/`smul`, `norm_def`, `inner_def`;
  - real instances `instNormedSpaceReal` and `instModuleReal`, as on the submodule;
  - `PhaseDerivativeProduct.proj`/`ofComponents`/`norm_sq_eq`;
  - named `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`, `CoeFun` instances.
- A-ready shape: `val` is the shared `components` (injective, isometric, linear via `valL`), and
  `derivative a` is the component map. The name map for a move to the shared
  `PhaseSobolevSpace` is `val` → `components`, `valL` → `componentsLinear`,
  `val_injective` → `components_injective`, `norm_def` → `isometry_components`.
  - The 579 `.val` uses were not renamed. Field notation falls back to `Subtype.val` on the
    unfolded `def`, so a rename cannot be driven by build errors; it needs type-aware tooling.
- The switch itself needed these edits (no statement changes):
  - `RealStructure`: `ofComponents` instead of `WithLp.toLp` with an ascription;
  - `EnergyPivot`: the named `NormedAddCommGroup` instance instead of `(phaseSobolevSubmodule …)`;
  - `Dissipation/Combined`: one `rfl`;
  - `ForwardTrialSequence`: second countability via `PiLp.homeomorph`;
  - `Forward/GaussianProfile`: `hp.smul (𝕜 := ℝ)`.

**(i) Options.** Method:
- strip all 228 options in main AMSY;
- rebuild everything and re-insert only the options of failing declarations (22 rounds);
- test each member of multi-option and file-level groups, and each group matched only to
  knock-on "kernel unknown constant" errors, by deleting it alone (scripts and logs:
  `scratchpad/amsyB/optrm.py`, `refine.py`, `single.py`, `strip*.log`).

Result: `maxHeartbeats` 99 → 34, `synthInstance.maxHeartbeats` 98 → 5,
`respectTransparency` 31 → 1. No new options. Kept options, each verified needed by deletion
(the reason is the error without it; the default is 200k heartbeats, synthInstance 20k):
  - `Energy/ContinuousCoercivity.lean` `exists_continuous_collision_coercive_of_form`: maxHeartbeats 450000 — timeout (whnf) at 200k
  - `GlobalExistence/Gaussian/Cutoff.lean` `gaussianSpatialCutoff`: maxHeartbeats 400000 — timeout (whnf) at 200k
  - `GlobalExistence/Gaussian/Space.lean` `GaussianSpatialSpace.lift`: maxHeartbeats 500000 — timeout (isDefEq) at 200k
  - `GlobalExistence/Gaussian/Dissipation/Combined.lean` `exists_gaussianSobolevTrajectory_of_phaseProfiles`: maxHeartbeats 400000 — timeout (whnf) at 200k
  - `GlobalExistence/Polynomial/MixedSource.lean` `polynomialSource_mode_eq_schwartz`: maxHeartbeats 400000 — timeout (whnf/isDefEq) at 200k
  - `GlobalExistence/Polynomial/Forward/ForwardTrialSequence.lean` (file-level synthInstance 150000, plus maxHeartbeats 500000 on `trial_secondCountable`) — synthesis through `PhaseSobolev × ForwardSpatialDerivatives` fails at 20k
  - `GlobalExistence/Polynomial/Profiles/Assembly.lean` (file-level): synthInstance.maxHeartbeats 150000 — synthesis of `Norm ↥H[m₀,k]` (forwardEnergySubmodule) times out at 20k
  - `GlobalExistence/Polynomial/Profiles/Hypotheses.lean` (file-level): synthInstance.maxHeartbeats 150000 — synthesis of `Norm ↥H[m₀,k]` (forwardEnergySubmodule) times out at 20k
  - `GlobalExistence/Polynomial/Profiles/Record.lean` `frameworkForwardRecord_of_garding`: maxHeartbeats 650000 — timeout (whnf/isDefEq) at 200k
  - `LocalExistence/Iteration/CollisionEnergy.lean` `exists_frozenDifference_collision_energy`: maxHeartbeats 650000 — timeout (whnf) at 200k
  - `LocalExistence/Iteration/FrozenIterationBall.lean` `zero_phase_energy`: synthInstance.maxHeartbeats 150000 — synthesis of `ZeroHomClass` for the energy-component map times out at 20k
  - `LocalExistence/Iteration/PhaseCollision.lean` `exists_iteration_phase_mixed_collision_bound`: maxHeartbeats 750000 — timeout (whnf) at 200k
  - `LocalExistence/Iteration/Profiles.lean` `ae_lowerBackgroundComponent_eq_inclusion`: maxHeartbeats 450000 — timeout (whnf) at 200k
  - `LocalExistence/Iteration/Profiles.lean` `realVelocityInclusion_compLpL_comp`: maxHeartbeats 650000 — timeout (isDefEq) at 200k
  - `LocalExistence/Iteration/LowerWeight/DensityProfiles.lean` `phaseSignGelfand_lowerPhaseEnergyComponent`: maxHeartbeats 450000 — timeout (whnf) at 200k
  - `LocalExistence/Iteration/LowerWeight/EnergyMaps.lean` `exists_ae_bound_background_derivative`: maxHeartbeats 500000 — timeout (whnf) at 200k
  - `LocalExistence/Iteration/LowerWeight/EnergyMoments.lean` `inner_phaseEnergyTest_eq_componentMoment`: maxHeartbeats 550000 — timeout (whnf) at 200k
  - `LocalExistence/Iteration/LowerWeight/EnergyMoments.lean` `phaseTransport_inner_test`: maxHeartbeats 950000 — timeout (isDefEq) at 200k
  - `LocalExistence/Iteration/LowerWeight/TestCore.lean` `dense_span_phaseEnergyTest`: maxHeartbeats 300000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/FrozenBackgroundFields.lean` `lowerBackground_full_fields`: maxHeartbeats 550000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/FullDensityWeakEquation.lean` `frozenWeakEquation_full_density_tests`: maxHeartbeats 650000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/CollisionEstimates/FrozenCollisionTest.lean` `exists_continuous_frozen_and_density_collisionMoment`: maxHeartbeats 350000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/Instance/FrameworkInstance.lean` `memLp_forwardCollisionInTime`: backward.isDefEq.respectTransparency false — without it, `X →L[ℝ] Y` coercion and `SMulCommClass ℝ ℝ` on the dual fail to unify
  - `LocalExistence/Linear/Instance/GraphCore.lean` `dense_forwardTrial_finite_modes`: maxHeartbeats 550000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/Instance/Collision/SpatialFormComponents.lean` `forwardThirdCollisionTest`: synthInstance.maxHeartbeats 150000 — typeclass timeout while elaborating pending instances
  - `LocalExistence/Linear/Instance/Collision/SpatialWeakForm.lean` `integrate_forwardVelocityCollision_finite_modes`: maxHeartbeats 550000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/Instance/Collision/SpatialWeakForm.lean` `integral_realWeightedCollision_finite_modes`: maxHeartbeats 350000 — timeout (whnf/isDefEq) at 200k
  - `LocalExistence/Linear/Instance/Collision/VelocityBackground.lean` `exists_forwardVelocityCollision`: maxHeartbeats 300000 — timeout (whnf) at 200k
  - `LocalExistence/Linear/Instance/Collision/VelocityTest.lean` `exists_forwardTestVelocity_pairing`: maxHeartbeats 300000 — timeout (whnf) at 200k
  - `LocalExistence/NonNegativity/ContinuousSignTest.lean` `exists_continuousCollision_le_signed_negativePart`: maxHeartbeats 300000 — timeout (whnf) at 200k
  - `LocalExistence/NonNegativity/SignedCollision.lean` `phaseCollision_le_phaseNegativePart`: maxHeartbeats 400000 — timeout (whnf/isDefEq) at 200k
  - `LocalExistence/NonNegativity/SignedCollision.lean` `exists_phaseCollision_signed_energy_bound`: maxHeartbeats 700000 — timeout (whnf/isDefEq) at 200k
  - `LocalExistence/NonNegativity/SignedCollisionEnergy.lean` `continuousCollision_le_velocityNegativePart`: maxHeartbeats 350000 — timeout (whnf) at 200k
  - `LocalExistence/NonNegativity/SignedTransport.lean` `phaseTransport_inner_pivot_eq_zero`: maxHeartbeats 700000 — timeout (whnf) at 200k
  - `Spaces/PhaseSobolevProduct.lean` `exists_tsum_top_contraction_profiles_le`: maxHeartbeats 450000 — timeout (whnf) at 200k
  - `Spectral/PhysicalCollisionForm.lean` `exists_gaussianCollisionTest_of_formDomain`: maxHeartbeats 300000 — timeout (whnf) at 200k
  - `UpperBounds/CommutatorExtension.lean` `exists_odd_commutator_weighted_extension`: maxHeartbeats 350000 — timeout (whnf/isDefEq) at 200k
  - `UpperBounds/MaxwellianPairing.lean` `exists_norm_weakCollision_weightedMaxwellian_le`: maxHeartbeats 350000 — timeout (whnf) at 200k
  - `UpperBounds/SpatialCollisionVelocity.lean` `exists_norm_weakCollision_spatial_weighted_second_le`: maxHeartbeats 300000 — timeout (whnf) at 200k

The three file-level `synthInstance` options all come from `forwardEnergySubmodule`
(`LocalExistence/Linear/Instance/EnergySpace.lean`), a submodule of the submodule
`weightedEnergyRange` that is still reached through `↥`. The same `def` treatment there would
likely remove them (deferred). The remaining `maxHeartbeats` are elaboration cost of long
proofs, not instance search.

**(ii) f₂ → real weak solution with `MemW.entropy_le_exp_of_absorb`: not done; the net line change
would be positive.**
- `GlobalExistence/Gaussian/` has 3,183 lines. The polynomial part (`Polynomial/CutoffForm`,
  `Forward/GaussianProfile`) consumes `Space`, `Cutoff`, `Embedding`, `Real` and
  `Dissipation/*`, so at most the mild and semigroup files could go: `Semigroup`, `TimeEstimate`,
  `DecayEstimate`, `ForcedEnergy`, `FourierLift`, `WeakEquation` and parts of `Dissipation/`.
  That is about 1.1–1.6k lines.
- The replacement needs:
  - a real Gelfand triple for the Gaussian space on 𝕋³ × ℝ³;
  - existence of a weak solution of the f₂ equation on it (a framework instance like
    `LocalExistence/Linear/Instance/*`; the current f₂ exists only as a mild solution);
  - the full-space compensator `⊕ₙ (ε₀/|n|²)(Bₙ† + Aₙ)` as a bounded operator on the pivot;
  - the absorbed energy inequality along `MemW`.
- The S2.4 estimate for this was 1.5–3k new lines, so the change would add at least as many lines
  as it removes. Stopped per the instruction.

**Verification.**
- All 294 main AMSY modules plus `KineticTheory.All`: EXIT 0 (`scratchpad/amsyB/final-build.log`).
- Axioms of `localWellPosedness` and `globalStabilityDecay`: `[propext, Classical.choice, Quot.sound]`
  (`scratchpad/amsyB/axioms.log`).
- `Main/` differs from the backup only by the three removed option lines in `LocalTheorem.lean`;
  statements are unchanged.
- No sorry or axiom, and no new line over 100 characters.
- 64 files changed. Originals are in `Archive/AMSY-B-originals-2026-12-06/`.
- Main AMSY: 66,155 → 66,087 lines (−68). `YSpace.lean` 609 → 730.

## S2.3'' typed pivot spaces (2026-12-06, AMSY pivot fork)

Goal: the same typed treatment as S2.3' (B) for the energy pivots, then synthInstance and
respectTransparency options to zero (user scope extension). No statement changes to the main
theorems; no new options.

Design.
- `Energy/EnergyPivot.lean`: `weightedEnergyRange` stays the range submodule; new type
  `WeightedEnergySpace s m₀ k := ↥(weightedEnergyRange s m₀ k)` (a `def`) with named instances
  (normed group, complex and real inner product, normed space, module, topology, completeness),
  `val`/`mk`/`property`/`ext`, and the isometry `WeightedEnergySpace.valₗᵢ`. `weightedEnergyToRange`
  now lands in the type; new `weightedEnergyToRange_injective`. `weightedEnergyGelfand` no longer
  passes instances explicitly.
- `LocalExistence/Linear/Instance/EnergySpace.lean`: `forwardEnergySubmodule` is a real submodule of
  the typed complex space; new type `ForwardEnergySpace s m₀ k` (a `def`) with named instances, `val`,
  `property`, `ext`, `valₗᵢ`. `realForwardEnergyEquiv` targets the type. Type uses in 15 files moved
  from `forwardEnergySubmodule` to `ForwardEnergySpace` (mostly local notations).
- `LocalExistence/Linear/Instance/Spaces.lean`: `ForwardTrialSpace` changed from `abbrev` to `def`
  with named instances (instance names unchanged) plus `val`, `property`, `mk`, `ext`, `valₗᵢ`,
  `valL`, `continuous_val`. This was needed for the respectTransparency removal: the slow searches
  (`ContinuousConstSMul ℝ V[m₀,k]`, `SMulCommClass ℝ ℝ (V →L ℝ)`) went through the `abbrev`'d subtype.
  One follow-up fix in `GraphCore.lean` (closure via `valₗᵢ.isometry.isEmbedding`).
- Removed the duplicate instances `PhaseReal.phaseNormedSpaceReal` and `phaseModuleReal` (YSpace
  already declares both since S2.3'); this emptied namespace `PhaseReal`, so 38 dead
  `open scoped PhaseReal` were removed (including `Main/LocalTheorem.lean`, which has no other change).

Options removed, each fixed at the source:
- `Profiles/Assembly.lean`, `Profiles/Hypotheses.lean` (file-level synthInstance): gone with the
  typed `ForwardEnergySpace`.
- `FrozenIterationBall.lean` `zero_phase_energy` (ZeroHomClass): rewrite through
  `norm_sq_weightedEnergyToRange` (map into the typed pivot) instead of the `PiLp` embedding.
- `ForwardTrialSequence.lean` (file-level synthInstance, plus maxHeartbeats 500000 on
  `trial_secondCountable`): explicit second-countability for `ForwardSpatialDerivatives` and the
  product `PhaseSobolev × ForwardSpatialDerivatives`.
- `SpatialFormComponents.lean` `forwardThirdCollisionTest`: typed `let`s for each factor.
- `FrameworkInstance.lean` `memLp_forwardCollisionInTime` (respectTransparency): with the typed trial
  space the proof is now the one-line `memLp_map_add_const hG Q.background Q.maxwellian`.

Result: options (maxHeartbeats / synthInstance / respectTransparency) 34 / 5 / 1 → 33 / 0 / 0.
Lines (main, excl. Supplementary): 66,087 → 66,185 (+98: named instances and API for three types).
52 files touched (39 only for the `open scoped PhaseReal` removal); originals in
`Archive/AMSY-pivot-originals-2026-12-06/`. Build: all 294 main modules plus
`PDEResLib.KineticTheory.All`, 4,343 jobs, EXIT 0. Axioms of `localWellPosedness` and
`globalStabilityDecay`: `[propext, Classical.choice, Quot.sound]`. No sorry, no new line over 100
characters (two wrapped after the instance renames).

Deferred: the 33 maxHeartbeats were not re-tested after the typing (some may now be removable);
the `.val` → `components` renames from S2.3' remain.

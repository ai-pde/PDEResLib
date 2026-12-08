# AMUXY ARMA 2011 formalization log

## 2026-12-06 11:48 PST

Re-read `ROADMAP.md` §R. Started with the approved Guo promotion. The cleanup plan explicitly
authorizes moving 1,569 lines in the 13 named modules. Applied the roughly 1,000-line limit to
additional paper prerequisites. Only the JFA microscopic form-domain proof had to move.

The new shared compensator and dissipation modules build. The promoted modules have no direct
paper imports. Updated the JFA declaration index and the cleanup plan. Full JFA and AA builds
and the axiom audit are running before the Part A statement checkpoint.

## 2026-12-06 12:50 PST

Re-read §R, including the 12:14 reviewer note about the moved theorem header. The promoted files
have no direct paper imports. The dependency walk found one existing indirect He 2018 edge through
`NonCutoff/TrilinearEstimates/SharpUpperBound.lean` from the Schwartz form-domain bound.

## 2026-12-06 13:00 PST — Part A statement checkpoint

The full JFA and AA build passed (4,251 jobs) with the shared Guo targets. Both Guo
results and the JFA/AA existence theorems depend only on `propext`, `Classical.choice`
and `Quot.sound`. The 13 relocated modules and two shared support modules have 1,686 lines
in total. The wrapping requested in the 12:14 note was checked by rebuilding the form-domain
module. The full-build and axiom outputs are
`.lake/jfa-retrofit/arma-guo-full-build.log` and `.lake/jfa-retrofit/arma-guo-axioms.log`.

The four ARMA Lean modules have 393 lines. They define the kernel ranges, the real Gaussian
classes and the C¹ physical weak test equation. The check includes the Maxwellian lift
commuting with the free differential and (4.11) for all mixed derivatives. The JFA implication
on a smooth test takes the integrated equilibrium transport/initial equality and the collision
pairing agreement as premises. The latter still requires the continuous realization of the
angular-cutoff limit on the solution norms. The first audit and proposed statements of
Theorems 1.2–1.4 are in `README.md` for approval.

ARMA build and axiom outputs are `.lake/jfa-retrofit/arma-phase1-build.log` and
`.lake/jfa-retrofit/arma-phase1-axioms.log`. The audited ARMA declarations use the same three
standard axioms. No new heartbeat overrides were used.

### Main declaration locations

```text
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/FunctionClasses.lean:37	Etilde0
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/FunctionClasses.lean:42	Etilde
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/FunctionClasses.lean:49	Btilde
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/WeakSolution.lean:39	IsWeakSolutionF
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/WeakSolution.lean:76	freeDerivative_maxwellianLift
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/WeakSolution.lean:106	tendsto_cutoffPhaseCollision_of_perturbative_test
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/SpatialWeight.lean:108	exists_norm_iteratedFDeriv_spatialVelocityWeight_le
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeInstance.lean:17	guoMode_isHypocoerciveCompensator
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeDissipation.lean:69	exists_guoMode_modifiedEntropy_dissipation
```

### Files added or edited

```text
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/FunctionClasses.lean
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/Kernel.lean
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/SpatialWeight.lean
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/WeakSolution.lean
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/README.md
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/STATEMENTS.tsv
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/LOG.md
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/GuoMacroDensity.lean
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/GuoMacroRows.lean
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/GuoModeCoercivity.lean
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/GuoModeInteraction.lean
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/GuoModeTransportBound.lean
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/ModeMacroscopic.lean
PDEResLib/KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/ModeTransport.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeCollisionBounds.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeCoupling.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeDissipation.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/GuoModeInstance.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/ModeCollisionAction.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/ModeMicroscopicWeight.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/KernelFormDomain.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/WeightedEnergy.lean
PDEResLib/KineticTheory/Equations/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/FormApproximation.lean
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/VelocityEstimates.lean
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/README.md
PDEResLib/KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/STATEMENTS.tsv
PDEResLib/KineticTheory/Design-Note/Restructuring/LIBRARY-CLEANUP-PLAN-2026-12-04.md
.lake/jfa-retrofit/JFAGuoAxioms.lean
.lake/jfa-retrofit/ARMAPhase1Axioms.lean
```

The old JFA `Section6/Energy/Hypocoercivity/` files were relocated to the two
shared folders listed above.

## 2026-12-06 13:07 PST — Resume Part A

Re-read §R, including the user's approval at 13:06. Revised Theorem 1.4 in the
README to quantify the hard and soft decay constants before the data and solution.
Started Phase 2 with the velocity estimates of §2.1–2.3.

## 2026-12-06 13:23 PST

Re-read §R and picked up the 13:08 instruction. The next checkpoint is the
end of Phases 2–3 and the shared weak-formulation generalization, before Phase 4.

The elaborator hit 200,000 heartbeats in
`AMUXY-ARMA-2011/Collision/UpperExtension.lean` while packaging the existing
continuous trilinear forms at unified weights. Trying a local 400,000-heartbeat
limit to diagnose the remaining type conversions.

## 2026-12-06 13:44 PST

Re-read §R. Proposition 2.1 and both estimates of Lemma 2.6 check. Proposition
2.10 checks on the Schwartz core. The cutoff Gaussian substitution yields
(4.3) in the physical weak formulation. The shared test and time-primitive
modules and the ARMA adapter also check. The velocity extension record now
builds at the default heartbeat limit.

## 2026-12-06 14:25 PST — Gaussian cancellation and shared testing

Re-read §R. Fixed the radial integral in `Collision/Hardy.lean` and the
Hölder factorization in `Collision/GaussianCancellation.lean`. The three bounds
in (2.12) now check for the cutoff cancellation-kernel convolution. The
test-side estimate uses the weighted Sobolev norm alone, and the auxiliary
order can be chosen below both `s` and `3/4` for every admissible kinetic
exponent.

`SharedWeakEquation.lean` now adapts (4.3) to `HasPhaseWeakEquation` by
including the damping term in the tested source. The adapter takes the
spatial integrability of the transport and damping pairings and the time
integrability of the damping pairing as premises. The existing adapters for
the physical and perturbation equations use the same shared test class.

The Phase 4 review checkpoint is still ahead. Next in Phase 2, identify the
convolution with the cutoff diagonal collision term, then prove the
difference-energy estimate of Lemma 2.12 and assemble Proposition 2.13
and Corollary 2.15. The rest of the modified collision estimates and the
weak-formulation work on the intended solution classes remain open.

All ARMA and shared weak-solution modules build together (3,609 jobs).
The six audited results use only `propext`, `Classical.choice`, and
`Quot.sound`. Logs are `.lake/jfa-retrofit/arma-resume-build.log` and
`.lake/jfa-retrofit/arma-resume-axioms.log`.

## 2026-12-06 — §R re-read after the continuation request

Re-read the 14:24 reviewer note. The 14:25 entry records the Hardy and Gaussian
cancellation work resumed after the interruption. Wrapped the three flagged lines
and resumed the identification of the cutoff diagonal term.

The cutoff collision-measure identity now checks with explicit integrability
premises. This identifies the signed diagonal square difference with the
convolution bounded in (2.12). The ARMA and shared weak-solution build passed
all 3,609 jobs. The new identity depends only on `propext`, `Classical.choice`,
and `Quot.sound`. See `.lake/jfa-retrofit/arma-diagonal-build.log` and
`.lake/jfa-retrofit/arma-diagonal-axioms.log`.

The integrability premises still need to be verified on the paper's solution
classes. Lemma 2.12 and the pre-Phase 4 review remain open.

## 2026-12-06 14:40 PST — §R re-read

Re-read the 14:38 instruction to continue between verified milestones. Resumed
Phase 2 at the integrability premises of the cutoff cancellation identity.

The global gain and loss integrability now supplies the velocity slices in
the cutoff collision identity. A Gaussian envelope gives the gain and loss
integrability, and the Schwartz relative-power bound gives convolution
integrability. The resulting identity is checked for a Maxwellian-weighted
Schwartz input over the full kinetic range. The ARMA and shared build passed
all 3,609 jobs. Build log is `.lake/jfa-retrofit/arma-prop29-review-build.log`.

Phase 2 statement-change stop. The printed positive weight of Proposition 2.9
fails in the soft range. The common translation and concentration example
and the proposed replacement weight are recorded in `README.md`. This requires
review before formalizing the corrected proposition. The pre-Phase 4 review
has not been reached.

The three audited cancellation results use only `propext`, `Classical.choice`,
and `Quot.sound`. See `.lake/jfa-retrofit/arma-prop29-review-axioms.log`.

## 2026-12-06 15:25 PST — §R re-read and Proposition 2.9 audit

Re-read §R and recorded the 15:23 approval in the README.

- For the physical weak collision on `Ẽ^s` and `B̃^s`, use `ℓ = m = 0`
  and choose the paper's `ε < 1-s`. The correction leaves the velocity
  weight at `(γ+2s)₊`. Gaussian slack supplies this weight and the first
  input's moment. On finite time intervals the `B̃` bounds provide an
  essentially bounded velocity `L²` factor and a square-integrable Sobolev
  factor. Cutoff agreement is a separate proof obligation.
- Lemmas 4.5 and 4.6 use the diagonal difference, Gaussian cancellation and
  coercivity estimates. Lemmas 4.8 and 4.9 use weight geometry and the
  modified commutator. None directly invokes Proposition 2.9.
- Lemma 4.7 (4.9) does invoke Proposition 2.9. The uses in (4.18) and
  Proposition 4.11 take a positive parameter `λ = ℓ-γ/2` in the soft
  range. Then the corrected weight is `λ`, exactly the weight already
  used there. The inputs have Gaussian slack in Proposition 4.10, and
  for Proposition 4.11 one can choose `3/2 < α < ℓ < 3-|γ|/2` since
  `γ > -3`. The hard decay use takes `λ=0, m=s`, where the weight is
  unchanged. The all-real-weights version of (4.9) still needs a
  Gaussian-localized argument when its printed weight is negative.
  The diagonal (4.10) uses Proposition 2.13.
- Phase 8 (§6.2) uses the JFA weighted energy and moment estimates, rather
  than Proposition 2.9. The velocity weight hierarchy there therefore
  does not inherit this correction. The direct §3 uses, (3.5) and
  Lemma 3.9, already display the stronger weight; their regularity
  hypotheses supply that weight. They are Part B.

This audit did not identify a weight-driven change to an approved main
statement. Resume Phase 2 by proving the corrected soft branch, then
check the remaining norm placements against the published proof.

Theorem 4.3 also uses (4.18) for its term `B̃₃`. On the hard branch
Theorem 1.3 permits choosing its initial weight large enough for
`ℓ − γ/2 + (γ+2s)₊`. On the soft branch, including `γ+2s=0` where the
modified polynomial weights become one, the route through Theorem 4.4
uses the Gaussian slack of `F=μ+√μg` to place both solutions in `B̃^s`.
This avoids requiring a positive perturbation weight from the unweighted
endpoint. The coercivity and solution-class identifications remain to
be formalized.

The corrected Proposition 2.9 estimate now checks on the Schwartz core
except at `γ+2s=ℓ=0`, with a continuous extension for the soft branch.
The full ARMA and shared weak-solution build passed 3,609 jobs.
The endpoint variants check with any positive first-input moment or
with a positive Maxwellian factor on the first input and an unweighted
L² coefficient. No heartbeat overrides were used.

Endpoint proof stop under §R. The available assembly requires a uniform
positive moment bound at `γ+2s=ℓ=0`. A common translation preserves the
first input's printed L¹ and L² norms while making its positive moment
arbitrarily large. The dyadic scale sum is `j+1` in that branch, so the
required moment bound cannot be discharged on the unrestricted class
using this argument. This does not furnish a counterexample to the
endpoint estimate itself. The corrected proposition is still incomplete
at that endpoint and the pre-Phase-4 checkpoint remains ahead.

## 2026-12-06 15:36 PST — §R re-read and continuation

Re-read §R. Retain the unrestricted Proposition 2.9 endpoint as an open
proof item. Its dyadic summation problem does not block independent
Phase 2 estimates. Resume with the signed cutoff diagonal identity
that combines Lemma 2.11 with the difference energy in Lemma 2.12.

The signed cutoff diagonal identity builds at the default heartbeat limit,
including its specialization to the Maxwellian-weighted Schwartz background
of Proposition 2.13. It expresses the diagonal as the cancellation
convolution minus the signed difference integral. Continue with
the difference-energy estimates.

Lemma 2.12 now checks at kinetic exponent `γ=0` on Schwartz inputs, with any
positive Maxwellian power and any polynomial input weight. The proof uses
the Maxwell molecule difference bound and a Gaussian-weighted L¹ moment
estimate. The nonzero kinetic exponents remain open.

Phase 2 statement-change stop. For Proposition 2.8, take `s=1/4`, `γ=0`,
`ℓ=−4`, and translate three gain-supported bumps by `Re₁`. The commutator
is of order `R^{−5}`, while the printed bound is `O(R^{−13/2+ε})`.
The counterexample and proposed restriction to `ℓ≥0` are in the README.
Both explicit uses of (2.9) in the paper occur in Part B with nonnegative
weights. The proposed restriction awaits review under §R.

The final ARMA and shared weak-solution build passed 3,610 jobs. The three
audited results use only `propext`, `Classical.choice`, and `Quot.sound`.
See `.lake/jfa-retrofit/arma-prop28-review-build.log` and
`.lake/jfa-retrofit/arma-prop28-review-axioms.log`.

## 2026-12-06 16:09 PST — §R re-read and Proposition 2.8 scope

Re-read §R and recorded the approved nonnegative weight restriction.
The only explicit references to (2.9) apply it to nonnegative
regularization weights in §3 (Part B). No Part A use requires
negative weights. The local estimate in Proposition 2.5, used in
Proposition 2.9, has its own separate weight parameters. The modified
commutators in §4.1 use independent estimates. Continue with the
raw collision commutator at cutoff as a step toward (2.9).

The raw cutoff commutator and its angular limit now build on the real
Schwartz core. The gain formula isolates the velocity-weight increment, and
its angular limit uses only the locally integrable kinetic power. The
quantitative estimate (2.9) still needs the commutator bounds. Continue in
parallel with the regularized part of the Lemma 2.12 difference estimate.

Proposition 2.8 statement-change stop. The approved nonnegative restriction
still includes a failing case: `s=1/4`, `γ=0`, `ℓ=1/4`, `ε=1/8`.
An L¹-normalized first input supported at speeds comparable to R produces
a grazing gain growing at least as `R^{1/2}` against fixed compact tests.
The asserted weighted first-input norm grows only as `R^{3/8}`. The cap
construction and the resulting necessary weight are recorded in the README.
No Part A use of (2.9) has been identified. A further amendment of the
auxiliary proposition requires review.

Before pausing, completed the regularized and large relative-speed
difference-energy bounds in Lemma 2.12 for the full kinetic range and
any positive Maxwellian power. The local part for nonzero kinetic
exponent remains open. The ARMA and shared weak-formulation build passed
3,611 jobs. See `.lake/jfa-retrofit/arma-positive-prop28-build.log`.

The axiom checks for the raw commutator limit and far difference-energy
bound report only `propext`, `Classical.choice`, and `Quot.sound`.
See `.lake/jfa-retrofit/arma-positive-prop28-axioms.log`.

## 2026-12-06 16:22 PST — §R re-read and Proposition 2.8 deferral

Re-read §R. The 16:22 decision defers Proposition 2.8 and (2.9) to Part B.
The README retains both counterexamples and the necessary first-input weight.
No Part A module imports the raw cutoff polynomial commutator file. Leave
that file in place for later use. Resume Phase 2 with the small relative-speed
part of Lemma 2.12.

The near-region test-difference comparison passed its 3,458-job build. It
uses the full energy to control the near integral after removal of the
angular truncation. The local displacement estimate exceeded 200,000 Lean
heartbeats during elaboration. The next build will use explicit arguments
and a local 400,000-heartbeat budget for that estimate.

## 2026-12-06 16:32 PST — Lemma 2.12 on the Schwartz core

The local displacement bound and the near/far assembly passed Lean
(3,558 jobs). The positive Maxwellian power absorbs the polynomial losses
in the small relative-speed region. The uniform cancellation bound in
the non-isotropic energy also passed Lean (3,342 jobs). Proposition 2.13
will reuse the angular-limit lemma from the raw cutoff commutator file.

Proposition 2.13 now builds on the Schwartz core, both as a uniform
cutoff bound and for the raw non-cutoff pairing (3,568 jobs). The proof
uses the signed diagonal split, Lemma 2.12, and uniform cancellation.

The small-perturbation coercivity theorem reached the default 200,000
Lean heartbeats. Its next check will use a local 400,000-heartbeat budget.

Lean also timed out at 400,000 during elaboration of Corollary 2.15.
The next diagnostic build will use 800,000 locally with diagnostics enabled.

## 2026-12-06 16:37 PST — perturbative coercivity and modified cutoff form

Corollary 2.15 and the cutoff comparison identity for Lemma 4.5 passed
a joint Lean build (3,589 jobs). Corollary 2.15 uses the paper's weighted
loss and absorbs the perturbation with coefficient 1/4 on the non-isotropic
energy. Specifying the volume measure in the Schwartz L² membership proof
resolved the elaboration timeout, so the corollary uses the default budget.
The Lemma 4.5 identity isolates the gain integral containing the partner
Gaussian increment. The quantitative estimates remain in progress.

Gaussian-background transfer reached 200,000 elaboration heartbeats.
The next build will check it at 400,000 locally.

## 2026-12-06 16:52 PST — §R re-read and modified estimates

Re-read §R and confirmed the Proposition 2.8 deferral. The Part A proof
of Proposition 2.13 now uses the cutoff-to-raw pairing limit in the
commutator file. The file is retained for that use.

Verified the uniform time-dependent background transfer of Lemma 2.12,
the clipped Gaussian slice estimate against an unweighted L² background,
and the polar midpoint cancellation for the first term of Lemma 4.5. In
the midpoint identity, swapping the polar directions fixes the outgoing
velocity and turns the increment into a symmetric second difference.
The shared damped weak equation also builds with local spacetime
integrability as its compact-test hypothesis. Continue with the
quantitative comparison and its consequences.

## 2026-12-06 17:08 PST — zero-weight comparison and shared class bridges

The cutoff form of Lemma 4.5 at auxiliary weight zero builds (3,587
jobs). Its three terms use the polar midpoint cancellation, the clipped
Gaussian square against the incoming and outgoing tests, and Cauchy–Schwarz
against the unmodified difference energy. This is the auxiliary weight
used in the diagonal argument. The general auxiliary weight remains open.
The shared phase equation for the Gaussian-conjugated `Ẽ` and `B̃`
classes passed its build. The `B̃` bridge uses its uniform velocity L²
bound, and the `Ẽ` bridge lowers the nonnegative Sobolev order to L².

## 2026-12-06 17:22 PST — §R re-read and diagonal estimate

Re-read §R. The 16:22 Part B deferral and the pre-Phase-4 stop remain in
force. The uniform cutoff version of (4.10) passed Lean. The positive
Maxwellian-power cancellation estimates and the time-dependent versions
with the loss on the test also passed. Continued with the dissipation
limit, the weighted comparison and the cutoff commutator.

Applied the 17:09 reviewer note by wrapping the three cited lines and
wrapped the other non-import lines over 100 characters in the changed files.

## 2026-12-06 18:14 PST — §R re-read after the interruption

Re-read §R on resumption. The 17:09 line-wrap note is complete. The
Proposition 2.8 deferral and the pre-Phase-4 checkpoint still apply.
Resumed the angular limit and finite angular moment estimates.

## 2026-12-06 18:21 PST — Schwartz angular limit and finite angular moments

The isolated build passed for the modified angular limit and the finite
angular moment bounds (3,597 jobs, `arma-angular-fixes2.log`). The limit
uses compact smooth approximation of the velocity test in weighted L²
and the uniform comparison estimate. The moment bound allows a Gaussian
at either collision endpoint and uses `2s < ν` and `p > −3/2` for the
angular and relative kinetic powers. Continued with the untruncated
bounds and the weight commutator.

## 2026-12-06 18:33 PST — Non-cutoff diagonal and commutator increments

The non-cutoff modified pairing and (4.10) passed the isolated build
(`arma-diagonal-limit.log`, 3,598 jobs). The lifted angular moment,
both endpoint weight increments, and the commutator terms containing
the test difference or Gaussian increment are checked. Cauchy–Schwarz
bounds both terms with the same squared increment estimate. The signed
term containing only the weight increment still needs the radial bound
after azimuthal averaging.

## 2026-12-06 18:44 PST — §R re-read and Phase 3 budget review

Re-read §R and found the 18:41 budget note. The signed angular average,
including its Taylor bound and the cancellation of the azimuthal linear
term, is checked. The remaining work is to assemble the commutator
estimate, complete the mixed Sobolev upper estimate and the minimum in
the dissipation bound, and extend the Schwartz estimates to the
velocity slices of the paper's solution classes.

## 2026-12-06 18:50 PST — Phase 3 budget stop

Wrapped the two lines cited in §R 18:41 and the other non-import lines
over 100 characters in the new work. Recorded the declarations in
`STATEMENTS.tsv`. The full isolated ARMA and shared weak-solutions build
passed (3,632 jobs, `arma-budget-final-build.log`). The signed estimate
for the third commutator term and the raw Gaussian-input upper estimate
for all real velocity weights now compile. The latter uses the
Gaussian's first-input moments, including at `γ + 2s = 0`, and
preserves the approved Proposition 2.9 statements.

Phase 3 has 4,428 lines in `Modified/` against the 2,000–3,500 planning
budget and the 5,250-line stop threshold. Remaining Lean line estimates:

| Work | Lines |
|---|---:|
| Lemma 4.5 angular-limit statement and Lemma 4.7 mixed bound (4.9) | 110–150 |
| Lemma 4.6 minimum, sharing the signed diagonal proof | 110–160 |
| Lemma 4.9 assembly, cutoff representative agreement and passage to the limit | 175–240 |
| Extension to the paper's slices, preserving the bounds and identifying the cutoff limits | 480–650 |

Lemma 4.8's weight geometry and Lemma 4.7's (4.10) are checked.
The projected total is 5,303–5,628 lines. The lower estimate includes
the weighted Sobolev density and continuity work needed for mixed
pairings, the nonnegative diagonal estimate, and the commutator
difference energy on `Ẽ` and `B̃` slices. This invokes the projection
stop in §R 18:41. Phase 4 has not started.

The axiom check covered 18 selected collision and shared-equation
declarations. It reported only `propext`, `Classical.choice`, and
`Quot.sound` (`arma-budget-axioms.log`).

## 2026-12-06 18:58 PST — §R re-read and resumption

The 18:57 decision raises the Phase 3 stop line to 6,000 lines. Resumed
with the angular-limit comparison and the mixed Sobolev upper estimate.
The pre-Phase-4 checkpoint still follows the remaining Phase 3 estimates
and the shared weak-formulation generalization.

## 2026-12-06 19:05 PST — Non-cutoff comparison, mixed bound and dissipation

The Schwartz angular-limit statement of Lemma 4.5, Lemma 4.7 (4.9)
for all real weights, and the minimum in Lemma 4.6 with its improved
weighted L² remainder compiled (`arma-core-assembly.log`, Upper and
Diagonal targets). Both dissipation branches share the proof using the
cutoff diagonal split. Continued with the commutator assembly and the
extensions from the real Schwartz core.

The mixed-space extension took the default 200,000 heartbeats during
elaboration. Use 400,000 locally for
`exists_modifiedWeakCollision_extension` while checking the transfer
from the ENNReal bound to the normed trilinear extension.

## 2026-12-06 19:26 PST — Commutator and measurable slice domains

Lemma 4.9 on the Schwartz core now builds. The mixed bound extends by
density to a continuous real trilinear form on L² and the weighted
Sobolev spaces. Gaussian slice representatives, the measurable
background difference estimate on the form domain, and angular
cutoff removal on measurable L² slices against compact smooth tests
also build. Continued with identification and stability of the
pairings on the solution slices.

## 2026-12-06 19:29 PST — §R re-read

The 19:26 note adds line wraps. The 6,000-line limit and the
pre-Phase-4 checkpoint still apply.

## 2026-12-06 19:38 PST — Revised Phase 3 budget stop

Wrapped the lines named in §R 19:26 and checked all non-import lines in
`Modified/`. The combined ARMA and shared weak-solutions build passed
3,638 jobs (`arma-second-budget-final2.log`). The measurable slice
estimates now include continuity of the difference energy in L² for
the background and the non-isotropic form norm for the test, a
quantitative compact-test angular limit, and an almost-everywhere
collision domain result under the slice bounds of either paper class.

`Modified/` has 5,800 lines. The remaining Lean work is estimated at:

| Work | Lines |
|---|---:|
| Identify the continuous trilinear form with the compact-test cutoff limit by density | 110–160 |
| Transfer the sharp diagonal bound, including nonnegative approximation and both remainder norms | 120–180 |
| Transfer the commutator bound with compatible weighted approximants and difference energy | 125–185 |
| Instantiate the estimates on the paper's slice classes and check compatibility with the shared tests | 45–65 |

The resulting projection is 6,200–6,390 lines. The §R 18:41 projection
rule applies with the 6,000-line limit approved at 18:57. The
pre-Phase-4 checkpoint remains pending and Phase 4 has not started.

The axiom check on 15 selected estimates and shared equation adapters
reported only `propext`, `Classical.choice`, and `Quot.sound`
(`arma-second-budget-axioms.log`).

## 2026-12-06 21:04 PST — §R re-read and resumption

The 20:10 decision raises the Phase 3 projection limit to 6,450 lines.
Resumed with compact-test identification, before transferring the
diagonal and commutator bounds and instantiating the slice classes.

## 2026-12-06 21:12 PST — §R re-read

Wrapped the compact-density statement as requested at 21:11. The default
200,000 heartbeats were exhausted in the compact-test identification proof.
Testing a local 400,000 heartbeat limit for that theorem only.

## 2026-12-06 21:26 PST — Compact-test identification

The continuous trilinear extension agrees with the physical angular cutoff
limit for compact smooth tests along strong Schwartz approximations.
The compact limit is represented by a fixed measurable velocity-pair
density with an L² × L² bound. The isolated verification passed
(`arma-ident7.log`, 3,601 jobs).

The signed Schwartz diagonal estimate also builds (`arma-ident6.log`).
It adds half the difference energy of the negative-part error, with
the original nonnegative bounds recovered as wrappers. This permits
strong Schwartz approximation without imposing positivity on each term.

## 2026-12-06 21:28 PST — Diagonal transfer

The signed Schwartz bound now passes to the limit along strong approximations
of a nonnegative background. Velocity L² convergence sends the negative-part
error to zero and form convergence identifies the dissipation. The weighted
energy and both Sobolev remainders enter by their scalar limits. Lean checked
`SliceTransfer.lean` (`arma-slice-transfer3.log`, 3,600 jobs).

## 2026-12-06 21:30 PST — Commutator transfer

The two commutator pairings now pass to their limits along compatible
Schwartz sequences. The proof uses continuity of the square root of the
difference energy and the weighted L² and Sobolev remainder factors.
Lean checked `SliceTransfer.lean` (`arma-comm-transfer2.log`, 3,607 jobs).
The estimates now require a common approximation sequence on the
Gaussian solution slices. The compact-test identification alone does
not provide the convergence for the weighted commutator pairings.

## 2026-12-06 21:30 PST — §R re-read and Phase 3 projection stop

The latest §R budget decision is still the 6,450-line projection ceiling.
The requested compact-density statement wrap is complete. No Lean code line
in `Modified/` exceeds 100 characters, excluding imports.

`Modified/` has **6,201** lines. The remaining Phase 3 work is the
instantiation of the transferred estimates on the paper's Gaussian slices:

| Work | Additional Lean lines |
|---|---:|
| Construct a common Schwartz sequence for the Gaussian slice and its spatial–velocity weighted version, with convergence in all required Sobolev orders | 90–115 |
| Derive strong L², weighted velocity energy and collision form convergence from those representatives | 70–85 |
| Apply compact-test identification and both transferred estimates to the slice representatives, and obtain the almost-everywhere results for the two classes | 95–120 |
| **Total additional** | **255–320** |

The projection is **6,456–6,521**, above the approved 6,450. This includes
only `Modified/`; shared weak-formulation lines are excluded. The largest
remaining dependency is simultaneous approximation of the weighted and
unweighted inputs for the two commutator pairings. Separate density
arguments for each input would not preserve the pointwise multiplier
relation required by Lemma 4.9. The estimate uses the existing
Schwartz multiplier and Sobolev lifts, and includes the representative
and almost-everywhere class bookkeeping.

Stopped under the projection rule. The pre-Phase-4 checkpoint and the
remaining shared weak-formulation work are pending. Phase 4 has not started.
The complete ARMA and shared-module target build passed (3,639 jobs,
`arma-third-budget-build.log`). The 21 selected declarations use only
`propext`, `Classical.choice` and `Quot.sound`
(`arma-third-budget-axioms.log`).

## 2026-12-06 21:36 PST — §R re-read and final Phase 3 budget

The 21:35 note raises the final ceiling to 6,550 lines, with any work
above that ceiling deferred at the pre-Phase-4 checkpoint. Resumed at
6,201 lines with a common real Schwartz approximation of each Gaussian
slice and its spatial–velocity weighted version.

## 2026-12-06 21:41 PST — Common approximation and collision convergence

Lean verified the common Schwartz sequences and their weighted L² and
collision-form convergence (`arma-approx6.log`). The default 200,000
heartbeats were exhausted in the diagonal slice application after fixing
the normalized extension's types. Testing 400,000 locally for that theorem.

## 2026-12-06 21:45 PST — Diagonal slice estimate verified

The fixed-`(t,x)` Gaussian slice diagonal estimate passed, with the
compact-test cutoff identification and the three Sobolev representatives
(`arma-classdiag8.log`). It uses (2s) on the background and (s) on the test.
The lower-order commutator uses the common weighted sequence proved here,
but the application to its pairings and the almost-everywhere class wrappers
would exceed the remaining Phase 3 allowance. Under the final raise
instruction, defer those items and finish the shared generalization.

## 2026-12-06 21:47 PST — §R re-read and pre-Phase-4 checkpoint

The 21:40 wraps are complete, and `Modified/` ends at 6,545 lines under
the final 6,550-line ceiling. Phase 2's `Collision/` contains 3,332 lines
against 2,000–4,000. Phase 3's `Modified/` contains 6,545 against the
original 2,000–3,500 and the final 6,550 cap. The generalization contains
442 lines in shared `Boltzmann/WeakSolutions/` and 205 lines of
paper-specific adapters in `SharedWeakEquation.lean`, 647 total against
the 1,500–3,000 planning allowance. It reuses the Toolkit test-separation
and time-regularity proofs.

### Shared design

- `PhaseTests.lean` provides `PhaseTest`, `freeDerivative` and tensor
  `moment` tests. `PhaseEquation.lean` provides `HasPhaseWeakEquation`
  and `HasPhaseWeakEquation.moment_identity`.
- `TimePrimitive.lean` provides `HasSeparatedMomentEquation.ae_eq_primitive`,
  `ae_eq_primitive_of_vanishesBeforeEnd`, and
  `HasPhaseWeakEquation.ae_eq_moment_primitive`. The last gives the
  spatial L² primitive when the tested flux and collision source have
  an integrable spatial L² representative. The strict terminal-time
  condition is handled on a countable cover of smaller time intervals.
- The perturbative adapter takes JFA's physical weak solution predicate
  as used by JFA and AA. The Gaussian class adapters cover ARMA's
  non-perturbative `Ẽ` and `B̃` for compact phase tests. JFA
  `Section6/Moments/Time/` can repoint its tensor identities and time
  primitives. AA can repoint its compact test and moment plumbing in
  `Section3/PhysicalTests/`, `Section4/Tests/` and
  `Section4/Moments/SeparatedPrimitives.lean`. The collision and flux
  representative proofs remain specific to each equation.

### Deferred under the 6,550-line ceiling

| Deferred work | Additional Lean lines |
|---|---:|
| Identify the weighted and unweighted extended pairings along the common slice sequence and apply the transferred Lemma 4.9 | 95–130 |
| Package the estimates almost everywhere on `Ẽ` and `B̃`, including the lower-order coercive diagonal branch used with `B̃^s` | 55–85 |

The existing Gaussian slice theorem supplies compact agreement and the
sharp fixed-slice diagonal inequality at background order `2s` and test
order `s`. The compatible approximants and collision-form convergence
are already checked. The deferred items use these results.

### Proposed Phase 4 justification

Choose route (a), with the regularizer read from pp. 641–642 of the
paper. The symbol `S(τ)` defines the spatial Fourier cutoff
`S_N(Dₓ) = S(2^(−2N)|Dₓ|²)`. Apply it after forming the weighted
difference equation, keeping the collision source in tested form.
Use the regularized weak equation for the time pairing and initial trace,
cancel the free transport in the regularized energy, then pass to the
limit in the damping and collision terms. This follows Proposition 4.10
with the spatial regularity given for `Ẽ` and `B̃`.
The viscous linear-evolution energy theorem would additionally require
a transport domain and a verified solution in its energy triple. Those
premises are not available from the slice assumptions alone.

Estimate 700–1,200 lines for the justification and 2,200–3,800 lines for
Phase 4 overall, excluding the deferred Phase 3 work. Phase 4 has not
started.

The full ARMA and shared target build passed (3,640 jobs,
`arma-prephase4-build.log`). All 29 selected declarations depend only on
`propext`, `Classical.choice` and `Quot.sound`
(`arma-prephase4-axioms.log`). Paused at the requested checkpoint.

## 2026-12-06 22:06 PST — §R re-read and Phase 4 start

The 21:53 decision approves the spatial Fourier cutoff justification
and assigns the deferred slice estimates to Phase 4. Start with Lemma
4.9 on compatible Gaussian slices, then the almost-everywhere class
estimates. The Phase 4 projection limit is 6,000 new lines. The final
checkpoint is at the end of Phase 9.

## 2026-12-06 22:11 PST — Test-side diagonal transfer

The test-side bound of Lemma 4.6 now transfers with velocity L²
convergence of the background. It shares the dissipation, sign-error
and background-norm limits with the minimum bound. The slice transfer
target passed (`arma-phase4-testside1.log`).

The fixed-slice commutator proof exhausted the default 200,000
heartbeats while elaborating the uniform estimate. Testing 400,000
locally for that theorem.

## 2026-12-06 22:13 PST — Gaussian test-side diagonal

The test-side fixed-slice estimate with an L² background builds
(`arma-phase4-diag1.log`). The commutator theorem with explicitly
instantiated transfer parameters reached the declaration-level reduction
limit at 400,000 heartbeats. Testing 800,000 locally for the commutator
theorem to resolve the remaining type checking.

## 2026-12-06 22:17 PST — Class slice estimates and weight audit

The two fixed-slice estimates and their almost-everywhere lifts on the
common Gaussian slice witnesses build (`arma-phase4-class4.log`). The
witnesses come from either paper class and preserve the uniform L² and
time-dependent higher bounds.

Visual inspection of p. 638 confirmed that the Lean definition of
`spatialVelocityWeight` had the opposite exponent on the phase bracket.
The paper divides by ϕ. For a spatially constant nonzero admissible
velocity profile, multiplying by ϕ cannot give spatial L²; the reciprocal
gives the required decay. Correct the implementation to match the paper
and recheck the geometry and commutator before the weighted equation.
This corrects the Lean encoding of the printed definition.

## 2026-12-06 22:36 PST — §R re-read

The 22:22 note approves the weight encoding correction and calls for
registry annotations, a rebuild of the dependent files, and splitting
the commutator proof to lower the heartbeat limit. The 22:26 cutoff line
wrap is addressed. The corrected class lifts build. The weighted L²
lemma and compact tested weighted equation also build, including the
transport term from differentiating the weight. The spatial multiplier
already builds as a self-adjoint contraction converging strongly to the
identity. Continuing its transport and velocity-multiplication identities.

## 2026-12-06 22:53 PST — Integrated angular limit and energy lemmas

Lean checked the uniform angular-cutoff bound and its dominated-convergence
application to compact spacetime tests (`arma-phase4-collisionlimit6.log`).
The limit of the integrated pairings is the integral of the slice limits.
The Gaussian margin and the three test bounds give a common majorant.
The weighted weak equation and phase L² bound passed separately.
The regularized energy identity and its scalar limit passage also
build (`arma-phase4-energy2.log`).

The cutoff profile is a spatial multiplier on the Hilbert product;
self-adjointness, contraction, strong convergence, and commutation with
Schwartz differentiation and velocity-coordinate multiplication passed
(`arma-phase4-uniformcutoff2.log`). The 22:40 lines are wrapped. The
registry marks all 9 entries naming the affected weight and the
additional commutator declarations whose types depend on it. The base
ϕ definition remains as printed.

Splitting the convergence of the curried pairings and the zero-weight
Bessel norm into two lemmas did not get the remaining commutator theorem
below 400,000 heartbeats. Restored its previously logged 800,000 limit
for the combined verification. A further proof split is still pending.

## 2026-12-06 22:57 PST — GAP in the energy-test justification

Proposition 4.10, pp. 641–642, tests (4.4) against
`W S_N(Dₓ)^2 W g` and then states the energy identity that yields
(4.16)–(4.18). This test is neither compactly supported in x nor smooth
in time for a given weak solution. The cutoff identities checked so far
do not license inserting that test into the compact weak equation. The
paper gives no proof of the required extension and time pairing there.

1. Extend the tested source by the mixed velocity Sobolev estimate and
   establish the time derivative only for `S_N(Wg)`. Reuse
   `exists_modifiedWeakCollision_extension`, the compact collision limit,
   the spatial multiplier identities and the Toolkit
   `memW_of_forall_weak_initial` and Lions–Magenes identity. Estimate
   650–1,000 lines for the extension, representation and limiting step.
2. Approximate `S_N(Wg)` by finite sums of compact phase tensors and
   use the shared `PhaseTest.moment` and time primitives on those sums.
   Reuse the Toolkit Schwartz-test density and the JFA tensor derivative
   lemmas. The additional tensor approximation and convergence of the
   tested source are estimated at 1,000–1,500 lines.

Use the first proof route. It preserves the paper's hypotheses and the
approved spatial regularization. The missing step is a proof obligation,
not an extra premise in the paper statements. Work continues on the
source representation and on the spatial energy bounds.

## 2026-12-06 23:10 PST — §R re-read

The 22:40 entry remains the latest review. The 22:22 rebuild covered
all 11 files using `spatialVelocityWeight` as dependencies of the
weighted equation and cutoff build (`arma-phase4-weight-rebuild.log`).
The nine directly affected registry rows and six commutator rows
indirectly affected now record the encoding correction. The compact
weak equation for the weighted difference and measurable velocity Sobolev
sections are being checked.

## 2026-12-06 23:38 PST — §R re-read and 23:14 resolution

Use the existing compact regularizer in AA `hardComponentEnergy_eq`,
which combines JFA's even position mollification with a velocity cutoff
for its bounded skew transport operator. The same phase graph admits
compact test density in both potential ranges by the AA lemma. JFA's
`componentEnergy_eq_of_testRegularization` by itself has a soft-potential
constraint, so the AA entry point avoids duplicating either proof. Its
field and source still have to be represented in the order-zero graph
and its dual. With `VelocityGraphSections`, `SobolevCoercivity` and the
checked compact cutoff limit, estimate 350–550 new lines for the energy
test and its compact-test bridge, against 650–1,000 with the Fourier
cutoff. The phase and velocity source bounds are required in both routes.

## 2026-12-07 00:05 PST — §R re-read

The 23:41 note is the latest. The 23:38 entry compares the compact
regularization with the original proof and selects AA's existing
energy theorem. The AA theorem and its transport regularizers built
in `arma-phase4-source2.log`.

`measurable_modifiedWeakCollision_time` reaches the default heartbeat
limit after the angular cutoff measurability has been factored out.
Testing a local 400,000 limit at this declaration. The scalar
Grönwall lemma checked in `arma-phase4-source1.log`. The line cited
in the 23:41 note is wrapped and the Unicode check passed.

## 2026-12-07 00:35 PST — §R re-read

No new note after 23:41. Factoring the cutoff pairing on constant
Schwartz sections into its own lemma removed the heartbeat increase
for the measurable time pairing (`arma-phase4-source5.log`). The
compact-test bridge uses smaller time intervals covered by rational
endpoints, as in the shared time-primitive proof. Its separated phase
test and transport pairing compile. The remaining checks focus on
field/source representation in the order-zero graph.

## 2026-12-07 01:05 PST — §R re-read and graph energy milestone

Read §R again. The 23:41 note remains the latest. The compact equation
now feeds AA's mollified graph energy identity
(`arma-phase4-family2.log`). The Bochner graph representation follows
from the spacetime L² field and collision increments
(`arma-phase4-graphfield4.log`). The real velocity-weight multiplication
bound passed (`arma-phase4-velocitymult8.log`). The continuous physical
representative is recovered from a.e. equality by compact spatial
testing (`arma-phase4-contrep.log`). The uniform change of Gaussian
exponent is being checked to preserve the time-integrability bounds.

The spacetime graph bound for the weighted Gaussian field reaches the
default heartbeat limit on the two Tonelli estimates combined. Testing
a local 400,000 limit on that theorem while splitting the estimates.

## 2026-12-07 01:12 PST — GAP in the polynomial-weight accounting

Proposition 4.10, pp. 641–643, cases (2) and (3), uses (4.18) with
$m=0$. The upper bound there needs
$g_2\in H^s_{\ell-\gamma/2+(\gamma+2s)_+}$. The printed lower bound
$\ell_0>3/2+\max(1,(\gamma+2s)_+)$ need not allow that weight for
any $\ell>3/2$. For example $s=3/4$, $\gamma=-14/5$,
$\ell_0=13/5$ are in range, yet the required weight exceeds
$29/10$. Thus the displayed application of Lemma 4.7 cannot be
justified by the stated finite-polynomial norm in these cases.
The example concerns the proof's norm implication.

1. Seek a sharper split of the trilinear weights with the Gaussian
   first input. Reuse the shared `WeightedCollision` upper bounds,
   JFA's `exists_weightedSobolev_of_nonIsotropicEnergy`, and the
   ARMA Gaussian cancellation bounds. Estimate 250–450 Lean lines
   if the loss can be distributed without losing the damping bound.
2. A sufficient change for this use of (4.18) is the additional
   threshold $\ell_0>3/2-\gamma/2+(\gamma+2s)_+$. This uses the
   existing Lemma 4.7 extension directly, with under 50 lines of
   weight arithmetic, but strengthens the paper statement.
3. Continue the separate Gaussian-class applications with a strict
   margin, using `exists_weightedVelocitySobolev_of_gaussianSlice_uniform`
   for any polynomial weight. Estimate 80–140 lines of bookkeeping
   around the shared source estimate. The perturbative case and the
   broader polynomial version of Proposition 4.10 still need their
   own weight argument.

Continue the Gaussian-class route for Theorems 1.2 and 4.4 and reuse
the same estimates when checking the first option. No proposition or
hypothesis in the statement registry has been changed for this gap.

## 2026-12-07 01:19 PST — §R re-read and Phase 4 projection stop

Read the 01:10 reviewer note. The three flagged lines are wrapped
and the Unicode line-length check found no remaining overlength
non-import lines in the ARMA folder.

The table counts new Lean lines, including blank lines. It uses the
pre-Phase-4 baseline of 6,545 lines in `Modified/`.

| Phase 4 item | Lines spent | Estimated additional lines |
|---|---:|---:|
| Energy-test gap, including Fourier fallback, graph and compact-test bridge | 619 | 0 |
| Source bounds, angular limit, spacetime estimates and representation | 1,346 | 700–900 |
| Deferred Phase 3 pairings and class operations | 442 | 0 |
| Weighted equation, Grönwall, continuous representatives and remaining proofs | 322 | 2,050–2,830 |
| Changes in `Modified/` since the checkpoint | 248 | included above |
| **Total** | **2,977** | **2,750–3,730** |

Projected Phase 4 total: **5,727–6,707** against the **6,000** stop line,
with a working estimate around 6,200. The estimate for the remaining
proofs comprises the three energy estimates and soft coefficient
(1,050–1,300), application to the Gaussian classes (300–500),
perturbative uniqueness (600–850), and integration and verification
(100–180). The 01:12 polynomial-weight gap's separate estimate is
outside this projection. The spacetime graph membership and the
compact energy bridge both build. The outstanding source work is
identification and estimation of its graph dual on the energy test.

Pause expansion of the Phase 4 theorem proofs under the projection
rule. Keep working on verification of the existing modules, the
requested heartbeat split, and checking which estimates can use
existing JFA/AA forms. Re-read §R while waiting for a decision.

## 2026-12-07 01:30 PST — §R re-read and build audit

Read the 01:32 entry as it appears in §R. The 6,000-line projection
stop remains in effect. No revised statement or hypothesis is under
implementation. The requested paper analysis follows.

The combined ARMA build passed 4,095 jobs
(`arma-phase4-projection-full-build.log`). The final line wrap was
rebuilt. All 50 Phase 4 public theorem audits returned only
`propext`, `Classical.choice` and `Quot.sound`
(`arma-phase4-projection-axioms.log`). The commutator now passes
at the default limit after splitting the three Schwartz approximation
arguments (`arma-phase4-commutator-split4.log`). The weighted field
uses a uniform Gaussian-exponent bound across the time interval.
The source-slice theorem identifies the graph-bound mixed Sobolev
pairing with the physical angular cutoff on compact velocity tests.

## 2026-12-07 01:30 PST — Paper analysis of (4.18)

Put δ = γ + 2s, $u = W_{\phi,\ell}(g_1-g_2)$ and
$d = \max(1,\delta_+)$. Keep the printed choice
$3/2 < \alpha < \ell < \ell_0-d$. The key position factor is
$a_x(v)=\langle x\rangle^\alpha(1+|x|^2+|v|^2)^{-\alpha/2}$.
It is a uniformly bounded, Lipschitz multiplier in $v$, and
$\|\langle x\rangle^{-\alpha}(g_1-g_2)\|_2 \le \|u\|_2$
since $\ell\ge\alpha$. At Lemma 4.7 parameter $L$, the B3 bound
therefore has the form
$$
 |B_3| \lesssim
  \|g_2\|_{L^\infty_x H^{s+m}_{L+\delta_+}}\,
  \|u\|_2\,\|u\|_{L^2_x H^{s-m}_{\ell-L}}.
$$

- **Case (1), $m=s$ in Lemma 4.7.** Use $L=\ell$. The test is
  $L^2$, and $\ell+\delta_+<\ell_0$ throughout the stated range.
  This repairs B3 in case (1), including Remark 4.2's asymmetric
  regularity.
- **Cases (2) and (3), $m=0$.** Moving any positive amount
  θ of the weight directly from $g_2$ to the test in (4.9) gives
  $H^s_{\gamma/2+\theta}$. That norm cannot be bounded by
  $H^s_{\gamma/2}$ together with the damping norm $L^2_1$.
  For instance, packets
  $\chi(v-Re_1)e^{iR^N v_1}$, with a fixed compact bump χ, have
  the two $H^s$ norms of orders $R^{Ns+\gamma/2+\theta}$ and
  $R^{Ns+\gamma/2}$, while their damping norm is of order $R$.
  Taking $Ns+\gamma/2>1$ gives an unbounded ratio. The weight
  can go onto the damping term only for estimates in which the
  test factor carrying it is $L^2$.

A sharper split is available by separating the raw collision from
the Gaussian cancellation before choosing the weights.

1. For $Q(\mu_\kappa g,g_2)$, use the independent Sobolev
   weights $w_2=\gamma/2-\ell$ on the test and
   $w_1=\delta-w_2=\ell+\delta/2+s$ on $g_2$, both of order $s$.
   The weight sum is exactly δ. The independent-weight estimate
   `HasAngularTailBound.exists_weighted_bound_of_kinetic_estimates_of_weights`
   only requires $w_1+w_2\ge\delta$. Its first-input moment conditions
   are met by taking a sufficiently large Gaussian-supplied first-input
   weight. For δ below −1, the low kinetic block in
   `SoftPotentials.lean` supplies the unweighted estimate before the
   independent weights are introduced. Applying the normalized
   position multiplier leaves the required test norm $H^s_{\gamma/2}$.
2. For $\Gamma^t-Q(\mu_\kappa\cdot,\cdot)$, use the free weight
   parameter β of the checked Lemma 4.5 with $\beta=\ell$.
   The background difference-energy bound and the JFA form upper
   estimate give $H^s_{\ell+\delta/2}$ on $g_2$. The weighted
   $L^2$ test in Lemma 4.5 has weight $\delta/2-\ell$, so after
   multiplication by $W$ the test costs only $\|u\|_{L^2_{\delta/2}}$.
   The damping estimate applies because $\delta/2<1$.
   Young's inequality yields a small multiple of
   $\kappa\|u\|_{L^2_1}^2$ and a multiple of $\|u\|_2^2$.
   This uses (4.5)'s tested estimate, rather than an interpolation
   inequality with extra derivatives on the damping term.

For this split the largest requirement on $g_2$ is
$\ell+\delta/2+s$. The printed condition permits it whenever
$\delta/2+s \le d$. The remaining range **for this argument** is
$$
  1/2 < s < 1,\qquad 2-4s < \gamma < 0.
$$
At either endpoint the strict slack in $\ell_0-d>3/2$
suffices. In particular this split covers the very soft
$\gamma<-2$ range, while it leaves part of −2 < γ < 0 open,
including the review example $\gamma=-1,s=0.9$. An anisotropic
upper bound that uses the full collision norm on the raw test
could improve that range. The isotropic weight-sum estimate and
damping alone do not supply this bound.

### Downstream statements

| Statement | Effect of the uncovered range |
|---|---|
| Theorem 1.2, also the nonnegative $\widetilde E^{2s}$ case of Theorem 4.1 | B3 uses the case (1) choice $L=\ell$. The argument covers all admissible γ, and a strict Gaussian margin supplies all the polynomial weights needed in any event. |
| Theorem 1.3 | The paper uses perturbative uniqueness. For $\delta<2$, the high-order Sobolev perturbations supply Gaussian slices after multiplication by $\sqrt\mu$. Smallness gives the strong raw coercivity (4.15) via Corollary 2.15. This uses the Gaussian class, including $\delta=0$ where the soft modified Sobolev norm alone supplies no polynomial weight on the ungauged perturbation. For $\delta\ge2$, γ is positive and the perturbative weight requirement fits a sufficiently large choice of the theorem's existential $\ell_0$. |
| Theorem 4.3 | The printed perturbative B3 bound needs $\ell-\gamma/2+\delta_+$. Its printed threshold on $\ell_1$ permits this if $\gamma\ge0$ or $\delta\le0$, but in general fails for $\gamma<0<\delta$. This whole latter range has $\delta<2$. The theorem already assumes $\widetilde E^s$, and Corollary 2.15 supplies (4.15) under (4.2). The Gaussian-class proof of the strong-coercivity branch can therefore replace that part of the perturbative argument. For $\delta\ge2$, the printed perturbative weights suffice. |
| Theorem 4.4 | Its range has $\delta\le0$ and γ > −3, so $\ell+\lvert \gamma\rvert /2<3$ for $\ell>3/2$ close enough to (3/2). Proposition 4.11's printed $\ell_2\ge3$ fits. The Gaussian class also gives every polynomial weight with an $L^2_t$ majorant. |

For the Gaussian application to Theorem 4.3, use the zero initial
difference in the tested equation. This only needs the common trace,
rather than an additional Gaussian-class hypothesis on each initial
representative. The table concerns proof routes still to be connected
to the checked source and energy bridge.

## 2026-12-07 01:32 PST — Paper-only repair of B3 over the full range

The residual strip in the previous entry can also be covered without
changing Proposition 4.10. The damping can pay for extra weight on
the **first, $L^2$** factor of (4.9). To achieve this, relax the
proof's internal ordering $\ell>\alpha$, which was used to bound
$\langle x\rangle^{-\alpha}g$ by $W_{\phi,\ell}g$.

Since the printed hypothesis implies $\ell_0>5/2$, choose
$$
 \tfrac12<\ell<\min(\tfrac32,\ell_0-2),\qquad
 \tfrac32<\alpha<\ell+1.
$$
Write $\theta=\alpha-\ell\in(0,1)$ and $u=W_{\phi,\ell}g$.
From $1+|x|^2+|v|^2\le (1+|x|^2)(1+|v|^2)$,
$$
 \langle x\rangle^{-\alpha}|g|\le\langle v\rangle^\theta |u|.
$$
The normalized test multiplier $a_x$ and the transport weight
bound are unchanged, as is the admissibility of these α and
ℓ for Lemmas 4.8 and 4.9. The choice $\ell+2<\ell_0$ also
gives square integrability of the full damping source.

For cases (2) and (3), retain $L=\ell-\gamma/2$ and $m=0$ in
Lemma 4.7. The second-input weight $\ell+q$ fits because
$$
 q=(\gamma+2s)_+-\gamma/2
 =\begin{cases}
     -\gamma/2 < 3/2, & \gamma+2s\le0,\\
     (\gamma+2s)/2+s < 2, & \gamma+2s>0.
   \end{cases}
$$
The modified form of (4.18) now gives
$$
 |B_3|\lesssim G\,\|u\|_{L^2_\theta}\,
                         \|u\|_{L^2_xH^s_{\gamma/2}},
 \qquad G=\|g_2\|_{L^\infty_{t,x}H^s_{\ell+q}}<\infty.
$$
Apply Young's inequality first, choosing the small coefficient of
the $H^s_{\gamma/2}$ term against the coercive part of the energy
estimate. Then use
$\langle v\rangle^{2\theta}\le\varepsilon\langle v\rangle^2+C_\varepsilon$
with ε chosen against κ after accounting for the uniform $G^2$.
This absorbs the additional first-input weight and leaves a constant
times $\|u\|_2^2$. The same weight choice also works in case (1):
take $L=\ell,m=s$, obtaining
$G\|u\|_{L^2_\theta}\|u\|_2$ and a second-input weight
$\ell+(\gamma+2s)_+<\ell_0$. Again absorb the $L^2_\theta$ term
against the damping. Alternatively use the original ℓ > α
choice and the simpler case (1) calculation in the preceding entry.

Thus **no γ, s range remains uncovered by the B3 weight accounting
for Proposition 4.10**. The proof uses the original Lemma 4.7 and
interpolates an $L^2$ weight, rather than strengthening a Bessel
weight at unchanged derivative order. For Proposition 4.11 keep
$\ell>\alpha$ and $\theta=0$, as its (G(t)) is only in $L^2_t$.
The perturbative argument has no damping. For Theorem 4.3 retain the
Gaussian-class strong-coercivity route when δ < 2 and the printed
perturbative weight choice when δ ≥ 2, as in the table above.
No Lean statement or proof has been changed for this repair.

## 2026-12-07 01:36 PST — Reuse in the hard perturbative branch

The part of Theorem 4.3 with δ ≥ 2 can reuse the same tested
collision extension with κ = 0 and ρ = 1/4. The normalized
`sqrt μ` is a constant times `muKappa (1/4) 0 t`, so the frozen
angular-cutoff pairing differs from the perturbative pairing by
one fixed factor. The compact energy theorem can be applied with
this factor in the source. The transport regularization and
small-initial-difference argument can be used directly.

In this branch γ > 0. Taking the original ℓ > α, Lemma 4.7
bounds B3 by the $L^2$ norm of the weighted difference times
its $H^s_{\gamma/2}$ norm. The input weight
$\ell+\delta-\gamma/2$ fits within ℓ₁. Young's inequality
absorbs the $H^s_{\gamma/2}$ term using the collision norm.
The lower-order (L^2_{s'+\gamma/2}) in B2 is strictly below
the collision-controlled $L^2_{s+\gamma/2}$ weight, so interpolation
with $L^2$ also makes its collision contribution arbitrarily small.
These steps need no Gaussian damping when κ = 0. The leading
estimate is the particle form and small-perturbation estimate in
(4.21), for which the JFA/AA linearized forms and the shared
perturbative trilinear form are the reuse points.

This avoids a second cutoff proof and limits the perturbative branch
to source agreement, coercivity and the absorption. The remaining
work still needs approval under the projection stop.

## 2026-12-07 01:48 PST — §R 01:42 and the small-ℓ audit

Re-read §R at 01:45. The reviewer accepted the 01:32 repair as
proof-only. Proposition 4.10 keeps the printed hypotheses. No
hypothesis change is needed. The 6,000-line projection stop stands.

Let $\delta=\gamma+2s<2$, $1/2<\ell<\min(3/2,\ell_0-2)$,
$3/2<\alpha<\ell+1$, and $u=W_{\phi,\ell}g$. These are the
uses of the weight ordering in §4 and the bounds that enter the
checked Lean route.

- **Initial choice and B3, pp. 641–642, (4.18).** The proof explicitly chooses
  $\ell>\alpha>3/2$. This allows (4.18) to compare
  $\langle x\rangle^{-\alpha}\le W_{\phi,\alpha}\le W_{\phi,\ell}$.
  Replace this comparison by $\langle x\rangle^{-\alpha}|g|\le\langle
  v\rangle^{\alpha-\ell}|u|$ and the Young/damping estimate at 01:32. The
  normalized test factor $a_x=\langle x\rangle^\alpha/\phi$ acts on $H^0$ and $H^s$
  with bounds uniform in $x$ for all $\alpha\ge0$. The Lean results are
  `exists_lipschitz_normalized_spatialWeight` and `exists_enorm_sq_bessel_mul_le`
  in `VelocityWeightMultiplier.lean`. The modified upper bound and its extension
  allow every real placement $L$, including $L=\ell$ and $L=\ell-\gamma/2$
  (Modified/Upper.lean and Modified/Extension.lean).
- **Transport correction and damping, p. 642.** With
  $\phi=(1+|x|^2+|v|^2)^{\alpha/2}$, $(v\cdot\nabla_x W)/W=-\alpha\,x\cdot
  v/(1+|x|^2+|v|^2)$, bounded in magnitude by $\alpha/2$ here.
  `exists_norm_transportWeight_phaseVelocityWeight_le` in `WeightedEquation.lean`
  is already stated for all real $\alpha,\ell$. The correction costs only
  $\|u\|_2^2$. Damping tests $\langle v\rangle u$, and even $\langle v\rangle^2u$
  as an untested $L^2$ source fits $\ell+2<\ell_0$.
- **Lemma 4.8, pp. 638–639, (4.11)–(4.13).** The paper allows every real $\ell$.
  `exists_norm_iteratedFDeriv_spatialVelocityWeight_le` in `SpatialWeight.lean` is
  valid for all real $\alpha,\ell$. In `Modified/WeightGeometry.lean` the relative
  derivative and collision-increment bounds use $\alpha\ge0$, with factors
  involving $|\ell-1|$ or $|\ell-2|$. Those factors affect the Gaussian constants
  and allow this $\ell$.
- **B1, pp. 642–643, (4.16), (4.20).** The diagonal and signed comparison bounds
  apply to the test $u$. Their assumptions concern $s'$, $\gamma$, the regularity
  and sign of $g_1$, or the raw coercivity. The lower velocity weight is
  $(s+\gamma/2)_+<1$, and interpolation of $H^{s'}_{\gamma/2}$ leaves
  $L^2_{\gamma/2}$, also strictly below damping. The baseline $H^s$ norms needed
  for the continuous collision pairing require at most the weight $\delta_+<2$ on
  $u$. `SliceDiagonal.lean` only asks for the Gaussian-slice background/test norms
  and the angular/velocity conditions.
- **Lemma 4.9 and B2, pp. 639–642, (4.17).** The paper assumes $\ell\ge0$; thus it
  allows $1/2<\ell<3/2$. The transfers in `Modified/CommutatorLimit.lean`,
  `Modified/SliceTransfer.lean`, `Uniqueness/SliceCommutator.lean`, and
  `HasGaussianVelocitySlices.ae_commutator` keep $3/2<\alpha$ and $0\le\ell$. They
  require $\max(2s-1,0)<s'<s$ and $\gamma+2s'>-3/2$, which are independent of
  $\ell$. The explicit velocity weights $\gamma/2$, $s'+\gamma/2$, $s+\gamma/2$ are
  all strictly below 1. The leading difference form is treated as in (4.17).
- **Phase $L^2$, Sobolev, and collision-graph lifts.** `phaseVelocityWeight_le`
  uses $\alpha\ge0$ to bound $W$ by $\langle x\rangle^{-\alpha}\langle
  v\rangle^\ell$. `memLp_mul_phaseVelocityWeight`,
  `ae_memLp_weighted_gaussianProfile` and
  `HasGaussianVelocitySlices.exists_memLp_plainCollisionGraph` use $\alpha>3/2$ for
  $\int\langle x\rangle^{-2\alpha}\,dx<\infty$ and accept arbitrary real $\ell$.
  `exists_weightedSobolev_mul_phaseVelocityWeight` accepts arbitrary real $w,\ell$,
  with $\alpha\ge0$; it gains the same $x$ decay. Spatial cutoff and strong
  approximation work with the resulting phase norms or at fixed $x$. In particular
  `exists_schwartz_mul_spatialVelocityWeight` allows all real $\alpha,\ell$. The
  Gaussian margin in `GaussianSliceUniform.lean` supplies each fixed polynomial
  order for all $\ell$. The dense-core and source/energy interfaces take
  their inputs as phase norms.

For the unchanged perturbative argument in Theorem 4.3 (pp. 643–644),
the paper uses $\ell>\alpha$ in its B3 estimate again. Keep that
choice in the $\delta\ge2$ branch, and use the accepted damped route
for $\delta<2$. Proposition 4.11 (p. 645) explicitly ends its B3
estimate with $\|W_{\phi,\alpha}g\|_2^2$. Here keep $\ell>\alpha$,
as the time-dependent coefficient is only integrable. Since $\gamma>-3$
and $\ell_2\ge3$, one can choose $3/2<\alpha<\ell<\ell_2-|\gamma|/2$.
The polynomial proof there needs the damping as a quadratic form
($\ell+1<\ell_2$ is possible as well). The Gaussian application has
the stronger velocity moments. Section 5's use of $\alpha>3/2$ and
the later decay theorem's threshold on its own polynomial index are
independent of this choice in Proposition 4.10.

The Lean audit found no existing declaration imposing $\ell>\alpha$
or $\ell>3/2$ on this phase weight. The above verifies the parameter
choice for the reuse points and the paper estimates. The full tested
source bridge and final inequalities remain to be assembled in Lean.

## 2026-12-07 01:53 PST — Reuse for the spatial source bound

JFA's `plainGraphSections` is already an isometry from the phase
collision graph into $L^2_x$ of the velocity graph. Its representative
theorem identifies the field with the velocity sections. Together
with the lower bound of Proposition 2.2 and the ARMA weight
multiplier, this gives for a phase graph test $h$
$$
 \|W(x,\cdot)h_x\|_{H^s_{\gamma/2-\ell}}
 \lesssim \langle x\rangle^{-\alpha}\|h_x\|_{\mathrm{graph}} .
$$
Use $m=0$ and $L=\ell-\gamma/2$ in the source extension for both
terms of $\Gamma^t(g_1,g)+\Gamma^t(g,g_2)$, even when the sharper
energy bound later takes $m=s$. The source bound uses the
spatial Cauchy–Schwarz pairing of $\langle x\rangle^{-\alpha}$
with $\|h_x\|_{\mathrm{graph}}$. It is linear in the time-dependent
$H^s$ bound of the second input because the first uses the uniform
$L^2$ bound in `HasGaussianVelocitySlices`. Thus both soft-class terms
have an $L^2_t$ dual majorant. Using the two time-dependent bounds
together would only give an $L^1_t$ majorant.

For measurability of the extended source, the existing coordinate
isometry in `GraphField.lean` embeds the phase graph in the product of
two $L^2$ spaces. Their measures are σ-finite and their measurable
spaces are countably generated. Mathlib's `Lp.SecondCountableTopology`
gives the hypothesis of `exists_memLp_dual_of_core`. The same source
bound and JFA section isometry give continuity of the integrated
pairing on arbitrary phase graph tests at each good time. This
identifies the extension on the energy test after agreement on
the dense compact core. The compact-test agreement uses the
already checked angular limit and does not require a new cutoff limit
on that energy test. This reuses the existing 700–900 line source
estimate; no projection or implementation change.

### Damping in the finite-polynomial case of Proposition 4.11

At $\ell_2=3$ and $3/2<\alpha<\ell$, the proof can use
$\langle v\rangle u\in L^2_{t,x,v}$ by choosing $\ell<\ell_2-1$,
also keeping $\ell+|\gamma|/2<\ell_2$. Direct application of the
current energy bridge with damping as a phase $L^2$ source would
instead require two extra velocity orders. The checked Gaussian
application already has those orders.

For the finite-polynomial argument, use JFA's velocity cutoff
$P_n u=\chi_n(v)u$ in the given weighted equation. It commutes with
transport. Its action on compact tests, its graph norm bound, and
its strong limit on the graph and on phase $L^2$ are available in
JFA's `VelocityMultiplier` and `VelocityRegularization`. For fixed
$n$ the damping source $\kappa\langle v\rangle^2P_nu$ is in $L^2$.
Use `ae_energy_eq_of_graph_source` on $P_nu$ with the remaining
source pulled back by $P_n$. The right side then tests that source
on $P_n^2u$ and subtracts $\kappa\|\langle v\rangle P_nu\|_2^2$.
The first term converges in $L^1_t$ by the graph bounds and
$L^2_t$ dual majorant. Dominated convergence handles the damping
term with the single velocity moment. The checked
`ae_norm_sq_eq_of_cutoff_energy` applies to the scalar limit.
This proof route reuses the existing energy estimate and preserves
the printed polynomial requirement.

### Independent auxiliary orders for B1 and B2

The checked test-side diagonal bound in `SliceDiagonal.lean` uses
$s'_1<3/4$. The commutator uses $s'_2>\max(2s-1,0)$. Allow the
orders to differ, especially when $s\ge7/8$. For B1 choose
$\max(0,(-3/2-\gamma)/2)<s'_1<\min(s,3/4)$, using
$\gamma+2s>-3/2$ and $\gamma>-3$. For B2 choose
$\max(0,2s-1,(-3/2-\gamma)/2)<s'_2<s$, using $s<1$ and the same
admissibility condition. Both resulting lower-order terms retain
their respective interpolation or damping bounds.

In case (1) use the background branch of Lemma 4.6, which bounds
the diagonal remainder by the $H^{2s'_1}$ norm of $g_1$ times a
velocity moment of $u$. When $\gamma>-3/2$ the same remainder
uses only the $L^2$ norm of $g_1$, as required by Remark 4.2.
The papers' case (2) absorbs the $H^{s'_1}_{\gamma/2}$ remainder
against the coercive $H^s_{\gamma/2}$ term. To reuse (4.1) on the
$D$ term in (4.16), the raw diagonal split gives
$D=-2(Q(f_1,u),u)+R$ for the cancellation remainder $R$.
Use `cutoffWeakCollision_schwartz_diagonal_split` and the uniform
`exists_enorm_muKappa_cancellation_le_test_sobolev` bound before
the cutoff limit, with the already checked strong approximation
for $D$. The interpolation uses
`BesselPotentialSpace.norm_inclusion_sq_le_interp` after applying
the weight $\langle v\rangle^{\gamma/2}$. The remaining velocity
moments fit the damping with the same small $\ell$.

### Compact source agreement for polynomial inputs

`exists_modifiedCutoffWeakCollision_compact_density` already
identifies the compact angular limit on measurable velocity
$L^2$ inputs. The integrated cutoff theorem in `CollisionLimit.lean`
also takes uniform velocity $L^2$ bounds directly. For the polynomial
versions of the propositions and the hard perturbative branch, use
`tendsto_modifiedCutoffWeakCollision_eq_extension` directly
with the polynomial Sobolev representatives. All second-slot
weights used for this identification can be taken nonnegative.
With a fixed such weight $w$, approximate $\langle v\rangle^w g$
in its unweighted Sobolev norm by real Schwartz functions and apply
the inverse bracket multiplier $\langle v\rangle^{-w}$. The
weighted Schwartz multiplier identity gives convergence in $H^a_w$,
and $\langle v\rangle^{-w}\le1$ gives convergence in velocity $L^2$.
Density in velocity $L^2$ handles the first slot. These sequences
meet the hypotheses of the existing identification theorem, so
the Gaussian-class construction of approximants can be replaced
without rebuilding the angular limit or spacetime dominated
convergence.

## 2026-12-07 02:03 PST — Reuse for the hard perturbative diagonal

For (4.21), use JFA's `exists_weightedParticleForm_coercive` at
particle weight zero, and `weightedParticleForm_eq_collisionForm`
on the common Schwartz core. Its lower-order norm is
$L^2_{\gamma/2}$. Since $s+\gamma/2>\gamma/2\ge0$, interpolate it
between $L^2$ and the collision-controlled $L^2_{s+\gamma/2}$.
This absorbs any chosen fraction of the leading coercive term.

For the small perturbation use the already checked
`exists_enorm_modifiedWeakCollision_diagonal_le` at $\rho=1/4$,
$\kappa=0$. It bounds the diagonal by the first input's unweighted
$L^2$ norm times the test's collision energy. Thus the absorption
uses exactly the smallness norm in (4.2). To match the particle
normalization, `symmetricPerturbationPairing_eq_cutoff_weakCollision`
and `tendsto_smoothCollisionPairing` give the core equality after
extracting the constant relating $\mu^{1/2}$ and $\mu_\kappa$.
The resulting diagonals can be passed through the same strong
velocity approximations used for the polynomial source. This
requires no new trilinear coercivity estimate.

## 2026-12-07 02:15 PST — §R re-read at the projection stop

The 01:42 note remains the latest. The requested small-ℓ audit
is recorded above, along with reuse for the graph-dual source,
the soft polynomial damping, and the hard perturbative diagonal.
Phase 4 still accounts for 3,070 Lean lines. The projected total
exceeds the 6,000-line cap. A 7,500-line cap has been requested
to cover the projected work and the polynomial-weight repair.
Awaiting the user's budget decision.

## 2026-12-07 02:45 PST — §R re-read at the projection stop

The 01:42 note still governs. The paper audit is complete and
the budget decision remains open. The 6,000-line projection stop
continues to apply.

## 2026-12-07 02:49 PST — Default heartbeat verification

Lean checked the full `WeightedGraphField.lean` proof at 200,000
heartbeats with the local override removed from the input stream.
The audit used the isolated build dependencies. This verifies
that the remaining Phase 4 override can be dropped when editing
resumes.

## 2026-12-07 03:15 PST — §R re-read at the projection stop

The 01:42 note remains the latest. The 6,000-line cap still applies
and the requested budget decision is pending.

## 2026-12-07 03:22 PST — Verification replay

The statement audit again found only `Classical.choice`,
`Quot.sound` and `propext` across all 50 Phase 4 declarations
(`arma-phase4-reread-axioms.log`). The ARMA Lean files pass
the 100-character check for non-import lines.

## 2026-12-07 03:45 PST — §R re-read at the projection stop

The 01:42 note remains the latest. Awaiting the Phase 4 budget
decision under the 6,000-line cap.

## 2026-12-07 04:15 PST — §R re-read at the projection stop

The 01:42 note remains the latest. Continuing to monitor for the budget
decision while the 6,000-line stop applies.

## 2026-12-07 04:23 PST — Phase 4 budget decision

The user approved a 7,500-line cap. Resume implementation at 3,070
Lean lines, starting with the graph-dual source and compact-test
agreement. The 01:48 entry audits the repair of Proposition 4.10.

## 2026-12-07 04:36 PST — Weighted tests on the collision graph

The graph test now has a linear weighted Sobolev representative
on each velocity section. Its norm is bounded by a constant
times the velocity graph norm times the spatial decay. The
representatives are strongly measurable in position, and the phase
graph inherits second countability from its two L² coordinates.
Removed the verified heartbeat override from `WeightedGraphField`.
The isolated build passed 3,761 jobs
(`arma-phase4-graph-bridge05.log`). The 100-character check passed.

## 2026-12-07 04:48 PST — Spatial source agreement

The phase graph dual now integrates the bounded velocity pairing
on every graph test. The separated compact tests agree with the
angular limit, using the same weighted velocity tests. The isolated
build passed 4,085 jobs (`arma-phase4-graph-bridge12.log`).

The initial Gaussian instantiation reached the 200,000-heartbeat
limit. Raise this theorem locally to 400,000 while checking the
combined source representatives. Recheck the default after splitting
the cutoff agreement and source construction if needed.

## 2026-12-07 04:52 PST — §R re-read and Gaussian source

The 04:23 decision remains the latest note. Lean checked the
Gaussian instantiation of the graph-dual source, including the
compact-test agreement and the evaluation on arbitrary graph
tests (`arma-phase4-graph-bridge16.log`, Gaussian target).
The lower-order phase L² fields are being connected to it.

## 2026-12-07 05:00 PST — Lower-order sources

The transport correction and damping now have square-integrable
phase source fields (`arma-phase4-graph-bridge18.log`, 4,082 jobs).
The combined energy assembly hit the default heartbeat cap.
Use a local 400,000 limit for the initial check, then split the
separated-test calculation if the higher limit remains needed.

## 2026-12-07 05:21 PST — §R re-read

The 04:23 approval remains the latest note. Phase 4 is at 4,053
Lean lines during the energy assembly. The scoped 400,000 cap
stays on the energy assembly theorem while checking its split
proof.

## 2026-12-07 05:25 PST — B3 weight allocation

Lean checked the choice of small ℓ under the printed threshold,
the transfer of the spatial factor onto the first velocity input,
and the damping interpolation for moments below order one.
The pointwise B3 estimate for the order-s second input uses that
transfer and the weighted test in the coercive Sobolev norm
(`arma-phase4-graph-bridge29.log`, 3,763 jobs).

## 2026-12-07 05:29 PST — Weighted Gaussian energy identity

The weighted difference now satisfies the integrated energy
identity with zero initial trace when the compact collision
source is supplied by the graph dual. The transport derivative
and the positive damping form have checked phase L² pairings.
The isolated build passed 4,096 jobs
(`arma-phase4-graph-bridge34.log`). Next connect the two frozen
collision sources and the velocity estimates on the energy test.

## 2026-12-07 05:35 PST — Source polarization and verification

The Gaussian energy assembly now checks at the default heartbeat
limit after making the Bochner source sum explicit. The Grönwall
and continuous-representative step also builds
(`arma-phase4-graph-bridge35.log`, 4,098 jobs).
The new polarization theorem spends the default heartbeat budget
instantiating the first Gaussian source. Use a local 400,000 check
with the source parameters explicit.

## 2026-12-07 05:49 PST — Diagonal realization and compact velocity tests

The two frozen-background source fields build
(`arma-phase4-graph-bridge39.log`). For the diagonal, keep the
existing compact-limit result and identify its functional using
density of compact velocity tests
(`arma-phase4-graph-bridge46.log`, compact-test target).
The agreement of differently weighted realizations reaches the
default heartbeats during common approximation. Check it at
400,000 locally before reducing the proof.

## 2026-12-07 05:50 PST — Section R checkpoint

Re-read §R. The 7,500-line cap and existing stop rules still
apply. The agreement proof has reached the first-input L² limit.
Move that limit to its own lemma and continue the spatial integration.

## 2026-12-07 05:55 PST — Collision realization agreement

The first-input limit split verifies agreement of the two Gaussian
collision realizations. The commutator now applies to the actual
source pairing and the diagonal pairing. The next diagonal lemma
spends the default heartbeats identifying its compact-limit
functional. Check that lemma at 400,000 locally.

## 2026-12-07 05:57 PST — Slice bounds on the phase energy test

The graph pairing bound now integrates the two velocity estimates,
and the nonnegative diagonal realization builds on the same
compact-limit functional. Assemble the diagonal and commutator
on Gaussian slices using uniform bounds on the background.
Use up to 400,000 heartbeats locally in that assembly.

## 2026-12-07 06:00 PST — Finite moments and diagonal assembly

The scalar diagonal and commutator absorption checks. The slice
assembly reaches the current heartbeat limit. Trace that theorem
at 800,000 locally to isolate the expensive step.

### GAP — Comparison with a reference below order 2s in Theorem 4.1

Theorem 4.1, p. 633, allows a reference in `Ẽᵐ` for `m ≥ s` and
states uniqueness in `Ẽ²ˢ`. Proposition 4.10(1), pp. 641–642,
assumes both solutions have order `2s`, with the lower-order first
input allowed when `γ > −3/2`. The background branch of (4.16)
requires `2s' ≤ m` and `γ + 2s' > −3/2`. Those inequalities can
fail together for a reference of order `s`, even with (1.2).
Comparison of two members of `Ẽ²ˢ` uses Proposition 4.10(1)
directly.

- In the part of the range where `γ + m > −3/2`, choose the
  auxiliary order using that condition. Reuse
  `exists_modified_diagonal_le_of_strong_approximation` and
  `exists_weightedVelocitySobolev_of_gaussianSlice_uniform`.
  Estimate 40–80 Lean lines after the order-`2s` comparison.
- For the remaining range, seek a cancellation estimate using the
  weighted order-`s'` test bound and a direct estimate of the
  remainder by the nonnegative background difference form. Reuse
  `exists_modified_diagonal_le_gaussianSlices_testSobolev` and the
  JFA test interpolation on Bessel potentials. Without uniform
  coercivity this still needs a bound in terms of that particular
  background. Estimate 250–450 lines if such a bound holds.
- The paper's coercivity branches supply the missing control through
  (4.1) or (4.15). They are separate printed hypotheses and cannot
  be imposed on the first branch.

Proceed with Proposition 4.10(1) and the uniqueness comparison
within `Ẽ²ˢ`. Keep the lower-order reference comparison open
where the stated diagonal proof does not apply.

## 2026-12-07 06:04 PST — Assemble the nonnegative Gaussian comparison

Use the checked measurable collision family and the pointwise
estimates on the sections of the same energy field. Allow up to
400,000 heartbeats locally for the weak-equation assembly.

The two finite-moment checks and the diagonal branch selection now
elaborate in the slice estimate. Trace its final combination at a
local 1,200,000 heartbeats to locate the remaining elaboration cost.
The order-2s cross-term assembly reaches the default bound while
selecting the second realization. Check it at 400,000 locally.

## 2026-12-07 06:10 PST — Verified diagonal and axiom audit

The combined B1 and B2 slice estimate builds. Its coefficient uses
only the uniform background bound and the `γ + 2s` moment of the
weighted difference. The 96-theorem audit of the preceding
Phase 4 modules reports only `propext`, `Classical.choice`, and
`Quot.sound` (`arma-phase4-progress-axioms.log`).
The cross bound now reaches the uniform second-input lift.
Trace its proof at 800,000 before splitting further.

The cross term now builds on the same weighted source pairing.
The phase comparison spends 400,000 heartbeats after the source
family conversion. Trace that theorem locally at 800,000.

## 2026-12-07 06:15 PST — Phase 4 projection stop

| Implemented Phase 4 work | New Lean lines |
|---|---:|
| Energy regularization, weak equation, lower-order fields, and scalar limit | 1,300 |
| Collision limits, graph tests, and source representation | 1,784 |
| Weighted velocity estimates and class lifts | 1,272 |
| Pointwise energy estimates and nonnegative Gaussian comparison | 1,131 |
| Changes to `Modified/` from the 6,545-line checkpoint | 248 |
| **Total** | **5,735** |

| Remaining work | Estimated new Lean lines |
|---|---:|
| Finish the nonnegative comparison and the `γ > −3/2` variant | 50–110 |
| Gaussian coercivity cases, including the soft time majorant | 410–590 |
| Finite-polynomial source and energy passage for Propositions 4.10–4.11 | 680–1,000 |
| Hard perturbative comparison for Theorem 4.3 | 550–750 |
| Statement assembly and verification | 50–100 |
| **Total** | **1,740–2,550** |

The projected total is **7,475–8,285 lines**, with a working
estimate near **7,900**, against the approved 7,500. This estimate
excludes any additional proof of the lower-order reference
comparison identified in the gap above. Stop expansion of the
remaining proof branches. Continue verifying the written
nonnegative comparison, the combined build, and the declaration
audit while waiting for the budget decision.

The initial trace and Gaussian class wrapper elaborate with the
checked comparison in scope. The comparison now reaches its
spatial integral at the current heartbeat limit. Trace that proof
at 1,600,000 locally, then split the costly steps.

## 2026-12-07 06:20 PST — Section R re-read at the projection stop

Read the new 05:55 reviewer note. Before the Phase 4 checkpoint,
test the seven listed local heartbeat raises at the default and
split the expensive declarations where possible. Record the
reason for any retained raise. The 7,500-line cap remains in force
while the budget request is pending. The isolated build of the
preceding modules passed 4,110 jobs, and the 101-theorem axiom
audit reports only the three standard Lean axioms
(`arma-phase4-progress-full-build.log`, `arma-phase4-stop-axioms.log`).

The default-heartbeat scratch checks pass for the diagonal slice
approximation, the near-displacement energy bound, and the
Gaussian difference source. Remove those three raises and
rebuild their dependents.

## 2026-12-07 06:22 PST — Nonnegative Gaussian uniqueness

Lean checks the zero-trace energy comparison and the order-`2s`
Gaussian uniqueness statement, including the `Ẽ₀⁰` initial-data
lift (`arma-phase4-graph-bridge73.log`). Apply the same verification
to the full module graph. The second raise in `Extension.lean`
also checks at the default when the first declaration retains its
local allowance, so remove it.

## 2026-12-07 06:26 PST — Combined build and declaration audit

All ARMA modules built together in 4,111 jobs
(`arma-phase4-nonnegative-full-build.log`). The audit now includes
103 uniqueness theorems and reports only `propext`,
`Classical.choice`, and `Quot.sound`
(`arma-phase4-nonnegative-axioms.log`). The rewritten phase
comparison checks at 800,000 heartbeats. Reduce its local
allowance from 1,600,000.

The default graph-source check passes after giving the two velocity
field lifts explicit parameters. Remove the fifth of the seven raises
listed in §R 05:55. The two remaining declarations are
`exists_uniform_modifiedWeakCollision_extension`, where elaboration
exhausts the default while selecting its Schwartz form in the time
family, and `eq_modifiedCollision_of_compatible_gaussianSlices`,
where it exhausts the default at the paired approximation. Explicit
parameters and the approximation split preserve the proof but the
two declarations still need their local 400,000 limits.

## 2026-12-07 06:29 PST — Heartbeat verification

The rebuilt ARMA graph passed 4,111 jobs with five of the seven
listed raises removed (`arma-phase4-nonnegative-reverify.log`).
The later `exists_energyDiagonal_le_of_compatible_pairing` check
still uses 400,000 for the compact-limit identification.
`exists_crossCollision_le_gaussianSlices_of_order_two` needs
800,000 for the second-input lift and the two realizations.
`exists_nonnegative_energyCollision_le_gaussianSlices` needs
1,200,000 for the simultaneous diagonal and commutator bounds.
`eq_of_gaussian_nonnegative_order_two` checks at 800,000 and
exhausts 400,000 in the phase assembly. The declarations are
registered. Wrap the one line flagged by the length check.

### Reuse for the pending finite-polynomial comparison

Use `WeightedBesselPotentialSpace.inclusionWeight` and
`WeightedBesselPotentialSpace.inclusion` as continuous maps that
preserve the distribution. The real Schwartz core is dense at the
highest printed order and weight. A single approximating sequence
there therefore converges in each lower placement used in the
pairing, including order zero and weight zero. The latter gives
the velocity L² convergence needed by the compact angular limit.
`exists_aestronglyMeasurable_velocitySobolev` takes jointly
measurable slices directly and retains the stated time majorant.
This supplies the measurable polynomial source fields from the
same graph-dual construction used for Gaussian sources.

For the coercivity hypothesis stated on `L²ₓ Sᵥ`, test first
on a fixed Schwartz velocity test multiplied by the indicator of
a finite-measure spatial set. The integrated inequality then
gives the slice inequality by
`ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite`.
A countable dense family of velocity tests and continuity of the
weighted diagonal extend it on a common full-measure set.
This keeps the coercivity assumption in its printed integrated
form. The raw-to-modified comparison uses
`exists_enorm_modifiedWeakCollision_sub_raw_weighted_le` at
weight zero. Its first term can spend part of the coercive
non-isotropic norm using the uniform L² background bound.

## 2026-12-07 06:32 PST — Phase 4 budget decision

The user raised the projection cap to 8,500 lines. Resume with
the printed hypotheses. Build the continuous weighted inclusions
and common Schwartz approximation used by the polynomial source
and by the extension of the coercivity estimates.

## 2026-12-07 06:40 PST — Polynomial slices and compact raw tests

The continuous weighted inclusions and common Schwartz
approximation build. They identify the compact angular limit
on polynomial slices (`arma-phase4-polynomial05.log`,
`PolynomialSlices` target). Use the same limit to realize the raw
diagonal on compact tests by placing reciprocal Gaussian factors
on the second input and on the test. Check the polynomial
graph-source assembly at 400,000 local heartbeats if needed.

## 2026-12-07 06:47 PST — Polynomial source and raw diagonal

The polynomial source realizes the compact cutoff pairing and
the graph-dual action with the same velocity fields
(`arma-phase4-polynomial09.log`, `PolynomialSource` target).
The raw diagonal on compact tests and the Schwartz comparison
bound check. Use 400,000 local heartbeats for the L² extension
of that comparison while checking the density argument.
The L² comparison now builds (`arma-phase4-polynomial13.log`).
The polynomial graph assembly reaches the default limit when
combining the spacetime L² bounds. Check that theorem locally
at 400,000.
Use the same local limit for the compact coercivity transfer
while making the scalar Young inequality explicit.

## 2026-12-07 06:50 PST — Section R re-read and comparison range

Read the 06:35 and 06:40 notes. Add the comparison with a
reference of order `m ≥ s` when `γ + m > −3/2`, using its
additional room for the auxiliary order. Then make one
cancellation estimate attempt for the remaining range within
the authorized 450 lines. The reviewer approved recording a
narrower first branch if that estimate cannot be closed.
Wrap the flagged Lean lines and retain the 8,500-line cap.

### Bounded cancellation attempt for Theorem 4.1

Test the proposed estimate of the positive cancellation remainder
by an arbitrarily small multiple of the background difference
energy plus a uniform quadratic moment. Let the background and
test be smooth nonnegative profiles supported in one velocity
ball. At scale `r ∈ (0,1)`, rescale their amplitudes by
`r^(m−3/2)` and `r^(−3/2)`, respectively. The background
has bounded inhomogeneous Hᵐ norm by Fourier scaling, and the
test has bounded polynomial L² moments.

For a forward power kernel the positive raw cancellation
convolution scales as `r^(γ+m+3/2)`, up to constants from
the bounded Gaussian on the rescaled support. Its coefficient
is positive by the cancellation factor
`cos(θ/2)^(-3-γ) − 1` and `γ > −3`. The difference energy
is bounded above by the same power. Where the test difference
is supported, either the incoming or the outgoing test velocity
lies in the ball of radius r. In the outgoing case, the forward
angle gives `|v′−v*| ≥ |v−v*|/√2`, so the incoming velocity
also lies in a ball of radius proportional to r. After rescaling,
the square increment is bounded by a constant times θ², which
is integrable in the angular singularity.

For `γ+m < −3/2`, an arbitrarily small coefficient of the
difference energy therefore leaves a divergent remainder on
this family. The scaling does not settle the equality case.
This attempt used no Lean lines. Close the attempted branch
under the 06:35 decision and record the narrower comparison
range in the statement table.

## 2026-12-07 06:58 PST — Theorem 4.1 comparison with an order-m reference

The Gaussian nonnegative comparison now checks for a reference
of order m ≥ s satisfying γ + m > −3/2 against an order-2s
solution. The two order-2s solutions remain covered because
admissibility gives γ + 2s > −3/2. The `NonnegativeUniqueness`
target passed in `arma-phase4-lower-reference03.log`. The same
build still has a separate polynomial graph-field obligation.
Register the narrower comparison approved in §R 06:35.

The pointwise polynomial graph estimate now has its own lemma.
Trace the remaining phase assembly locally at 800,000
heartbeats and check the cutoff energy identity.

## 2026-12-07 07:14 PST — Polynomial nonnegative comparison

The cutoff damping identity checks in `DampedCutoffEnergy`.
The inverse Gaussian weak-equation transformation and the
nonnegative part of Proposition 4.10 check in
`arma-phase4-compact-density01.log`. Use the positive margin
on the (4.3) slab to recover a physical Gaussian slice bound
at a smaller exponent. The comparison reuses the Gaussian
energy proof and applies to spacetime equivalence classes.
This introduces no additional polynomial velocity weight.

Wrapped all seven lines listed in §R 07:10. The full ARMA
Unicode check now runs before each build. The separate
cutoff-limit and compact-density targets still have proof
obligations.

## 2026-12-07 07:59 PST — Section R re-read and cutoff limit

Read the 07:59 note. The cutoff-limit target passed in
`arma-phase4-compact-density02.log`. The proof passes the
quadratic damping and the graph-dual collision work to the
limit separately before recovering the weighted energy
identity. The nonnegative proposition target passed again.
The compact diagonal and the assembly of the polynomial
graph field remain open. A trace located the latter timeout
in the initial phase measurability declarations. Continue
with the explicit phase projection and the compact limit.

## 2026-12-07 08:05 PST — Phase 4 projection stop

The polynomial graph assembly passed in
`arma-phase4-compact-density04.log`. Explicit phase projections
remove its elaboration timeout. The spatial collision source
now returns the integrability of each velocity pairing. This
allows the coercive and commutator terms to be combined inside
the spatial integral.

The current count is 7,624 lines
(`Uniqueness/` plus the change in `Modified/` from 6,545).
The estimate now accounts separately for the two coercivity
transfers and the hard perturbative branch.

| Remaining Phase 4 work | New Lean lines |
|---|---:|
| Strong Gaussian comparison and signed spatial energy bound | 190–275 |
| Positive-background Sobolev coercivity transfer for (4.1) | 130–200 |
| Hard perturbative comparison with the JFA particle form | 475–650 |
| Physical and polynomial class wrappers | 100–155 |
| Remaining local verification and proof repairs | 40–70 |
| **Total remaining** | **935–1,350** |

The projected total is **8,559–8,974** against the approved
8,500. Pause expansion of the paper-level comparisons.
Continue checking the written compact diagonal, localization,
and commutator proofs, then audit the declarations and local
heartbeat limits while waiting for the budget decision.

The compact-density transfer, scalar commutator bound, and
order-s cross estimate passed in `arma-phase4-raw-coercivity03.log`.
The spatial localization and Gaussian commutator wrappers
reach the default heartbeat limit. Try a local limit of
400,000 for each while tracing their elaboration. Review both
limits after the wrappers check.

## 2026-12-07 08:11 PST — Phase 4 resumes under 9,100 lines

The user approved raising the Phase 4 cap to 9,100. The
localized strong coercivity bound passed in
`arma-phase4-raw-coercivity06.log`. Its weighted velocity
density proof still needs the local 400,000 heartbeat limit.
The polynomial graph assembly passed at the default limit
after making the phase projection explicit, so remove its raise.

Raise the Gaussian commutator wrapper locally to 1,200,000
while it elaborates the weighted velocity pairing. The
400,000 trace stops when unpacking the velocity commutator
estimate. This is the same application that dominates the
nonnegative B1 and B2 proof. Reduce the limit after the
comparison is checked.

The strong comparison assembles the two graph sources with
the raw diagonal and the weight commutator. Use a local
1,200,000 heartbeat limit initially, following the combined
nonnegative comparison. For positive γ+2s its coefficient
uses a uniform reference Sobolev bound and the quadratic
damping. For nonpositive γ+2s it uses the square-integrable
time bounds, since the remainder moment is exactly L².

## 2026-12-07 08:22 PST — Coercive commutator and frozen particle comparison

The Gaussian commutator wrapper passed in
`arma-phase4-strong-hard01.log`. The proof retains a chosen
fraction of the non-isotropic energy and an affine reference
Sobolev coefficient on the remainder moment.

For the hard diagonal, use JFA's compact particle remainder
at velocity weight zero. It already supplies the ordinary
L² remainder after moment interpolation. Use JFA's Schwartz
cutoff pairing identity to align the fixed Gaussian with the
normalized square root. Try 400,000 heartbeats locally for
the diagonal with its dense L² first-input extension.

For the hard energy estimate, use the purely spatial weight
`〈x〉^(-α)` with α > 3/2. It commutes with each velocity
collision pairing, so there is no velocity-weight commutator.
Its transport correction costs the moment of order 1, which
is strictly below the collision-controlled moment of order
γ+2s ≥ 2. Interpolate those moments to spend an arbitrary
fraction of the particle dissipation. The second collision
input only needs `Hs_(γ+2s−γ/2)` and the velocity graph
membership uses `Hs_(s+γ/2)`. Both fit ℓ₁. Spatial
regularization still uses the tested graph equation.

## 2026-12-07 08:28 PST — Section R re-read and strong energy comparison

Read the 08:13 note. The 9,100-line cap is final. The strong
Gaussian comparison passed in `arma-phase4-strong-hard04.log`.
The physical and polynomial wrappers and the hard particle
diagonal are under verification. Continue with shared graph
testing for the spatial weight and count the remaining proofs
against the final projection limit.

## 2026-12-07 08:38 PST — Coercivity wrappers and frozen diagonal

`arma-phase4-spatialweight02.log` checks Theorem 4.4, the
strong polynomial comparison covering Proposition 4.10(3)
and Proposition 4.11, and the fixed Maxwellian particle
diagonal. The spatial graph and hard perturbative energy
assembly are in verification. The graph test and graph-source
identification now accept a smooth phase weight, and the
existing Gaussian callers rebuild with the original weight.

The purely spatial polynomial graph target passed in
`arma-phase4-frozen05.log`. Remove the unused combined-weight
polynomial graph construction and keep its phase L² bound,
which the spatial construction uses. The direct cutoff
damping identity and limit remain checked independently.

## 2026-12-07 09:05 PST — Section R re-read

No new §R note. The final Phase 4 cap remains 9,100.
The frozen comparison is in elaboration. The soft
perturbative wrapper transfers compact raw coercivity
from the checked Schwartz estimate through first-input
L² density.

The default heartbeat limit is exhausted in the hard
spatial energy comparison and its physical wrapper. Try
1,600,000 locally for the comparison, which instantiates
two polynomial graph sources and the trace identity, and
400,000 for the wrapper. Review these after elaboration.

## 2026-12-07 09:35 PST — Section R re-read

No new §R note. The strong physical comparison and the
spatial graph are checked. Continue elaborating the hard
polynomial comparison and the small-perturbation coercivity
wrapper. The 9,100-line limit remains final.

The hard comparison still exhausts 1,600,000 heartbeats
after constructing both graph sources and the transport
field. Trace the assembled tested equation locally at
3,200,000 to identify and split the expensive subproof.

## 2026-12-07 10:12 PST — Section R re-read

The 10:00 note adopts the shared kinetic energy layer for
Phase 5 onward. The 10:10 note keeps the hard comparison
at or below 1,600,000 heartbeats and calls for separately
typed graph sources and transport before assembly.

The scratch trace started before the 10:10 note located
the expensive inferred `MemLp.add` application. Using
the typed `memLp_source_add` lemma lets the comparison at
1,600,000 reach three remaining integral and scalar
rewrite obligations. Further checks stay at that limit.

## 2026-12-07 11:02 PST — Section R re-read

No instruction newer than 10:10. The explicitly typed
spatial transport field checks in `arma-phase4-frozen15.log`.
The assembled tested equation, integral splitting, and
transport energy bound elaborate within 1,600,000 heartbeats.
The remaining frozen comparison errors are in the velocity
estimate. The net Phase 4 count is about 8,800.

## 2026-12-07 11:22 PST — Frozen perturbative comparison

`arma-phase4-frozen19.log` checks both the hard comparison
in the frozen gauge and the physical hard half of Theorem 4.3.
The graph equation uses two typed polynomial collision sources
and the checked spatial transport field. The joint perturbative
statement reached the soft compact-test transfer. Its remaining
errors were a Schwartz-to-L² change of representation and the
name of the square-root measurability theorem.

## 2026-12-07 12:13 PST — Section R re-read and perturbative uniqueness

Read the 12:10 note. The two listed errors were repaired in
`arma-phase4-frozen20.log`, which checks the full Theorem 4.3
at the printed polynomial weight. The initial combined build
passed 4,128 jobs for 91 ARMA modules and their imports.
The axiom audit of 184 theorems reported only `propext`,
`Classical.choice`, and `Quot.sound`.
The declaration registry covers all 518 named declarations
found by the source audit. There are no Lean proof placeholders.

### Heartbeat review

The five increases removed in the 06:20–06:26 checks remain
removed. The two other increases from §R 05:55 stay at 400,000
for the time-uniform collision extension and the compatible
Gaussian-slice density limit, for the reasons recorded at
06:26. The commutator slice proof from §R 22:22 also uses the
default limit after splitting the strong approximation.

The physical hard wrapper checks at the default limit in
`arma-phase4-frozen-physical-default.log`. Remove its local
400,000 allowance. Keep 1,600,000 in the frozen comparison.
The 800,000 check in `arma-phase4-frozen-lower-heartbeats.log`
times out in the cross-source and spatial-integration estimates
after the separately typed source and transport constructions.

The later compact diagonal transfer, raw spatial localization,
and compatible commutator pairing retain their checked 400,000
limits. Their default checks time out during density or
representative instantiation. The polynomial source also
retains 400,000 for the joint pairing. The frozen particle
diagonal retains 400,000 for extension from the form core.
The Gaussian cross and collision bounds and the nonnegative
and strong comparisons retain their checked local limits for
the weighted representative and energy estimates.

### Phase 4 projection stop

The net count is 8,806 Lean lines, using the established
`Uniqueness/` plus change in `Modified/` count with baseline
6,545. That leaves 294 lines under the final 9,100 cap.
The remaining items below are for Proposition 4.10(2),
pp. 641–643, and the nonnegative Sobolev-coercivity branch
of Theorem 4.1, p. 633. The estimates assume reuse of the
strong comparison's graph source, weighted equation,
energy identity, and class lifts.

| Remaining proof obligation | Estimated net Lean lines |
|---|---:|
| Transfer the raw compact diagonal to the modified form with the actual background difference energy, using `tendsto_modified_differenceEnergy_root` | 85–110 |
| Match the lower-order test-side diagonal with the graph pairing and interpolate its Sobolev remainder | 55–75 |
| Localize (4.1) on a common compact test family and pass to the weighted Sobolev limit retaining both dissipative terms | 55–75 |
| Absorb the commutator into the background difference energy and the cross term into the coercive Sobolev energy, and close the spatial energy inequality | 90–125 |
| Expose the physical and polynomial comparisons for (4.1) | 35–50 |
| **Total remaining** | **320–435** |

The projected total is **9,126–9,241**. Stop expansion under
§R 08:13. The checked order-`2s` result already gives
Theorem 1.2. The previously approved restriction for an
order-`m < 2s` reference in the first branch of Theorem 4.1
remains `γ + m > −3/2`. The Sobolev-coercivity branch is
open with its printed hypotheses. Phase 5 remains pending.

## 2026-12-07 12:38 PST — Section R re-read and stop verification

No new §R notes. After removing the physical wrapper's heartbeat
increase, the combined build passed all 4,128 jobs
(`arma-phase4-checkpoint-final-build.log`). The full 184-theorem
audit again found only the three standard Lean axioms
(`arma-phase4-checkpoint-final-axioms.log`). The final line and
placeholder checks passed. The measured 8,806 lines and the
projection stop above stand.

## 2026-12-07 14:53 PST — Section R re-read and Phase 4 resumes

The 14:40 decision authorizes the remaining five Sobolev-coercivity
items under the new hard cap of 9,250 lines. There are 444 lines
available. Reuse the strong comparison's phase equation and energy
passage, and retain the true background difference energy alongside
the Sobolev norm in the diagonal and commutator estimates. Phase 5
follows the Phase 4 close-out and uses the shared kinetic energy
layer.

The compact nonnegative transfer reached the default heartbeat
limit. Check it at 400,000 while making the background and
test convergence explicit.
The localized diagonal defaults to 200,000 and also times out
there. Test it at 800,000 for the countable-family passage.
The first checked pass exposed scalar absorption obligations
and exhausted both local limits. Use 800,000 for the compact
transfer and 1,600,000 for localization while repairing the
scalar inequalities. Split further if either reaches the ceiling.

The shared coercivity comparison now uses the two separately
typed collision estimates and the existing phase energy theorem.
Check the combined comparison at 1,600,000 heartbeats. The
commutator estimate with background dissipation checks in
`arma-phase4-sobolev05.log`. The countable-test argument is split
from the strong Sobolev limit.

## 2026-12-07 15:06 PST — Sobolev-coercive diagonal

`arma-phase4-sobolev08.log` checks the compact raw-to-modified
transfer with actual background difference energy, the interpolation
of the lower-order Sobolev term, and the localized form-core limit.
The final diagonal spends one sixteenth of the background difference
energy and a positive coefficient of the order-`s` Sobolev energy.
The phase comparison and class wrappers are in verification.

## 2026-12-07 15:11 PST — Phase 4 closed

Lean checks Proposition 4.10(2) and the nonnegative Sobolev-coercivity
branch of Theorem 4.1. The shared phase comparison uses the background
difference energy to absorb the commutator and the coercive Sobolev
norm to absorb the cross collision term. The strong and perturbative
entry points continue to build.

The final net Phase 4 count is 9,246 of 9,250. The 92-module combined
build passed 4,129 jobs in `arma-phase4-sobolev11-full.log`. The
198-theorem axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound` in `arma-phase4-sobolev11-axioms.log`. The registry
covers 530 named declarations. The line-length and placeholder
checks passed. The newly split diagonal transfer and the phase
comparison retain the local limits tested above.

Start Phase 5. Reuse the shared kinetic energy layer. JFA already
supplies `plainTransportEnergySpace` when `SoftPotential s γ`
holds. Its density proof uses the soft hypothesis. Check the
remaining parameter ranges separately alongside the sign estimate.

## 2026-12-07 15:14 PST — Phase 5 transport space and sign estimates

The shared transport-energy instance checks for all admissible
power-law kernels. It combines `AA.denseRange_plainCollisionCore`
with JFA's existing position translation and velocity cutoff.
`arma-phase5-sign03.log` checks the contraction of the non-isotropic
form under splitting into sign parts and the off-diagonal sign
at a cutoff and in its angular limit.

### GAP — Negative-part transport chain rule

The step from (5.4) to (5.5), pp. 647–648, tests the weak
transport equation with the negative part of a weighted unknown.
`KineticTheory/WeakSolutions/` exposes the regularizations and
the quadratic energy identity. It has no negative-part chain
rule or cancellation of the regularized transport pairing with
the negative part. The ordinary skew identity tests against
the full regularized field.

- Reuse the layer's regularization, the Toolkit weak-time
  derivative and subgradient inequality, and prove the nonlinear
  transport cancellation in the ARMA adapter. Estimated 240–420
  lines beyond the collision graph's sign-part instance.
- Construct positive cutoff evolutions and identify the limit
  via the shared energy uniqueness argument. Estimated 550–900
  lines beyond the sign estimate. In the soft case a nonnegative
  background alone can vanish, so uniform coercivity of the whole
  non-isotropic graph cannot be assumed for this route.

Use the first route with the printed regularity hypotheses.
The shared layer remains a dependency. The sign-part instance
and the collision estimates can be checked independently.

The negative-part graph representative, pivot identification,
and norm contraction check in `arma-phase5-negPart02.log`.
The strong continuity proof uses pointwise convergence of the
increments under a subsequence and dominated convergence with
an error that vanishes in L². Try 400,000 heartbeats for the
generic dominated-convergence step after the 200,000 timeout.

For the nonlinear transport cancellation, prove the identity
on compact smooth phase tests and extend by density. At any
fixed regularization both the transport commutator and the
pivot negative-part map are continuous. This avoids proving
an additional convolution representation.
The dominated-convergence helper still times out at 400,000.
Check at 800,000 while making the L² convergence steps explicit.

## 2026-12-07 15:23 PST — Section R re-read

The 15:10 note confirms the Phase 4 cap. The final verified
count is 9,246 and Phase 4 has no pending proof obligations
within the approved scope. Continue Phase 5 under §R 14:40
and its 4,000-line stop rule. The remaining Phase 5 proof uses
the compact-test transport cancellation and the Toolkit
subgradient inequality.

## 2026-12-07 15:27 PST — Transport cancellation and strong sign testing

`arma-phase5-negEnergy02.log` checks the nonlinear cancellation
for the regularization and the strong continuity of the collision
graph negative part. Giving the last L² estimate explicit types
restored default heartbeats for the convergence helper. The
abstract subgradient inequality is in verification.

## 2026-12-07 15:35 PST — Section R re-read and renormalization handoff

The 15:25 and 15:32 notes route the negative-part transport
identity through the shared kinetic renormalization layer.
The earlier local prototype passed `arma-phase5-negEnergy07.log`
(3,216 jobs) before this re-read. Further ARMA builds of that
prototype are suspended. Phase 5 will use the shared result
and the checked collision-graph sign-part instance. Continuing
the independent cutoff-to-extension sign estimate, starting
with a disjoint smooth compact approximation of the two signs.

## 2026-12-07 15:38 PST — Smooth sign functions and collision-form convergence

The smooth one-sided truncation checks in `arma-phase5-smoothSign02.log`
(3,556 jobs). The L² and velocity collision-vector convergence under
1-Lipschitz truncations checks in `arma-phase5-velocitySign01.log`
(4,049 jobs), at default heartbeats. The strong convergence proof
combines existing almost-everywhere collision evaluation with the
dominated-convergence estimate for a vanishing L² error.

## 2026-12-07 15:40 PST — Disjoint compact sign core

`arma-phase5-compactSign03.log` checks the common smooth compact
approximation of both signs in velocity L² and the collision form
(4,103 jobs). Both sequences have disjoint signs pointwise at each
index. The weighted Sobolev lift now uses the existing lower bound
for the collision form on the corresponding weighted test.

## 2026-12-07 15:44 PST — Section R re-read

The 16:00 reviewer note reports the shared renormalization layer
ready. Checking its concrete negative-part instantiation and
repointing the Gronwall corollary. The old transport-cancellation
file will be removed once the instantiation has built.

## 2026-12-07 15:45 PST — Shared negative-part inequality instantiated

The concrete `collisionRenormalizedNegativePart` compiles in
`arma-phase5-sharedSign01.log` with the shared `SignParts` module.
The general local chain rule has been replaced by the one-line
shared corollary and the duplicate transport cancellation removed.
The separate Gronwall argument remains in the ARMA adapter.

## 2026-12-07 16:10 PST — Collision extension elaboration

The off-diagonal limit proof twice exhausted the default
heartbeats during elaboration of continuity of a bilinear map.
Try 400,000 locally after giving the product limit explicit
types. The dominated-convergence proofs remain at defaults.

## 2026-12-07 16:12 PST — Off-diagonal sign in the continuous collision form

The compact-test cutoff limit and the off-diagonal sign on the
weighted Sobolev extension now compile in
`arma-phase5-signDiagonal04.log`. Moving bilinear convergence
to a lemma over normed spaces restored default heartbeats.

## 2026-12-07 16:13 PST — Frozen equation and sign Gronwall

`arma-phase5-frozenEq02.log` checks the bilinear physical
formulation of (5.2), its Gaussian-conjugated compact equation,
and the Gronwall argument for total work (4,080 jobs). The
compact formulation uses the first iterate in the frozen
collision slot and the next iterate in the evolving slot.

## 2026-12-07 16:14 PST — Section R re-read

No new instructions since the shared renormalization handoff.
The Gaussian multiplier for the weighted sign core also
compiled in `arma-phase5-signDiagonal05.log`. The separated
test derivative is made public for reuse by the Phase 5
equation bridge, with no additional Phase 4 lines.

## 2026-12-07 16:17 PST — Soft diagonal elaboration

The background approximation and trilinear limit are now
separate lemmas at default heartbeats. Try 400,000 on the
remaining assembly of the soft diagonal estimate after a
default-limit timeout. The hard diagonal uses the existing
compact-family extension directly.

## 2026-12-07 16:30 PST — Diagonal bounds, tested equation and renormalized work

Lean checked the soft and hard diagonal bounds in
`arma-phase5-weightedEq02.log`, the sign-test projection and
renormalized phase inequality in `arma-phase5-weightedEq03.log`,
the spatially weighted frozen equation in
`arma-phase5-frozenGraph02.log`, and both moment absorption
bounds in `arma-phase5-iteratePositivity01.log`. After splitting
the graph construction from its velocity-slice work estimate,
both still exhausted default heartbeats. Try a local limit of
400,000 on these two assembly proofs.

## 2026-12-07 16:33 PST — Phase graph verification

The per-time work estimate passed with 400,000 heartbeats.
The graph construction still exhausts 400,000 at the final
measurable slice and work instantiation. Use the named
product-section measurability lemma and try 800,000 on the
graph construction only.

## 2026-12-07 16:35 PST — Frozen scheme on the velocity test core

`arma-phase5-main05.log` checks `FrozenLinearization.lean`.
The affine perturbation of the stationary Maxwellian gives
the three terms of the JFA frozen equation. Its second
slot contributes the term with the Maxwellian in the frozen
slot, as in `FrozenIterationData.form_eq`. Its first slot
contributes the source `-L₂(f t)` used by `FrozenBall`.
The physical weak equation and the phase work estimate are
implemented for the frozen input. The proposition wrappers
and full build remain in verification.

Phase 5 has 2,850 Lean lines on disk. The remaining verification
and equation identification are projected within the 4,000-line
cap. For the Part II application in Phase 6, the printed
(e^{\langle v\rangle^2/2} F) premise of Proposition 5.2 is stronger
than the polynomial perturbation estimates returned by the
public AA existence theorem. The fixed-gauge argument can be
reused with polynomial slices because all estimates for the
negative test are at finite polynomial weights. The compact
weak equation for the underlying iteration must also be
identified and the sign passed to the limit.

## 2026-12-07 16:36 PST — Graph work checked

`arma-phase5-main06.log` checks `FrozenGraph.lean`. The remaining
Gaussian-class assembly exhausted the default heartbeats.
Try 400,000 for that assembly. Its uniform Gaussian lift is
already a separate lemma.

## 2026-12-07 16:37 PST — Split Gaussian slice work

The Gaussian velocity sign and diagonal estimates now assemble
in a separate slice lemma at default heartbeats. The remaining
Gaussian phase-class theorem still times out at 400,000 during
final elaboration. Try a local 800,000 on this phase-class theorem.

## 2026-12-07 16:39 PST — GAP for Theorem 1.3, pp. 602 and 646–649

The frozen positivity proof applies to the bilinear compact
equation (5.2). JFA's weighted local proof uses
`exists_frozenIterationSequence`, but exports only the nonlinear
limit through `exists_modifiedNonlinearEnergySolution_below`.
Its physical-test bridge is stated for the nonlinear limit.
AA's public hard theorem uses `exists_semilinearEnergySolution`
with `Γ(v,v)` as the source, so its exported proof does not
supply the sequence with only the first collision input frozen.
In addition, AA gives finite polynomial weights on the
perturbation, which do not imply the Gaussian premise printed
in Proposition 5.2. These are identification obligations for
the application of Section 5, even after the proposition
wrappers compile.

1. Keep the frozen construction. Reuse the JFA iteration
   sequence and the weighted physical test lift for Part I
   (450–750 lines), and construct the one-input-frozen hard
   steps with AA's scaled linear data and collision estimate
   (550–900 lines). The cutoff-to-physical equation bridge and
   passage to the limit could share 300–550 lines across both
   branches. The hard sign test should use polynomial slices
   in the fixed gauge (100–200 lines).
2. Prove positivity on the nonlinear limits. Split the first
   input into its two signs. The term with the negative
   first input has a velocity L² factor, so the mixed
   collision bound and a small portion of coercivity absorb
   it. Reuse the signed diagonal estimate, perturbative raw
   coercivity, and Phase 5 renormalization (650–1,050 lines).
   The physical cutoff conversion is still needed (300–550
   lines). This is a proof-only route with the printed
   Theorem 1.3 data hypotheses.

Prefer option 2 for the Part II application. Continue checking
Phase 5 and auditing the shared results for the independent
existence and uniqueness conversion. Re-estimate the Phase 6
total against its 2,000-line cap when those dependencies are
counted.

## 2026-12-07 16:41 PST — Proposition 5.1 and 5.2 wrappers verified

`arma-phase5-main15.log` checks the two frozen-step positivity
propositions and the initial phase L² trace (4,159 jobs).
The trace follows from the L² perturbation in the initial
datum of Section 5. The soft proof chooses a strictly positive
Gaussian margin and damping rate. The hard proof uses the
fixed Maxwellian gauge and obtains its small L² distance
from the printed non-isotropic energy smallness. Both results
use the solution's collision graph and the shared renormalized
inequality directly. The full Phase 5 build and axiom audit
are in progress.

## 2026-12-07 16:43 PST — Phase 5 close and Phase 6 start

`arma-phase5-full-build.log` passed all 115 ARMA modules
(4,171 jobs). `arma-phase5-axioms.log` reports only `propext`,
`Classical.choice`, and `Quot.sound` across 57 public Phase 5
theorems. The source check found no placeholders or non-import
lines over 100 characters. Phase 5 closes at 2,905 new Lean
lines against 4,000. The remaining local heartbeat settings
are 400,000 for the soft diagonal and slice work, and
800,000 for the two phase assembly proofs. Start Phase 6
with the perturbative Sobolev-class lifts and physical weak
formulation conversion. Use the 2,000-line stop rule.

## 2026-12-07 16:44 PST — Section R re-read and heartbeat cleanup

The 16:40 note approves the direct nonlinear-limit sign proof
for Theorem 1.3 with the printed hypotheses and the 2,000-line
stop rule. It also requires reducing the Phase 5 local heartbeat
limits before close. The earlier Phase 5 build and axiom audit
are recorded above. Treat the close as pending this cleanup.
There are four current settings on disk, including the two
at 800,000. Check all four at default and split any remaining
timeouts before starting new Phase 6 Lean files.

## 2026-12-07 16:47 PST — Section R re-read

The 16:40 instruction is current. The per-time graph work and
graph assembly now compile at default heartbeats. Continue by
isolating the remaining soft diagonal transfer and Gaussian
collision-family specialization.

## 2026-12-07 16:50 PST — Phase 5 close at default heartbeats

All four local heartbeat raises are removed. The diagonal
proof now separates the strong approximation, moment
estimate, and transfer. The Gaussian assembly specializes
the measurable collision family through an order- and
weight-indexed predicate, so the transport proof can use it
at the required parameters without rewriting dependent
function spaces. The graph work uses the three velocity
moment identities directly.

The length gate passed. The full ARMA build in
`arma-phase5-default-full.log` passed 115 modules (4,171 jobs).
The 57 public Phase 5 theorems in
`arma-phase5-default-axioms.log` use only `propext`,
`Classical.choice`, and `Quot.sound`. Phase 5 closes at
2,979 of 4,000 Lean lines. Continue Phase 6 under the
2,000-line projection stop in the 16:40 review.

## 2026-12-07 16:54 PST — GAP: Theorem 1.3(2) cites a different soft weight

The displayed definition immediately above Theorem 1.3 on
ARMA p. 602 gives $\widetilde W_\ell=\langle v\rangle^{|s+\gamma/2|\ell}$.
The proof on p. 650 cites JFA Theorem 1.5 in that same space.
JFA pp. 919–920 instead give
$\widetilde W_\ell=\langle v\rangle^{|2s+\gamma|\ell}$ and apply the
index $\ell-|\beta|$ to the component with velocity-derivative
order $|\beta|$. Both exponents were checked on the rendered
PDF pages. JFA's `modifiedWeightExponent` encodes its own
printed exponent.

For $a=|s+\gamma/2|>0$ and derivative order $b$, the ARMA
and JFA exponents are $a(\ell_A-b)$ and $2a(\ell_J-b)$.
The pure spatial component requires $2\ell_J\le\ell_A$ to
bound the JFA initial norm by the printed ARMA norm. The
top velocity component requires
$2\ell_J\ge\ell_A+k$ to bound the printed ARMA solution
norm by the JFA norm. These necessary directions can
also be seen on velocity-translated compact bumps with
rapid oscillation in $x_1$, respectively $v_1$, so the
corresponding top-order derivative controls the norm.
Changing the free parameter cannot supply the two
embeddings. For $\gamma+2s=0$ both weights equal one.

JFA (6.12) spends $s+\gamma/2$ from each collision norm to
control the velocity-derivative transport commutator.
The resulting factor is $\langle v\rangle^{-2a}$.
`exists_transportWeightPairing_le` formalizes this exact
estimate. The ARMA slope instead gives
$\langle v\rangle^{-a}$. Translated unit L² velocity bumps
show why the same two-norm bound cannot be substituted:
the pairing scales as $R^{-a}$, while the two collision
norms have product $O(R^{-2a})$ by the existing weighted
Sobolev upper bound. This is a failure of the cited
argument, with the theorem at the printed weight open.

1. Adopt the normalization of JFA pp. 919–920 for strict
   soft potentials as a correction to ARMA p. 602. Reuse
   `globalExistence_classical` and its restart data.
   This is a change to the data and solution classes.
   The weight alignment itself takes 0–35 Lean lines,
   apart from the common Phase 6 adapters. Recommended
   if the intended theorem was the one cited on p. 650.
2. Keep the printed classes and look for an estimate
   beyond the cited two-norm argument. The existing
   JFA transport and continuation results can supply
   the framework, but a new bound is needed to replace
   (6.12). Allow at least 1,200–2,000 additional lines
   for the energy/restart work if such a bound is found.
   This would take the Phase 6 projection over 2,000.
3. Leave the strict-soft existence implication open
   and formalize the unaffected hard case and
   $\gamma+2s=0$, reusing AA and JFA respectively. A
   narrower main theorem would require reviewer approval.

This also affects the printed soft class in Theorem 1.4(2),
which invokes the JFA energy inequality at two adjacent
weight levels in ARMA §6.2. Proceed with the common weak
form conversion and the velocity slice estimates needed
for the hard case and the endpoint. The approved Phase 6
statement is unchanged.

## 2026-12-07 17:03 PST — Phase 6 slice foundations verified

The weighted velocity L² estimate after two spatial
derivatives is checked in `Existence/PhaseSlices.lean`.
It also transfers the phase energy envelope to the
pointwise velocity smallness used for perturbative
coercivity. `Existence/VelocityDerivatives.lean` uses the
phase mollifier and the Toolkit Fubini L² isometry to
restrict each weak velocity derivative to almost every
position. Both modules build at default heartbeats
(`arma-phase6-slice-derivatives04.log`, 3,320 jobs).
Proceed with the integer velocity Sobolev lift.

## 2026-12-07 17:16 PST — Section R re-read and velocity Sobolev lift

The 16:40 approval and the 2,000-line cap are current. The
strict-soft weight GAP at 16:54 is awaiting review. Lean
checks the quantitative integer-order velocity Sobolev
lift from at most two additional spatial derivatives
(`arma-phase6-sobolev-displacement01.log`, successful
`Existence.SobolevSlices` target). Use order three to
control the input difference in the symmetric collision
form with a single derivative on each side. Verify the
Gaussian displacement moment and the bounded Lipschitz
representative for the physical C¹ cutoff bridge next.

## 2026-12-07 21:03 PST — Section R re-read on resumption

The workspace clock advanced from 17:17 to 21:03 between
checks. The 16:40 note remains the latest and the 16:54
strict-soft gap is pending. Resume verification of the
two collision adapter prerequisites.

## 2026-12-07 21:04 PST — Phase 6 projection stop

The bounded Lipschitz representatives from velocity H³ and
the integrable Gaussian second angular moment now build at
default heartbeats (`arma-phase6-cutoff-lipschitz07.log`,
3,325 jobs). Five checked Phase 6 modules account for
636 Lean lines. Taking the two affordable soft options of
GAP 16:54, the remaining proof obligations are:

| Phase 6 item | Remaining Lean lines |
|---|---:|
| C¹ cutoff conversion, including absolute cutoff agreement, symmetric form identification on a common core, and spacetime transport and cutoff limits | 520–675 |
| Weighted velocity H¹ lift and the affine Gaussian and fixed-gauge classes | 115–165 |
| Direct first-input sign split, positive-part Sobolev bound, signed diagonal and damping in the two ranges, shared renormalization application | 440–575 |
| Expose the quantitative small-data envelopes of AA and JFA using their local integrated energy and continuation results | 185–235 |
| Uniform uniqueness threshold, almost-everywhere comparison and branch assembly | 115–165 |
| Total including the verified 636 | **2,011–2,451** |

The ordinary velocity slice lift, bounded Lipschitz result
and angular moment already count in the 636. The C¹
conversion uses the symmetric form and the Toolkit compact
C¹ approximation. The signed diagonal reuses
`HasRawCoercivityOnCompactTests.exists_modifiedDiagonal_le`
for positive damping and `exists_frozen_diagonal_le_weighted`
in the fixed gauge. The direct proof uses
`ae_nonneg_of_frozen_slice_bound` for the transport work.
The global public theorems give an essential energy bound
with no quantitative relation to the initial norm. The
restart and integrated energy estimates carry that
relation, so the smallness budget includes the missing
certificates. The re-estimate already assumes these reuse
routes. A new strict-soft energy argument at the printed
weight would be additional work.

The 2,000-line projection rule now applies. Finish the
combined verification of the five existing modules and
audit independent Phase 7 reuse while awaiting the budget
and strict-soft decisions. The approved statements and
the strict-soft class have not been changed.

## 2026-12-07 21:06 PST — Projection-stop verification and independent §6.1 audit

All 120 ARMA modules build in `arma-phase6-projection-build.log`
(4,176 jobs). The eight public Phase 6 lemmas use only `propext`,
`Classical.choice`, and `Quot.sound` (`arma-phase6-projection-axioms.log`).
All Phase 6 declarations, including file-private lemmas, are registered.
The Unicode line, import, placeholder and heartbeat checks passed.

The hard microscopic gap follows for γ+2s ≥ 0 from
`IsPowerLawNonCutoff.exists_microscopic_energy_bounds_on_formDomain`
and `exists_weightedVelocityEnergy_le`. The velocity weight
⟨v⟩^(γ+2s) dominates one. This covers γ < 0 < γ+2s.
Use microscopic exponent zero with the shared compensator.
The exported Guo entropy theorem treats soft potentials and
its smallness parameter depends on frequency. The hard application
needs uniform constants. The Guo rows scale as |ξ|/(1+|ξ|²) by
`guoModeWeight` and linearity in ξ. Transport scales as |ξ|.
The collision mixed term has coefficient O(|ξ|/(1+|ξ|²)) and
the transport mixed terms have coefficient O(|ξ|²/(1+|ξ|²)).
Keep the frequency factors in Young's inequality to obtain
one entropy parameter and the rate |ξ|²/(1+|ξ|²).

For the Fourier lift, `lpUncurry` supplies the phase to
spatial-Hilbert L² isometry. Vector-valued Fourier Plancherel
and `norm_fourier_le` give the Fourier L² and low-frequency
bounds. The weak transport/collision equation, graph-domain
mode tests and the trace still need to be transported to Fourier
coordinates. Then `GelfandTriple.MemW.entropy_le_exp_of_absorb`
and `lintegral_weight_le_of_duhamel` apply after source absorption.
`fixedZeroCollision_macro_eq_zero` supplies the vanishing
macroscopic projection. The hard L²_v source bound is the
order split m=s of Lemma 4.7 in the fixed Gaussian gauge, with
test order zero and middle-input weight γ+2s.

AA's `exists_hardIntegratedEnergyBound` gives the full energy.
The improved energy (6.5) on pp. 654–655 still needs the
selective spatial and microscopic estimates (6.6)–(6.8).
The general-data statement also needs the Phase 6 comparison
to the small AA solution in the class at ℓ>3/2+γ+2s.

A first scope estimate is 450–750 lines for uniform hard
mode coercivity, 950–1,550 for the Fourier weak equation and
Duhamel bound, and 2,300–3,600 for the selective estimate,
source bounds and time bootstrap. This is preparatory
analysis under the Phase 6 stop.


## 2026-12-07 21:09 PST — A soft fallback preserving the printed data class

The weight mismatch also admits a different partial statement.
Take ℓ_A ≥ 2k and use JFA with ℓ_J=ℓ_A/2. For 0 ≤ b ≤ k,
the JFA exponent a(ℓ_A−2b) is at most the printed initial
exponent a(ℓ_A−b) and at least the printed exponent at level
ℓ_A−k, namely a(ℓ_A−k−b). Thus the printed initial class
gives an existence bound in the printed scale at level ℓ_A−k.
`energyRestriction` and `energyRestriction_representative`
give the continuous graph inclusions and identify the physical
functions. This costs about 50–95 lines beyond the common
adapters. It preserves the printed initial-data hypothesis
and weakens the solution weight in Theorem 1.3(2). The same
weight on both sides still requires the GAP decision.


## 2026-12-07 21:12 PST — Uniform frequency choices for the hard compensator

In `IsHypocoerciveCompensator.re_inner_modifiedEntropyOperator_add_le`,
write r=‖ξ‖ and ρ=r²/(1+r²). If C₁ ≤ c₁r/(1+r²) and
C_M+γ ≤ c₂ρ, choose the transport Young parameter δ as
a small constant and the collision Young parameter δ₁=d₁r
with a small constant d₁. Then C₁δ₁ ≤ c₁d₁ρ and
C₁/δ₁ ≤ c₁/d₁. A single small entropy parameter preserves
both the hard microscopic gap and a fixed share of ρ
on the macroscopic projection. At ξ=0 the decay rate is zero.
For Mathlib's Fourier convention use `modeTransport` at
2πξ and compare its normalized rate to `lowRate ξ`.


## 2026-12-07 21:33 PST — Section R re-read during the projection stop

The latest note is still 16:40. The 2,000-line projection
stop and the strict-soft normalization decision remain
pending. The combined build and all eight new axiom
checks passed. The verification and independent hard-mode
audit above are complete.

## 2026-12-07 22:03 PST — Section R re-read during the projection stop

The 16:40 note remains current. The Phase 6 cap and the
printed strict-soft statement still govern the work.
The budget and strict-soft decisions remain pending.

## 2026-12-07 22:12 PST — Independent §6.1 dependency build

Guo mode dissipation, Toolkit whole-space decay, Toolkit
entropy decay, and AA's integrated hard energy estimate
build together in arma-phase7-dependency-audit.log
(4,204 jobs). The audit used the existing sources.

## 2026-12-07 22:33 PST — Section R re-read during the projection stop

The 16:40 note remains current. The Phase 6 budget and
strict-soft decisions are pending. The independent
Phase 7 dependency build passed at 22:12.

## 2026-12-07 23:03 PST — Section R re-read during the projection stop

The 16:40 note remains current. Await the Phase 6
budget and strict-soft class decisions.

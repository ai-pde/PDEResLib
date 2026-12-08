# AMUXY JFA 2012

Formalization of Alexandre, Morimoto, Ukai, Xu and Yang, *The Boltzmann equation
without angular cutoff in the whole space: I, Global existence for soft
potential*. The target is Theorems 1.1–1.5. See [ROADMAP.md](ROADMAP.md) and
the [formalization outline](AMUXY-JFA-2012-Formalization-Outline.pdf).

## Theorem map

[Main.lean](Main.lean) imports the public entry points for Theorems 1.1–1.5.

| Paper result | Lean entry point | Status |
| --- | --- | --- |
| Theorem 1.1 | `VelocityEstimates.exists_microscopic_energy_bounds_on_schwartz` | Full kernel range on the real Schwartz core |
| Theorem 1.1 | `VelocityEstimates.exists_microscopic_energy_bounds_of_softPotential` | Measurable square-integrable inputs for `γ + 2s ≤ 0` |
| Theorem 1.1 | `linearized_coercivity` in [Main.lean](Main.lean), from `exists_microscopic_energy_bounds_on_formDomain` | Two-sided coercivity on the square-integrable non-isotropic form domain for all `γ > -3` |
| Theorem 1.2 | `IsPowerLawNonCutoff.exists_collisionForm_le`, `IsPowerLawNonCutoff.exists_norm_collisionForm_le`, and `IsPowerLawNonCutoff.globalCollisionForm` | Finite-energy inequality with the minimum term. The bundled continuous form uses the ordinary velocity (L^2) graph of the Phase 1 collision increments |
| Theorems 1.3 and 5.2 | `IsPowerLawNonCutoff.local_weighted_existence_of_moderate_softPotential` in [Main.lean](Main.lean) | Physical weak equation, essentially bounded ordinary polynomial Sobolev norm, and square-integrable collision graph for `γ + 2s > -3/2` within the soft range |
| Theorem 5.5 | `IsPowerLawNonCutoff.exists_localSpatialSolution` | Physical weak solution in the spatial energy and collision graph |
| Theorem 1.4 | [`IsPowerLawNonCutoff.globalExistence_L2`](Section6/GlobalSpatialExistence.lean) | Global physical weak solution with an essentially bounded spatial Sobolev norm |
| Remark 5.3 | [`IsPowerLawNonCutoff.exists_modifiedNonlinearEnergySolution_below`](Section7/ModifiedLocalSolution.lean), [`IsPowerLawNonCutoff.modifiedNonlinearWeakSolution_physical_test`](Section7/WeightedPhysicalTest.lean) | Local weighted solution and its physical weak equation |
| Theorem 1.5 | [`IsPowerLawNonCutoff.globalExistence_classical`](Section7/GlobalModifiedExistence.lean) | Global physical weak solution with essentially bounded modified weighted Sobolev energy and locally square-integrable weighted collision dissipation |

File-qualified names in this table identify the modules. Kernel methods use
`KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff`. The three Theorem 1.1
entry points use `KineticTheory.Boltzmann.AMUXY.JFA`.

## Continuation and the linearized Guo estimate

Theorem 1.4 and Theorem 1.5 use the Toolkit's uniform continuation theorem through
the autonomous trace segment instance. The lower velocity orders in the weighted
dissipation are summed using the Toolkit's triangular absorption theorem.
[Continuation](Section6/Continuation/GlobalContinuation.lean) ·
[Weighted dissipation](Section7/Energy/Balance/DissipationHierarchy.lean)

For (6.8), `guoMode_isHypocoerciveCompensator` verifies the Guo correction on the
real and imaginary velocity components at each spatial frequency. The normalized
interaction uses the density, stress and energy rows of the spatial functional.
Its microscopic-input part and macroscopic-input part give `A` and `K` in the
Toolkit estimate. [Compensator](../../NonCutoff/Linearized/Hypocoercivity/GuoModeInstance.lean)

`exists_guoMode_modifiedEntropy_dissipation` proves the homogeneous linearized
estimate at nonzero frequency for the Dirichlet-form realization of the collision
action. The dissipation controls the weighted microscopic norm and the macroscopic
projection, with macroscopic coefficient proportional to
\( |\xi|^2 / (1 + |\xi|^2) \). The nonlinear spatial estimate continues to use the
source bounds in the moment equations. [Mode dissipation](../../NonCutoff/Linearized/Hypocoercivity/GuoModeDissipation.lean)

## Velocity estimate audit

| Result | Lean entry point | Domain |
| --- | --- | --- |
| Prop. 2.1 upper bound | `TripleNormCoercivity/DirichletForm` | Measurable inputs |
| Prop. 2.2 lower bound | `IsPowerLawNonCutoff.exists_weightedSobolev_of_nonIsotropicEnergy` | Measurable finite-energy inputs. Includes the full weighted velocity term |
| Prop. 2.2 upper bound | `IsPowerLawNonCutoff.exists_nonIsotropicEnergy_le_weightedSobolev` | Real weighted Sobolev inputs, with the weighted representative identified in \(L^2\) |
| Prop. 2.3 | `IsPowerLawNonCutoff.exists_regularized_energy_comparison` | Measurable inputs |
| Prop. 2.4 | `IsPowerLawNonCutoff.exists_bracket_weight_energy_comparison` | Measurable inputs and both kinetic powers greater than −3 |
| Prop. 2.10 | `IsPowerLawNonCutoff.exists_regularized_difference_comparison` | Measurable inputs, with the weighted velocity term on both sides |
| Lemma 2.14 and Prop. 2.16 | `IsPowerLawNonCutoff.exists_particle_energy_comparisons` | Measurable inputs. The remainder uses \(L^2_{\gamma/2}\) |
| Lemma 2.15 | `IsPowerLawNonCutoff.exists_mixed_pairing_le` and `IsPowerLawNonCutoff.exists_continuous_mixed_pairing` | Finite collision-energy pairing and its continuous extension in the \(\mu^{1/103}\)-weighted \(L^2\) norm |
| Lemma 2.17 | `IsPowerLawNonCutoff.exists_background_energy_le_gaussian` | Measurable inputs with finite right-hand norms, at any positive Gaussian width |
| Cor. 2.18 | `IsPowerLawNonCutoff.exists_background_energy_le` | Measurable inputs with finite background norm and non-isotropic test energy |
| Props. 3.7–3.8 and Lemmas 3.9–3.10 | `Trilinear/` | Components used in the completed trilinear bound. Audit the individual paper domains if needed in §4 |
| Prop. 3.1 | `IsPowerLawNonCutoff.exists_symmetricPairing_le_of_lipschitz` | Bounded Lipschitz first input and measurable finite-energy second and test inputs |
| Prop. 3.3 | `IsPowerLawNonCutoff.exists_collisionForm_le_local` and `IsPowerLawNonCutoff.exists_norm_collisionForm_le_local_weakSobolev` | Exact smooth-core estimate for \(\gamma>-3\). The soft branch extends to the velocity graph and the ordinary two-derivative space used in Proposition 4.6 |
| Prop. 3.4(i) | `IsPowerLawNonCutoff.exists_collisionForm_le_of_gamma_gt_neg_three_halves` | Finite-energy extension for \(\gamma>-3/2\), with the minimum term |
| Prop. 3.4(ii) and Cor. 3.5 | `IsPowerLawNonCutoff.exists_norm_collisionForm_le_two_weights` and `IsPowerLawNonCutoff.exists_norm_symmetricPairing_regularized_le_two_weights` | Two weighted terms on measurable finite-energy inputs. Neither estimate requires an ordinary unweighted (L^2) norm. Cor. 3.5 uses the regularized kinetic power |
| Prop. 3.13 | `IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le_sharp` | Smooth core in the Phase 1 velocity norms, with \(\gamma+2s>-3/2\) |
| Cor. 3.15 | `IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le` | Smooth core in the Phase 1 velocity norms for \(\gamma>-3\), with both alternatives for the local term |

Import `VelocityEstimates` for the Phase 2 entry points. Theorem 1.1
uses the finite non-isotropic form domain in the hard range. The soft-range
version applies to all square-integrable inputs.

## Before item 5 (review note, 2026-12-04)

Do changes 1 and 2 before building the dissipation space (ROADMAP Phase 1 placement note and
lesson 12); item 5 itself is specified in 3.

1. **Done 2026-12-04 18:41 (moved by the reviewer): the four generic files are now in
   `KineticTheory/Equations/Boltzmann/PhaseSobolev/` (modules `PDEResLib.KineticTheory.Equations.Boltzmann.PhaseSobolev.*`;
   namespace unchanged); all JFA imports were rewritten and build.** Original instruction:
   **Move the generic construction to the framework layer.** The graph, its closedness, the
   identification with the weak-derivative class and the norm formula
   (`WeakDerivatives`, `WeightedComponents`, `WeightedGraph`, the generic part of `EnergySpace`)
   go to `KineticTheory/Equations/Boltzmann/PhaseSobolev/`, stated for `Vel dx × Vel dv` with a finite index
   set of multi-indices and a weight depending on the multi-index and the velocity. Keep the
   specializations `SpatialSobolevSpace`, `PolynomialSobolevSpace`, `ModifiedSobolevSpace` here in
   `Spaces/`. The user decided: framework-generic, not Toolkit-generic, in a shared Boltzmann folder (Landau does not need it).
2. **Make the space a type with named instances.** Replace `abbrev PhaseSobolevSpace := ↥graph` by
   a one-field structure (as the Toolkit `WkpSpace` does) with named global `NormedAddCommGroup`,
   `InnerProductSpace ℝ` and `CompleteSpace` instances, declared once. No structural instances
   through the submodule, no `scoped`/`local` overrides. In [11] structurally found instances made a
   simple inequality about 500k characters long and every restatement cost 50–250k heartbeats.
3. **Item 5 is `W = H ∩ D`, not `D ↪ H`.** In the soft range (`γ + 2s ≤ 0`) the non-isotropic norm
   controls only `‖⟨v⟩^{s+γ/2} g‖`, a decaying weight, so the dissipation space does not embed
   continuously into the energy space. Build instead:
   - the dissipation energy as an extended-real quantity,
     `∑ ∫ |||W^{ℓ−|β|} ∂^α_β g(x, ·)|||² dx`, after proving once that `x ↦ |||g(x, ·)|||²` is
     measurable;
   - `W` = energy-space elements with finite dissipation, norm `‖u‖²_W = ‖u‖²_H + ‖u‖²_D`, with
     completeness (as a type with named instances, item 2) and density of the smooth core;
   - the continuous inclusion `W ↪ H` (trivial).
   Gårding bounds `c‖u‖²_D − a(t)‖u‖²_H` are then used as `c‖u‖²_W − (a(t) + c)‖u‖²_H`.

4. **Density of the smooth core: reuse the Toolkit for the energy part.** The weighted-Sobolev
   half of the density argument exists generically in `Toolkit/FunctionSpaces/Sobolev/`:
   - `Weighted/Density.lean`: density of test functions for any continuous weight
     (`MemWeightedWkp.exists_testFunction_tendsto`); mollifier convergence in weighted `Lᵖ`
     (`ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub`,
     `…_of_isCompact`), Young's inequality for comparable weights
     (`ContinuousWeight.eLpNorm_normed_convolution_le`) and the comparability of `⟨x⟩^η`
     (`ContinuousWeight.bracketRpow_add_le`: `⟨x + y⟩^η ≤ 3^{|η|/2}⟨x⟩^η` for `‖y‖ ≤ 1`);
   - `Calculus/Leibniz/ProductRule.lean`: `HasWeakLineDeriv.smul_of_contDiffOn` /
     `HasWeakFDeriv.smul_of_contDiffOn` (product with a smooth cutoff).
   The component weights `⟨v⟩^{ℓ−|β|}` depend only on `v` and are comparable, so these lemmas apply
   component by component. Write new code only for the Boltzmann-specific part: convergence in the
   collision (non-isotropic) norm and its cutoff estimates. Where the expanding cutoff,
   weak convolution, translation or derivative product proofs re-derive a generic step,
   replace it by the Toolkit lemma.

## Whole-space evolution

Phase 1 uses the common [phase Sobolev graph](../../PhaseSobolev/EnergySpace.lean) on
`Vel dx × Vel dv` with a finite downward-closed derivative family and
component-dependent positive continuous velocity weights. The spatial-only,
polynomial and modified-weight spaces specialize that construction.

- [WeightedL2.lean](Spaces/Energy/WeightedL2.lean) defines the weighted velocity and
  phase-space \(L^2\) spaces.
- [DissipationSpace.lean](Spaces/Dissipation/DissipationSpace.lean) constructs the complete
  real Hilbert space \(W=H\cap D\), with squared norm
  \(\|u\|_W^2=\|u\|_H^2+\|u\|_D^2\).
  [DissipationDensity.lean](Spaces/Density/DissipationDensity.lean) proves smooth-core
  density with one expanding cutoff and one phase mollifier. The weighted
  \(L^2\) step uses the Toolkit's compact-support weighted mollifier theorem.
- [PureSpatialEmbedding.lean](Spaces/Embeddings/PureSpatialEmbedding.lean)
  proves Lemma 4.2 on \(X^2\). Its right-hand side uses only the three spatial
  orders of collision dissipation. The estimate holds for almost every \(x\).
  [OrdinarySliceEmbedding.lean](Spaces/Embeddings/OrdinarySliceEmbedding.lean)
  gives the corresponding \(L^2_v\) bound on the spatial energy domain.
- [MacroDensity.lean](Spaces/Embeddings/MacroDensity.lean) proves Lemma 6.1
  for \(A\in H^N(\mathbb R^3)\), using equivalent finite sums of partial-derivative
  norms on the right. The proof uses spatial Sobolev and
  Gagliardo–Nirenberg estimates and extends by Toolkit test-function density.
- [TransportSpace.lean](Spaces/Transport/TransportSpace.lean) defines \(V\)
  from the same phase Sobolev construction as \(H\).
  [TransportOperator.lean](Spaces/Transport/TransportOperator.lean) proves
  boundedness of \(v\cdot\nabla_x:V\to H\) and identifies its physical
  representative. [TransportSkew.lean](Spaces/Transport/TransportSkew.lean)
  proves \(\big| (v\cdot\nabla_x u,u)_H\big|\le C\|u\|_H^2\).

## Review note, 2026-12-04 19:50

Before closing Phase 1: (1) 18 lines exceed 100 characters (`CollisionEmbedding`,
`TransportOperator`, `MacroProduct`, `PureSpatialEmbedding`, `MacroSobolev`, `TransportSpace`,
`TransportSkew`, `Density/VelocityCutoff`); wrap them (rule: lines ≤ 100). (2) `Spaces/` now has
18 flat files; group them (for example `Spaces/Transport/` for the V and skew files,
`Spaces/Embeddings/` for the Lemma 4.2 / 6.1 files), as `Spaces/Density/` already is.

Both changes are applied below `Spaces/`.

## C1.5 proposal for approval

**Status: APPROVED by the user on 2026-12-05** (details in ROADMAP §R, note of 00:45).

All fields are real-valued. Let \(z=(x,v)\in\mathbb R^3\times\mathbb R^3\),
\(\langle v\rangle=(1+|v|^2)^{1/2}\), and write \(I_{N,M}\) for
\(|\alpha|+|\beta|\le N\), \(|\beta|\le M\). Each energy norm is the square
root of the sum of \(\|w_\beta\partial_x^\alpha\partial_v^\beta g\|_2^2\)
over its index set.

| Space | Index set | Component multiplier |
| --- | --- | --- |
| \(H^N_\ell\) | \(I_{N,N}\) | \(\langle v\rangle^{\ell-\lvert\beta\rvert}\) |
| \(H_x^N L_v^2\) | \(I_{N,0}\) | \(1\) |
| \(\widetilde H^N_\ell\) | \(I_{N,N}\) | \(\langle v\rangle^{\lvert 2s+\gamma\rvert(\ell-\lvert\beta\rvert)}\) |

The velocity and phase-space \(L^2_{s+\gamma/2}\) norms use
\(\langle v\rangle^{s+\gamma/2}\) as the multiplier. The norms of
\(B^N_\ell\), \(X^N\) and \(\widetilde B^N_\ell\) replace each weighted
velocity \(L^2\) norm in the table by the non-isotropic velocity norm,
with the square integrated over position. The framework uses \(W=H\cap D\)
with \(\|g\|_W^2=\|g\|_H^2+\|g\|_D^2\). Its transport test space \(V\)
uses \(I_{N+1,M}\) and the multiplier \(\langle v\rangle w_\beta\).
For the modified weight the extra factor is one actual power of the bracket.

The velocity weights are \(W_\ell(v)=\langle v\rangle^\ell\) and
\(\widetilde W_\ell(v)=\langle v\rangle^{\ell\lvert 2s+\gamma\rvert}\).
For the \(V\hookrightarrow W\) inclusion required by `LinearEvolutionData`,
the frozen solver also needs to control the collision dissipation. In the
spatial-only branch \(V\) permits rough velocity dependence. The roadmap's
velocity regularization belongs to the solver assembly after approval.

**Paper-form weak solution to (1.3).** For every real
\(\phi\in C_c^\infty([0,T)\times\mathbb R^6)\), with all the displayed
scalar pairings integrable in time, require
\[
\int_0^T\!
  \left[-(g,\partial_t\phi+v\cdot\nabla_x\phi)_{L^2_{x,v}}
        +\langle Lg,\phi\rangle
        -\langle\Gamma(g,g),\phi\rangle\right]dt
   =(g_0,\phi(0))_{L^2_{x,v}}.
\]
The two collision brackets denote the continuous pairings integrated in
position. They use \(L=L_1+L_2\), \(L_1g=-\Gamma(\sqrt\mu,g)\),
\(L_2g=-\Gamma(g,\sqrt\mu)\), and the same perturbative collision form
\(\Gamma\) as in the velocity estimates, with the soft local branch
constructed on its full parameter range. This identity incorporates the
initial datum. A global solution satisfies it on every finite interval
with the same initial datum.

Assume (1.2), \(0<s<1\) and \(\gamma+2s\le0\) in all three proposals.
The smallness threshold may depend on the kernel and the space parameters.

- **Theorem 1.3.** If \(\gamma>-3\), \(N\ge6\), and \(\ell\ge N\), there is
  \(\varepsilon>0\) such that every \(g_0\in H^N_\ell\) with
  \(\|g_0\|_{H^N_\ell}\le\varepsilon\) admits a solution of (1.3) on
  some \([0,T]\), \(T>0\), in \(L^\infty([0,T];H^N_\ell)\).
- **Theorem 1.4.** If \(\gamma>\max\{-3,-3/2-2s\}\) and \(N\ge4\), there is
  \(\varepsilon>0\) such that every \(g_0\in H_x^NL_v^2\) with
  \(\|g_0\|_{H_x^NL_v^2}\le\varepsilon\) admits a global solution of
  (1.3) in \(L^\infty([0,\infty);H_x^NL_v^2)\).
- **Theorem 1.5.** If \(\gamma>\max\{-3,-3/2-2s\}\), \(N\ge4\), and
  \(\ell\ge N\), there is \(\varepsilon>0\) such that every
  \(g_0\in\widetilde H^N_\ell\) with
  \(\|g_0\|_{\widetilde H^N_\ell}\le\varepsilon\) admits a global
  solution of (1.3) in \(L^\infty([0,\infty);\widetilde H^N_\ell)\).

### Review during Phases 2–4 (2026-12-04)

The Phase 2 review checked the three parameter ranges, the component
weights, and the sign and initial term of the weak formulation against
(1.3) and Theorems 1.3–1.5. The local theorem uses the full range
\(\gamma>-3\), \(\gamma+2s\le0\). The two global results use
\(\gamma+2s>-3/2\) in addition. The Phase 3 review checked the velocity
pairing against these ranges. Theorem 1.2 gives the global-range form-core
limit. The local pairing agrees with the same collision form on the
ordinary velocity graph and two-derivative velocity Sobolev domain. In
case (3) of Proposition 4.6 the second input has four derivatives
available, two for velocity and two for the spatial embedding.
Revisit the velocity regularization
required for the frozen solver's \(V\hookrightarrow W\) inclusion before
Phase 5.

## Open hypotheses

The Phase 1 estimates use the declared paper kernel and Sobolev domains.
C1.5 was approved on 2026-12-05 at 00:45 PST. The theorem and velocity
audits track the remaining analytic results.

## Phase 3 review (2026-12-05)

Phase 3 closed on 2026-12-05. The velocity estimates and their
norm-domain extensions build in Lean.
The paper modules are grouped by collision forms, local forms, weight
commutators, local commutator terms and local velocity estimates. The
general Gaussian localization estimates are shared under
[`NonCutoff/TrilinearEstimates/GaussianLocalization/`](../../NonCutoff/TrilinearEstimates/README.md).
See the [log](LOG.md) for the build, lint and line counts.

## Review note 2026-12-04 23:25 (corrected 23:35)

Phase 3 budget: count only the lines new in Phase 3 (2,791 in ten files, per the LOG), not the
earlier Theorem 1.2 files in `Trilinear/`. That is 0.7× the 4k upper budget, so continue; the
stop-and-report line is 6k new lines. Heartbeats: see the updated rule in ROADMAP §2: no raises; if a
declaration cannot get under the default, report it in `LOG.md` before raising. The four raises
(`LocalInputEnergy` 177 and 435, `RegularKineticEstimate` 121, `LocalSegmentMoment` 208) must be
removed or reported.

## Phase 3 continuation (2026-12-05)

- The global evolution form is bundled in
  [ContinuousForm](../../NonCutoff/TrilinearEstimates/Forms/ContinuousForm.lean).
  The graph uses ordinary velocity (L^2) and the two collision increments.
  Its application theorem identifies the underlying `collisionForm`, and
  its Schwartz agreement uses the weak pairing. Theorem 1.2 retains the
  separate finite-energy norm bound with the minimum term.
- Proposition 3.4(ii) and Corollary 3.5 extend to the finite-energy domain
  by form-core approximation and Fatou. Their real bounds use the existing
  weighted velocity (L^2) type.
- `IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_sharp` gives
  Proposition 3.13 in the full paper range. The near test-difference
  estimate uses the diagonal soft-potential trilinear bound and angular
  cancellation, as in ARMA 2011, Lemma 2.7.
- The bounded-background estimate for the absolute local term in
  Corollary 3.15 uses the Fourier representation of the translation
  difference and the angular minimum moment. The real-norm version uses
  the equivalent \(L^2\)-plus-gradient norm for the integer Sobolev factor.
- The local soft-potential range uses the same `collisionForm`, identified
  with the physical symmetric integral by a compatible approximation.
  The second input in the high-first-derivative case of Proposition 4.6
  is an ordinary real \(W^{2,2}_v\) field. The Fourier Sobolev estimate
  serves to prove its bound. The low-first-derivative cases use
  Proposition 3.1.
- See [ROADMAP §R](ROADMAP.md#r-reviewer-notes-newest-first) for the updated
  budget and [the log](LOG.md) for the heartbeat checks.

## Paper corrections pending review

- Lemma 4.1, equation (4.1) on PDF p. 60 has two norms on the
  left and a squared norm on the right. Both left-hand terms
  are homogeneous of degree one under \(g\mapsto t g\), so no
  fixed \(C_\beta\) gives the displayed estimate for small \(t>0\)
  when the left-hand side is nonzero. The estimate from the
  Gaussian projection formula and integration by parts has
  \(C_\beta\|\partial_x^\alpha g\|_{L^2_{x,v}}\) on the right.
  Its square also gives the estimate for the sum of the squared
  left-hand norms. The printed (4.1) remains open pending review
  of that correction. Equation (4.2) uses the squared estimate.
- Proposition 4.6, case A2(1) on PDF p. 65 prints
  \(|\alpha_1+\beta_2|\le1\). The proof uses
  \(|\alpha_1+\beta_1|\le1\), the order of the first input.
  Together with A2(2) and A2(3), this partitions the first-input
  derivative orders. The statement of the proposition is unaffected.
- The printed Proposition 4.6 allows every `γ > −3`, while the start
  of §4 recalls the restriction `γ + 2s ≤ 0`. In A1 the proof uses
  the ordinary weighted energy norm in place of a velocity norm
  with the extra power `s + γ/2`. For a positive extra power,
  the needed norm comparison fails on translates of a compactly
  supported bump. The soft-range estimate is formalized, which
  supplies §5.1. A proof of the printed range needs a new allocation
  of the hard-potential weight in A1 and A2. The alternative reading
  is that §4's opening restriction also applies to Proposition 4.6.
- In Proposition 4.7 the proof applies Remark 3.14 and Theorem 1.2
  to each `T(f,g,∂^β√μ)`. The cited estimates treat `√μ` itself.
  Pointwise Gaussian domination does not transfer the signed
  cancellation used in the sharp local branch. Lean proves the extension
  by expanding `∂^β√μ = P_β √μ` using momentum conservation and estimating
  the remaining terms with their Gaussian increments. The resulting
  `IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm_global` supplies
  Proposition 4.7 on the energy-dissipation graph.
- Lemma 6.6 on PDF p. 91 states the source bound using only the
  differentiated field at the output order. In its expansion for
  \(M_2\), velocity derivatives also land on the Maxwellian factors.
  Proposition 4.5 gives Gaussian-weighted norms of these lower
  derivatives as well. For the estimate of \(K_5\) in (6.12), they
  can be charged to the lower-order dissipation in (6.16). The printed
  version of Lemma 6.6 remains open.
- The estimate of `K3` on PDF pp. 89–90 treats `|α| ≤ N−1`. Equation
  (6.12) also includes `|α| = N` with `β = 0`. At that order the
  projection commutator places an extra spatial derivative on a
  macroscopic coefficient or a microscopic velocity moment. The
  displayed bound by `D_N` does not supply it. One correction is to
  retain the microscopic test for `|α| ≤ N−1` and use the full
  perturbation for the top pure spatial components. The latter commute
  with transport. Their linear collision cross terms test the
  microscopic part against Gaussian profiles with `N` spatial
  derivatives of the coefficients, which `D_N` controls. The weighted
  energy with these components is equivalent by the Gaussian projection
  bounds. The top-order estimate and its integration still need to be checked.

## Section 5 construction

The frozen equation uses Toolkit's duality existence and vanishing-viscosity
argument. The auxiliary test space adds one admissible velocity order
to the approved transport space and retains its extra bracket weight.
The compact smooth fields are dense in the revised test space.
The velocity (H^1) upper bound gives its continuous inclusion into
the phase energy-dissipation graph. The viscosity is only in the
approximating equation. The argument uses the whole spatial domain.

The weighted energy transport form includes the bounded symmetric
commutator correction, so its negative value on the test is the
forward transport pairing on the common domain.
The frozen Gårding form combines the two energy factors of
Proposition 4.6 with the first-linearized coercivity.
The weighted and spatial frozen solutions satisfy the framework energy
estimate. The invariant ball uses one time interval for every sufficiently
small initial value and every frozen input in the ball. The implicit
nonlinear iteration converges in the full time-energy norm. Its
zero-data difference equation yields the contraction on the same
interval in the weighted and spatial cases. The limits satisfy the
nonlinear framework weak equation.
[PhysicalEquation.lean](Section5/WeakTests/Physical/PhysicalEquation.lean) states the
approved weak equation. The inverse spatial Sobolev symbol gives an exact
test lift for the time, transport and initial-data terms on separated tests.
[CoreAdjoint.lean](Section5/WeakTests/Adjoint/CoreAdjoint.lean) verifies the collision
adjoint on the compact core. The spatial graph pairing now agrees with
the ordinary physical velocity representatives. The linearized and nonlinear
test lifts give the physical pairings on measurable representatives.
[SpatialPhysicalTest.lean](Section5/WeakTests/Physical/SpatialPhysicalTest.lean)
verifies all terms of the physical equation on arbitrary compact smooth
spacetime tests, including the initial pairing.
[LocalExistence.lean](Section5/Spatial/LocalExistence.lean) combines this
identity with the local iteration and a jointly measurable representative
to prove Theorem 5.5. The weighted differential test lift is open.

The microscopic coercivity contribution to (6.10) holds on the spatial
collision graph in
[MicroscopicGraph.lean](Section6/Energy/Bounds/MicroscopicGraph.lean).
The shared Gaussian projection and dual moment tests provide the
coefficient extraction of (6.1)–(6.3). The Schwartz estimate (6.7) holds
with arbitrary real weights. For nonpositive exponents it extends to
measurable inputs with finite ordinary and collision energy in
[PolynomialMomentExtension.lean](Section6/Moments/Projection/PolynomialMomentExtension.lean).
Its angular proof uses the first-moment cancellation and a quadratic Taylor
remainder. The exact viscous energy identity is available in
[ViscousIdentity.lean](Section6/Energy/Forward/ViscousIdentity.lean). The shared momentum
stress has the elliptic divergence used in Lemma 6.3.
[TestIdentity.lean](Section6/Moments/Time/TestIdentity.lean) gives the weak
velocity moment identity. [MacroTransportWeak.lean](Section6/Moments/Transport/MacroTransportWeak.lean)
splits its transport part into the thirteen weak expressions of (6.3) and
microscopic transport. Lean checks the collision conservation laws and the
macroscopic linearized null space on the velocity graph. The spatial
projection preserves the weak derivative graph, and the full microscopic
collision norm agrees with the dissipation in (6.10).
[QuadraticMomentBounds.lean](Section6/Moments/Collision/QuadraticMomentBounds.lean)
controls individual differentiated quadratic moment terms by the mixed
spatial energy and collision norms, with either input carrying the
collision norm. [DifferentiatedCollision.lean](Section6/Moments/Collision/DifferentiatedCollision.lean)
proves the weak spatial Leibniz rule for the continuous collision
moment on the solution graph.
[CollisionMomentComponents.lean](Section6/Moments/Collision/CollisionMomentComponents.lean)
identifies its zeroth order with the physical collision moment.
[DualCollisionMoment.lean](Section6/Moments/Collision/DualCollisionMoment.lean)
proves (6.6) for all thirteen dual tests, including the macroscopic
product contribution. [LinearizedMomentMap.lean](Section6/Moments/Linearized/LinearizedMomentMap.lean)
proves the microscopic collision bound in (6.5).
[ActualMomentPrimitive.lean](Section6/Moments/Time/ActualMomentPrimitive.lean)
obtains the time primitives of the thirteen total moments of the local solution.
[MacroMomentSystem.lean](Section6/Moments/Transport/MacroMomentSystem.lean) gives
the thirteen weak equations with the linearized term reduced to the
microscopic field. [ConservationTransport.lean](Section6/Moments/Conservation/ConservationTransport.lean)
moves the spatial derivative onto the flux of each conserved moment.
[LocalMomentPrimitives.lean](Section6/Moments/Time/LocalMomentPrimitives.lean)
gives the differentiated moment primitives used in (6.8).
[ScalarInteraction.lean](Section6/Energy/Interaction/ScalarInteraction.lean) and
[MomentumInteraction.lean](Section6/Energy/Interaction/MomentumInteraction.lean)
give the integrated rows used in the combined interaction bound. [ConservedMomentTime.lean](Section6/Moments/Time/ConservedMomentTime.lean)
constructs the time primitives of the five conserved coefficients.
[NonlinearEnergy.lean](Section6/Energy/Bounds/NonlinearEnergy.lean) proves
(6.11) on the full spatial solution graph, including cancellation of
the macroscopic test and all four terms of the microscopic pairing.

[SpatialForward.lean](Section6/Energy/Forward/SpatialForward.lean) constructs the
weak limit for the full linearized operator with prescribed forcing and
proves its forward energy inequality. The limit retains the complete
Dirichlet diagonal and the signed work of the forcing.
[LocalForwardEnergy.lean](Section6/Energy/Forward/LocalForwardEnergy.lean)
identifies this solution with the local nonlinear iterate by uniqueness
in the lower triple. [MicroscopicEstimate.lean](Section6/Energy/Bounds/MicroscopicEstimate.lean)
combines the forward energy, (6.10), and (6.11) into the integrated
microscopic estimate (6.9).
[EndpointTest.lean](Section6/Continuation/EndpointTest.lean) proves the
boundary identity at a common trace time, and
[TraceGluing.lean](Section6/Continuation/TraceGluing.lean) joins two
primitive equations used in global continuation.

### Derivative budget in Section 6.1

Lemma 6.2 prints `|α| ≤ N` in (6.5), which differentiates `r`
and the transport part of `l` once more in space. The proof of
Lemma 6.3 applies this estimate for `|α| ≤ N − 1`, as explained
before (6.8). The same restriction handles the `∇ₓ∂^α A` term in
(6.8). Also, the paper's bound for the `Lg₂` part of `l` uses
`‖g₂‖_{X^N}`. A slowly varying spatial bump times a fixed
microscopic velocity profile cannot in general control this part by
`‖∇ₓg₂‖_{X^{N−1}}` alone. The estimates used in the continuation
argument have `‖g₂‖_{X^N}` on the right and need no extra derivative.
The wider derivative range printed in (6.5) and (6.8) remains open.

The linear combination on PDF p. 85 prints the sign of
\((\partial^\alpha b,\nabla_x\partial^\alpha a)\) opposite to
the sign in (6.8). Step (a) of Lemma 6.3 moves this time derivative
to the left with the plus sign. The energy combination therefore
uses the interaction functional as it appears in (6.8). If the
first interaction term is integrated by parts, that changes the
sign of the \(r\) term and leaves the \(b,\nabla_x a\) term with
a plus sign.


## Section 6 continuation and reuse

The integrated interaction estimate (6.8) controls the positive spatial
derivatives of the macroscopic coefficients. The integrated microscopic
estimate (6.9) supplies the complementary collision dissipation. Their
combination yields a modified energy comparable to the squared spatial
Sobolev norm. A uniform local lifespan on a sublevel set of this energy
allows continuation at interior times where the evolution trace agrees
with the solution. The global theorem has one jointly measurable field
and one weak formulation on every finite horizon.

The [weighted interface](Section6/Interface/WeightedInteraction.lean)
restricts a mixed-derivative collision graph to its unweighted spatial
derivatives. Its inputs are the derivative orders and the retained
velocity-weight inequalities. The scalar physical moment equations give
the time primitives and their spatial derivatives on the restricted graph.
The [weighted macroscopic projection](Section6/Interface/WeightedMacroMicro.lean)
commutes with this restriction. The interaction form pulls back through
the energy restriction map. The shared interaction and energy combination
lemmas live in `Equations/Boltzmann/MacroMicro`.


## Section 6.2 weighted continuation

Theorem 1.5 uses the kernel hypotheses (1.2), with
`max (-3) (-3/2 - 2s) < γ`, `γ + 2s ≤ 0`, `N ≥ 4` and `ℓ ≥ N`.
Small data in the modified weighted Sobolev space give one jointly measurable
solution that satisfies the physical weak equation on every finite horizon.
The energy is essentially bounded for all positive times and the collision
graph is square integrable on each finite time interval.
[GlobalModifiedExistence.lean](Section7/GlobalModifiedExistence.lean)

The weighted component energy uses the full solution for the top pure
spatial derivatives. The lower components use the microscopic field. This
keeps the collision estimate within the available derivative order. The
integrated weighted estimate combines these components with the unweighted
macroscopic interaction to control the restart energy.
[ModifiedEnergyControl.lean](Section7/Energy/Balance/ModifiedEnergyControl.lean)
[ModifiedRestart.lean](Section7/ModifiedRestart.lean)

## Open range of Theorem 1.3

For `-3 < γ` and `γ + 2s ≤ -3/2`, the weighted energy construction
`IsPowerLawNonCutoff.exists_weightedNonlinearEnergySolution` applies.
The physical weak formulation in this range is deferred. The Riesz lift
in [WeightedPhysicalTest.lean](Section7/WeightedPhysicalTest.lean)
identifies the framework equation with (1.3) using the global-range
trilinear form. The deferred case needs this identification using the
local soft-potential form.

## Phase 8 assembly

The paper directory has 58,053 Lean lines in 416 files. There is no
separate appendix material. Shared `MacroMicro/` has 2,062 Lean lines.
Phase 8 added 131 net lines after the weak-solutions retrofit.

The spatial embedding starts from the Toolkit's
`BesselPotentialSpace.eLpNorm_top_le`. Lemma 4.2 applies it uniformly to
velocity samples and integrates the collision increments or the ordinary
velocity norm. Lemma 6.1 uses the same spatial bound on the lower-order
factor and Hölder on the other. The allocation of derivatives among the
macroscopic factors is specific to this estimate.

The first derivative of a cutoff times a weakly differentiable field uses
`HasWeakLineDeriv.contDiff_smul`. Both energy spaces now use the same
expanding cutoff proof and the Toolkit's weighted approximate identity
for the ordinary square-integrable component. The collision component
uses its own difference estimates.


## Phase 7 checkpoint

The full paper-folder build passed. Lean checked `globalExistence_classical`
with `propext`, `Classical.choice` and `Quot.sound`. The same axioms were
reported for the audited entry points for Theorems 1.1, 1.2, 5.5 and 1.4.

The close-out grouped the adjoint and energy modules by topic and extracted
named helpers for the longer proofs. The longest audited proof body has 88
lines. The longest full declaration has 117 lines, including its statement.
Section 7 grew from 15,730 to 16,009 Lean lines during this pass. The paper
folder has 65,215 Lean lines in total.

The standard linter run elaborated all 150 selected files and reported two
unused-section-variable warnings. Batteries reported seven diagnostics in the
paper folder and 86 in dependencies. The log records the remaining diagnostics
and the checkpoint checks.
[LOG.md](LOG.md) · [STATEMENTS.tsv](STATEMENTS.tsv)

Stage B follows the Phase 7 close-out. The weak-solutions retrofit follows Stage B.

## Stage B shared collision estimates

The kernel hypothesis (1.2) is `IsPowerLawNonCutoff`. Its library projections
give forward support, the angular tail bound and bounds near grazing.
The parameter ranges for trilinear estimates and global existence are
stated on the corresponding theorems.
[PowerLaw](../../NonCutoff/AngularKernel/PowerLaw.lean)

The global collision form and its velocity-space extension are available
through [CollisionForm](../../NonCutoff/TrilinearEstimates/Forms/CollisionForm.lean)
and [ContinuousForm](../../NonCutoff/TrilinearEstimates/Forms/ContinuousForm.lean).

The global-range Corollary of Proposition 3.13 is
`IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le_global`.
It applies when \(\gamma+2s>-3/2\) and bounds the smooth-core pairing by
polynomially weighted velocity norms and the test dissipation.
[CommutatorNorms](../../NonCutoff/TrilinearEstimates/Commutators/CommutatorNorms.lean)

The local-range forms, the local-range trilinear estimates and the two
local alternatives in Corollary 3.15 are in this paper's `Trilinear/`
folder. The global commutator imports the common near-velocity lemmas
from the shared library. [LocalNorms](Trilinear/LocalCommutators/LocalNorms.lean)


The Stage B paper and `NonCutoff/` build passed in 4,132 jobs.
Lean reports only `propext`, `Classical.choice` and `Quot.sound` for
Theorems 1.1, 1.2, 1.4 and 1.5, the continuous collision form and the
global commutator corollary. All 46 new shared modules passed the
standard Mathlib linter. [Stage B log](LOG.md)

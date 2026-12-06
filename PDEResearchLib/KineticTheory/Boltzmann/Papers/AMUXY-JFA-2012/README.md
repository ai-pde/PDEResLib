# AMUXY JFA 2012

Formalization of Alexandre, Morimoto, Ukai, Xu and Yang, *The Boltzmann equation
without angular cutoff in the whole space: I, Global existence for soft
potential*. The target is Theorems 1.1–1.5. See [ROADMAP.md](ROADMAP.md) and
the [formalization outline](AMUXY-JFA-2012-Formalization-Outline.pdf).

## Theorem map

| Paper result | Lean entry point | Status |
| --- | --- | --- |
| Theorem 1.1 | `VelocityEstimates.exists_microscopic_energy_bounds_on_schwartz` | Full kernel range on the real Schwartz core |
| Theorem 1.1 | `VelocityEstimates.exists_microscopic_energy_bounds_of_softPotential` | Measurable square-integrable inputs for `γ + 2s ≤ 0` |
| Theorem 1.1 | `VelocityEstimates.exists_microscopic_energy_bounds_on_formDomain` | Square-integrable inputs of finite non-isotropic energy for all `γ > -3` |
| Theorem 1.2 | `JFAKernel.exists_collisionForm_le` and `JFAKernel.exists_norm_collisionForm_le` | Named form with the minimum term on the finite-energy domain. The real-norm version uses the Phase 1 weighted velocity space |
| Theorem 1.3 | §5.1 | Open. Keep `γ > -3` throughout the soft range |
| Theorem 1.4 | §§5.2, 6.1 | Open |
| Theorem 1.5 | Remark 5.3 and §6.2 | Open |

File-qualified names in this table identify the modules. The declarations use
the namespace `KineticTheory.Boltzmann.AMUXY.JFA`.

## Velocity estimate audit

| Result | Lean entry point | Domain |
| --- | --- | --- |
| Prop. 2.1 upper bound | `TripleNormCoercivity/DirichletForm` | Measurable inputs |
| Prop. 2.2 lower bound | `JFAKernel.exists_weightedSobolev_of_nonIsotropicEnergy` | Measurable finite-energy inputs. Includes the full weighted velocity term |
| Prop. 2.2 upper bound | `JFAKernel.exists_nonIsotropicEnergy_le_weightedSobolev` | Real weighted Sobolev inputs, with the weighted representative identified in \(L^2\) |
| Prop. 2.3 | `JFAKernel.exists_regularized_energy_comparison` | Measurable inputs |
| Prop. 2.4 | `JFAKernel.exists_bracket_weight_energy_comparison` | Measurable inputs and both kinetic powers greater than −3 |
| Prop. 2.10 | `JFAKernel.exists_regularized_difference_comparison` | Measurable inputs, with the weighted velocity term on both sides |
| Lemma 2.14 and Prop. 2.16 | `JFAKernel.exists_particle_energy_comparisons` | Measurable inputs. The remainder uses \(L^2_{\gamma/2}\) |
| Lemma 2.15 | `JFAKernel.exists_mixed_pairing_le` and `JFAKernel.exists_continuous_mixed_pairing` | Finite collision-energy pairing and its continuous extension in the \(\mu^{1/103}\)-weighted \(L^2\) norm |
| Lemma 2.17 | `JFAKernel.exists_background_energy_le_gaussian` | Measurable inputs with finite right-hand norms, at any positive Gaussian width |
| Cor. 2.18 | `JFAKernel.exists_background_energy_le` | Measurable inputs with finite background norm and non-isotropic test energy |
| Props. 3.7–3.8 and Lemmas 3.9–3.10 | `Trilinear/` | Components used in the completed trilinear bound. Audit the individual paper domains if needed in §4 |
| Prop. 3.1 | `JFAKernel.exists_symmetricPairing_le_of_lipschitz` | Bounded Lipschitz first input and measurable finite-energy second and test inputs |
| Prop. 3.3 | `JFAKernel.exists_collisionForm_le_local` | Schwartz inputs for \(\gamma>-3\), with the paper's two Gaussian-localized terms |
| Prop. 3.4(i) | `JFAKernel.exists_collisionForm_le_of_gamma_gt_neg_three_halves` | Finite-energy extension for \(\gamma>-3/2\), with the minimum term |
| Prop. 3.4(ii) and Cor. 3.5 | `JFAKernel.exists_collisionForm_le_weighted_of_gamma_gt_neg_three_halves` and `JFAKernel.exists_symmetricPairing_regularized_le_weighted` | Two weighted terms on the Schwartz core. Cor. 3.5 uses the regularized kinetic power |
| Prop. 3.13 and Cor. 3.15 | `Trilinear/WeightCommutator.lean` | Cutoff identities, angular limit on the Schwartz core, and weight geometry proved. The norm inequalities remain open |

Import `VelocityEstimates` for the Phase 2 entry points. Theorem 1.1
uses the finite non-isotropic form domain in the hard range. The soft-range
version applies to all square-integrable inputs.

## Before item 5 (review note, 2026-12-04)

Do changes 1 and 2 before building the dissipation space (ROADMAP Phase 1 placement note and
lesson 12); item 5 itself is specified in 3.

1. **Done 2026-12-04 18:41 (moved by the reviewer): the four generic files are now in
   `KineticTheory/Boltzmann/PhaseSobolev/` (modules `PDEResLib.KineticTheory.Boltzmann.PhaseSobolev.*`;
   namespace unchanged); all JFA imports were rewritten and build.** Original instruction:
   **Move the generic construction to the framework layer.** The graph, its closedness, the
   identification with the weak-derivative class and the norm formula
   (`WeakDerivatives`, `WeightedComponents`, `WeightedGraph`, the generic part of `EnergySpace`)
   go to `KineticTheory/Boltzmann/PhaseSobolev/`, stated for `Vel dx × Vel dv` with a finite index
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
limit. Proposition 3.3 gives the full-range local bound on Schwartz inputs
with Gaussian-weighted Sobolev and supremum norms. The local weak statement
still needs the continuous extension with the input regularity supplied by
\(H^N_\ell\) and the local dissipation. Revisit the velocity regularization
required for the frozen solver's \(V\hookrightarrow W\) inclusion before
Phase 5.

## Open hypotheses

The Phase 1 estimates use the declared paper kernel and Sobolev domains.
The C1.5 statements await approval before Phase 5. The theorem and velocity
audits track the remaining analytic results.

## Phase 3 review (2026-12-04)

The `Trilinear/` directory passed the review's 6,000-line reporting
threshold, including the earlier Theorem 1.2 development. See the
[log](LOG.md) for the line count and proof decisions. Phase 3 is open.

- Prove the weighted commutator estimates in Proposition 3.13 and
  Corollary 3.15. The cutoff decomposition leaves the norm estimates for
  the gain integral, including the Gaussian redistribution and the
  cancellation remainder. The local contribution must retain the two
  alternative input norms in Corollary 3.15 down to \(\gamma>-3\).
- Prove continuity and trilinearity of `collisionForm` on the evolution
  domains. The global statement establishes a common Schwartz-approximation
  limit and its bound. For the local range, the approximation must also
  converge in the Gaussian-localized input norms supplied by Proposition 3.3.
- Extend the two-weight bounds from the Schwartz core and give the remaining
  real-norm estimates on the Phase 1 spaces for use in Phase 4.

## Review note 2026-12-04 23:25 (corrected 23:35)

Phase 3 budget: count only the lines new in Phase 3 (2,791 in ten files, per the LOG), not the
earlier Theorem 1.2 files in `Trilinear/`. That is 0.7× the 4k upper budget, so continue; the
stop-and-report line is 6k new lines. Heartbeats: see the updated rule in ROADMAP §2: no raises; if a
declaration cannot get under the default, report it in `LOG.md` before raising. The four raises
(`LocalInputEnergy` 177 and 435, `RegularKineticEstimate` 121, `LocalSegmentMoment` 208) must be
removed or reported.

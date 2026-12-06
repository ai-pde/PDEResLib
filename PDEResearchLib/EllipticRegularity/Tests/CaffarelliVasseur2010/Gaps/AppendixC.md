# Gap log: Appendix C (existence with the energy inequalities)

## Outcome

`appendixC` was **false as first stated** (`ContDiff ℝ ⊤` tests, missing `Measurable θ₀`); proved in Lean in a since-deleted `AppCStatement.lean`; both defects are now fixed in the statements
(`AppC.appendixC_statement_false`, `N ≥ 2`, axioms `propext`, `Classical.choice`, `Quot.sound`).
The `sorry` in `AppendixC.lean` is left, per protocol.

| Defect | Evidence | Fix |
|---|---|---|
| `θ 0 = θ₀` plus `Measurable (uncurry θ)` force `θ₀` to be Borel; only `MemLp θ₀ 2` is assumed | `AppC.measurable_of_init`, `AppC.exists_memLp_not_measurable`, `AppC.appendixC_statement_false` | add `Measurable θ₀` |
| `ContDiff ℝ ⊤` is `C^ω`, so compactly supported tests are `0`: the divergence-free hypothesis and the weak formulation in `IsWeakSolution` are vacuous (this also affects `AppendixB`, which assumes `IsWeakSolution`) | `AppC.eq_zero_of_contDiff_top`, `AppC.divFree_hyp_vacuous`, `AppC.isWeakSolution_iff` | `ContDiff ℝ ∞` in `Equation.lean`, `AppendixC.lean` |
| a.e.-`t₁` global `LevelSetEnergy` needs tightness of the approximations; with `v ∈ L²_loc` of arbitrary growth, mass can go to infinity in finite time and come back (finite-time escape of div-free flows, e.g. `v = ∇^⊥(x₂ e^{x₁})`) | no proof known (risk, not a counterexample) | add `v ∈ L²((0,T) × ℝᴺ)` for all `T` (true for QG) |

## Generic results proved here (core-gap candidates)

| Lean name | Statement | Why generic | Lines |
|---|---|---|---|
| `AppC.eq_zero_of_contDiff_top` | `ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ → φ = 0` on `ℝ × ℝᴺ` | identity theorem; a lint for statements | 5 |
| `AppC.exists_null_not_measurableSet` | `N ≥ 2`: there is a non-Borel Lebesgue-null `A ⊆ ℝᴺ` | cardinality (`2^𝔠` subsets of a hyperplane vs `𝔠` Borel sets) | 40 |
| `AppC.exists_memLp_not_measurable` | there is `θ₀ ∈ L²(ℝᴺ)` that is not Borel measurable | counterexample source for "`MemLp` vs `Measurable`" statements | 8 |

## Generic pieces needed for the corrected statement (not in the core)

Route (b'): on `ℝᴺ`, Galerkin in `H¹(ℝᴺ)` with artificial viscosity `εΔ`. Details are in the docstring of
`AppendixC.lean`. Rough sizes are guesses.

1. **Real Hilbert space `H¹(ℝᴺ)` with the Gelfand triple `H¹ ⊂ L²`** (and `H^{1/2}`). Toolkit has
   `W^{s,2}` as a Banach space (norm `‖u‖₂ + [u]`) and a complex Fourier `Hˢ`, but no inner-product
   `H¹(ℝᴺ; ℝ)`. Needed to call `AbstractGalerkin.exists_weakSolution`. ~200 lines.
2. **Density of `C_c^∞` divergence-free fields in div-free `L²_loc`**, using the Poincaré homotopy
   potential `A_{ij} = ∫₀¹ s^{N−1}(x_i v_j(sx) − x_j v_i(sx)) ds` and `w = div(χ A)`. ~400 lines.
3. **`u' ∈ L²(0,T;V')` for abstract weak solutions**, and the **Lions–Magenes chain rule for
   convex truncations**: `t ↦ ∫ρ ψ(u(t))` is absolutely continuous with derivative `⟨u', ρψ'(u)⟩`,
   for `ψ(s) = (s − λ)₊²`. The core needs this for any truncated energy (De Giorgi) inequality of a
   weak solution. ~400 lines.
4. **Stroock–Varopoulos / Córdoba–Córdoba in Gagliardo form**: the pointwise inequality
   `(a−b)((a−λ)₊−(b−λ)₊) ≥ ((a−λ)₊−(b−λ)₊)²`, and `⟨Λu, (u−λ)₊⟩ ≥ c [(u−λ)₊]²_{Ḣ^{1/2}}` (needs the
   polarized `seminorm_two_sq_eq` of `Toolkit/Sobolev/Fractional/L2`). Already listed as a gap in
   the README (Córdoba–Córdoba). ~150 lines.
5. **Dirichlet-to-Neumann tested with `H¹` truncations of the extension** (`η²(θ* − k)₊`).
   Toolkit's `integral_inner_gradient_poissonExtension` covers `C¹_c` tests only; its docstring itself
   lists the truncation case as untreated. ~300 lines.
6. **Strong compactness (Aubin–Lions–Simon or Kolmogorov–Riesz in space-time) on `ℝᴺ`, local**,
   with `∂ₜu` bounded in `L¹(H^{−s}_loc)`, and **weak-`L²` convergence at every `t`** (Arzelà–Ascoli
   in the weak topology). `Galerkin/Abstract/Compactness` has only weak compactness in `L²(0,T;X)`.
   ~600 lines.
7. **Weak lower semicontinuity of convex integral functionals** `f ↦ ∫ρ (f − k)₊²` on `L²`
   (Legendre or Mazur). ~80 lines.
8. **Tightness for linear drift–diffusion with `v ∈ L²(L²)`**: split `θ₀ = θ₀^M + r` by linearity,
   use the maximum principle for `θ^M`, and a weighted energy with `1 − χ_R²`; the commutator of `Λ`
   with a cutoff is `O(R^{−1/2})`. ~300 lines.
9. Paper-specific: assembling the limit passage for `LocalEnergyDrift`. This needs `θ_n* → θ*`
   with gradients pointwise in `z > 0` (from weak `L²` convergence and the Poisson kernel), and the
   uniform `L^∞` bound from `theorem1`. ~500 lines.

## Reuse assessment

* `Galerkin/Abstract`: `exists_weakSolution` (all of step 2 once item 1 exists), `exists_basis`,
  `exists_weak_subseq_L2`. Not reusable as is: `IsWeakSolution` gives no `u'`, so there is no
  chain rule (item 3), and `Parabolic/*` assumes a bounded form. That is fine here because the
  mollified drift is bounded, but it fails for the paper's `L²` drift directly.
* `Toolkit/Sobolev/Fractional`: `poissonExtension`, energy identity, trace inequality, DtN
  (`C¹_c` tests), `seminorm_le_liminf` (Fatou for the Gagliardo seminorm: the dissipation term in
  the limit), `poissonExtension_le_of_ae_le` (maximum principle: bounds on `θ*` for the `cut` term).
* The paper's bounded-domain route (a) would also need spectral theory of the Dirichlet Laplacian
  on balls and the convergence of the spectral `(−Δ_{B_M})^{1/2}` to `Λ`. Neither is in the core,
  hence route (b').

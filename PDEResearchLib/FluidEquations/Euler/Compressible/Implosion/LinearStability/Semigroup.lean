import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.Generation
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.Estimates
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.GenEigen
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.FarField

/-!
# Semigroup estimates of the limiting operator `L_E` (BCGJVY §4.3)

* **Generation** (Proposition 4.7, first part; [23, §3.4]): the closure in `X^{2k}_{ℂ,η}` of
  `L_E` on radial test fields generates a `C₀`-semigroup `e^{sL_E}`, which preserves the real
  space `X^{2k}_η`
  (`exists_c0Semigroup_LE`). This is the hyperbolic well-posedness in the paper's weighted space.
* **Proposition 4.7** (`semigroup_estimates`): given generation and a bounded `K` with the
  dissipativity (4.18) of `L_E − K` on radial test fields, `D_k = L_E − K` generates `e^{sD_k}` with
  `‖e^{sD_k}‖ ≤ e^{−λ_η s}`, `‖e^{sL_E}‖ ≤ e^{C_k s}`, and `{Re z > −λ_η} ⊂ ρ(D_k)` (4.25), (4.26).
  **Proved** from the Toolkit (bounded perturbation, Lumer–Phillips bound, resolvent bridge).
* **Hyperbolic decomposition** (§4.3.3, (4.28)–(4.31a), `hyperbolic_decomposition`): for
  `λ_s < λ_η`, a finite-rank projection `Q` commuting with `e^{sL_E}`, with `‖e^{sL_E}f‖ ≤
  C e^{−λ_s s}‖f‖` on `ker Q`, and finitely many spectral values (all eigenvalues) with
  `Re z > −λ_s`. **Proved** from Proposition 4.7, compactness of `K` (Prop. 4.6 (b)) and
  `C0Semigroup.exists_stable_splitting` ([35, IV Cor. 2.11] in the paper).
* **Generation** `exists_c0Semigroup_LE`: **proved** by Lumer–Phillips from the quasi-dissipativity
  `re_xInner_LE_le` (from (4.15), (4.16), for every `ϖ > 0`) and the range condition
  `range_closure_LE` (**proved** in `RangeLE.lean` modulo one isolated K5 helper, see below). The
  reality `c0Semigroup_LE_real` is **proved** (the conjugation `J = cjX` of `X^n_{ℂ,η}` commutes
  with `L̄_E`; `J e^{sL_E} J` is a `C₀`-semigroup with the same generator, `antiConj_commute`;
  `X^n_η` is the fixed space of `J`).
* `TD_real`: **proved** (variation of constants in the quotient by `X^{2k}_η` and Grönwall,
  `perturbation_preserves`).
* (4.31b) `unstable_backward`: **proved** (Gelfand's formula on `ran Q` for `(e^{L_E}|_{ran Q})⁻¹`,
  whose eigenvalues are `e^{−z}`, `z` eigenvalues of `L_E` on `ran Q`).
* (4.33) `unstable_smooth`: **proved** from the corrected Lemma 4.8 `chain_mem_range` (abstract:
  splittings `Splitting` at a common rate on `X ⊃ ι(Y)`, projection `piZ` onto the generalized
  eigenspace at `z`, `unstable_backward`), the consistency of `e^{sL_E}` across the spaces
  (`incl_generator`, `intertwine_of_generator`), Proposition 4.6 at the levels `2k` and
  `2 max(k, n)` and the hyperbolic decomposition.
* Proposition 4.9 `far_field_decay`: **proved**, from finite speed of propagation
  `LE_finite_propagation` (**proved**: localized energy `‖θ e^{sL_E}W₀‖²_{L²}` with a radial cutoff
  `θ` nonincreasing beyond the sonic point, where all characteristic speeds are outgoing,
  Grönwall on the orbit, and the characterization of `supportedOut` by local vanishing; see
  `FiniteSpeedLE.lean`), with `K` the finite-rank operator of the Ehrling construction (which
  vanishes on fields supported outside `B(0, 4R_η)`) and variation of constants
  (`norm_le_of_perturbation_vanishes`).

## Remaining `sorry`

None in this file. `range_closure_LE` is proved from `RangeLE.lean`: closability and the closed
range of `λ − Ā` for a densely defined quasi-dissipative operator (`exists_closure_smul_sub_eq`),
the embedding `H^{2k}_{⟨X⟩^{η+4k}} ⊂ X^{2k}_η` (`exists_xNormSq_le_hkNormSq`), and the density of
`(λ − L_E)(radial test fields)` (`denseRange_smul_sub_LE`), which rests on the isolated helper
`exists_radial_resolvent_approx` (proved: K5's resolvent in `H^{2k}_{⟨X⟩^{η+4k}}` and the Haar
rotation average over `O(3)` of `Radialize/`).

## Lemma 4.8

The abstract Lemma 4.8 ([23, Lemma 3.9]) is **false as stated**: take
`X_i = closed span{e_n : n ≥ i}`
in `ℓ²`, `A = −2 Id + 2P` (`P` the orthogonal projection on `e₁`), `i₀ = 1`, `λ = 1`, and for
`i ≥ 1`: `D_i = −2 Id` on `X_i`, `K₁ = 2P : X₀ → X₁`, `K_i = 0` (`i ≥ 2`). All hypotheses hold
(`A = D_i + K_i` on `X_i`, `{Re z > −1} ⊂ ρ(D_i)`), `(0 − A)e₁ = 0`, `e₁ ∈ X₁`, but `e₁ ∉ X₂`. A
correct version needs `X_{i+1}` dense in `X_i` and consistency of `A` across the `X_i` (then the
Riesz projections of `A` on `X_i` and `X_{i+1}` agree on `X_{i+1}`, and a finite-dimensional range
with a dense subset in `X_{i+1}` lies in `X_{i+1}`). This corrected form is `chain_mem_range`;
its consequence for `L_E` is `unstable_smooth`.
-/

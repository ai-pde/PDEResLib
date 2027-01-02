import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# Multiplication by a smooth function on the bundled Sobolev spaces

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` open, `F` a real Banach space and `1 ≤ p ≤ ∞`. For `ψ ∈ C^k(Ω)` with
`‖D^i ψ x‖ ≤ M` on `Ω` for `i ≤ k`, multiplication by `ψ` is a bounded operator on the Sobolev
space `W^{k,p}(Ω; F)` (`Sobolev/Basic/Space.lean`), by the Leibniz rule
(`Sobolev/Calculus/Leibniz/Leibniz.lean`).

## Main definitions

* `PDEResLib.WkpSpace.smulCLM μ Ω p k F hψ hM`: `u ↦ ψ • u` as a continuous linear map
  `W^{k,p}(Ω; F) →L[ℝ] W^{k,p}(Ω; F)`.

## Main results

* `PDEResLib.WkpSpace.coeFn_smulCLM`: `smulCLM … u = ψ • u` a.e. on `Ω`.
* `PDEResLib.WkpSpace.norm_smulCLM_apply_le`, `PDEResLib.WkpSpace.norm_smulCLM_le`:
  `‖ψ • u‖_{W^{k,p}} ≤ C(k, n) max(M, 0) ‖u‖_{W^{k,p}}` with
  `C(k, n) = Σ_{j ≤ k} 2^j √(n^j)`, `n = dim E`. The factor `2^j` counts the terms of the
  Leibniz formula and `√(n^j)` compares the operator norm with the Frobenius norm used by the
  bundled spaces.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ContDiff ENNReal NNReal Finset

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ψ : E → ℝ} {M : ℝ}

namespace WkpSpace

variable (μ Ω p k F) in
/-- Multiplication by `ψ ∈ C^k(Ω)` with bounded derivatives on `W^{k,p}(Ω; F)`, as a linear map.
See `WkpSpace.smulCLM` for the continuous linear map. -/
def smulₗ (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    WkpSpace μ Ω p k F →ₗ[ℝ] WkpSpace μ Ω p k F where
  toFun u := ofMemWkp (u.memWkp.contDiffOn_smul hψ hM)
  map_add' u v := ofMemWkp_eq_add _ _ _ ((Lp.coeFn_add u.toLp v.toLp).mono fun x hx ↦
    (congrArg (ψ x • ·) hx).trans (smul_add _ _ _))
  map_smul' c u := ofMemWkp_eq_smul _ _ ((Lp.coeFn_smul c u.toLp).mono fun x hx ↦
    (congrArg (ψ x • ·) hx).trans (smul_comm _ _ _))

/-- `smulₗ` is multiplication by `ψ`, a.e. on `Ω`. -/
theorem coeFn_smulₗ (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    (smulₗ μ Ω p k F hψ hM u : E → F) =ᵐ[μ.restrict Ω] fun x ↦ ψ x • u x :=
  coeFn_ofMemWkp (u.memWkp.contDiffOn_smul hψ hM)

omit [BorelSpace E] [CompleteSpace F] in
/-- The `Lᵖ` norm of a multilinear map `D` of order `j`, measured pointwise in the norm of
`FrobeniusMultilinear E F j`, if `‖D‖_{Lᵖ(ν)} ≤ M Σ_{s ⊆ {1, …, j}} A` for the operator norm. -/
theorem norm_le_mul_of_eLpNorm_le_sum {G : Type*} [NormedAddCommGroup G] {ν : Measure E} {j : ℕ}
    {D : E → E [×j]→L[ℝ] F} (hD : MemLp D p ν) {g : Lp (FrobeniusMultilinear E F j) p ν}
    (hg : g =ᵐ[ν] fun x ↦ FrobeniusMultilinear.toFrobenius (D x)) {u : G}
    (h : eLpNorm D p ν ≤ ENNReal.ofReal M * ∑ _s : Finset (Fin j), ‖u‖ₑ) :
    ‖g‖ ≤ 2 ^ j * √((finrank ℝ E : ℝ) ^ j) * max M 0 * ‖u‖ := by
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine (norm_le_sqrt_finrank_pow_mul_of_ae_eq hD hg).trans ((mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (by finiteness) h) (Real.sqrt_nonneg _)).trans_eq ?_)
  simp [ENNReal.toReal_ofReal']
  ring

variable [Fact (1 ≤ p)]

/-- The Leibniz estimate for one weak differential, in the norm of the bundled space:
`‖D^j (ψ • u)‖ ≤ 2^j √(n^j) max(M, 0) ‖u‖`. -/
private theorem norm_derivLp_smulₗ_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) {j : ℕ}
    (hj : j ≤ k) :
    ‖derivLp j hj (smulₗ μ Ω p k F hψ hM u)‖ ≤
      2 ^ j * √((finrank ℝ E : ℝ) ^ j) * max M 0 * ‖u‖ := by
  refine norm_le_mul_of_eLpNorm_le_sum ((smulₗ μ Ω p k F hψ hM u).memWkp.memLp_weakIteratedFDeriv
    hj) (coeFn_derivLp j hj _) ?_
  rw [eLpNorm_congr_ae (weakIteratedFDeriv_congr_ae (coeFn_smulₗ hψ hM u))]
  refine (u.memWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le Fact.out hψ hM hj).trans ?_
  gcongr with s
  exact u.eLpNorm_weakIteratedFDeriv_le_enorm
    (((Finset.card_le_univ sᶜ).trans_eq (Fintype.card_fin j)).trans hj)

/-- **The norm of a smooth multiplier**: `‖ψ • u‖_{W^{k,p}} ≤ C(k, n) max(M, 0) ‖u‖_{W^{k,p}}`,
`C(k, n) = Σ_{j ≤ k} 2^j √(n^j)`, `n = dim E`. -/
private theorem norm_smulₗ_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    ‖smulₗ μ Ω p k F hψ hM u‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 * ‖u‖ := by
  refine (PiLp.norm_le_sum_norm _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun j _ ↦ norm_derivLp_smulₗ_le hψ hM u (Nat.lt_succ_iff.1 j.isLt)

variable (μ Ω p k F) in
/-- **Multiplication by a smooth function** `ψ ∈ C^k(Ω)` with `‖D^i ψ‖ ≤ M` on `Ω` (`i ≤ k`), as a
continuous linear map `W^{k,p}(Ω; F) →L[ℝ] W^{k,p}(Ω; F)`. -/
def smulCLM (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    WkpSpace μ Ω p k F →L[ℝ] WkpSpace μ Ω p k F :=
  (smulₗ μ Ω p k F hψ hM).mkContinuous _ (norm_smulₗ_le hψ hM)

/-- `smulCLM` is multiplication by `ψ`, a.e. on `Ω`. -/
theorem coeFn_smulCLM (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    (smulCLM μ Ω p k F hψ hM u : E → F) =ᵐ[μ.restrict Ω] fun x ↦ ψ x • u x :=
  coeFn_smulₗ hψ hM u

/-- **The Leibniz estimate in `W^{k,p}`**:
`‖ψ • u‖_{W^{k,p}} ≤ C(k, n) max(M, 0) ‖u‖_{W^{k,p}}`, `C(k, n) = Σ_{j ≤ k} 2^j √(n^j)`,
`n = dim E`. -/
theorem norm_smulCLM_apply_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WkpSpace μ Ω p k F) :
    ‖smulCLM μ Ω p k F hψ hM u‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 * ‖u‖ :=
  norm_smulₗ_le hψ hM u

/-- The operator norm of `smulCLM`: `‖u ↦ ψ • u‖ ≤ C(k, n) max(M, 0)`. -/
theorem norm_smulCLM_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    ‖smulCLM μ Ω p k F hψ hM‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_smulₗ_le hψ hM)

end WkpSpace

end PDEResLib

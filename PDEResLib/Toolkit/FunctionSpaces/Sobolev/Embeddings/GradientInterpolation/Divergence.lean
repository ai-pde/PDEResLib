import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Lp

/-!
# Gradient interpolation in `Lᵖ` on `W₀^{1,p}(Ω)`, `p ≥ 2`, given the divergence of `|Du|^{p-2}∇u`

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ`, `Ω ⊆ E` open (no boundedness or regularity) and `2 ≤ p < ∞`. For `u ∈ W₀^{1,p}(Ω)`
such that the vector field `F = |Du|^{p-2} ∇u` has a weak divergence `g ∈ L^{p'}(Ω)`,
`p' = p/(p-1)`, with `|g| ≤ K |Du|^{p-2} |h|` for some `h ∈ Lᵖ(Ω)`,

  `∫_Ω |Du|^p ≤ K^{p/2} (∫_Ω |u|^p)^{1/2} (∫_Ω |h|^p)^{1/2}`.

For `u ∈ W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)` one expects `div F` to exist with
`|div F| ≤ (p - 1) n |Du|^{p-2} |D²u|` (chain rule for `z ↦ |z|^{p-2} z` applied to `Du`); this is
the input of `MemWkp.setIntegral_norm_weakFDeriv_rpow_le_of_divergence`, with `|D²u|` the Frobenius
norm. For `p = 2` the field is `∇u`, its divergence is `Δu`, and the inequality holds outright
(`MemWkp.setIntegral_norm_weakFDeriv_sq_le_finrank_mul`); on `W₀^{2,p}(Ω)` it holds outright for all
`p ≥ 2` (`MemWkpZero.eLpNorm_weakFDeriv_le`).

## Main results

* `PDEResLib.MemWkpZero.setIntegral_norm_weakFDeriv_rpow_le_of_divergence`: the inequality for
  `u ∈ W₀^{1,p}(Ω)`, given the weak divergence of `F` and the bound on it.
* `PDEResLib.MemWkp.setIntegral_norm_weakFDeriv_rpow_le_of_divergence`: the case
  `u ∈ W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)`, `h = |D²u|_F`, `K = (p - 1) n`.

## Implementation notes

* `∫ |Du|^p = ∫ Du(F) = -∫ u g` (integration by parts on `W₀^{1,p}(Ω)`,
  `MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg`), then the three-factor Hölder inequality with
  exponents `(p, p/(p-2), p)` (`integral_prod_rpow_le`) and the algebraic step
  `X ≤ C X^{(p-2)/p} ⇒ X^{1/p} ≤ C^{1/2}` (`rpow_one_div_le_of_le_mul_rpow`).
* The chain rule for the non-Lipschitz map `z ↦ |z|^{p-2} z` (`2 < p`) is not available, so the
  divergence of `F` is a hypothesis, stated for the given `u` only.
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace Distributions
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- `p` and `p' = p/(p-1)` are Hölder conjugate (`2 ≤ p < ∞`). -/
theorem holderConjugate_ofReal_div_sub_one {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hpt : p ≠ ⊤) :
    p.HolderConjugate (ENNReal.ofReal (p.toReal / (p.toReal - 1))) := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
  have hrc : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
    Real.HolderConjugate.conjExponent (by linarith)
  rw [ENNReal.holderConjugate_iff]
  have h := hrc.inv_add_inv_ennreal
  rwa [ENNReal.ofReal_toReal hpt] at h

omit [μ.IsAddHaarMeasure] in
/-- **Gradient interpolation on `W₀^{1,p}(Ω)`, `2 ≤ p < ∞`, given the divergence of the field
`F = |Du|^{p-2} ∇u`**: if `F` has a weak divergence `g ∈ L^{p'}(Ω)` (`∫_Ω Dφ(F) = -∫_Ω φ g` for
all test functions `φ`) with `|g| ≤ K |Du|^{p-2} |h|` a.e. on `Ω`, `h ∈ Lᵖ(Ω)`, then
`∫_Ω |Du|^p ≤ K^{p/2} (∫_Ω |u|^p)^{1/2} (∫_Ω |h|^p)^{1/2}`. -/
theorem MemWkpZero.setIntegral_norm_weakFDeriv_rpow_le_of_divergence [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hpt : p ≠ ⊤) {u : E → ℝ} (hu : MemWkpZero μ Ω p 1 u) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p.toReal / (p.toReal - 1))) (μ.restrict Ω))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) •
      (InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)) ∂μ = -∫ x in Ω, φ x * g x ∂μ)
    {h : E → ℝ} (hh : MemLp h p (μ.restrict Ω)) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᵐ x ∂μ.restrict Ω, |g x| ≤ K * (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) * |h x|)) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ p.toReal ∂μ ≤
      K ^ (p.toReal / 2) * (∫ x in Ω, |u x| ^ p.toReal ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x in Ω, |h x| ^ p.toReal ∂μ) ^ (1 / 2 : ℝ) := by
  set r := p.toReal with hr_def
  have hr : 2 ≤ r := by simpa using ENNReal.toReal_mono hpt hp2
  have hr0 : 0 < r := by linarith
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp2).ne'
  set q := ENNReal.ofReal (r / (r - 1))
  have : p.HolderConjugate q := holderConjugate_ofReal_div_sub_one hp2 hpt
  set ν := μ.restrict Ω
  set Du := weakFDeriv μ Ω u
  set G : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (Du x)
  set F : E → E := fun x ↦ ‖Du x‖ ^ (r - 2) • G x
  have huL : MemLp u p ν := hu.memWkp.memLp
  have hDu : MemLp Du p ν := hu.memWkp.memLp_weakFDeriv le_rfl
  have hGm : AEStronglyMeasurable G ν :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hDu.aestronglyMeasurable
  have hnG : ∀ x, ‖G x‖ = ‖Du x‖ := fun x ↦ LinearIsometryEquiv.norm_map _ _
  -- `F ∈ L^{p'}(Ω)`
  have hF : MemLp F q ν := by
    have hpow : MemLp (fun x ↦ ‖Du x‖ ^ (r - 1)) q ν := by
      refine (memLp_iff_eLpNorm_of_ne_zero
        (ENNReal.ofReal_pos.2 (div_pos hr0 (by linarith))).ne').2 ?_
      have e := eLpNorm_norm_rpow (μ := ν) (p := q) Du hDu.aestronglyMeasurable
        (show 0 < r - 1 by linarith)
      have hq : q * ENNReal.ofReal (r - 1) = p := by
        rw [← ENNReal.ofReal_mul (div_nonneg hr0.le (by linarith)),
          div_mul_cancel₀ _ (by linarith),
          hr_def, ENNReal.ofReal_toReal hpt]
      rw [show (fun x ↦ ‖Du x‖ ^ (r - 1)) = fun x ↦ ‖Du x‖ ^ (r - 1) from rfl]
      have e' : eLpNorm (fun x ↦ ‖Du x‖ ^ (r - 1)) q ν = eLpNorm Du p ν ^ (r - 1) := by
        rw [← hq]
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using e
      rw [e']
      exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hDu.eLpNorm_ne_top
    refine hpow.of_le ((Real.continuous_rpow_const (by linarith) |>.comp_aestronglyMeasurable
      hDu.aestronglyMeasurable.norm).smul hGm) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, hnG, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases (norm_nonneg (Du x)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact Real.rpow_nonneg le_rfl _
    · rw [← Real.rpow_add_one h0.ne']; ring_nf; rfl
  -- `∫ |Du|^p = -∫ u g`
  have hibp := hu.setIntegral_weakFDeriv_apply_eq_neg hF hg hdiv
  have hDF : ∀ x, Du x (F x) = ‖Du x‖ ^ r := fun x ↦ by
    simp only [F, G, map_smul, smul_eq_mul]
    have : Du x ((InnerProductSpace.toDual ℝ E).symm (Du x)) = ‖Du x‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
        LinearIsometryEquiv.norm_map]
    rw [this]
    rcases (norm_nonneg (Du x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hr0.ne']; simp
    · rw [← Real.rpow_natCast, ← Real.rpow_add h0]; norm_num
  set X := ∫ x in Ω, ‖Du x‖ ^ r ∂μ
  set A := ∫ x in Ω, |u x| ^ r ∂μ
  set B := ∫ x in Ω, |h x| ^ r ∂μ
  have hX : X = -∫ x in Ω, u x * g x ∂μ := by
    rw [← hibp]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hDF x).symm)
  -- integrability of the three powers and of the Hölder product
  have hi1 : Integrable (fun x ↦ |u x| ^ r) ν := by
    simpa [Real.norm_eq_abs] using huL.integrable_norm_rpow hp0 hpt
  have hi2 : Integrable (fun x ↦ ‖Du x‖ ^ r) ν := hDu.integrable_norm_rpow hp0 hpt
  have hi3 : Integrable (fun x ↦ |h x| ^ r) ν := by
    simpa [Real.norm_eq_abs] using hh.integrable_norm_rpow hp0 hpt
  have e : ∀ x, (|u x| ^ r) ^ (1 / r) * (‖Du x‖ ^ r) ^ ((r - 2) / r) * (|h x| ^ r) ^ (1 / r) =
      |u x| * (‖Du x‖ ^ (r - 2) * |h x|) := fun x ↦ by
    have h2 : r * ((r - 2) / r) = r - 2 := by field_simp
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg (Du x)), h2, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hr0.ne', Real.rpow_one]
    ring
  have hprod : Integrable (fun x ↦ |u x| * (‖Du x‖ ^ (r - 2) * |h x|)) ν := by
    refine Integrable.mono' (((hi1.const_mul (1 / r)).add (hi2.const_mul ((r - 2) / r))).add
      (hi3.const_mul (1 / r))) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (huL.aestronglyMeasurable.norm.mul
        ((hDu.aestronglyMeasurable.norm.aemeasurable.pow_const (r - 2)).aestronglyMeasurable.mul
        hh.aestronglyMeasurable.norm)).congr (Eventually.of_forall fun x ↦ by
        simp [Real.norm_eq_abs])
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← e]
      exact Real.geom_mean_le_arith_mean3_weighted (by positivity) (by
        have : (0 : ℝ) ≤ r - 2 := by linarith
        positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by field_simp; ring)
  -- the main chain
  have hH := integral_prod_rpow_le (μ := ν) (Finset.univ : Finset (Fin 3))
    (f := ![fun x ↦ |u x| ^ r, fun x ↦ ‖Du x‖ ^ r, fun x ↦ |h x| ^ r])
    (fun i _ x ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> positivity)
    (fun i _ ↦ by fin_cases i <;> simp [hi1, hi2, hi3])
    (a := ![1 / r, (r - 2) / r, 1 / r]) (by simp [Fin.sum_univ_three]; field_simp; ring)
    (fun i _ ↦ by
      fin_cases i <;> simp only [one_div, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        inv_nonneg, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
      · positivity
      · have : (0 : ℝ) ≤ r - 2 := by linarith
        positivity
      · positivity)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hH
  simp_rw [e] at hH
  have hmain : X ≤ (K * A ^ (1 / r) * B ^ (1 / r)) * X ^ ((r - 2) / r) := by
    have hug : Integrable (fun x ↦ u x * g x) ν := by
      have := MemLp.fun_mul (p := p) (q := q) (r := 1) huL hg
      exact memLp_one_iff_integrable.1 this
    calc X = -∫ x in Ω, u x * g x ∂μ := hX
      _ ≤ ∫ x in Ω, |u x| * |g x| ∂μ := by
          rw [← integral_neg]
          refine integral_mono hug.neg (hug.norm.congr (Eventually.of_forall fun x ↦ by
            simp)) fun x ↦ ?_
          have := neg_abs_le (u x * g x)
          rw [abs_mul] at this
          simp only
          linarith
      _ ≤ ∫ x in Ω, K * (|u x| * (‖Du x‖ ^ (r - 2) * |h x|)) ∂μ := by
          refine integral_mono_ae (hug.norm.congr (Eventually.of_forall fun x ↦ by
            simp)) (hprod.const_mul K) ?_
          filter_upwards [hbound] with x hx
          calc |u x| * |g x| ≤ |u x| * (K * (‖Du x‖ ^ (r - 2) * |h x|)) :=
                mul_le_mul_of_nonneg_left hx (abs_nonneg _)
            _ = K * (|u x| * (‖Du x‖ ^ (r - 2) * |h x|)) := by ring
      _ = K * ∫ x in Ω, |u x| * (‖Du x‖ ^ (r - 2) * |h x|) ∂μ := integral_const_mul _ _
      _ ≤ K * (A ^ (1 / r) * X ^ ((r - 2) / r) * B ^ (1 / r)) :=
          mul_le_mul_of_nonneg_left hH hK
      _ = (K * A ^ (1 / r) * B ^ (1 / r)) * X ^ ((r - 2) / r) := by ring
  have hX0 : 0 ≤ X := integral_nonneg fun x ↦ by positivity
  have hA : 0 ≤ A := integral_nonneg fun x ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun x ↦ by positivity
  have h1 := rpow_one_div_le_of_le_mul_rpow hr hX0 (by positivity) hmain
  calc X = (X ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul hX0, one_div_mul_cancel hr0.ne', Real.rpow_one]
    _ ≤ ((K * A ^ (1 / r) * B ^ (1 / r)) ^ (1 / 2 : ℝ)) ^ r :=
        Real.rpow_le_rpow (by positivity) h1 hr0.le
    _ = K ^ (r / 2) * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hK (by positivity), ← Real.rpow_mul hA, ← Real.rpow_mul hB]
        have e1 : 1 / r * (1 / 2 * r) = 1 / 2 := by field_simp
        have e2 : (1 / 2 : ℝ) * r = r / 2 := by ring
        rw [e1, e2]

/-- **Gradient interpolation in `W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)`, `2 ≤ p < ∞`**, given the chain-rule
input for `F = |Du|^{p-2} ∇u`: if `F` has a weak divergence `g ∈ L^{p'}(Ω)` with
`|g| ≤ (p - 1) n |Du|^{p-2} |D²u|` a.e. (`|D²u|` the Frobenius norm, `n = dim E`), then
`∫_Ω |Du|^p ≤ ((p - 1) n)^{p/2} (∫_Ω |u|^p)^{1/2} (∫_Ω |D²u|^p)^{1/2}`. -/
theorem MemWkp.setIntegral_norm_weakFDeriv_rpow_le_of_divergence {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hpt : p ≠ ⊤) {u : E → ℝ} (hu : MemWkp μ Ω p 2 u) (hu0 : MemWkpZero μ Ω p 1 u) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p.toReal / (p.toReal - 1))) (μ.restrict Ω))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) •
      (InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)) ∂μ = -∫ x in Ω, φ x * g x ∂μ)
    (hbound : ∀ᵐ x ∂μ.restrict Ω, |g x| ≤ (p.toReal - 1) * finrank ℝ E *
      (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) *
        ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 2 u x)‖)) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ p.toReal ∂μ ≤
      ((p.toReal - 1) * finrank ℝ E) ^ (p.toReal / 2) *
        (∫ x in Ω, |u x| ^ p.toReal ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x in Ω, ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 2 u x)‖ ^ p.toReal
          ∂μ) ^ (1 / 2 : ℝ) := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
  have hh : MemLp (fun x ↦ ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 2 u x)‖)
      p (μ.restrict Ω) :=
    (((FrobeniusMultilinear.continuousLinearEquiv E ℝ 2).symm :
      (E [×2]→L[ℝ] ℝ) →L[ℝ] FrobeniusMultilinear E ℝ 2).comp_memLp'
        (hu.memLp_weakIteratedFDeriv le_rfl)).norm
  have := hu0.setIntegral_norm_weakFDeriv_rpow_le_of_divergence hp2 hpt hg hdiv hh
    (K := (p.toReal - 1) * finrank ℝ E) (by have : (0 : ℝ) ≤ p.toReal - 1 := by linarith
                                            positivity)
    (hbound.mono fun x hx ↦ by rwa [abs_norm])
  simpa only [abs_norm] using this

end PDEResLib

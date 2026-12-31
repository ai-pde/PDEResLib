import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Plane
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

/-!
# Gradient interpolation in `Lᵖ`

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ`. For `φ ∈ C²_c(E)` and `r ≥ 2` (Evans, Chapter 5, Problem 10):

* `∫ |Dφ|^r ≤ (n + r - 2) ∫ |φ| |Dφ|^{r-2} |D²φ|`;
* (a) `‖Dφ‖_{Lʳ} ≤ (n + r - 2)^{1/2} ‖φ‖_{Lʳ}^{1/2} ‖D²φ‖_{Lʳ}^{1/2}`;
* (b) `‖Dφ‖_{L^{2p}} ≤ (n + 2p - 2)^{1/2} ‖φ‖_{L^∞}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}` for `1 ≤ p`,

with `Dφ`, `D²φ` measured pointwise in the operator norm (at most the Frobenius norm). By density,
(a) holds on `W₀^{2,p}(Ω)` for every open `Ω` and `2 ≤ p < ∞`.

## Main results

* `PDEResLib.integral_prod_rpow_le`: the generalized Hölder inequality
  `∫ ∏ᵢ fᵢ^{aᵢ} ≤ ∏ᵢ (∫ fᵢ)^{aᵢ}` for real functions (from Mathlib's
  `ENNReal.lintegral_prod_norm_pow_le`).
* `PDEResLib.integral_norm_fderiv_rpow_le`: the integration-by-parts inequality.
* `PDEResLib.rpow_one_div_le_of_le_mul_rpow`: `X ≤ C X^{(r-2)/r} ⇒ X^{1/r} ≤ C^{1/2}`.
* `PDEResLib.rpow_integral_norm_fderiv_rpow_le`, `PDEResLib.eLpNorm_fderiv_le`: (a).
* `PDEResLib.rpow_integral_norm_fderiv_rpow_le_eLpNorm_top`: (b).
* `PDEResLib.MemWkpZero.eLpNorm_weakFDeriv_le`: (a) on `W₀^{2,p}(Ω)`.

## Implementation notes

* The field `|Dφ|^{r-2} ∇φ` is not `C¹` for `2 < r < 4`; it is regularized with the weight
  `w_ε = (|Dφ|² + ε²)^s`, `s = (r - 2)/2`. Integration by parts along an orthonormal basis gives
  `∫ w_ε |Dφ|² = -∫ φ (Dw_ε(∇φ) + w_ε Δφ)`, and `|Dw_ε(∇φ)| ≤ 2s w_ε |D²φ|`,
  `|Δφ| ≤ n |D²φ|`. The left side dominates `∫ |Dφ|^r`; the right side converges as `ε → 0` by
  dominated convergence.
* Hölder's inequality with exponents `(r, r/(r-2), r)`, resp. `(p/(p-1), p)`, and the algebraic
  step `X ≤ C X^{(r-2)/r} ⇒ X^{1/r} ≤ C^{1/2}` finish (a) and (b).
* On `W₀^{2,p}(Ω)`, (a) for the approximating test functions passes to the limit; the right-hand
  side is monotone in the norms, so only one-sided triangle inequalities are needed.
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace Distributions
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Hölder's inequality for products of powers -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- **Generalized Hölder inequality** for nonnegative real integrable functions:
`∫ ∏ᵢ fᵢ^{pᵢ} ≤ ∏ᵢ (∫ fᵢ)^{pᵢ}` for exponents `pᵢ ≥ 0` with `∑ pᵢ = 1`. -/
theorem integral_prod_rpow_le {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hfi : ∀ i ∈ s, Integrable (f i) μ) {a : ι → ℝ}
    (ha : ∑ i ∈ s, a i = 1) (ha0 : ∀ i ∈ s, 0 ≤ a i) :
    ∫ x, ∏ i ∈ s, f i x ^ a i ∂μ ≤ ∏ i ∈ s, (∫ x, f i x ∂μ) ^ a i := by
  have hnn : ∀ x, 0 ≤ ∏ i ∈ s, f i x ^ a i := fun x ↦
    Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf0 i hi x) _
  have hm : AEMeasurable (fun x ↦ ∏ i ∈ s, f i x ^ a i) μ :=
    Finset.aemeasurable_fun_prod _ fun i hi ↦ (hfi i hi).1.aemeasurable.pow_const _
  have hofReal : ∀ x, ENNReal.ofReal (∏ i ∈ s, f i x ^ a i) =
      ∏ i ∈ s, ENNReal.ofReal (f i x) ^ a i := fun x ↦ by
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi ↦ Real.rpow_nonneg (hf0 i hi x) _]
    exact Finset.prod_congr rfl fun i hi ↦ (ENNReal.ofReal_rpow_of_nonneg (hf0 i hi x)
      (ha0 i hi)).symm
  have hL := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
    (f := fun i x ↦ ENNReal.ofReal (f i x))
    (fun i hi ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hfi i hi).1.aemeasurable) ha ha0
  have hI : ∀ i ∈ s, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ = ENNReal.ofReal (∫ x, f i x ∂μ) :=
    fun i hi ↦ (ofReal_integral_eq_lintegral_ofReal (hfi i hi)
      (Eventually.of_forall (hf0 i hi))).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable]
  simp_rw [hofReal]
  refine (ENNReal.toReal_mono ?_ hL).trans (le_of_eq ?_)
  · exact ENNReal.prod_ne_top fun i hi ↦ by
      rw [hI i hi]; exact ENNReal.rpow_ne_top_of_nonneg (ha0 i hi) ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hI i hi, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg (hf0 i hi))]

/-! ### The integration-by-parts inequality for `C²_c` functions -/

/-- `a^r = (a²)^{(r-2)/2} a²` for `a ≥ 0`, `r ≠ 0`. -/
private theorem rpow_eq_sq_rpow_mul_sq {a r : ℝ} (ha : 0 ≤ a) (hr : r ≠ 0) :
    a ^ r = (a ^ 2) ^ ((r - 2) / 2) * a ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [Real.zero_rpow hr]
  rw [← Real.rpow_two, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
  congr 1; ring

/-- **The integration-by-parts inequality** (Evans, Chapter 5, Problem 10): for `φ ∈ C²_c(E)`,
`n = dim E` and `r ≥ 2`, `∫ |Dφ|^r ≤ (n + r - 2) ∫ |φ| |Dφ|^{r-2} |D²φ|`, with `Dφ`, `D²φ`
measured pointwise in the operator norm. -/
theorem integral_norm_fderiv_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {r : ℝ} (hr : 2 ≤ r) :
    ∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ ≤ ((finrank ℝ E : ℝ) + r - 2) *
      ∫ x, |φ x| * (‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖) ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set s : ℝ := (r - 2) / 2
  have hs : 0 ≤ s := by simp only [s]; linarith
  have hr0 : 0 < r := by linarith
  set b := stdOrthonormalBasis ℝ E
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set ψ : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ fderiv ℝ φ x (b i)
  have hψ : ∀ i, ContDiff ℝ 1 (ψ i) := fun i ↦
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i ↦ hφc.fderiv_apply ℝ (b i)
  set D2 := fderiv ℝ (fderiv ℝ φ)
  have hD2c : Continuous D2 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hD2n : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ = ‖D2 x‖ := fun x ↦ by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  set g : E → ℝ := fun x ↦ ∑ i, ψ i x ^ 2
  have hg : ContDiff ℝ 1 g := ContDiff.sum fun i _ ↦ (hψ i).pow 2
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hgn : ∀ x, g x = ‖fderiv ℝ φ x‖ ^ 2 := fun x ↦ (norm_sq_eq_sum_sq_apply b _).symm
  -- the gradient vector `G x = ∑ᵢ ∂ᵢφ bᵢ`
  set G : E → E := fun x ↦ ∑ i, ψ i x • b i
  have hGn : ∀ x, ‖G x‖ ^ 2 = g x := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simp only [G, g, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.1 b.orthonormal]
    simp [sq]
  have hDg : ∀ x v, fderiv ℝ g x v = 2 * D2 x v (G x) := fun x v ↦ by
    have h : HasFDerivAt g (∑ i, (2 * ψ i x) • fderiv ℝ (ψ i) x) x := by
      have := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (((hψ i).differentiable one_ne_zero) x).hasFDerivAt.pow 2
      simpa [g] using this
    rw [h.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, G, map_sum, map_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fderiv_apply_eq hφ]
    ring
  have hφc' : Continuous φ := hφ1.continuous
  have hD2s : HasCompactSupport D2 := (hφc.fderiv ℝ).fderiv ℝ
  have hD2apply : ∀ x u, |D2 x u u| ≤ ‖D2 x‖ * ‖u‖ ^ 2 := fun x u ↦ by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (D2 x).le_opNorm₂ u u
  -- the regularized estimate
  have key : ∀ ε : ℝ, 0 < ε → ∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ ≤
      (n + 2 * s) * ∫ x, |φ x| * ((g x + ε ^ 2) ^ s * ‖iteratedFDeriv ℝ 2 φ x‖) ∂μ := by
    intro ε hε
    have hpos : ∀ x, 0 < g x + ε ^ 2 := fun x ↦ by have := hg0 x; positivity
    set w : E → ℝ := fun x ↦ (g x + ε ^ 2) ^ s
    have hw : ContDiff ℝ 1 w :=
      (hg.add contDiff_const).rpow_const_of_ne fun x ↦ (hpos x).ne'
    have hw0 : ∀ x, 0 ≤ w x := fun x ↦ Real.rpow_nonneg (hpos x).le _
    have hDw : ∀ x v, fderiv ℝ w x v = s * (g x + ε ^ 2) ^ (s - 1) * fderiv ℝ g x v :=
      fun x v ↦ by
        rw [(((hg.differentiable one_ne_zero x).hasFDerivAt.add_const (ε ^ 2)).rpow_const
          (p := s) (Or.inl (hpos x).ne')).fderiv]
        simp [mul_assoc]
    set h : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ w x * ψ i x
    have hh : ∀ i, ContDiff ℝ 1 (h i) := fun i ↦ hw.mul (hψ i)
    set T : E → ℝ := fun x ↦ ∑ i, fderiv ℝ (h i) x (b i)
    have hTc : Continuous T := continuous_finsetSum _ fun i _ ↦
      ((hh i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hTx : ∀ x, T x = fderiv ℝ w x (G x) + w x * ∑ i, D2 x (b i) (b i) := fun x ↦ by
      simp only [T, h, G, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_fun_mul ((hw.differentiable one_ne_zero) x)
        (((hψ i).differentiable one_ne_zero) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [fderiv_fderiv_apply_eq hφ]
      ring
    have hT : ∀ x, |T x| ≤ (n + 2 * s) * (w x * ‖D2 x‖) := fun x ↦ by
      rw [hTx, hDw, hDg]
      have hb : |∑ i, D2 x (b i) (b i)| ≤ n * ‖D2 x‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |D2 x (b i) (b i)| ≤ ∑ _i : Fin (finrank ℝ E), ‖D2 x‖ :=
              Finset.sum_le_sum fun i _ ↦ (hD2apply x (b i)).trans (by
                rw [b.orthonormal.1 i, one_pow, mul_one])
          _ = n * ‖D2 x‖ := by simp [n]
      have hG : |D2 x (G x) (G x)| ≤ ‖D2 x‖ * g x := by
        rw [← hGn x]; exact hD2apply x (G x)
      have hgw : (g x + ε ^ 2) ^ (s - 1) * g x ≤ w x := by
        rw [Real.rpow_sub_one (hpos x).ne']
        rw [div_mul_eq_mul_div, div_le_iff₀ (hpos x)]
        exact mul_le_mul_of_nonneg_left (by linarith [hpos x, sq_nonneg ε]) (hw0 x)
      have h1 : |s * (g x + ε ^ 2) ^ (s - 1) * (2 * D2 x (G x) (G x))| ≤
          2 * s * (w x * ‖D2 x‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (Real.rpow_nonneg
          (hpos x).le _), abs_two]
        calc s * (g x + ε ^ 2) ^ (s - 1) * (2 * |D2 x (G x) (G x)|)
            ≤ s * (g x + ε ^ 2) ^ (s - 1) * (2 * (‖D2 x‖ * g x)) := by gcongr
          _ = 2 * s * (‖D2 x‖ * ((g x + ε ^ 2) ^ (s - 1) * g x)) := by ring
          _ ≤ 2 * s * (‖D2 x‖ * w x) := by gcongr
          _ = 2 * s * (w x * ‖D2 x‖) := by ring
      have h2 : |w x * ∑ i, D2 x (b i) (b i)| ≤ n * (w x * ‖D2 x‖) := by
        rw [abs_mul, abs_of_nonneg (hw0 x)]
        calc w x * |∑ i, D2 x (b i) (b i)| ≤ w x * (n * ‖D2 x‖) := by gcongr
          _ = n * (w x * ‖D2 x‖) := by ring
      calc |s * (g x + ε ^ 2) ^ (s - 1) * (2 * D2 x (G x) (G x)) + w x * ∑ i, D2 x (b i) (b i)|
          ≤ 2 * s * (w x * ‖D2 x‖) + n * (w x * ‖D2 x‖) := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = (n + 2 * s) * (w x * ‖D2 x‖) := by ring
    -- integration by parts
    have hIBP : ∫ x, w x * g x ∂μ = -∫ x, φ x * T x ∂μ := by
      have hi1 : ∀ i, Integrable (fun x ↦ h i x * ψ i x) μ := fun i ↦
        ((hh i).continuous.mul (hψ i).continuous).integrable_of_hasCompactSupport
          (hψc i).mul_left.mul_right
      have hi2 : ∀ i, Integrable (fun x ↦ fderiv ℝ (h i) x (b i) * φ x) μ := fun i ↦
        ((((hh i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          hφc').integrable_of_hasCompactSupport hφc.mul_left
      calc ∫ x, w x * g x ∂μ = ∫ x, ∑ i, h i x * ψ i x ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [g, h, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i, -∫ x, fderiv ℝ (h i) x (b i) * φ x ∂μ := by
            rw [integral_finsetSum _ fun i _ ↦ hi1 i]
            exact Finset.sum_congr rfl fun i _ ↦
              integral_mul_fderiv_eq_neg_of_hasCompactSupport (hh i) hφ1 hφc (b i)
        _ = -∫ x, φ x * T x ∂μ := by
            rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hi2 i]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [T, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnr : Continuous fun x ↦ ‖fderiv ℝ φ x‖ ^ r :=
      (hφ1.continuous_fderiv one_ne_zero).norm.rpow_const fun x ↦ Or.inr hr0.le
    have hlow : ∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ ≤ ∫ x, w x * g x ∂μ := by
      refine integral_mono (hnr.integrable_of_hasCompactSupport ((hφc.fderiv ℝ).mono
        fun x hx h' ↦ hx (by simp [h', Real.zero_rpow hr0.ne'])))
        ((hw.continuous.mul hg.continuous).integrable_of_hasCompactSupport ?_) fun x ↦ ?_
      · exact ((hφc.fderiv ℝ).mono fun x hx h' ↦ hx (by simp [g, ψ, h'])).mul_left
      · rw [rpow_eq_sq_rpow_mul_sq (norm_nonneg _) hr0.ne', ← hgn]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hg0 x) (by nlinarith) hs) (hg0 x)
    have hw2 : Continuous fun x ↦ w x * ‖iteratedFDeriv ℝ 2 φ x‖ := by
      exact hw.continuous.mul (hφ.continuous_iteratedFDeriv (by norm_num)).norm
    have hup : -∫ x, φ x * T x ∂μ ≤
        (n + 2 * s) * ∫ x, |φ x| * (w x * ‖iteratedFDeriv ℝ 2 φ x‖) ∂μ := by
      rw [← integral_const_mul]
      refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans (integral_mono
        ((hφc'.mul hTc).abs.integrable_of_hasCompactSupport hφc.mul_right.abs)
        ((continuous_const.mul (hφc'.abs.mul hw2)).integrable_of_hasCompactSupport
          hφc.abs.mul_right.mul_left) fun x ↦ ?_))
      dsimp only
      rw [abs_mul, hD2n]
      calc |φ x| * |T x| ≤ |φ x| * ((n + 2 * s) * (w x * ‖D2 x‖)) :=
            mul_le_mul_of_nonneg_left (hT x) (abs_nonneg _)
        _ = _ := by ring
    linarith
  -- the limit `ε → 0`
  set k : E → ℝ := fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖
  have hk : Continuous k := (hφ.continuous_iteratedFDeriv (by norm_num)).norm
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ x, |φ x| * ((g x + ε ^ 2) ^ s * k x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, |φ x| * (g x ^ s * k x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |φ x| * ((g x + 1) ^ s * k x)) (Eventually.of_forall fun ε ↦
        (hφc'.abs.mul (((hg.continuous.add continuous_const).rpow_const
          fun x ↦ Or.inr hs).mul hk)).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      refine Eventually.of_forall fun x ↦ ?_
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
      have hb : (g x + ε ^ 2) ^ s ≤ (g x + 1) ^ s :=
        Real.rpow_le_rpow (by have := hg0 x; positivity) (by linarith) hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg0 x; positivity)]
      gcongr
    · exact (hφc'.abs.mul (((hg.continuous.add continuous_const).rpow_const
        fun x ↦ Or.inr hs).mul hk)).integrable_of_hasCompactSupport hφc.abs.mul_right
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 : Tendsto (fun ε : ℝ ↦ g x + ε ^ 2) (𝓝[>] 0) (𝓝 (g x)) := by
        have := ((continuous_const.add (continuous_pow 2)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun ε : ℝ ↦ g x + ε ^ 2)
        simpa using this
      exact ((h1.rpow_const (Or.inr hs)).mul_const (k x)).const_mul |φ x|
  have hfin := ge_of_tendsto (hlim.const_mul (n + 2 * s))
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ key ε hε)
  have e1 : n + 2 * s = n + r - 2 := by simp only [s]; ring
  have e2 : ∀ x, g x ^ s = ‖fderiv ℝ φ x‖ ^ (r - 2) := fun x ↦ by
    rw [hgn, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; simp only [s]; push_cast; ring
  rw [e1] at hfin
  simp_rw [e2] at hfin
  exact hfin

/-! ### The interpolation inequalities for `C²_c` functions -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The algebraic step: `X ≤ C X^{(r-2)/r}` implies `X^{1/r} ≤ C^{1/2}` (`X, C ≥ 0`, `r ≥ 2`). -/
theorem rpow_one_div_le_of_le_mul_rpow {X C r : ℝ} (hr : 2 ≤ r) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (h : X ≤ C * X ^ ((r - 2) / r)) : X ^ (1 / r) ≤ C ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  rcases hX.eq_or_lt with rfl | hX
  · rw [Real.zero_rpow (by positivity)]; positivity
  have hsplit : X = X ^ ((r - 2) / r) * X ^ (2 / r) := by
    rw [← Real.rpow_add hX, show (r - 2) / r + 2 / r = 1 by field_simp; ring, Real.rpow_one]
  have h2 : X ^ (2 / r) ≤ C := by
    have hpos : 0 < X ^ ((r - 2) / r) := Real.rpow_pos_of_pos hX _
    have h' : X ^ ((r - 2) / r) * X ^ (2 / r) ≤ X ^ ((r - 2) / r) * C := by
      rw [← hsplit, mul_comm]; exact h
    exact le_of_mul_le_mul_left h' hpos
  calc X ^ (1 / r) = (X ^ (2 / r)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hX.le]; congr 1; field_simp
    _ ≤ C ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

/-- **Gradient interpolation in `Lʳ`** (Evans, Chapter 5, Problem 10(a)): for `φ ∈ C²_c(E)`,
`n = dim E` and `r ≥ 2`,
`‖Dφ‖_{Lʳ} ≤ (n + r - 2)^{1/2} ‖φ‖_{Lʳ}^{1/2} ‖D²φ‖_{Lʳ}^{1/2}`, with `‖f‖_{Lʳ} = (∫ |f|^r)^{1/r}`
and `Dφ`, `D²φ` measured pointwise in the operator norm. -/
theorem rpow_integral_norm_fderiv_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {r : ℝ} (hr : 2 ≤ r) :
    (∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ) ^ (1 / r) ≤ ((finrank ℝ E : ℝ) + r - 2) ^ (1 / 2 : ℝ) *
      (((∫ x, |φ x| ^ r ∂μ) ^ (1 / r)) ^ (1 / 2 : ℝ) *
        ((∫ x, ‖iteratedFDeriv ℝ 2 φ x‖ ^ r ∂μ) ^ (1 / r)) ^ (1 / 2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  set X := ∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ
  set A := ∫ x, |φ x| ^ r ∂μ
  set B := ∫ x, ‖iteratedFDeriv ℝ 2 φ x‖ ^ r ∂μ
  set K : ℝ := (finrank ℝ E : ℝ) + r - 2
  have hK : 0 ≤ K := by simp only [K]; have : (0 : ℝ) ≤ finrank ℝ E := by positivity
                        linarith
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hcs1 : HasCompactSupport fun x ↦ |φ x| ^ r :=
    hφc.mono fun x hx h ↦ hx (by simp [h, Real.zero_rpow hr0.ne'])
  have hcs2 : HasCompactSupport fun x ↦ ‖fderiv ℝ φ x‖ ^ r :=
    (hφc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [h, Real.zero_rpow hr0.ne'])
  have hcs3 : HasCompactSupport fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖ ^ r :=
    (hφc.iteratedFDeriv 2).mono fun x hx h ↦ hx (by
      dsimp only
      rw [show iteratedFDeriv ℝ 2 φ x = 0 from h, norm_zero, Real.zero_rpow hr0.ne'])
  have hi1 : Integrable (fun x ↦ |φ x| ^ r) μ :=
    (hφ1.continuous.abs.rpow_const fun x ↦ Or.inr hr0.le).integrable_of_hasCompactSupport hcs1
  have hi2 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ r) μ :=
    ((hφ1.continuous_fderiv one_ne_zero).norm.rpow_const
      fun x ↦ Or.inr hr0.le).integrable_of_hasCompactSupport hcs2
  have hi3 : Integrable (fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖ ^ r) μ :=
    ((hφ.continuous_iteratedFDeriv (by norm_num)).norm.rpow_const
      fun x ↦ Or.inr hr0.le).integrable_of_hasCompactSupport hcs3
  have hH := integral_prod_rpow_le (μ := μ) (Finset.univ : Finset (Fin 3))
    (f := ![fun x ↦ |φ x| ^ r, fun x ↦ ‖fderiv ℝ φ x‖ ^ r,
      fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖ ^ r])
    (fun i _ x ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> positivity)
    (fun i _ ↦ by fin_cases i <;> simp [hi1, hi2, hi3])
    (a := ![1 / r, (r - 2) / r, 1 / r]) (by simp [Fin.sum_univ_three]; field_simp; ring)
    (fun i _ ↦ by fin_cases i <;> simp only [one_div, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, inv_nonneg, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> positivity)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hH
  have e : ∀ x, (|φ x| ^ r) ^ (1 / r) * (‖fderiv ℝ φ x‖ ^ r) ^ ((r - 2) / r) *
      (‖iteratedFDeriv ℝ 2 φ x‖ ^ r) ^ (1 / r) =
      |φ x| * (‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖) := fun x ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one,
      Real.rpow_one, show r * ((r - 2) / r) = r - 2 by field_simp]
    ring
  simp_rw [e] at hH
  have h1 := integral_norm_fderiv_rpow_le (μ := μ) hφ hφc hr
  have hmain : X ≤ (K * A ^ (1 / r) * B ^ (1 / r)) * X ^ ((r - 2) / r) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hH hK).trans (le_of_eq ?_))
    ring
  have hA : 0 ≤ A := integral_nonneg fun x ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun x ↦ by positivity
  refine (rpow_one_div_le_of_le_mul_rpow hr (integral_nonneg fun x ↦ by positivity)
    (by positivity) hmain).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK (by positivity)]
  ring

/-- **Gradient interpolation with the sup norm** (Evans, Chapter 5, Problem 10(b)): for
`φ ∈ C²_c(E)`, `n = dim E` and `1 ≤ p`,
`‖Dφ‖_{L^{2p}} ≤ (n + 2p - 2)^{1/2} ‖φ‖_{L^∞}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}`, with `Dφ`, `D²φ` measured
pointwise in the operator norm. -/
theorem rpow_integral_norm_fderiv_rpow_le_eLpNorm_top {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, ‖fderiv ℝ φ x‖ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
      ((finrank ℝ E : ℝ) + 2 * p - 2) ^ (1 / 2 : ℝ) * (((eLpNorm φ ⊤ μ).toReal) ^ (1 / 2 : ℝ) *
        ((∫ x, ‖iteratedFDeriv ℝ 2 φ x‖ ^ p ∂μ) ^ (1 / p)) ^ (1 / 2 : ℝ)) := by
  set r := 2 * p
  have hr : 2 ≤ r := by simp only [r]; linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  set X := ∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ
  set B := ∫ x, ‖iteratedFDeriv ℝ 2 φ x‖ ^ p ∂μ
  set M := (eLpNorm φ ⊤ μ).toReal
  set K : ℝ := (finrank ℝ E : ℝ) + r - 2
  have hK : 0 ≤ K := by simp only [K]; have : (0 : ℝ) ≤ finrank ℝ E := by positivity
                        linarith
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφM : ∀ᵐ x ∂μ, |φ x| ≤ M := by
    have hmem : MemLp φ ⊤ μ := hφ1.continuous.memLp_of_hasCompactSupport hφc
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable] at hx
    have := ENNReal.toReal_mono hmem.eLpNorm_ne_top hx
    rwa [toReal_eNorm, Real.norm_eq_abs] at this
  have hY : Continuous fun x ↦ ‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ :=
    ((hφ1.continuous_fderiv one_ne_zero).norm.rpow_const fun x ↦ Or.inr (by linarith)).mul
      (hφ.continuous_iteratedFDeriv (by norm_num)).norm
  have hYs : HasCompactSupport fun x ↦ ‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ :=
    (hφc.iteratedFDeriv 2).norm.mul_left
  have h1 := integral_norm_fderiv_rpow_le (μ := μ) hφ hφc hr
  have h2 : ∫ x, |φ x| * (‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖) ∂μ ≤
      M * ∫ x, ‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((hφ1.continuous.abs.mul hY).integrable_of_hasCompactSupport
      hYs.mul_left) ((continuous_const.mul hY).integrable_of_hasCompactSupport hYs.mul_left) ?_
    filter_upwards [hφM] with x hx
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hi2 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ r) μ :=
    ((hφ1.continuous_fderiv one_ne_zero).norm.rpow_const
      fun x ↦ Or.inr hr0.le).integrable_of_hasCompactSupport
      ((hφc.fderiv ℝ).mono fun x hx h ↦ hx (by
        dsimp only; rw [show fderiv ℝ φ x = 0 from h, norm_zero, Real.zero_rpow hr0.ne']))
  have hi3 : Integrable (fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖ ^ p) μ :=
    ((hφ.continuous_iteratedFDeriv (by norm_num)).norm.rpow_const
      fun x ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      ((hφc.iteratedFDeriv 2).mono fun x hx h ↦ hx (by
        dsimp only; rw [show iteratedFDeriv ℝ 2 φ x = 0 from h, norm_zero,
          Real.zero_rpow hp0.ne']))
  have hH := integral_prod_rpow_le (μ := μ) (Finset.univ : Finset (Fin 2))
    (f := ![fun x ↦ ‖fderiv ℝ φ x‖ ^ r, fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖ ^ p])
    (fun i _ x ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one] <;> positivity)
    (fun i _ ↦ by fin_cases i <;> simp [hi2, hi3])
    (a := ![(p - 1) / p, 1 / p]) (by simp [Fin.sum_univ_two]; field_simp; ring)
    (fun i _ ↦ by fin_cases i <;> simp only [one_div, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inv_nonneg] <;> positivity)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hH
  have e : ∀ x, (‖fderiv ℝ φ x‖ ^ r) ^ ((p - 1) / p) * (‖iteratedFDeriv ℝ 2 φ x‖ ^ p) ^ (1 / p) =
      ‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ := fun x ↦ by
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one, show r * ((p - 1) / p) = r - 2 by
        simp only [r]; field_simp]
  simp_rw [e] at hH
  have hmain : X ≤ (K * M * B ^ (1 / p)) * X ^ ((r - 2) / r) := by
    have e2 : (r - 2) / r = (p - 1) / p := by simp only [r]; field_simp
    rw [e2]
    calc X ≤ K * (M * (X ^ ((p - 1) / p) * B ^ (1 / p))) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hH hM)) hK)
      _ = (K * M * B ^ (1 / p)) * X ^ ((p - 1) / p) := by ring
  have hB : 0 ≤ B := integral_nonneg fun x ↦ by positivity
  refine (rpow_one_div_le_of_le_mul_rpow hr (integral_nonneg fun x ↦ by positivity)
    (by positivity) hmain).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK hM]
  ring

/-- **Gradient interpolation in `Lᵖ`, `eLpNorm` form**: for `φ ∈ C²_c(E)` and `2 ≤ p < ∞`,
`‖Dφ‖_{Lᵖ} ≤ (n + p - 2)^{1/2} ‖φ‖_{Lᵖ}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}`. -/
theorem eLpNorm_fderiv_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (fderiv ℝ φ) p μ ≤ ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2)) *
      eLpNorm φ p μ ^ (1 / 2 : ℝ) * eLpNorm (iteratedFDeriv ℝ 2 φ) p μ ^ (1 / 2 : ℝ) := by
  have hp0 : p ≠ 0 := by rintro rfl; norm_num at hp2
  have hr : 2 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp2; simpa using this
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have m0 : MemLp φ p μ := hφ1.continuous.memLp_of_hasCompactSupport hφc
  have m1 : MemLp (fderiv ℝ φ) p μ :=
    (hφ1.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  have m2 : MemLp (iteratedFDeriv ℝ 2 φ) p μ :=
    (hφ.continuous_iteratedFDeriv (by norm_num)).memLp_of_hasCompactSupport
      (hφc.iteratedFDeriv 2)
  have hK : 0 ≤ (finrank ℝ E : ℝ) + p.toReal - 2 := by
    have : (0 : ℝ) ≤ finrank ℝ E := by positivity
    linarith
  rw [m0.eLpNorm_eq_integral_rpow_norm hp0 hpt, m1.eLpNorm_eq_integral_rpow_norm hp0 hpt,
    m2.eLpNorm_eq_integral_rpow_norm hp0 hpt,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := rpow_integral_norm_fderiv_rpow_le (μ := μ) hφ hφc hr
  simp only [Real.norm_eq_abs, one_div] at h ⊢
  rw [Real.sqrt_eq_rpow, mul_assoc]
  simpa only [one_div] using h

/-! ### Gradient interpolation on `W₀^{2,p}(Ω)` -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- `‖f‖_p ≤ ‖f - g‖_p + ‖g‖_p` (`1 ≤ p`), through real-valued pointwise norms. -/
private theorem eLpNorm_le_eLpNorm_sub_add {G : Type*} [NormedAddCommGroup G] {ν : Measure E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : E → G} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) :
    eLpNorm f p ν ≤ eLpNorm (fun x ↦ f x - g x) p ν + eLpNorm g p ν :=
  calc eLpNorm f p ν ≤ eLpNorm (fun x ↦ ‖f x - g x‖ + ‖g x‖) p ν :=
        eLpNorm_mono_real hf fun x ↦ by simpa using norm_add_le (f x - g x) (g x)
    _ ≤ eLpNorm (fun x ↦ ‖f x - g x‖) p ν + eLpNorm (fun x ↦ ‖g x‖) p ν :=
        eLpNorm_add_le (f := fun x ↦ ‖f x - g x‖) (g := fun x ↦ ‖g x‖) hp
    _ = _ := by
      have hsub : AEStronglyMeasurable (fun x ↦ f x - g x) ν := hf.sub hg
      rw [eLpNorm_norm _ hsub, eLpNorm_norm _ hg]

variable {Ω : Opens E}

/-- The bound for a single test function, with the errors to `u` made explicit. -/
private theorem eLpNorm_weakFDeriv_le_of_testFunction {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hpt : p ≠ ⊤)
    {u : E → ℝ} (hW : MemWkp μ Ω p 2 u) (φ : 𝓓(Ω, ℝ)) :
    eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤
      eLpNorm (fun x ↦ fderiv ℝ φ x - weakFDeriv μ Ω u x) p (μ.restrict Ω) +
        ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2)) *
          (eLpNorm (fun x ↦ φ x - u x) p (μ.restrict Ω) + eLpNorm u p (μ.restrict Ω)) ^
            (1 / 2 : ℝ) *
          (eLpNorm (fun x ↦ iteratedFDeriv ℝ 2 φ x - weakIteratedFDeriv μ Ω 2 u x) p
            (μ.restrict Ω) + eLpNorm (weakIteratedFDeriv μ Ω 2 u) p (μ.restrict Ω)) ^
              (1 / 2 : ℝ) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp2
  have hc' : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) φ := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : ContDiff ℝ 2 φ := hc'
  have hsupp : tsupport φ ⊆ Ω := φ.tsupport_subset
  have hcl := eLpNorm_fderiv_le (μ := μ) hc φ.hasCompactSupport hp2 hpt
  have e0 : eLpNorm φ p (μ.restrict Ω) = eLpNorm φ p μ :=
    eLpNorm_restrict_eq_of_support_subset (by fun_prop) ((subset_tsupport _).trans hsupp)
  have e2 : eLpNorm (iteratedFDeriv ℝ 2 φ) p (μ.restrict Ω) =
      eLpNorm (iteratedFDeriv ℝ 2 φ) p μ :=
    eLpNorm_restrict_eq_of_support_subset (by fun_prop) (ε := E [×2]→L[ℝ] ℝ)
      ((subset_tsupport _).trans ((tsupport_iteratedFDeriv_subset 2).trans hsupp))
  rw [← e0, ← eLpNorm_fderiv_restrict_eq_of_tsupport_subset (μ := μ) hsupp p, ← e2] at hcl
  have hφm : AEStronglyMeasurable φ (μ.restrict Ω) := φ.continuous.aestronglyMeasurable
  have hDφ : AEStronglyMeasurable (fderiv ℝ φ) (μ.restrict Ω) :=
    (hc.continuous_fderiv (by norm_num)).aestronglyMeasurable
  have hD2φ : AEStronglyMeasurable (iteratedFDeriv ℝ 2 φ) (μ.restrict Ω) :=
    (hc.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
  have h1 := eLpNorm_le_eLpNorm_sub_add hp1
    (hW.memLp_weakFDeriv (by norm_num)).aestronglyMeasurable hDφ
  have h0 := eLpNorm_le_eLpNorm_sub_add hp1 hφm hW.memLp.aestronglyMeasurable
  have h2 := eLpNorm_le_eLpNorm_sub_add hp1 hD2φ
    (hW.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  rw [eLpNorm_congr_norm_ae (f := fun x ↦ weakFDeriv μ Ω u x - fderiv ℝ φ x)
    (g := fun x ↦ fderiv ℝ φ x - weakFDeriv μ Ω u x)
    ((hW.memLp_weakFDeriv (by norm_num)).aestronglyMeasurable.sub hDφ)
    (hDφ.sub (hW.memLp_weakFDeriv (by norm_num)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ norm_sub_rev (weakFDeriv μ Ω u x)
    (fderiv ℝ φ x))] at h1
  refine h1.trans (add_le_add le_rfl (hcl.trans ?_))
  gcongr

/-- **Gradient interpolation on `W₀^{2,p}(Ω)`**, any open `Ω`, `2 ≤ p < ∞`:
`‖Du‖_{Lᵖ(Ω)} ≤ (n + p - 2)^{1/2} ‖u‖_{Lᵖ(Ω)}^{1/2} ‖D²u‖_{Lᵖ(Ω)}^{1/2}`, with `Du`, `D²u`
measured pointwise in the operator norm. -/
theorem MemWkpZero.eLpNorm_weakFDeriv_le {p : ℝ≥0∞} {u : E → ℝ} (hu : MemWkpZero μ Ω p 2 u)
    (hp2 : 2 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤
      ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2)) *
        eLpNorm u p (μ.restrict Ω) ^ (1 / 2 : ℝ) *
          eLpNorm (weakIteratedFDeriv μ Ω 2 u) p (μ.restrict Ω) ^ (1 / 2 : ℝ) := by
  obtain ⟨hW, φ, hφ⟩ := hu
  set ν := μ.restrict Ω
  set c := ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2))
  have ht0 : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - u x) p ν) atTop (𝓝 0) := by
    refine (hφ 0 (Nat.zero_le _)).congr fun n ↦ ?_
    have : (fun x ↦ iteratedFDeriv ℝ 0 (φ n) x - weakIteratedFDeriv μ Ω 0 u x) =
        fun x ↦ (continuousMultilinearCurryFin0 ℝ E ℝ).symm (φ n x - u x) := by
      funext x
      rw [weakIteratedFDeriv_zero_apply, map_sub]
      congr 1
    rw [this]
    exact eLpNorm_linearIsometryEquiv_comp _ _
  have ht1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x - weakFDeriv μ Ω u x) p ν)
      atTop (𝓝 0) := by
    refine (hφ 1 (by norm_num)).congr fun n ↦ ?_
    have : (fun x ↦ iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ Ω 1 u x) =
        fun x ↦ (continuousMultilinearCurryFin1 ℝ E ℝ).symm
          (fderiv ℝ (φ n) x - weakFDeriv μ Ω u x) := by
      funext x
      rw [weakIteratedFDeriv_one_eq, map_sub]
      congr 1
      ext m; simp [iteratedFDeriv_one_apply]
    rw [this]
    exact eLpNorm_linearIsometryEquiv_comp _ _
  have ht2 := hφ 2 le_rfl
  have hA : eLpNorm u p ν ≠ ⊤ := hW.memLp.eLpNorm_ne_top
  have hB : eLpNorm (weakIteratedFDeriv μ Ω 2 u) p ν ≠ ⊤ :=
    (hW.memLp_weakIteratedFDeriv le_rfl).eLpNorm_ne_top
  have hrpow : ∀ {a : ℕ → ℝ≥0∞} {A : ℝ≥0∞}, Tendsto a atTop (𝓝 0) →
      Tendsto (fun n ↦ (a n + A) ^ (1 / 2 : ℝ)) atTop (𝓝 (A ^ (1 / 2 : ℝ))) :=
    fun {a A} ha ↦ by
      have := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 + A)).comp
        (ha.add_const A)
      simpa [Function.comp_def] using this
  have hlim : Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x - weakFDeriv μ Ω u x) p ν +
      c * (eLpNorm (fun x ↦ φ n x - u x) p ν + eLpNorm u p ν) ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x ↦ iteratedFDeriv ℝ 2 (φ n) x - weakIteratedFDeriv μ Ω 2 u x) p ν +
          eLpNorm (weakIteratedFDeriv μ Ω 2 u) p ν) ^ (1 / 2 : ℝ)) atTop
      (𝓝 (0 + c * eLpNorm u p ν ^ (1 / 2 : ℝ) *
        eLpNorm (weakIteratedFDeriv μ Ω 2 u) p ν ^ (1 / 2 : ℝ))) := by
    refine ht1.add (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (hrpow ht0)
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr ?_) (hrpow ht2) (Or.inr ?_))
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA)
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    eLpNorm_weakFDeriv_le_of_testFunction hp2 hpt hW (φ n))

end PDEResLib

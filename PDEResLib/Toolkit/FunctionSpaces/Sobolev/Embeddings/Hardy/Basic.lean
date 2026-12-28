import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Basic
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Hardy's inequality

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 3` with an additive
Haar measure `μ`. Hardy's inequality with the sharp constant:

  `∫ u² / ‖x‖² ≤ (2 / (n - 2))² ∫ ‖Du‖²`,

for `u ∈ C¹_c(E)` and for `u ∈ W^{1,2}(E) = H¹(E)` (Evans §5.8.4, Theorem 7), together with
`u / ‖x‖ ∈ L²(E)`. Here `Du` is measured pointwise in the operator norm, which is the Euclidean
norm of the gradient. Both sides scale in the same way under a change of Haar measure.

## Main results

* `PDEResLib.integral_mul_div_norm_sq_add_sq_eq`: integration by parts of `w ∈ C¹_c(E)` against
  the regularized radial field `x / (‖x‖² + ε)`, whose divergence is
  `((n - 2) ‖x‖² + n ε) / (‖x‖² + ε)²`.
* `PDEResLib.integral_sq_div_norm_sq_le`: Hardy's inequality for `u ∈ C¹_c(E)`;
  `PDEResLib.eLpNorm_div_norm_le`: the same in `L²` form, `‖u / ‖x‖‖₂ ≤ 2 / (n - 2) ‖Du‖₂`.
* `PDEResLib.setIntegral_sq_div_norm_sq_le_of_tsupport_subset`: for `u ∈ C¹` supported in the
  ball `B(0, r)`, `∫_{B(0, r)} u² / ‖x‖² ≤ 4 / (n - 2)² ∫_{B(0, r)} (‖Du‖² + u² / r²)`.
* `PDEResLib.MemWkp.eLpNorm_div_norm_le`, `PDEResLib.MemWkp.integral_sq_div_norm_sq_le`: Hardy's
  inequality on `W^{1,2}(E)`.

## Implementation notes

* The field `x / ‖x‖²` is singular at `0`; it is replaced by the smooth field
  `V_ε x = x / (‖x‖² + ε)`. The divergence identity is Mathlib's one-dimensional integration by
  parts `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` along the vectors `bᵢ` of an
  orthonormal basis, summed over `i`; the basis only enters through `∑ ⟪bᵢ, x⟫ bᵢ = x` and
  `∑ ⟪bᵢ, x⟫² = ‖x‖²`.
* With `w = u²` the identity and `2ab ≤ t a² + b² / t`, `t = (n - 2)/2`, give
  `∫ u² ‖x‖² / (‖x‖² + ε)² ≤ (2 / (n - 2))² ∫ ‖Du‖²` without Hölder's inequality; monotone
  convergence as `ε ↓ 0` gives the `C¹_c` statement.
* `W^{1,2}(E)` follows by density of `C¹_c(E)` (`PDEResLib.MemWkp.exists_contDiff_tendsto`), Fatou's
  lemma for the `L²` norm along an a.e. convergent subsequence, and convergence of `‖Dψₖ‖₂`.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace
open L2Convergence (toReal_eLpNorm_two_eq_sqrt_integral_norm_sq)

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The regularized radial field `x / (‖x‖² + ε)` -/

/-- The derivative of the component `y ↦ ⟪v, y⟫ / (‖y‖² + ε)` of the regularized radial field. -/
theorem hasFDerivAt_inner_div_norm_sq_add {ε : ℝ} (hε : 0 < ε) (v x : E) :
    HasFDerivAt (fun y : E => ⟪v, y⟫ / (‖y‖ ^ 2 + ε))
      ((‖x‖ ^ 2 + ε)⁻¹ • innerSL ℝ v -
        (⟪v, x⟫ * ((‖x‖ ^ 2 + ε) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x := by
  have h1 := (innerSL ℝ v).hasFDerivAt (x := x)
  have h2 := (hasDerivAt_inv (by positivity : ‖x‖ ^ 2 + ε ≠ 0)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε)
  have e : (fun y : E => ⟪v, y⟫ / (‖y‖ ^ 2 + ε)) =
      ⇑(innerSL ℝ v) * (fun y : ℝ => y⁻¹) ∘ fun x : E => ‖x‖ ^ 2 + ε := by
    funext y; simp [div_eq_mul_inv]
  rw [e]
  refine (h1.mul h2).congr_fderiv ?_
  ext y
  simp [smul_eq_mul]
  ring

/-- `∂_v [⟪v, y⟫ / (‖y‖² + ε)] = ‖v‖² / (‖x‖² + ε) - 2 ⟪v, x⟫² / (‖x‖² + ε)²`. -/
theorem fderiv_inner_div_norm_sq_add_apply {ε : ℝ} (hε : 0 < ε) (v x : E) :
    fderiv ℝ (fun y : E => ⟪v, y⟫ / (‖y‖ ^ 2 + ε)) x v =
      ‖v‖ ^ 2 / (‖x‖ ^ 2 + ε) - 2 * ⟪v, x⟫ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 := by
  rw [(hasFDerivAt_inner_div_norm_sq_add hε v x).fderiv]
  simp [real_inner_comm x v]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Integration by parts against the regularized radial field** `V x = x / (‖x‖² + ε)`, whose
divergence is `((n - 2) ‖x‖² + n ε) / (‖x‖² + ε)²`: for `w ∈ C¹_c(E)`,
`∫ w ((n - 2) ‖x‖² + n ε) / (‖x‖² + ε)² = -∫ Dw(x) x / (‖x‖² + ε)`. -/
theorem integral_mul_div_norm_sq_add_sq_eq {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, w x * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) / (‖x‖ ^ 2 + ε) ^ 2 ∂μ =
      -∫ x, fderiv ℝ w x x / (‖x‖ ^ 2 + ε) ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  set g : Fin (finrank ℝ E) → E → ℝ := fun i y => ⟪b i, y⟫ / (‖y‖ ^ 2 + ε)
  have hgd : ∀ i y, DifferentiableAt ℝ (g i) y := fun i y =>
    (hasFDerivAt_inner_div_norm_sq_add hε (b i) y).differentiableAt
  have hpos : ∀ y : E, 0 < ‖y‖ ^ 2 + ε := fun y => by positivity
  have hgc : ∀ i, Continuous (g i) := fun i =>
    (continuous_const.inner continuous_id).div ((continuous_norm.pow 2).add continuous_const)
      fun y => (hpos y).ne'
  have hDg : ∀ i y, fderiv ℝ (g i) y (b i) =
      1 / (‖y‖ ^ 2 + ε) - 2 * ⟪b i, y⟫ ^ 2 / (‖y‖ ^ 2 + ε) ^ 2 := fun i y => by
    rw [fderiv_inner_div_norm_sq_add_apply hε, b.orthonormal.1 i, one_pow]
  have hDgc : ∀ i, Continuous fun y => fderiv ℝ (g i) y (b i) := fun i => by
    simp_rw [hDg]
    refine (continuous_const.div ((continuous_norm.pow 2).add continuous_const)
      fun y => (hpos y).ne').sub ((continuous_const.mul ((continuous_const.inner
        continuous_id).pow 2)).div (((continuous_norm.pow 2).add continuous_const).pow 2)
          fun y => (pow_pos (hpos y) 2).ne')
  have hDw : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
  have hIBP : ∀ i, ∫ x, w x * fderiv ℝ (g i) x (b i) ∂μ =
      -∫ x, fderiv ℝ w x (b i) * g i x ∂μ := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hDw.clm_apply continuous_const).mul (hgc i)).integrable_of_hasCompactSupport
        ((hwc.fderiv_apply ℝ (b i)).mul_right))
      ((hw.continuous.mul (hDgc i)).integrable_of_hasCompactSupport hwc.mul_right)
      ((hw.continuous.mul (hgc i)).integrable_of_hasCompactSupport hwc.mul_right)
      (fun x _ => hw.differentiable one_ne_zero x) (fun x _ => hgd i x)
  -- sum over the orthonormal basis
  have hL : ∀ x, w x * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
      (‖x‖ ^ 2 + ε) ^ 2 = ∑ i, w x * fderiv ℝ (g i) x (b i) := fun x => by
    simp_rw [hDg, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.sum_div, ← Finset.mul_sum]
    have h2 : ∑ i, ⟪b i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm]
    rw [h2, nsmul_eq_mul]
    field_simp
    ring
  have hR : ∀ x, fderiv ℝ w x x / (‖x‖ ^ 2 + ε) = ∑ i, fderiv ℝ w x (b i) * g i x := fun x => by
    rw [show fderiv ℝ w x x = fderiv ℝ w x (∑ i, ⟪b i, x⟫ • b i) by rw [b.sum_repr' x]]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_div, g]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun i _ => ?_, integral_finsetSum _ fun i _ => ?_,
    ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => hIBP i
  · exact ((hDw.clm_apply continuous_const).mul (hgc i)).integrable_of_hasCompactSupport
      ((hwc.fderiv_apply ℝ (b i)).mul_right)
  · exact (hw.continuous.mul (hDgc i)).integrable_of_hasCompactSupport hwc.mul_right

/-- `2ab ≤ t a² + b² / t` for `t > 0`. -/
private theorem two_mul_le_mul_sq_add_div {a b t : ℝ} (ht : 0 < t) :
    2 * a * b ≤ t * a ^ 2 + b ^ 2 / t := by
  have h : t * a ^ 2 + b ^ 2 / t - 2 * a * b = (t * a - b) ^ 2 / t := by
    field_simp; ring
  have : 0 ≤ (t * a - b) ^ 2 / t := by positivity
  linarith

/-- The regularized Hardy inequality: for `u ∈ C¹_c(E)`, `n ≥ 3` and `ε > 0`,
`∫ u² ‖x‖² / (‖x‖² + ε)² ≤ (2 / (n - 2))² ∫ ‖Du‖²`. -/
private theorem integral_sq_mul_div_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂μ ≤
      (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set c : ℝ := n - 2
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
    simp only [c]; linarith
  have hpos : ∀ y : E, 0 < ‖y‖ ^ 2 + ε := fun y => by positivity
  have hρc : Continuous fun y : E => ‖y‖ ^ 2 + ε := (continuous_norm.pow 2).add continuous_const
  set w : E → ℝ := fun x => u x ^ 2
  have hw : ContDiff ℝ 1 w := hu.pow 2
  have hwc : HasCompactSupport w := huc.mono fun x hx h => hx (by simp [w, h])
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hDw : ∀ x, fderiv ℝ w x x = 2 * u x * fderiv ℝ u x x := fun x => by
    rw [(((hu.differentiable one_ne_zero) x).hasFDerivAt.pow 2).fderiv]
    simp
  have hint : ∀ k : E → ℝ, Continuous k → Integrable (fun x => w x * k x) μ := fun k hk =>
    ((hu.continuous.pow 2).mul hk).integrable_of_hasCompactSupport hwc.mul_right
  set I := ∫ x, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂μ
  set G := ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ
  have hk1 : Continuous fun x : E => ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 :=
    (continuous_norm.pow 2).div (hρc.pow 2) fun y => (pow_pos (hpos y) 2).ne'
  have hk2 : Continuous fun x : E => (c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2 :=
    ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).div (hρc.pow 2)
      fun y => (pow_pos (hpos y) 2).ne'
  have hG : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) μ :=
    (hDu.norm.pow 2).integrable_of_hasCompactSupport (by
      exact (huc.fderiv ℝ).mono fun x hx h => hx (by simp [h]))
  -- the identity
  have hid := integral_mul_div_norm_sq_add_sq_eq (μ := μ) hw hwc hε
  have hid' : ∫ x, w x * ((c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2) ∂μ =
      -∫ x, 2 * u x * fderiv ℝ u x x / (‖x‖ ^ 2 + ε) ∂μ := by
    have h1 : (fun x => w x * ((c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2)) =
        fun x => w x * ((n - 2) * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2 := by
      funext x; simp only [c]; ring
    have h2 : (fun x => 2 * u x * fderiv ℝ u x x / (‖x‖ ^ 2 + ε)) =
        fun x => fderiv ℝ w x x / (‖x‖ ^ 2 + ε) := by
      funext x; rw [hDw]
    rw [h1, h2]
    exact hid
  -- lower bound
  have hlow : c * I ≤ ∫ x, w x * ((c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono ((hint _ hk1).const_mul c) (hint _ hk2) fun x => ?_
    have hw0 : 0 ≤ w x := sq_nonneg _
    have : c * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 ≤ (c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2 := by
      gcongr
      have : 0 ≤ n := by positivity
      nlinarith
    calc c * (u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2))
        = w x * (c * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) := by simp only [w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hw0
  -- upper bound
  have hC : Integrable (fun x => 2 * u x * fderiv ℝ u x x / (‖x‖ ^ 2 + ε)) μ := by
    refine (((continuous_const.mul hu.continuous).mul (hDu.clm_apply continuous_id)).div hρc
      fun y => (hpos y).ne').integrable_of_hasCompactSupport ?_
    exact huc.mono fun x hx h => hx (by simp [h])
  have hup : -∫ x, 2 * u x * fderiv ℝ u x x / (‖x‖ ^ 2 + ε) ∂μ ≤ c / 2 * I + 2 / c * G := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint _ hk1).const_mul _) (hG.const_mul _)]
    refine integral_mono hC.neg (((hint _ hk1).const_mul _).add (hG.const_mul _)) fun x => ?_
    set a := |u x| * ‖x‖ / (‖x‖ ^ 2 + ε)
    set b := ‖fderiv ℝ u x‖
    have h1 : -(2 * u x * fderiv ℝ u x x / (‖x‖ ^ 2 + ε)) ≤ 2 * a * b := by
      have h2 : |fderiv ℝ u x x| ≤ b * ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact (fderiv ℝ u x).le_opNorm x
      have h3 : -(2 * u x * fderiv ℝ u x x) ≤ 2 * |u x| * (b * ‖x‖) := by
        have := neg_abs_le (2 * u x * fderiv ℝ u x x)
        rw [abs_mul, abs_mul, abs_two] at this
        nlinarith [abs_nonneg (u x)]
      rw [← neg_div, div_le_iff₀ (hpos x)]
      simp only [a]
      rw [show 2 * (|u x| * ‖x‖ / (‖x‖ ^ 2 + ε)) * b * (‖x‖ ^ 2 + ε) =
        2 * |u x| * (b * ‖x‖) by field_simp]
      exact h3
    refine h1.trans ((two_mul_le_mul_sq_add_div (half_pos hc)).trans (le_of_eq ?_))
    simp only [a, div_pow, mul_pow, sq_abs, w]
    field_simp
  -- conclusion
  have hI : c / 2 * I ≤ 2 / c * G := by linarith
  calc I = 2 / c * (c / 2 * I) := by field_simp
    _ ≤ 2 / c * (2 / c * G) := by gcongr
    _ = (2 / c) ^ 2 * G := by ring

/-- **Hardy's inequality for `C¹_c` functions**: for `u ∈ C¹_c(E)`, `n = dim E ≥ 3`,
`u² / ‖x‖²` is integrable and `∫ u² / ‖x‖² ≤ (2 / (n - 2))² ∫ ‖Du‖²` (the sharp constant). -/
theorem integral_sq_div_norm_sq_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2 / ‖x‖ ^ 2) μ ∧
      ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
        (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  set C := (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  set k : ℕ → E → ℝ := fun j x => ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε j) ^ 2
  have hkc : ∀ j, Continuous (k j) := fun j =>
    (continuous_norm.pow 2).div (((continuous_norm.pow 2).add continuous_const).pow 2)
      fun y => (pow_pos (by positivity : 0 < ‖y‖ ^ 2 + ε j) 2).ne'
  have hwc : HasCompactSupport fun x => u x ^ 2 := huc.mono fun x hx h => hx (by simp [h])
  have hint : ∀ j, Integrable (fun x => u x ^ 2 * k j x) μ := fun j =>
    ((hu.continuous.pow 2).mul (hkc j)).integrable_of_hasCompactSupport hwc.mul_right
  set f : ℕ → E → ℝ≥0∞ := fun j x => ENNReal.ofReal (u x ^ 2 * k j x)
  have hfm : ∀ j, Measurable (f j) := fun j =>
    ENNReal.measurable_ofReal.comp ((hu.continuous.pow 2).mul (hkc j)).measurable
  have hmono : Monotone f := by
    intro i j hij x
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hεij : ε j ≤ ε i := one_div_le_one_div_of_le (by positivity) hij'
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hε j; positivity)
      (pow_le_pow_left₀ (by have := hε j; positivity) (by linarith) 2)
  have hsup : ∀ x, ⨆ j, f j x = ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f, k]
    refine iSup_eq_of_tendsto (fun i j hij => hmono hij x) (ENNReal.tendsto_ofReal ?_)
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add h1).pow 2
    have h3 := (tendsto_const_nhds (x := ‖x‖ ^ 2)).div h2 (by simpa using hx2.ne')
    convert (tendsto_const_nhds (x := u x ^ 2)).mul h3 using 2
    rw [add_zero, ← pow_mul]
    field_simp
  have hlint : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal C := by
    simp_rw [← hsup]
    rw [lintegral_iSup hfm hmono]
    refine iSup_le fun j => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint j)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (by positivity))]
    exact ENNReal.ofReal_le_ofReal (integral_sq_mul_div_le hn hu huc (hε j))
  have hnn : 0 ≤ᵐ[μ] fun x => u x ^ 2 / ‖x‖ ^ 2 := Eventually.of_forall fun x => by positivity
  have hm : AEStronglyMeasurable (fun x => u x ^ 2 / ‖x‖ ^ 2) μ :=
    ((hu.continuous.measurable.pow_const 2).div
      (continuous_norm.measurable.pow_const 2)).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal hC hlint

/-- **Hardy's inequality on a ball for `C¹` functions supported in the ball**, in the form
`∫_{B(0, r)} u² / ‖x‖² ≤ 4 / (n - 2)² ∫_{B(0, r)} (‖Du‖² + u² / r²)`, `n ≥ 3`, together with
`u / ‖x‖ ∈ L²(B(0, r))`. -/
theorem setIntegral_sq_div_norm_sq_le_of_tsupport_subset (hn : 3 ≤ finrank ℝ E) {r : ℝ}
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hsupp : tsupport u ⊆ ball 0 r) :
    MemLp (fun x => u x / ‖x‖) 2 (μ.restrict (ball 0 r)) ∧
      ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
        4 / ((finrank ℝ E : ℝ) - 2) ^ 2 *
          ∫ x in ball 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ := by
  obtain ⟨hint, hle⟩ := integral_sq_div_norm_sq_le (μ := μ) hn hu huc
  have hm : AEStronglyMeasurable (fun x => u x / ‖x‖) (μ.restrict (ball 0 r)) :=
    (hu.continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable
  have hoff : ∀ x ∉ ball (0 : E) r, u x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  have hDoff : ∀ x ∉ ball (0 : E) r, fderiv ℝ u x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun h => hx (hsupp h)
  have hDu : Continuous fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hDi : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) μ :=
    hDu.integrable_of_hasCompactSupport ((huc.fderiv ℝ).mono fun x hx h => hx (by simp [h]))
  have hui : Integrable (fun x => u x ^ 2 / r ^ 2) μ :=
    ((hu.continuous.pow 2).div_const _).integrable_of_hasCompactSupport
      (huc.mono fun x hx h => hx (by simp [h]))
  refine ⟨(memLp_two_iff_integrable_sq hm).2 ((hint.restrict).congr
    (Eventually.of_forall fun x => by simp [div_pow])), ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hoff x hx]]
  calc ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ
      ≤ (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := hle
    _ = 4 / ((finrank ℝ E : ℝ) - 2) ^ 2 * ∫ x in ball 0 r, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hDoff x hx],
          div_pow]
        norm_num
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono hDi.integrableOn
          (hDi.add hui).integrableOn fun x => ?_) (by positivity)
        have : 0 ≤ u x ^ 2 / r ^ 2 := by positivity
        dsimp only
        linarith

/-- **Hardy's inequality for `C¹_c` functions**, in `L²` form:
`‖u / ‖x‖‖_{L²} ≤ 2 / (n - 2) ‖Du‖_{L²}` for `u ∈ C¹_c(E)`, `n ≥ 3`. -/
theorem eLpNorm_div_norm_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    eLpNorm (fun x => u x / ‖x‖) 2 μ ≤
      ENNReal.ofReal (2 / ((finrank ℝ E : ℝ) - 2)) * eLpNorm (fderiv ℝ u) 2 μ := by
  obtain ⟨hint, hle⟩ := integral_sq_div_norm_sq_le (μ := μ) hn hu huc
  have hc : 0 < (finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  have hm : AEStronglyMeasurable (fun x => u x / ‖x‖) μ :=
    (hu.continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable
  have h1 : MemLp (fun x => u x / ‖x‖) 2 μ :=
    (memLp_two_iff_integrable_sq hm).2 (hint.congr (Eventually.of_forall fun x => by
      simp [div_pow]))
  have h2 : MemLp (fderiv ℝ u) 2 μ :=
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huc.fderiv ℝ)
  rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top, ← ENNReal.ofReal_toReal h2.eLpNorm_ne_top,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ((finrank ℝ E : ℝ) - 2)), ← Real.sqrt_mul
    (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  convert hle using 2
  simp [div_pow]

/-- **Hardy's inequality on `H¹(E)`** (Evans §5.8.4, Theorem 7), `L²` form: for
`u ∈ W^{1,2}(E)`, `n = dim E ≥ 3`, `u / ‖x‖ ∈ L²(E)` and
`‖u / ‖x‖‖_{L²} ≤ 2 / (n - 2) ‖Du‖_{L²}`, `Du = weakFDeriv μ ⊤ u`. -/
theorem MemWkp.eLpNorm_div_norm_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : MemWkp μ ⊤ 2 1 u) :
    MemLp (fun x => u x / ‖x‖) 2 μ ∧ eLpNorm (fun x => u x / ‖x‖) 2 μ ≤
      ENNReal.ofReal (2 / ((finrank ℝ E : ℝ) - 2)) * eLpNorm (weakFDeriv μ ⊤ u) 2 μ := by
  obtain ⟨ψ, hψc, hψs, hψf, hψD⟩ := hu.exists_contDiff_tendsto one_le_two ENNReal.ofNat_ne_top
  set c := ENNReal.ofReal (2 / ((finrank ℝ E : ℝ) - 2))
  set Du := weakFDeriv μ ⊤ u
  have huL : MemLp u 2 μ := by simpa using hu.memLp
  have hDu : MemLp Du 2 μ := by simpa using hu.memLp_weakFDeriv le_rfl
  have hm : AEStronglyMeasurable (fun x => u x / ‖x‖) μ :=
    (huL.aestronglyMeasurable.aemeasurable.div continuous_norm.measurable.aemeasurable).aestronglyMeasurable
  -- a subsequence converging a.e.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hψf).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun i => ψ (ns i) x / ‖x‖) atTop (𝓝 (u x / ‖x‖)) :=
    hae.mono fun x hx => hx.div_const _
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun i =>
    ((hψc (ns i)).continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable)
    _ hm hlim
  -- the bound along the subsequence
  have hbound : ∀ i, eLpNorm (fun x => ψ (ns i) x / ‖x‖) 2 μ ≤
      c * (eLpNorm (fun x => fderiv ℝ (ψ (ns i)) x - Du x) 2 μ + eLpNorm Du 2 μ) := by
    intro i
    refine (PDEResLib.eLpNorm_div_norm_le hn (hψc (ns i)) (hψs (ns i))).trans ?_
    gcongr
    exact eLpNorm_le_add_of_norm_le ((hψc (ns i)).continuous_fderiv one_ne_zero).aestronglyMeasurable
      (((hψc (ns i)).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub hDu.aestronglyMeasurable) hDu.aestronglyMeasurable
      one_le_two fun x => norm_le_norm_sub_add _ _
  have hconv : Tendsto (fun i => c * (eLpNorm (fun x => fderiv ℝ (ψ (ns i)) x - Du x) 2 μ +
      eLpNorm Du 2 μ)) atTop (𝓝 (c * eLpNorm Du 2 μ)) := by
    have h := (hψD.comp hns.tendsto_atTop).add_const (eLpNorm Du 2 μ)
    rw [zero_add] at h
    exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  have hle : eLpNorm (fun x => u x / ‖x‖) 2 μ ≤ c * eLpNorm Du 2 μ := by
    refine hfatou.trans ?_
    rw [← hconv.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDu.eLpNorm_lt_top)), hle⟩

/-- **Hardy's inequality on `H¹(E)`** (Evans §5.8.4, Theorem 7): for `u ∈ W^{1,2}(E)`,
`n = dim E ≥ 3`, `u / ‖x‖ ∈ L²(E)` and `∫ u² / ‖x‖² ≤ (2 / (n - 2))² ∫ ‖Du‖²` (the sharp
constant). -/
theorem MemWkp.integral_sq_div_norm_sq_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : MemWkp μ ⊤ 2 1 u) :
    MemLp (fun x => u x / ‖x‖) 2 μ ∧ ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
      (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖weakFDeriv μ ⊤ u x‖ ^ 2 ∂μ := by
  obtain ⟨h1, hle⟩ := hu.eLpNorm_div_norm_le hn
  refine ⟨h1, ?_⟩
  have hDu : MemLp (weakFDeriv μ ⊤ u) 2 μ := by simpa using hu.memLp_weakFDeriv le_rfl
  have hc : 0 < (finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith
  rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hDu.eLpNorm_ne_top,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hDu, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hA : 0 ≤ ∫ x, ‖u x / ‖x‖‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at this
  have e : (fun x => u x ^ 2 / ‖x‖ ^ 2) = fun x => ‖u x / ‖x‖‖ ^ 2 := by
    funext x
    simp [div_pow]
  rw [e]
  exact this

end PDEResLib

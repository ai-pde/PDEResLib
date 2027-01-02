import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Kernel

/-!
# The Gaussian upper bound of the fundamental solution

The fundamental solution of `∂ₜu − ∇·(A ∇u) = 0` with bounded measurable elliptic coefficients
satisfies `0 ≤ Γ(t, x; s, y) ≤ C (t − s)^{−d/2} exp(−c |x − y|² / (t − s))`, where `C` and `c`
depend only on the dimension and the ellipticity constants.

## Main results

* `isBoundedWeight_radial`: the weights `a |y − x|² R / (R² + |y − x|²)`.
* `exists_kernel_le_gaussian`: **the Gaussian upper bound** of the fundamental solution.
* `exists_abs_le_integral_gaussian`: the bound of solutions by the Gaussian mean of the initial
  value.
* `IsFundamentalSolution.integral_mul_eq_comp`: the **Chapman–Kolmogorov identity**, for the
  operators.

## Implementation notes

The bound with exponential weights is used with the weights of radius `R` between `|x − y| / 2` and
`|x − y|` and with slope proportional to `R / (t − s)`. Rational values of `R` suffice, so that the
bound holds for almost every `y`, for every `(t, x)`.

## References

* D. G. Aronson, *Bounds for the fundamental solution of a parabolic equation*, Bulletin of the
  American Mathematical Society 73 (1967), 890–896.
* E. B. Davies, *Explicit constants for Gaussian upper bounds on heat kernels*, American Journal of
  Mathematics 109 (1987), 319–333.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- If `|y − z|² ≤ K h`, then `|x − z|² / h ≤ 2 |x − y|² / h + 2 K`. -/
theorem norm_sub_sq_div_le {E : Type*} [SeminormedAddCommGroup E] {x y z : E} {h K : ℝ}
    (hh : 0 < h) (hK : ‖y - z‖ ^ 2 ≤ K * h) :
    ‖x - z‖ ^ 2 / h ≤ 2 * (‖x - y‖ ^ 2 / h) + 2 * K := by
  have h1 := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub x y z) 2).trans add_sq_le
  rw [div_le_iff₀ hh, add_mul, mul_assoc, div_mul_cancel₀ _ hh.ne']
  linarith

/-- **The radial weights**: `a (R − R³ / (R² + |y − x|²))` is smooth and bounded, with gradient at
most `a`. -/
theorem isBoundedWeight_radial {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    IsBoundedWeight a fun y ↦ a * (R - R ^ 3 / (R ^ 2 + ‖y - x‖ ^ 2)) := by
  have hpos (y : EuclideanSpace ℝ (Fin d)) : 0 < R ^ 2 + ‖y - x‖ ^ 2 := by positivity
  have hs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin d) ↦ R ^ 2 + ‖y - x‖ ^ 2 :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨contDiff_const.mul (contDiff_const.sub (contDiff_const.div hs fun y ↦ (hpos y).ne')),
    ⟨a * R, fun y ↦ ?_⟩, fun y ↦ ?_⟩
  · have h1 : R ^ 3 / (R ^ 2 + ‖y - x‖ ^ 2) ≤ R := by
      rw [div_le_iff₀ (hpos y)]
      nlinarith [mul_nonneg hR.le (sq_nonneg ‖y - x‖)]
    have h2 : 0 ≤ R ^ 3 / (R ^ 2 + ‖y - x‖ ^ 2) := by positivity
    rw [abs_of_nonneg (mul_nonneg ha (sub_nonneg.2 h1))]
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  · have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ R ^ 2 + ‖y - x‖ ^ 2)
        (2 • (innerSL ℝ (y - x))) y := by
      have := (((hasFDerivAt_id y).sub_const x).norm_sq).const_add (R ^ 2)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ ↦ a * (R - R ^ 3 / t))
        (a * (R ^ 3 / (R ^ 2 + ‖y - x‖ ^ 2) ^ 2)) (R ^ 2 + ‖y - x‖ ^ 2) := by
      refine (((((hasDerivAt_inv (hpos y).ne').const_mul (R ^ 3)).const_sub R).const_mul
        a).congr_deriv ?_)
      field_simp
    have h3 := h2.comp_hasFDerivAt y h1
    have h4 : ‖2 • (innerSL ℝ (y - x))‖ = 2 * ‖y - x‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
      simp
    have h5 : fderiv ℝ (fun y ↦ a * (R - R ^ 3 / (R ^ 2 + ‖y - x‖ ^ 2))) y =
        (a * (R ^ 3 / (R ^ 2 + ‖y - x‖ ^ 2) ^ 2)) • 2 • (innerSL ℝ (y - x)) := h3.fderiv
    rw [h5, norm_smul, h4, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_of_le_one_right ha ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    set r := ‖y - x‖
    nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg (R - r)), mul_nonneg (sq_nonneg R) (sq_nonneg r),
      sq_nonneg (r ^ 2)]

/-- The weighted bound of the integrals of the kernel: if `|∇φ| ≤ α` and `φ(x) = 0`, then
`∫_S Γ(t, x; s, y) dy ≤ C (t − s)^{−d/2} exp(K α² (t − s)) ∫_S e^{−φ}` for every measurable set `S`
of finite measure. -/
private theorem exists_setIntegral_kernel_le_weight (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ), IsBoundedWeight α φ → φ z.2 = 0 →
      ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S → volume S < ⊤ →
        ∫ y in S, Γ s z y ≤ C * (z.1 - s) ^ (-((d : ℝ) / 2)) * Real.exp (K * α ^ 2 * (z.1 - s)) *
          ∫ y in S, Real.exp (-φ y) := by
  obtain ⟨C, K, hC, hK, hb⟩ := exists_ae_abs_le_exp_mul_integral d hlam Lam
  refine ⟨C, K, hC, hK, fun T₀ T₁ A Γ h hA s hs z hz φ α hφ hφ0 S hS hSf ↦ ?_⟩
  have hf : MemLp (S.indicator fun _ ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hSf.ne)
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs hf
  have hae : uc s =ᵐ[volume] S.indicator fun _ ↦ (1 : ℝ) := hu0 ▸ hf.coeFn_toLp
  have h2 := hb s T₁ A u Du uc _ α hu (hA.mono (timeCylinder_mono hs.1 le_rfl le_rfl)) hφ.neg
    (((integrable_indicator_iff hS).2 (integrableOn_const hSf.ne)).congr hae.symm)
  have h3 : ∫ y, Real.exp (-φ y) * |uc s y| = ∫ y in S, Real.exp (-φ y) := by
    rw [← integral_mul_indicator_one hS]
    exact integral_congr_ae (hae.mono fun y hy ↦ by
      simp only [hy, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) y)])
  rw [h3] at h2
  have hc : ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ (y.1 - s) ^ (-((d : ℝ) / 2)))
      (Ioo s T₁ ×ˢ univ) :=
    ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (sub_pos.2 hy.1.1).ne'
  have hφc := hφ.contDiff.continuous
  set I := ∫ y in S, Real.exp (-φ y)
  have h4 := le_of_ae_le_of_continuousOn (μ := volume) (isOpen_Ioo.prod isOpen_univ)
    (h.continuousOn s hs _ hf) (g := fun y ↦ C * (y.1 - s) ^ (-((d : ℝ) / 2)) *
      Real.exp (K * α ^ 2 * (y.1 - s)) * I * Real.exp (φ y.2))
    (((continuousOn_const.mul hc).mul (by fun_prop)).mul continuousOn_const |>.mul (by fun_prop))
    (by
      filter_upwards [h1, h2] with y k1 k2
      rw [← k1]
      simpa only [neg_neg] using (le_abs_self _).trans k2) hz
  simpa only [hφ0, Real.exp_zero, mul_one, integral_mul_indicator_one hS] using h4

/-- The bound of the kernel with an exponential weight. -/
private theorem exists_kernel_le_weight (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ), IsBoundedWeight α φ → φ z.2 = 0 →
        ∀ᵐ y, Γ s z y ≤ C * (z.1 - s) ^ (-((d : ℝ) / 2)) * Real.exp (K * α ^ 2 * (z.1 - s)) *
          Real.exp (-φ y) := by
  obtain ⟨C, K, hC, hK, hb⟩ := exists_setIntegral_kernel_le_weight d hlam Lam
  refine ⟨C, K, hC, hK, fun T₀ T₁ A Γ h hA s hs z hz φ α hφ hφ0 ↦ ?_⟩
  obtain ⟨N, hN⟩ := hφ.exists_bound
  have hei (S : Set (EuclideanSpace ℝ (Fin d))) (hSf : volume S < ⊤) :
      IntegrableOn (fun y ↦ Real.exp (-φ y)) S := by
    refine Measure.integrableOn_of_bounded (M := Real.exp N) hSf.ne
      (Real.continuous_exp.comp hφ.contDiff.continuous.neg).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hN y)).1])
  have hΓi := (h.integral_le_one hA hs hz).1
  refine (ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun S _ hSf ↦ ((hei S hSf).const_mul _).sub hΓi.integrableOn) fun S hS hSf ↦ ?_).mono
    fun y hy ↦ sub_nonneg.1 hy
  simp only [Pi.sub_apply]
  rw [integral_sub ((hei S hSf).const_mul _) hΓi.integrableOn, sub_nonneg, integral_const_mul]
  exact hb T₀ T₁ A Γ h hA s hs z hz φ α hφ hφ0 S hS hSf

/-- **The Gaussian upper bound of the fundamental solution**:
`0 ≤ Γ(t, x; s, y) ≤ C (t − s)^{−d/2} exp(−c |x − y|² / (t − s))` for every `(t, x)` and almost
every `y`. The constants depend only on the dimension and the ellipticity constants. -/
theorem exists_kernel_le_gaussian (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
        ∀ᵐ y, 0 ≤ Γ s z y ∧ Γ s z y ≤
          C * (z.1 - s) ^ (-((d : ℝ) / 2)) * Real.exp (-(c * ‖z.2 - y‖ ^ 2 / (z.1 - s))) := by
  obtain ⟨C, K, hC, hK, hb⟩ := exists_kernel_le_weight d hlam Lam
  refine ⟨C, 1 / (64 * K), hC, by positivity, fun T₀ T₁ A Γ h hA s hs z hz ↦ ?_⟩
  have hτ : 0 < z.1 - s := sub_pos.2 hz.1.1
  set τ := z.1 - s with hτd
  -- the weights with rational radii
  have h1 : ∀ᵐ y, ∀ R : {R : ℚ // 0 < (R : ℝ)}, Γ s z y ≤ C * τ ^ (-((d : ℝ) / 2)) *
      Real.exp (K * (R / (4 * K * τ)) ^ 2 * τ) *
        Real.exp (-((R : ℝ) / (4 * K * τ) * (R - R ^ 3 / (R ^ 2 + ‖y - z.2‖ ^ 2)))) :=
    ae_all_iff.2 fun ⟨R, hR⟩ ↦ hb T₀ T₁ A Γ h hA s hs z hz _ _
      (isBoundedWeight_radial (a := R / (4 * K * τ)) (by positivity) hR z.2) (by
        simp only [sub_self, norm_zero]
        field_simp
        ring)
  have h0 := hb T₀ T₁ A Γ h hA s hs z hz _ 0 isBoundedWeight_zero rfl
  filter_upwards [h.ae_nonneg hA hs hz, h0, h1] with y h2 h3 h4
  refine ⟨h2, ?_⟩
  rcases (norm_nonneg (z.2 - y)).eq_or_lt with h5 | h5
  · rw [← h5]
    simpa using h3
  obtain ⟨R, hR1, hR2⟩ := exists_rat_btwn (half_lt_self h5)
  have hR : 0 < (R : ℝ) := (half_pos h5).trans hR1
  refine (h4 ⟨R, hR⟩).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [norm_sub_rev y z.2]
  set r := ‖z.2 - y‖
  -- the weight at distance at least `R` is at least `R / 2`
  have h6 : (R : ℝ) / 2 ≤ R - R ^ 3 / (R ^ 2 + r ^ 2) := by
    have h7 : (R : ℝ) ^ 3 / (R ^ 2 + r ^ 2) ≤ R / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_nonneg hR.le (sub_nonneg.2 (pow_le_pow_left₀ hR.le hR2.le 2))]
    linarith
  have h8 : (R : ℝ) / (4 * K * τ) * (R / 2) ≤
      R / (4 * K * τ) * (R - R ^ 3 / (R ^ 2 + r ^ 2)) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h9 : K * ((R : ℝ) / (4 * K * τ)) ^ 2 * τ - R / (4 * K * τ) * (R / 2) =
      -((R : ℝ) ^ 2 / (16 * K * τ)) := by
    field_simp
    ring
  have h10 : 1 / (64 * K) * r ^ 2 / τ ≤ (R : ℝ) ^ 2 / (16 * K * τ) := by
    have e : 1 / (64 * K) * r ^ 2 / τ = (r / 2) ^ 2 / (16 * K * τ) := by
      field_simp
      ring
    rw [e]
    gcongr
  linarith

/-- Gaussian functions on `ℝᵈ` are integrable. -/
theorem integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(b * ‖y‖ ^ 2))) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    0 (0 : EuclideanSpace ℝ (Fin d))).norm
  refine h.congr (.of_forall fun y ↦ ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- **The Gaussian bound of solutions**: the continuous representative of the solution with initial
value `f ∈ L²(ℝᵈ)` at the time `s` satisfies
`|u(t, x)| ≤ C (t − s)^{−d/2} ∫ exp(−c |x − y|² / (t − s)) |f(y)| dy` at every point. -/
theorem exists_abs_le_integral_gaussian (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsFundamentalSolution T₀ T₁ A Γ →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ∀ s ∈ Ico T₀ T₁, ∀ z ∈ Ioo s T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
        |∫ y, Γ s z y * f y| ≤ C * (z.1 - s) ^ (-((d : ℝ) / 2)) *
          ∫ y, Real.exp (-(c * ‖z.2 - y‖ ^ 2 / (z.1 - s))) * |f y| := by
  obtain ⟨C, c, hC, hc, hb⟩ := exists_kernel_le_gaussian d hlam Lam
  refine ⟨C, c, hC, hc, fun T₀ T₁ A Γ h hA s hs z hz f hf ↦ ?_⟩
  have hτ : 0 < z.1 - s := sub_pos.2 hz.1.1
  have hG : MemLp (fun y ↦ Real.exp (-(c * ‖z.2 - y‖ ^ 2 / (z.1 - s)))) 2 volume := by
    rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
    have h1 := (integrable_exp_neg_mul_norm_sq (d := d) (b := 2 * c / (z.1 - s))
      (by positivity)).comp_sub_left z.2
    refine h1.congr (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_ae ((h.memLp s hs z hz).integrable_mul hf).abs
    ((hG.integrable_mul hf.abs).const_mul _) ?_
  filter_upwards [hb T₀ T₁ A Γ h hA s hs z hz] with y hy
  rw [abs_mul, abs_of_nonneg hy.1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)

/-- **The Chapman–Kolmogorov identity** for the operators: the solution at the time `t` is the
potential from the time `r ∈ (s, t)` of the solution at the time `r`. -/
theorem IsFundamentalSolution.integral_mul_eq_comp {T₀ T₁ lam Lam s r : ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsFundamentalSolution T₀ T₁ A Γ)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0) (hs : s ∈ Ico T₀ T₁)
    (hr : r ∈ Ioo s T₁) {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ioo r T₁ ×ˢ univ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun w ↦ ∫ y, Γ s (r, w) y * f y) 2 volume ∧
      ∫ y, Γ s z y * f y = ∫ w, Γ r z w * ∫ y, Γ s (r, w) y * f y := by
  obtain ⟨u, Du, uc, hu, hu0, h1⟩ := h.exists_isSolutionPath hA hs hf
  have h2 := hu.coeFn_ae_eq (h.continuousOn s hs f hf) h1 hr
  have h3 : MemLp (fun w ↦ ∫ y, Γ s (r, w) y * f y) 2 volume := (Lp.memLp (uc r)).ae_eq h2
  refine ⟨h3, ?_⟩
  have hr' : r ∈ Ico T₀ T₁ := ⟨hs.1.trans hr.1.le, hr.2⟩
  have hsub : Ioo r T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo s T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo_left hr.1.le) Subset.rfl
  have h4 := h.ae_eq r hr' u Du uc (hu.mono hr.1.le le_rfl)
  have h5 (z' : ℝ × EuclideanSpace ℝ (Fin d)) :
      ∫ w, Γ r z' w * uc r w = ∫ w, Γ r z' w * ∫ y, Γ s (r, w) y * f y :=
    integral_congr_ae (h2.mono fun w hw ↦ by simp only [hw])
  simp only [h5] at h4
  exact Measure.eqOn_open_of_ae_eq (μ := volume)
    ((h1.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))).symm.trans h4)
    (isOpen_Ioo.prod isOpen_univ) ((h.continuousOn s hs f hf).mono hsub)
    (h.continuousOn r hr' _ h3) hz

end EllipticRegularity.Parabolic

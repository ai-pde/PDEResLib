import PDEResLib.Toolkit.FunctionSpaces.BD.GaugeHardy
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates

/-!
# Korn's second inequality for harmonic fields

Let `Ω` be a bounded open convex set containing the ball `B(0, r)`, and let `v` be a field with
harmonic components `vᵢ` in an orthonormal basis `b`. The entries `eᵢⱼ = (∂ᵢvⱼ + ∂ⱼvᵢ) / 2` of the
strain are harmonic, and the second derivatives of `v` are first derivatives of the strain,
`∂ₖ∂ᵢvⱼ = ∂ᵢeₖⱼ + ∂ₖeᵢⱼ - ∂ⱼeᵢₖ`. The interior gradient estimate bounds them in `L²(Ω)` with the
weight `1 - ρ`, `ρ` the gauge of `Ω`, and Hardy's inequality along rays bounds `∂ᵢvⱼ`.

## Main results

* `PDEResLib.enorm_fderiv_sq_le_of_harmonic`: the interior gradient estimate in `L²`.
* `PDEResLib.lintegral_weight_fderiv_sq_le_of_harmonic`: the weighted estimate
  `∫_Ω (1 - ρ)² |∇f|² ≤ C ∫_Ω f²` for harmonic `f`.
* `PDEResLib.exists_lintegral_fderiv_sq_le_of_harmonic`: Korn's second inequality for fields with
  harmonic components.
-/

open MeasureTheory Set Filter Topology Module Metric InnerProductSpace
open scoped ENNReal NNReal ContDiff Laplacian RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {r : ℝ}

/-! ### Interior estimates -/

variable (E) in
/-- The constant of the interior gradient estimate in `L²`. -/
def gradL2Const : ℝ :=
  (2 ^ (finrank ℝ E + 1) * finrank ℝ E / (volume : Measure E).real (ball 0 1)) ^ 2 *
    (volume : Measure E).real (ball 0 1)

variable (E) in
/-- The constant `gradL2Const` is nonnegative. -/
theorem gradL2Const_nonneg : 0 ≤ gradL2Const E :=
  mul_nonneg (sq_nonneg _) measureReal_nonneg

/-- **The interior gradient estimate in `L²`**: `|∇f(x)|² ≤ C R^{-n-2} ∫_{B(x,R)} f²` for `f`
harmonic near the closed ball. -/
theorem enorm_fderiv_sq_le_of_harmonic (ho : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hharm : ∀ x ∈ Ω, Δ f x = 0) {x : E} {R : ℝ} (hR : 0 < R) (hB : closedBall x R ⊆ Ω) :
    ‖fderiv ℝ f x‖ₑ ^ 2 ≤ ENNReal.ofReal (gradL2Const E * (R ^ (finrank ℝ E + 2))⁻¹) *
      ∫⁻ y in ball x R, ‖f y‖ₑ ^ 2 := by
  set n := finrank ℝ E
  set α := (volume : Measure E).real (ball 0 1)
  have hα : 0 < α := Laplace.measureReal_ball_pos 0 one_pos
  have hc : ContinuousOn f (closedBall x R) := hf.continuousOn.mono hB
  have hK : IsCompact (closedBall x R) := isCompact_closedBall x R
  have hi : IntegrableOn (fun y ↦ f y ^ 2) (ball x R) :=
    ((hc.pow 2).integrableOn_compact hK).mono_set ball_subset_closedBall
  have hi1 : IntegrableOn (fun y ↦ |f y|) (ball x R) :=
    (hc.abs.integrableOn_compact hK).mono_set ball_subset_closedBall
  have hvol : (volume : Measure E).real (ball x R) = R ^ n * α := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  -- the Cauchy–Schwarz inequality on the ball
  have hCS : (∫ y in ball x R, |f y|) ^ 2 ≤ R ^ n * α * ∫ y in ball x R, f y ^ 2 := by
    set I := ∫ y in ball x R, |f y|
    set J := ∫ y in ball x R, f y ^ 2
    set m := R ^ n * α
    have hm : 0 < m := by positivity
    have h : 0 ≤ ∫ y in ball x R, (m * |f y| - I) ^ 2 := integral_nonneg fun y ↦ sq_nonneg _
    have hfin : IsFiniteMeasure (volume.restrict (ball x R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have e : ∫ y in ball x R, (m * |f y| - I) ^ 2 = m ^ 2 * J - 2 * m * I * I + I ^ 2 * m := by
      have e1 (y : E) : (m * |f y| - I) ^ 2 =
          m ^ 2 * f y ^ 2 - 2 * m * I * |f y| + I ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]; ring
      simp only [e1]
      have i1 : Integrable (fun y ↦ m ^ 2 * f y ^ 2) (volume.restrict (ball x R)) := hi.const_mul _
      have i2 : Integrable (fun y ↦ 2 * m * I * |f y|) (volume.restrict (ball x R)) :=
        hi1.const_mul _
      have i3 : Integrable (fun y ↦ m ^ 2 * f y ^ 2 - 2 * m * I * |f y|)
        (volume.restrict (ball x R)) := i1.sub i2
      rw [integral_add i3 (integrable_const _), integral_sub i1 i2,
        integral_const_mul, integral_const_mul,
        integral_const, smul_eq_mul, measureReal_restrict_apply_univ, hvol]
      ring
    rw [e] at h
    have h2 : 0 ≤ m * (m * J - I ^ 2) := by nlinarith
    linarith [(mul_nonneg_iff_of_pos_left hm).1 h2]
  have hgrad : ‖gradient f x‖ ≤ 2 ^ (n + 1) * n / (α * R ^ (n + 1)) * ∫ y in ball x R, |f y| :=
    Laplace.norm_gradient_le_integral ho hR hB hf hharm
  have hnorm : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have hreal : ‖fderiv ℝ f x‖ ^ 2 ≤
      gradL2Const E * (R ^ (n + 2))⁻¹ * ∫ y in ball x R, f y ^ 2 := by
    rw [← hnorm]
    refine (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hCS (sq_nonneg _)).trans (le_of_eq ?_)
    have hG : gradL2Const E = (2 ^ (n + 1) * n / α) ^ 2 * α := rfl
    rw [hG]
    field_simp
    ring
  have hof : ∫⁻ y in ball x R, ‖f y‖ₑ ^ 2 = ENNReal.ofReal (∫ y in ball x R, f y ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y ↦ sq_nonneg _)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [hof, ← ENNReal.ofReal_mul (mul_nonneg (gradL2Const_nonneg E) (by positivity)),
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The gradient estimate at `x ∈ Ω` on the ball of radius `r (1 - ρ x) / 2`. -/
theorem enorm_fderiv_sq_le_gauge (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hr : 0 < r)
    (hB : ball 0 r ⊆ Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hharm : ∀ x ∈ Ω, Δ f x = 0)
    {x : E} (hx : x ∈ Ω) :
    ‖fderiv ℝ f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (gradL2Const E * ((r * (1 - gauge Ω x) / 2) ^ (finrank ℝ E + 2))⁻¹) *
        ∫⁻ y in ball x (r * (1 - gauge Ω x) / 2), ‖f y‖ₑ ^ 2 := by
  have h1 : 0 < r * (1 - gauge Ω x) :=
    mul_pos hr (sub_pos.2 ((mem_iff_gauge_lt_one hc ho (hB (mem_ball_self hr))).1 hx))
  exact enorm_fderiv_sq_le_of_harmonic ho hf hharm (half_pos h1)
    ((closedBall_subset_ball (half_lt_self h1)).trans (ball_subset_of_gauge hc ho hr hB x))

/-- The gradient estimate on `Ω / 2`: `|∇f(x)|² ≤ C ∫_Ω f²` if `ρ x ≤ 1/2`. -/
theorem enorm_fderiv_sq_le_of_gauge_le (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hr : 0 < r)
    (hB : ball 0 r ⊆ Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hharm : ∀ x ∈ Ω, Δ f x = 0)
    {x : E} (hx : gauge Ω x ≤ 1 / 2) :
    ‖fderiv ℝ f x‖ₑ ^ 2 ≤ ENNReal.ofReal (gradL2Const E * ((r / 4) ^ (finrank ℝ E + 2))⁻¹) *
      ∫⁻ y in Ω, ‖f y‖ₑ ^ 2 := by
  have hx' : x ∈ Ω := (mem_iff_gauge_lt_one hc ho (hB (mem_ball_self hr))).2 (by linarith)
  have h1 : r / 4 ≤ r * (1 - gauge Ω x) / 2 := by nlinarith
  refine (enorm_fderiv_sq_le_gauge hc ho hr hB hf hharm hx').trans (mul_le_mul' ?_ ?_)
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (gradL2Const_nonneg E))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _)
  · refine lintegral_mono_set ((ball_subset_ball ?_).trans (ball_subset_of_gauge hc ho hr hB x))
    linarith

/-- **The weighted gradient estimate** `∫_Ω (1 - ρ)² |∇f|² ≤ C ∫_Ω f²` for harmonic `f`. -/
theorem lintegral_weight_fderiv_sq_le_of_harmonic (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hr : 0 < r)
    (hB : ball 0 r ⊆ Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hharm : ∀ x ∈ Ω, Δ f x = 0) :
    ∫⁻ x in Ω, ENNReal.ofReal (1 - gauge Ω x) ^ 2 * ‖fderiv ℝ f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (gradL2Const E * 2 ^ (finrank ℝ E + 2) * (r ^ 2)⁻¹) *
        (ENNReal.ofReal ((3 / 2) ^ finrank ℝ E) * volume (ball (0 : E) 1)) *
          ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 := by
  set n := finrank ℝ E
  -- a measurable extension of `f²`
  let H : E → ℝ≥0∞ := Ω.indicator fun y ↦ ‖f y‖ₑ ^ 2
  have hH : Measurable H := by
    have h1 : Measurable (Ω.indicator f) := by
      classical
      have := (hf.continuousOn).measurable_piecewise (g := fun _ ↦ (0 : ℝ))
        continuous_const.continuousOn ho.measurableSet
      exact this
    have h2 : H = fun y ↦ ‖Ω.indicator f y‖ₑ ^ 2 := by
      funext y
      by_cases hy : y ∈ Ω <;> simp [H, hy]
    rw [h2]
    exact h1.eNorm.pow_const 2
  have hHΩ : ∫⁻ x in Ω, H x = ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 :=
    setLIntegral_congr_fun ho.measurableSet fun x hx ↦ indicator_of_mem hx _
  rw [mul_assoc, ← hHΩ]
  refine le_trans ?_ (mul_le_mul_right (lintegral_ball_average_le (μ := volume) hc ho hr hB hH) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' ho.measurableSet fun x hx ↦ ?_
  have h0 : 0 < 1 - gauge Ω x :=
    sub_pos.2 ((mem_iff_gauge_lt_one hc ho (hB (mem_ball_self hr))).1 hx)
  have h1 : 0 < r * (1 - gauge Ω x) := mul_pos hr h0
  have hb : ∫⁻ y in ball x (r * (1 - gauge Ω x) / 2), ‖f y‖ₑ ^ 2 =
      ∫⁻ y in ball x (r * (1 - gauge Ω x) / 2), H y :=
    setLIntegral_congr_fun measurableSet_ball fun y hy ↦ (indicator_of_mem
      (ball_subset_of_gauge hc ho hr hB x (ball_subset_ball (half_lt_self h1).le hy))
      fun y ↦ ‖f y‖ₑ ^ 2).symm
  refine (mul_le_mul_right (enorm_fderiv_sq_le_gauge hc ho hr hB hf hharm hx) _).trans
    (le_of_eq ?_)
  rw [hb, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow h0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg (gradL2Const_nonneg E) (by positivity)) (by positivity))]
  congr 2
  have hn : finrank ℝ E = n := rfl
  simp only [hn]
  generalize 1 - gauge Ω x = q at h0
  rw [div_pow, mul_pow r q (n + 2), mul_pow r q n]
  field_simp
  ring

/-! ### Harmonic fields -/

variable {ι : Type*} [Fintype ι]

/-- The entry `(∂ᵢvⱼ + ∂ⱼvᵢ) / 2` of the strain of a field with components `v`. -/
def strainEntry (b : OrthonormalBasis ι ℝ E) (v : ι → E → ℝ) (i j : ι) (x : E) : ℝ :=
  (fderiv ℝ (v j) x (b i) + fderiv ℝ (v i) x (b j)) / 2

section Smooth

variable {b : OrthonormalBasis ι ℝ E} {v : ι → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The first derivatives of a smooth function are smooth. -/
theorem contDiffOn_fderiv_apply [NormedSpace ℝ E]
    (ho : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (a : E) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x a) Ω :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The entries of the strain of a smooth field are smooth. -/
theorem contDiffOn_strainEntry (ho : IsOpen Ω) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) Ω) (i j : ι) :
    ContDiffOn ℝ ∞ (strainEntry b v i j) Ω :=
  ((contDiffOn_fderiv_apply ho (hv j) (b i)).add
    (contDiffOn_fderiv_apply ho (hv i) (b j))).div_const 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Second derivatives are first derivatives of the strain**:
`∂_c ∂ᵢ vⱼ = ∂ᵢ e_{cj} + ∂_c eᵢⱼ - ∂ⱼ eᵢ_c`. -/
theorem fderiv_fderiv_apply_eq_strainEntry (ho : IsOpen Ω) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) Ω)
    {x : E} (hx : x ∈ Ω) (i j k : ι) :
    fderiv ℝ (fun y ↦ fderiv ℝ (v j) y (b i)) x (b k) =
      fderiv ℝ (strainEntry b v k j) x (b i) + fderiv ℝ (strainEntry b v i j) x (b k) -
        fderiv ℝ (strainEntry b v i k) x (b j) := by
  have hd (l : ι) (a : E) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (v l) y a) x :=
    ((contDiffOn_fderiv_apply ho (hv l) a).differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds hx)
  have hd' (l : ι) : DifferentiableAt ℝ (fderiv ℝ (v l)) x :=
    (((hv l).fderiv_of_isOpen ho (m := ∞) (by simp)).differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds hx)
  have e2 (l : ι) (a c : E) : fderiv ℝ (fun y ↦ fderiv ℝ (v l) y a) x c =
      fderiv ℝ (fderiv ℝ (v l)) x c a := by
    rw [fderiv_clm_apply (hd' l) (differentiableAt_const _)]
    simp
  have hs (l : ι) (a c : E) : fderiv ℝ (fderiv ℝ (v l)) x a c =
      fderiv ℝ (fderiv ℝ (v l)) x c a :=
    (((hv l).contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp)) a c
  have he (p q : ι) (c : E) : fderiv ℝ (strainEntry b v p q) x c =
      (fderiv ℝ (fderiv ℝ (v q)) x c (b p) + fderiv ℝ (fderiv ℝ (v p)) x c (b q)) / 2 := by
    have h : HasFDerivAt (strainEntry b v p q)
        ((2 : ℝ)⁻¹ • (fderiv ℝ (fun y ↦ fderiv ℝ (v q) y (b p)) x +
          fderiv ℝ (fun y ↦ fderiv ℝ (v p) y (b q)) x)) x := by
      have h1 := ((hd q (b p)).hasFDerivAt.add (hd p (b q)).hasFDerivAt).const_smul (2 : ℝ)⁻¹
      refine h1.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      simp only [strainEntry, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h.fderiv, ← e2, ← e2]
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  rw [e2, he, he, he, hs j (b i) (b k), hs k (b i) (b j), hs i (b k) (b j)]
  ring

/-- The sum of the gradients of all entries of the strain. -/
def strainGrad (b : OrthonormalBasis ι ℝ E) (v : ι → E → ℝ) (x : E) : ℝ≥0∞ :=
  ∑ i, ∑ j, ‖fderiv ℝ (strainEntry b v i j) x‖ₑ

omit [FiniteDimensional ℝ E] in
/-- `strainGrad` is measurable. -/
theorem measurable_strainGrad : Measurable (strainGrad b v) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (measurable_fderiv ℝ (strainEntry b v i j)).eNorm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of one entry is bounded by `strainGrad`. -/
theorem enorm_fderiv_strainEntry_le (i j : ι) (x : E) :
    ‖fderiv ℝ (strainEntry b v i j) x‖ₑ ≤ strainGrad b v x :=
  (Finset.single_le_sum (f := fun j ↦ ‖fderiv ℝ (strainEntry b v i j) x‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖fderiv ℝ (strainEntry b v i j) x‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivatives of `v` are bounded by `3 n strainGrad`. -/
theorem enorm_fderiv_fderiv_apply_le (ho : IsOpen Ω) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) Ω)
    {x : E} (hx : x ∈ Ω) (i j : ι) (c : E) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ (v j) y (b i)) x c‖ₑ ≤
      3 * Fintype.card ι * ‖c‖ₑ * strainGrad b v x := by
  set L := fderiv ℝ (fun y ↦ fderiv ℝ (v j) y (b i)) x
  have h1 (p q k : ι) : ‖fderiv ℝ (strainEntry b v p q) x (b k)‖ₑ ≤ strainGrad b v x := by
    refine ((fderiv ℝ (strainEntry b v p q) x).le_opENorm (b k)).trans ?_
    rw [← ofReal_norm (b k), b.norm_eq_one, ENNReal.ofReal_one, mul_one]
    exact enorm_fderiv_strainEntry_le p q x
  have h2 (k : ι) : ‖L (b k)‖ₑ ≤ 3 * strainGrad b v x := by
    rw [fderiv_fderiv_apply_eq_strainEntry ho hv hx i j k]
    refine eNorm_sub_le.trans ((add_le_add_left (eNorm_add_le _ _) _).trans
      ((add_le_add (add_le_add (h1 _ _ _) (h1 _ _ _)) (h1 _ _ _)).trans (le_of_eq ?_)))
    ring
  have h3 : L c = ∑ k, ⟪b k, c⟫ * L (b k) := by
    conv_lhs => rw [← b.sum_repr c, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, b.repr_apply_apply]
  rw [h3]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ ‖c‖ₑ * (3 * strainGrad b v x)) fun k _ ↦ ?_).trans (le_of_eq ?_))
  · rw [eNorm_mul]
    refine mul_le_mul' ?_ (h2 k)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [b.norm_eq_one, one_mul]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

omit [FiniteDimensional ℝ E] in
/-- The bound along the ray through `x`: the derivative `∂ᵢvⱼ` at `x` is bounded by its value at
`x / 2` and the integral of the gradient of the strain. -/
theorem enorm_fderiv_apply_le_ray (hc : Convex ℝ Ω) (ho : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) Ω) {x : E} (hx : x ∈ Ω) (i j : ι) :
    ‖fderiv ℝ (v j) x (b i)‖ₑ ≤ ‖fderiv ℝ (v j) ((1 / 2 : ℝ) • x) (b i)‖ₑ +
      3 * Fintype.card ι * ‖x‖ₑ * ∫⁻ s in Ioo (1 / 2 : ℝ) 1, strainGrad b v (s • x) := by
  set g : E → ℝ := fun y ↦ fderiv ℝ (v j) y (b i)
  have hg : ContDiffOn ℝ ∞ g Ω := contDiffOn_fderiv_apply ho (hv j) (b i)
  have hsx {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) : s • x ∈ Ω := by
    have h := hc h0 hx (sub_nonneg.2 hs.2) (by linarith [hs.1]) (by ring : 1 - s + s = 1)
    simpa using h
  have hline (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s • x) x s := by
    simpa using (hasDerivAt_id s).smul_const x
  have hd : ∀ s ∈ uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (s • x)) (fderiv ℝ g (s • x) x) s := fun s hs ↦ by
    rw [uIcc_of_le (by norm_num)] at hs
    exact (((hg.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds (hsx hs))).hasFDerivAt).comp_hasDerivAt s (hline s)
  have hcont : ContinuousOn (fun s : ℝ ↦ fderiv ℝ g (s • x) x) (uIcc (1 / 2 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact ((hg.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (by fun_prop) fun s hs ↦ hsx hs).clm_apply continuousOn_const
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [one_smul, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo] at hF
  have e : g x = g ((1 / 2 : ℝ) • x) + ∫ s in Ioo (1 / 2 : ℝ) 1, fderiv ℝ g (s • x) x := by
    rw [hF]; ring
  change ‖g x‖ₑ ≤ ‖g ((1 / 2 : ℝ) • x)‖ₑ + _
  have hm : Measurable fun s : ℝ ↦ strainGrad b v (s • x) :=
    measurable_strainGrad.comp (measurable_id.smul_const x)
  rw [e, ← lintegral_const_mul _ hm]
  refine (eNorm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_)
  exact enorm_fderiv_fderiv_apply_le ho hv (hsx (Ioo_subset_Icc_self hs)) i j x

end Smooth

/-- Korn's second inequality for harmonic fields on a bounded open convex set containing a ball
around `0`. -/
private theorem exists_lintegral_fderiv_sq_le_of_ball_subset (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hr : 0 < r) (hB : ball 0 r ⊆ Ω) (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ≥0, ∀ v : ι → E → ℝ, (∀ i, ContDiffOn ℝ ∞ (v i) Ω) → (∀ i, ∀ x ∈ Ω, Δ (v i) x = 0) →
      ∀ i j, ∫⁻ x in Ω, ‖fderiv ℝ (v j) x (b i)‖ₑ ^ 2 ≤
        C * ((∫⁻ x in Ω, ‖v j x‖ₑ ^ 2) +
          ∑ k, ∑ l, ∫⁻ x in Ω, ‖strainEntry b v k l x‖ₑ ^ 2) := by
  classical
  have h0 : (0 : E) ∈ Ω := hB (mem_ball_self hr)
  obtain ⟨D, hD0, hD⟩ := hb.exists_pos_norm_le
  set N : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  -- the constants
  set A : ℝ≥0∞ := ENNReal.ofReal (gradL2Const E * ((r / 4) ^ (finrank ℝ E + 2))⁻¹) * volume Ω
  set B : ℝ≥0∞ := ENNReal.ofReal (gradL2Const E * 2 ^ (finrank ℝ E + 2) * (r ^ 2)⁻¹) *
    (ENNReal.ofReal ((3 / 2) ^ finrank ℝ E) * volume (ball (0 : E) 1))
  set K : ℝ≥0∞ := (3 * N * ENNReal.ofReal D) ^ 2 *
    (ENNReal.ofReal (12 * 2 ^ finrank ℝ E) * (N ^ 2 * B))
  have hN : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne
  have hB' : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  have hK : K ≠ ⊤ := by finiteness
  refine ⟨(2 * A + 2 * K).toNNReal, fun v hv hharm i j ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  set V := ∫⁻ x in Ω, ‖v j x‖ₑ ^ 2
  set T := ∑ k, ∑ l, ∫⁻ x in Ω, ‖strainEntry b v k l x‖ₑ ^ 2
  have hv2 (i : ι) : ContDiffOn ℝ 2 (v i) Ω := (hv i).of_le (WithTop.coe_le_coe.2 le_top)
  have hsmooth (k l : ι) : ContDiffOn ℝ 2 (strainEntry b v k l) Ω :=
    (contDiffOn_strainEntry ho hv k l).of_le (WithTop.coe_le_coe.2 le_top)
  -- the entries of the strain are harmonic
  have hsharm (k l : ι) : ∀ x ∈ Ω, Δ (strainEntry b v k l) x = 0 := fun x hx ↦ by
    have hd (l : ι) (a : E) : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (v l) y a) x :=
      ((contDiffOn_fderiv_apply ho (hv l) a).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffAt (ho.mem_nhds hx)
    have e : strainEntry b v k l = (2 : ℝ)⁻¹ • ((fun y ↦ fderiv ℝ (v l) y (b k)) +
        fun y ↦ fderiv ℝ (v k) y (b l)) := by
      funext y
      simp only [strainEntry, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h12 : ContDiffAt ℝ 2 ((fun y ↦ fderiv ℝ (v l) y (b k)) +
        fun y ↦ fderiv ℝ (v k) y (b l)) x := (hd l _).add (hd k _)
    rw [e, laplacian_smul _ h12, (hd l _).laplacian_add (hd k _),
      Laplace.laplacian_fderiv_eq_zero ho (hv2 l) (hharm l) _ x hx,
      Laplace.laplacian_fderiv_eq_zero ho (hv2 k) (hharm k) _ x hx]
    simp
  -- the value at `x / 2`
  have hhalf : ∫⁻ x in Ω, ‖fderiv ℝ (v j) ((1 / 2 : ℝ) • x) (b i)‖ₑ ^ 2 ≤ A * V := by
    refine (setLIntegral_mono' ho.measurableSet fun x hx ↦ ?_).trans
      (le_of_eq (setLIntegral_const Ω
        (ENNReal.ofReal (gradL2Const E * ((r / 4) ^ (finrank ℝ E + 2))⁻¹) * V))) |>.trans
      (le_of_eq (by simp only [A]; ring))
    have h1 : gauge Ω ((1 / 2 : ℝ) • x) ≤ 1 / 2 := by
      rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul]
      linarith [(mem_iff_gauge_lt_one hc ho h0).1 hx]
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 2)
      (enorm_fderiv_sq_le_of_gauge_le hc ho hr hB (hv2 j) (hharm j) h1)
    refine (ContinuousLinearMap.le_opENorm _ (b i)).trans ?_
    rw [← ofReal_norm (b i), b.norm_eq_one, ENNReal.ofReal_one, mul_one]
  -- Hardy's inequality for the gradient of the strain
  have hweight : ∫⁻ x in Ω, ENNReal.ofReal (1 - gauge Ω x) ^ 2 * strainGrad b v x ^ 2 ≤
      N ^ 2 * B * T := by
    have hwm : Measurable fun x ↦ ENNReal.ofReal (1 - gauge Ω x) ^ 2 := by
      have := (continuous_gauge hc (ho.mem_nhds h0)).measurable
      fun_prop
    have hm (k l : ι) : Measurable fun x ↦ ENNReal.ofReal (1 - gauge Ω x) ^ 2 *
        ‖fderiv ℝ (strainEntry b v k l) x‖ₑ ^ 2 :=
      hwm.mul ((measurable_fderiv ℝ (strainEntry b v k l)).eNorm.pow_const 2)
    have hpt (x : E) : strainGrad b v x ^ 2 ≤
        N ^ 2 * ∑ k, ∑ l, ‖fderiv ℝ (strainEntry b v k l) x‖ₑ ^ 2 := by
      have hs (a : ι → ℝ≥0∞) : (∑ k, a k) ^ 2 ≤ N * ∑ k, a k ^ 2 := by
        have := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun _ : ι ↦ (1 : ℝ≥0∞)) a
          Real.HolderConjugate.two_two
        have h2 (t : ℝ≥0∞) : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        have h3 := pow_le_pow_left₀ zero_le this 2
        rw [mul_pow, h2, h2] at h3
        simpa [N] using h3
      refine (hs _).trans ?_
      rw [sq N, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hs _
    calc
      _ ≤ ∫⁻ x in Ω, N ^ 2 * ∑ k, ∑ l, ENNReal.ofReal (1 - gauge Ω x) ^ 2 *
          ‖fderiv ℝ (strainEntry b v k l) x‖ₑ ^ 2 := by
        refine lintegral_mono fun x ↦ (mul_le_mul_right (hpt x) _).trans (le_of_eq ?_)
        simp only [← Finset.mul_sum]
        ring
      _ = N ^ 2 * ∑ k, ∑ l, ∫⁻ x in Ω, ENNReal.ofReal (1 - gauge Ω x) ^ 2 *
          ‖fderiv ℝ (strainEntry b v k l) x‖ₑ ^ 2 := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦
          Finset.measurable_sum _ fun l _ ↦ hm k l), lintegral_finsetSum _ fun k _ ↦
          Finset.measurable_sum _ fun l _ ↦ hm k l]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ lintegral_finsetSum _ fun l _ ↦ hm k l
      _ ≤ N ^ 2 * ∑ k, ∑ l, B * ∫⁻ x in Ω, ‖strainEntry b v k l x‖ₑ ^ 2 := by
        refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_) _
        exact lintegral_weight_fderiv_sq_le_of_harmonic hc ho hr hB (hsmooth k l) (hsharm k l)
      _ = _ := by simp only [← Finset.mul_sum, T]; ring
  have hhardy := (lintegral_sq_lintegral_ray_le (μ := volume) hc ho h0
    (measurable_strainGrad (b := b) (v := v))).trans (mul_le_mul_right hweight _)
  have hm1 : Measurable fun x ↦ ‖fderiv ℝ (v j) ((1 / 2 : ℝ) • x) (b i)‖ₑ ^ 2 :=
    (((measurable_fderiv_apply_const ℝ (v j) (b i)).comp
      (measurable_const_smul (1 / 2 : ℝ))).eNorm).pow_const 2
  calc
    _ ≤ ∫⁻ x in Ω, (2 * ‖fderiv ℝ (v j) ((1 / 2 : ℝ) • x) (b i)‖ₑ ^ 2 +
        2 * (3 * N * ENNReal.ofReal D) ^ 2 *
          (∫⁻ s in Ioo (1 / 2 : ℝ) 1, strainGrad b v (s • x)) ^ 2) := by
      refine setLIntegral_mono' ho.measurableSet fun x hx ↦ ?_
      have h1 := enorm_fderiv_apply_le_ray (b := b) hc ho h0 hv hx i j
      have h2 : ‖x‖ₑ ≤ ENNReal.ofReal D := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hD x hx)
      have h3 := h1.trans (add_le_add_right (mul_le_mul_left (mul_le_mul_right h2 _) _) _)
      refine (pow_le_pow_left₀ zero_le h3 2).trans ?_
      have hsq (p q : ℝ≥0∞) : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
        have h := ENNReal.rpow_add_le_mul_rpow_add_rpow p q (p := 2) (by norm_num)
        norm_num at h
        rwa [mul_add] at h
      refine (hsq _ _).trans (le_of_eq ?_)
      ring
    _ = 2 * (∫⁻ x in Ω, ‖fderiv ℝ (v j) ((1 / 2 : ℝ) • x) (b i)‖ₑ ^ 2) +
        2 * (3 * N * ENNReal.ofReal D) ^ 2 *
          ∫⁻ x in Ω, (∫⁻ s in Ioo (1 / 2 : ℝ) 1, strainGrad b v (s • x)) ^ 2 := by
      rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
        lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ 2 * (A * V) + 2 * (3 * N * ENNReal.ofReal D) ^ 2 *
        (ENNReal.ofReal (12 * 2 ^ finrank ℝ E) * (N ^ 2 * B * T)) :=
      add_le_add (mul_le_mul_right hhalf _) (mul_le_mul_right hhardy _)
    _ = 2 * A * V + 2 * K * T := by simp only [K]; ring
    _ ≤ (2 * A + 2 * K) * V + (2 * A + 2 * K) * T :=
      add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
    _ = _ := (mul_add _ _ _).symm

/-- **Korn's second inequality for harmonic fields** on a bounded open convex set: the first
derivatives are bounded in `L²` by the field and its strain. -/
theorem exists_lintegral_fderiv_sq_le_of_harmonic (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ≥0, ∀ v : ι → E → ℝ, (∀ i, ContDiffOn ℝ ∞ (v i) Ω) → (∀ i, ∀ x ∈ Ω, Δ (v i) x = 0) →
      ∀ i j, ∫⁻ x in Ω, ‖fderiv ℝ (v j) x (b i)‖ₑ ^ 2 ≤
        C * ((∫⁻ x in Ω, ‖v j x‖ₑ ^ 2) +
          ∑ k, ∑ l, ∫⁻ x in Ω, ‖strainEntry b v k l x‖ₑ ^ 2) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun v _ _ i j ↦ by simp⟩
  -- translate `x₀` to the origin
  let Ω' : Set E := (fun x ↦ x + x₀) ⁻¹' Ω
  have ho' : IsOpen Ω' := ho.preimage (continuous_id.add continuous_const)
  have hc' : Convex ℝ Ω' := hc.translate_preimage_left x₀
  have hb' : Bornology.IsBounded Ω' := by
    obtain ⟨D, hD⟩ := hb.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨D + ‖x₀‖, fun x hx ↦ ?_⟩
    have h := norm_sub_le (x + x₀) x₀
    rw [add_sub_cancel_right] at h
    linarith [hD _ hx]
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 ho' 0 (by simpa [Ω'] using hx₀)
  obtain ⟨C, hC⟩ := exists_lintegral_fderiv_sq_le_of_ball_subset hc' ho' hb' hr hB b
  refine ⟨C, fun v hv hharm i j ↦ ?_⟩
  have hint (g : E → ℝ≥0∞) : ∫⁻ x in Ω', g (x + x₀) = ∫⁻ x in Ω, g x :=
    (measurePreserving_add_right volume x₀).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight x₀) g Ω
  have hfd (l : ι) (x : E) : fderiv ℝ (fun y ↦ v l (y + x₀)) x = fderiv ℝ (v l) (x + x₀) :=
    fderiv_comp_add_right x₀
  have h := hC (fun l x ↦ v l (x + x₀))
    (fun l ↦ (hv l).comp (contDiff_id.add contDiff_const).contDiffOn fun x hx ↦ hx)
    (fun l x hx ↦ ?_) i j
  · simp only [strainEntry, hfd] at h
    rw [hint fun x ↦ ‖fderiv ℝ (v j) x (b i)‖ₑ ^ 2, hint fun x ↦ ‖v j x‖ₑ ^ 2] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      hint fun x ↦ ‖strainEntry b v k l x‖ₑ ^ 2
  · have h2 : fderiv ℝ (fun y ↦ v l (y + x₀)) = fun y ↦ fderiv ℝ (v l) (y + x₀) :=
      funext (hfd l)
    rw [Laplace.laplacian_eq_sum_fderiv2 b, h2, fderiv_comp_add_right,
      ← Laplace.laplacian_eq_sum_fderiv2 b]
    exact hharm l _ hx

end PDEResLib

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Gaussian-kernel operator `Tu(x) = (cos x/(1+|x|)) ∫ e^{−(x−y)²} u(y) dy` on `L²(ℝ)`

With `m(x) = cos x/(1+|x|)` and `G(t) = e^{−t²}`,

  `(Tu)(x) = m(x) ∫_ℝ G(x − y) u(y) dy`   (`GaussianKernel.Tfun`).

* `GaussianKernel.T : L²(ℝ) →L[ℝ] L²(ℝ)`: `T` is a **bounded (continuous) operator**, with
  `‖Tu‖₂ ≤ ‖G‖₂ ‖m‖₂ ‖u‖₂` — pointwise Cauchy–Schwarz `|∫ G(x−y)u(y)dy| ≤ ‖G‖₂‖u‖₂` and `m ∈ L²`.
* `GaussianKernel.adjoint_apply_ae`: the **adjoint** is the integral operator with the transposed
  kernel, `(T*g)(x) = ∫ e^{−(x−y)²} (cos y/(1+|y|)) g(y) dy` a.e. (Fubini on the product, the
  integrand being dominated by `G(x−y)(g(x)² + u(y)²)/2`).
* `GaussianKernel.inner_eq_zero_of_eq_of_adjoint_fixed`: if `Tu − u = f` and `T*g = g`, then
  `⟪f, g⟫ = 0` (the necessity half of the Fredholm alternative for `T − I`).

Compactness of `T` (Hilbert–Schmidt) and the sufficiency half of the Fredholm alternative are
not proved here.
-/

open MeasureTheory ENNReal Real Filter
open scoped RealInnerProductSpace

namespace GaussianKernel

/-- Hölder's inequality in integral form, `|∫ F G| ≤ ‖F‖_p ‖G‖_q`. -/
theorem norm_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] {F G : α → ℝ} (hF : MemLp F p μ) (hG : MemLp G q μ) :
    ‖∫ x, F x * G x ∂μ‖ ≤ (eLpNorm F p μ).toReal * (eLpNorm G q μ).toReal := by
  have h1 : ‖∫ x, F x * G x ∂μ‖ ≤ (∫⁻ x, ‖F x * G x‖ₑ ∂μ).toReal := by
    have := norm_integral_le_lintegral_norm (fun x ↦ F x * G x) (μ := μ)
    simpa only [ofReal_norm] using this
  have h2 : eLpNorm (fun x ↦ F x * G x) 1 μ ≤ 1 * eLpNorm F p μ * eLpNorm G q μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm (fun a b : ℝ ↦ a * b) 1 continuous_mul
      hF.aestronglyMeasurable hG.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      simp [nnNorm_mul])
  rw [one_mul] at h2
  rw [← eLpNorm_one_eq_lintegral_eNorm
    (hF.aestronglyMeasurable.fun_mul hG.aestronglyMeasurable)] at h1
  refine h1.trans ?_
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top) h2

/-! ### The weight `m` and the Gaussian `G` -/

/-- `m(x) = cos x / (1 + |x|)`. -/
noncomputable def m (x : ℝ) : ℝ := Real.cos x / (1 + |x|)

/-- `m` is continuous. -/
theorem continuous_m : Continuous m :=
  Real.continuous_cos.div (continuous_const.add continuous_abs) fun x ↦ by positivity

/-- The absolute value of `m x` is bounded above by `1 / (1 + |x|)`. -/
theorem abs_m_le (x : ℝ) : |m x| ≤ 1 / (1 + |x|) := by
  unfold m
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |x|)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) (by positivity)

/-- The absolute value of `m x` is bounded above by `1`. -/
theorem abs_m_le_one (x : ℝ) : |m x| ≤ 1 :=
  (abs_m_le x).trans (div_le_one_of_le₀ (by linarith [abs_nonneg x]) (by positivity))

/-- `m` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_m : MemLp m 2 volume := by
  rw [memLp_two_iff_integrable_sq continuous_m.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono' (continuous_m.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc |m x| ^ 2 ≤ (1 / (1 + |x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_m_le x) 2
    _ = 1 / (1 + |x|) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ (1 + x ^ 2)⁻¹ := by
        rw [one_div]
        apply inv_anti₀ (by positivity)
        nlinarith [abs_nonneg x, sq_abs x]

/-- `G(t) = e^{−t²}`. -/
noncomputable def G (t : ℝ) : ℝ := Real.exp (-t ^ 2)

/-- `G` is continuous. -/
theorem continuous_G : Continuous G := by unfold G; fun_prop

/-- `G t` is positive. -/
theorem G_pos (t : ℝ) : 0 < G t := Real.exp_pos _

/-- The Gaussian kernel is symmetric. -/
theorem G_sub_comm (x y : ℝ) : G (x - y) = G (y - x) := by
  unfold G; rw [← neg_sub y x, neg_sq]

/-- `G` is integrable. -/
theorem integrable_G : Integrable G := by
  have := integrable_exp_neg_mul_sq (b := 1) one_pos
  refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [G]

/-- `∫ t, G t` equals the square root of `π`. -/
theorem integral_G : ∫ t, G t = Real.sqrt π := by
  have := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at this
  exact this

/-- `G` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_G : MemLp G 2 volume := by
  rw [memLp_two_iff_integrable_sq continuous_G.aestronglyMeasurable]
  have := integrable_exp_neg_mul_sq (b := 2) two_pos
  refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [G, sq, ← Real.exp_add]
  congr 1; ring

/-- The map `fun y ↦ G (x - y)` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_G_sub (x : ℝ) : MemLp (fun y ↦ G (x - y)) 2 volume :=
  memLp_G.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

/-- The $L^2$ seminorm of `fun y ↦ G (x - y)` for `volume` equals the $L^2$ seminorm of `G` for
`volume`. -/
theorem eLpNorm_G_sub (x : ℝ) : eLpNorm (fun y ↦ G (x - y)) 2 volume = eLpNorm G 2 volume :=
  eLpNorm_comp_measurePreserving continuous_G.aestronglyMeasurable
    (Measure.measurePreserving_sub_left volume x)

/-- `‖G‖_{L²}`. -/
noncomputable def gaussNorm : ℝ := (eLpNorm G 2 volume).toReal

/-- `gaussNorm` is nonnegative. -/
theorem gaussNorm_nonneg : 0 ≤ gaussNorm := ENNReal.toReal_nonneg

/-! ### The Gaussian convolution `∫ G(x − y) u(y) dy` -/

/-- `convG u (x) = ∫ G(x − y) u(y) dy`. -/
noncomputable def convG (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, G (x - y) * u y

/-- If `u` belongs to $L^2$ with respect to `volume`, then `fun y ↦ G (x - y) * u y` is
integrable. -/
theorem integrable_G_mul {u : ℝ → ℝ} (hu : MemLp u 2 volume) (x : ℝ) :
    Integrable (fun y ↦ G (x - y) * u y) :=
  (memLp_G_sub x).integrable_mul hu

/-- If `u` belongs to $L^2$ with respect to `volume`, then the absolute value of `convG u x` is
bounded above by `gaussNorm * (eLpNorm u 2 volume).toReal`. -/
theorem abs_convG_le {u : ℝ → ℝ} (hu : MemLp u 2 volume) (x : ℝ) :
    |convG u x| ≤ gaussNorm * (eLpNorm u 2 volume).toReal := by
  have h := norm_integral_mul_le (memLp_G_sub x) hu
  rw [eLpNorm_G_sub] at h
  exact h

/-- `convG u x` equals `convG v x`. -/
theorem convG_congr {u v : ℝ → ℝ} (huv : u =ᵐ[volume] v) (x : ℝ) : convG u x = convG v x :=
  integral_congr_ae (huv.mono fun y hy ↦ by simp only [hy])

/-- If `u` belongs to $L^2$ with respect to `volume` and `v` belongs to $L^2$ with respect to
`volume`, then `convG (u + v) x` equals `convG u x + convG v x`. -/
theorem convG_add {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (x : ℝ) :
    convG (u + v) x = convG u x + convG v x := by
  unfold convG
  rw [← integral_add (integrable_G_mul hu x) (integrable_G_mul hv x)]
  congr 1; funext y; simp only [Pi.add_apply]; ring

/-- `convG (c • u) x` equals `c * convG u x`. -/
theorem convG_smul (c : ℝ) (u : ℝ → ℝ) (x : ℝ) : convG (c • u) x = c * convG u x := by
  unfold convG
  rw [← integral_const_mul]
  congr 1; funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- If `u` is almost everywhere strongly measurable with respect to `volume`, then `convG u` is
almost everywhere strongly measurable with respect to `volume`. -/
theorem aestronglyMeasurable_convG {u : ℝ → ℝ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (convG u) volume := by
  have h : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * u p.2)
      ((volume : Measure ℝ).prod volume) :=
    (continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hu.comp_snd
  exact h.integral_prod_right'

/-! ### The operator `T` -/

/-- `(Tu)(x) = m(x) ∫ G(x − y) u(y) dy`. -/
noncomputable def Tfun (u : ℝ → ℝ) (x : ℝ) : ℝ := m x * convG u x

/-- Formula for the operator with multiplier `cos x / (1 + |x|)` and Gaussian kernel. -/
theorem Tfun_eq (u : ℝ → ℝ) (x : ℝ) :
    Tfun u x = Real.cos x / (1 + |x|) * ∫ y, Real.exp (-|x - y| ^ 2) * u y := by
  unfold Tfun convG m G
  congr 2; funext y; rw [sq_abs]

/-- If `u` belongs to $L^2$ with respect to `volume`, then the absolute value of `Tfun u x` is
bounded above by `gaussNorm * (eLpNorm u 2 volume).toReal * |m x|`. -/
theorem abs_Tfun_le {u : ℝ → ℝ} (hu : MemLp u 2 volume) (x : ℝ) :
    |Tfun u x| ≤ gaussNorm * (eLpNorm u 2 volume).toReal * |m x| := by
  unfold Tfun
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_convG_le hu x) (abs_nonneg _)

/-- If `u` is almost everywhere strongly measurable with respect to `volume`, then `Tfun u` is
almost everywhere strongly measurable with respect to `volume`. -/
theorem aestronglyMeasurable_Tfun {u : ℝ → ℝ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (Tfun u) volume :=
  continuous_m.aestronglyMeasurable.mul (aestronglyMeasurable_convG hu)

/-- If `u` belongs to $L^2$ with respect to `volume`, then the $L^2$ seminorm of `Tfun u` for
`volume` is bounded above by `ENNReal.ofReal (gaussNorm * (eLpNorm u 2 volume).toReal) * eLpNorm m
2 volume`. -/
theorem eLpNorm_Tfun_le {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    eLpNorm (Tfun u) 2 volume
      ≤ ENNReal.ofReal (gaussNorm * (eLpNorm u 2 volume).toReal) * eLpNorm m 2 volume := by
  set C : ℝ := gaussNorm * (eLpNorm u 2 volume).toReal with hC
  have hC0 : 0 ≤ C := mul_nonneg gaussNorm_nonneg ENNReal.toReal_nonneg
  have h1 : eLpNorm (Tfun u) 2 volume ≤ eLpNorm (C • fun x ↦ ‖m x‖) 2 volume := by
    refine eLpNorm_mono_real (aestronglyMeasurable_Tfun hu.aestronglyMeasurable) fun x ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_Tfun_le hu x
  rw [eLpNorm_const_smul, eLpNorm_norm _ continuous_m.aestronglyMeasurable,
    Real.eNorm_eq_ofReal hC0] at h1
  exact h1

/-- If `u` belongs to $L^2$ with respect to `volume`, then `Tfun u` belongs to $L^2$ with respect
to `volume`. -/
theorem memLp_Tfun {u : ℝ → ℝ} (hu : MemLp u 2 volume) : MemLp (Tfun u) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_Tfun_le hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top memLp_m.eLpNorm_lt_top)

/-- If `u` belongs to $L^2$ with respect to `volume`, then `(eLpNorm (Tfun u) 2 volume).toReal` is
bounded above by `gaussNorm * (eLpNorm m 2 volume).toReal * (eLpNorm u 2 volume).toReal`. -/
theorem norm_Tfun_le {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    (eLpNorm (Tfun u) 2 volume).toReal
      ≤ gaussNorm * (eLpNorm m 2 volume).toReal * (eLpNorm u 2 volume).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top memLp_m.eLpNorm_ne_top)
    (eLpNorm_Tfun_le hu)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg gaussNorm_nonneg ENNReal.toReal_nonneg)] at h
  linarith [h]

/-- `T` as a linear map on `L²(ℝ)`. -/
noncomputable def TL : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun u := MemLp.toLp (Tfun u) (memLp_Tfun (Lp.memLp u))
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Tfun, Pi.add_apply]
    rw [convG_congr (Lp.coeFn_add u v) x, convG_add (Lp.memLp u) (Lp.memLp v)]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Tfun, Pi.smul_apply, smul_eq_mul]
    rw [convG_congr (Lp.coeFn_smul c u) x, convG_smul]
    ring

/-- `TL u` equals `MemLp.toLp (Tfun u) (memLp_Tfun (Lp.memLp u))`. -/
theorem TL_apply (u : Lp ℝ 2 (volume : Measure ℝ)) :
    TL u = MemLp.toLp (Tfun u) (memLp_Tfun (Lp.memLp u)) := rfl

/-- **`T` is a bounded operator on `L²(ℝ)`.** -/
noncomputable def T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  TL.mkContinuous (gaussNorm * (eLpNorm m 2 volume).toReal) fun u ↦ by
    rw [TL_apply, Lp.norm_toLp, Lp.norm_def]
    exact norm_Tfun_le (Lp.memLp u)

/-- The operator `T` takes `u` to the class of `Tfun u`. -/
theorem T_apply (u : Lp ℝ 2 (volume : Measure ℝ)) :
    T u = MemLp.toLp (Tfun u) (memLp_Tfun (Lp.memLp u)) := rfl

/-- The operator `T` is represented by `Tfun`. -/
theorem coeFn_T (u : Lp ℝ 2 (volume : Measure ℝ)) : (T u : ℝ → ℝ) =ᵐ[volume] Tfun u :=
  MemLp.coeFn_toLp (memLp_Tfun (Lp.memLp u))

/-- The norm of `T` is bounded by the `L²` norms of the Gaussian and of the multiplier. -/
theorem norm_T_le : ‖T‖ ≤ gaussNorm * (eLpNorm m 2 volume).toReal :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg gaussNorm_nonneg ENNReal.toReal_nonneg) _

/-! ### The adjoint -/

/-- The candidate adjoint `(T'g)(x) = ∫ G(x − y) m(y) g(y) dy`. -/
noncomputable def T'fun (g : ℝ → ℝ) (x : ℝ) : ℝ := convG (fun y ↦ m y * g y) x

/-- Formula for the adjoint operator. -/
theorem T'fun_eq (g : ℝ → ℝ) (x : ℝ) :
    T'fun g x = ∫ y, Real.exp (-|x - y| ^ 2) * (Real.cos y / (1 + |y|) * g y) := by
  unfold T'fun convG m G
  congr 1; funext y; rw [sq_abs]

/-- The product of the multiplier with an `L²` function is in `L²`. -/
theorem memLp_m_mul {g : ℝ → ℝ} (hg : MemLp g 2 volume) : MemLp (fun y ↦ m y * g y) 2 volume := by
  refine hg.of_le (continuous_m.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_m_le_one y)

/-- Pointwise bound for the adjoint operator by Cauchy–Schwarz. -/
theorem abs_T'fun_le {g : ℝ → ℝ} (hg : MemLp g 2 volume) (x : ℝ) :
    |T'fun g x| ≤ gaussNorm * (eLpNorm (fun y ↦ m y * g y) 2 volume).toReal :=
  abs_convG_le (memLp_m_mul hg) x

/-- The function `T'fun g` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_T'fun {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (T'fun g) volume :=
  aestronglyMeasurable_convG (continuous_m.aestronglyMeasurable.mul hg)

/-- Bounded measurable functions are locally integrable. -/
theorem locallyIntegrable_of_bounded {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf (Filter.Eventually.of_forall hM)

/-- The function `T'fun g` is locally integrable. -/
theorem locallyIntegrable_T'fun {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    LocallyIntegrable (T'fun g) volume :=
  locallyIntegrable_of_bounded (aestronglyMeasurable_T'fun hg.aestronglyMeasurable)
    (fun x ↦ by rw [Real.norm_eq_abs]; exact abs_T'fun_le hg x)

/-- The kernel `G(x − y) g(x)²` is integrable on the product. -/
theorem integrable_G_mul_sq_fst {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * g p.1 ^ 2) ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * g p.1 ^ 2)
      ((volume : Measure ℝ).prod volume) :=
    (continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_fst.pow 2)
  rw [integrable_prod_iff hmeas]
  constructor
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (integrable_G.comp_sub_left x).mul_const (g x ^ 2)
  · have : (fun x ↦ ∫ y, ‖G (x - y) * g x ^ 2‖) = fun x ↦ Real.sqrt π * g x ^ 2 := by
      funext x
      have h1 : ∀ y, ‖G (x - y) * g x ^ 2‖ = G (x - y) * g x ^ 2 := fun y ↦
        by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_pos _).le (sq_nonneg _))]
      simp only [h1]
      rw [integral_mul_const, integral_sub_left_eq_self, integral_G]
    rw [this]
    exact hg.integrable_sq.const_mul _

/-- The kernel `G(x − y) u(y)²` is integrable on the product. -/
theorem integrable_G_mul_sq_snd {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * u p.2 ^ 2) ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * u p.2 ^ 2)
      ((volume : Measure ℝ).prod volume) :=
    (continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_snd.pow 2)
  rw [integrable_prod_iff' hmeas]
  constructor
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact (integrable_G.comp_sub_right y).mul_const (u y ^ 2)
  · have : (fun y ↦ ∫ x, ‖G (x - y) * u y ^ 2‖) = fun y ↦ Real.sqrt π * u y ^ 2 := by
      funext y
      have h1 : ∀ x, ‖G (x - y) * u y ^ 2‖ = G (x - y) * u y ^ 2 := fun x ↦
        by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_pos _).le (sq_nonneg _))]
      simp only [h1]
      rw [integral_mul_const, integral_sub_right_eq_self, integral_G]
    rw [this]
    exact hu.integrable_sq.const_mul _

/-- The full integrand `m(x) g(x) G(x − y) u(y)` is integrable on the product. -/
theorem integrable_kernel {u g : ℝ → ℝ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ m p.1 * g p.1 * (G (p.1 - p.2) * u p.2))
      ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ m p.1 * g p.1 * (G (p.1 - p.2) * u p.2))
      ((volume : Measure ℝ).prod volume) :=
    ((continuous_m.comp continuous_fst).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_fst).mul
      ((continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable.comp_snd)
  refine Integrable.mono' (((integrable_G_mul_sq_fst hg).add (integrable_G_mul_sq_snd hu)).const_mul
    (1 / 2)) hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hG := (G_pos (p.1 - p.2)).le
  have hm := abs_m_le_one p.1
  rw [abs_of_nonneg hG]
  have hAM : |g p.1| * |u p.2| ≤ (g p.1 ^ 2 + u p.2 ^ 2) / 2 := by
    nlinarith [sq_nonneg (|g p.1| - |u p.2|), sq_abs (g p.1), sq_abs (u p.2)]
  calc |m p.1| * |g p.1| * (G (p.1 - p.2) * |u p.2|)
      ≤ 1 * |g p.1| * (G (p.1 - p.2) * |u p.2|) := by gcongr
    _ = G (p.1 - p.2) * (|g p.1| * |u p.2|) := by ring
    _ ≤ G (p.1 - p.2) * ((g p.1 ^ 2 + u p.2 ^ 2) / 2) := by gcongr
    _ = 1 / 2 * (G (p.1 - p.2) * g p.1 ^ 2 + G (p.1 - p.2) * u p.2 ^ 2) := by ring

/-- **Fubini**: `∫ (Tu)(x) g(x) dx = ∫ u(y) (T'g)(y) dy`. -/
theorem integral_Tfun_mul {u g : ℝ → ℝ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, Tfun u x * g x = ∫ y, u y * T'fun g y := by
  have hswap := integral_integral_swap (μ := (volume : Measure ℝ)) (ν := volume)
    (f := fun x y ↦ m x * g x * (G (x - y) * u y)) (integrable_kernel hu hg)
  have hL : ∫ x, Tfun u x * g x = ∫ x, ∫ y, m x * g x * (G (x - y) * u y) := by
    congr 1; funext x
    unfold Tfun convG
    rw [mul_comm _ (g x), ← mul_assoc, ← integral_const_mul]
    congr 1; funext y; ring
  have hR : ∫ y, u y * T'fun g y = ∫ y, ∫ x, m x * g x * (G (x - y) * u y) := by
    congr 1; funext y
    unfold T'fun convG
    rw [← integral_const_mul]
    congr 1; funext x
    rw [G_sub_comm y x]; ring
  rw [hL, hR, hswap]

/-- **The adjoint of `T` is the integral operator with the transposed kernel**:
`(T*g)(x) = ∫ G(x − y) m(y) g(y) dy` for a.e. `x`. -/
theorem adjoint_apply_ae (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ((ContinuousLinearMap.adjoint T) g : ℝ → ℝ) =ᵐ[volume] T'fun g := by
  have hTg : MemLp ((ContinuousLinearMap.adjoint T) g : ℝ → ℝ) 2 volume := Lp.memLp _
  refine (ae_eq_of_integral_contDiff_smul_eq (hTg.locallyIntegrable one_le_two)
    (locallyIntegrable_T'fun (Lp.memLp g)) fun φ hφ hφc ↦ ?_)
  -- the test function as an `L²` element
  have hφmem : MemLp φ 2 volume :=
    Continuous.memLp_of_hasCompactSupport hφ.continuous hφc
  let Φ : Lp ℝ 2 (volume : Measure ℝ) := hφmem.toLp φ
  have hΦ : (Φ : ℝ → ℝ) =ᵐ[volume] φ := hφmem.coeFn_toLp
  -- `⟪Φ, T* g⟫ = ⟪T Φ, g⟫`
  have h1 : ⟪Φ, (ContinuousLinearMap.adjoint T) g⟫ = ⟪T Φ, g⟫ :=
    ContinuousLinearMap.adjoint_inner_right T Φ g
  rw [L2.inner_def, L2.inner_def] at h1
  -- rewrite both inner products as integrals against `φ`
  have h2 : ∫ a, ⟪(Φ : ℝ → ℝ) a, ((ContinuousLinearMap.adjoint T) g : ℝ → ℝ) a⟫
      = ∫ x, φ x • ((ContinuousLinearMap.adjoint T) g : ℝ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hΦ] with a ha
    rw [ha, smul_eq_mul, Real.inner_apply]
  have h3 : ∫ a, ⟪(T Φ : ℝ → ℝ) a, (g : ℝ → ℝ) a⟫ = ∫ x, Tfun φ x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_T Φ] with a ha
    rw [ha, Real.inner_apply]
    unfold Tfun
    rw [convG_congr hΦ a]
  rw [h2, h3, integral_Tfun_mul hφmem (Lp.memLp g)] at h1
  exact h1

/-- `T*g = g` in `L²` iff `∫ G(x − y) m(y) g(y) dy = g(x)` for a.e. `x`. -/
theorem adjoint_fixed_iff (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (ContinuousLinearMap.adjoint T) g = g ↔ T'fun g =ᵐ[volume] (g : ℝ → ℝ) := by
  rw [Lp.ext_iff]
  constructor
  · intro h; exact (adjoint_apply_ae g).symm.trans h
  · intro h; exact (adjoint_apply_ae g).trans h

/-- **Necessity in the Fredholm alternative**: if `Tu − u = f` and `T*g = g`, then `⟪f, g⟫ = 0`. -/
theorem inner_eq_zero_of_eq_of_adjoint_fixed {u f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : T u - u = f) (hg : (ContinuousLinearMap.adjoint T) g = g) : ⟪f, g⟫ = 0 := by
  rw [← hu, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hg, sub_self]

end GaussianKernel

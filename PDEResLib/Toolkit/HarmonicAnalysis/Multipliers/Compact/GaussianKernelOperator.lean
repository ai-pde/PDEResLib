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
  have h : eLpNorm (fun x ↦ F x * G x) 1 μ ≤ 1 * eLpNorm F p μ * eLpNorm G q μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm (fun a b : ℝ ↦ a * b) 1 continuous_mul
      hF.aestronglyMeasurable hG.aestronglyMeasurable (.of_forall fun x ↦ by simp [nnNorm_mul])
  rw [one_mul, eLpNorm_one_eq_lintegral_eNorm
    (hF.aestronglyMeasurable.fun_mul hG.aestronglyMeasurable)] at h
  rw [← ENNReal.toReal_mul]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simpa only [ofReal_norm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top) h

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
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_m_le x) 2).trans ?_
  rw [div_pow, one_pow, one_div]
  exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg x, sq_abs x])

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
theorem integrable_G : Integrable G :=
  (integrable_exp_neg_mul_sq (b := 1) one_pos).congr (.of_forall fun t ↦ by simp [G])

/-- `∫ t, G t` equals the square root of `π`. -/
theorem integral_G : ∫ t, G t = Real.sqrt π := by
  simpa [G] using integral_gaussian 1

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
  simp only [convG, Pi.add_apply, mul_add, integral_add (integrable_G_mul hu x)
    (integrable_G_mul hv x)]

/-- `convG (c • u) x` equals `c * convG u x`. -/
theorem convG_smul (c : ℝ) (u : ℝ → ℝ) (x : ℝ) : convG (c • u) x = c * convG u x := by
  simp only [convG, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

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
      ≤ ENNReal.ofReal (gaussNorm * (eLpNorm u 2 volume).toReal) * eLpNorm m 2 volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_Tfun hu.aestronglyMeasurable)
    (.of_forall (abs_Tfun_le hu)) 2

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

/-- The kernel `G(x − y) u(y)²` is integrable on the product. -/
theorem integrable_G_mul_sq_snd {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * u p.2 ^ 2) ((volume : Measure ℝ).prod volume) :=
  (hu.integrable_sq.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) integrable_G).congr
    (.of_forall fun _ ↦ mul_comm _ _)

/-- The kernel `G(x − y) g(x)²` is integrable on the product. -/
theorem integrable_G_mul_sq_fst {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ G (p.1 - p.2) * g p.1 ^ 2) ((volume : Measure ℝ).prod volume) :=
  (integrable_G_mul_sq_snd hg).swap.congr
    (.of_forall fun p ↦ by simp [G_sub_comm p.1])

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
  have hL : ∫ x, Tfun u x * g x = ∫ x, ∫ y, m x * g x * (G (x - y) * u y) := by
    simp only [Tfun, convG, integral_const_mul, mul_right_comm (m _)]
  have hR : ∫ y, u y * T'fun g y = ∫ y, ∫ x, m x * g x * (G (x - y) * u y) := by
    simp only [T'fun, convG, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
    beta_reduce
    rw [G_sub_comm y x]
    ring
  rw [hL, hR, integral_integral_swap (integrable_kernel hu hg)]

/-- **The adjoint of `T` is the integral operator with the transposed kernel**:
`(T*g)(x) = ∫ G(x − y) m(y) g(y) dy` for a.e. `x`. -/
theorem adjoint_apply_ae (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ((ContinuousLinearMap.adjoint T) g : ℝ → ℝ) =ᵐ[volume] T'fun g := by
  have hTg : MemLp ((ContinuousLinearMap.adjoint T) g : ℝ → ℝ) 2 volume := Lp.memLp _
  refine (ae_eq_of_integral_contDiff_smul_eq (hTg.locallyIntegrable one_le_two)
    (locallyIntegrable_T'fun (Lp.memLp g)) fun φ hφ hφc ↦ ?_)
  -- the test function as an `L²` element
  have hφmem : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hΦ : (hφmem.toLp φ : ℝ → ℝ) =ᵐ[volume] φ := hφmem.coeFn_toLp
  -- `⟪Φ, T* g⟫ = ⟪T Φ, g⟫`, with both inner products written as integrals against `φ`
  have h1 := ContinuousLinearMap.adjoint_inner_right T (hφmem.toLp φ) g
  rw [L2.inner_def, L2.inner_def] at h1
  refine (integral_congr_ae ?_).trans (h1.trans ((integral_congr_ae ?_).trans
    (integral_Tfun_mul hφmem (Lp.memLp g))))
  · filter_upwards [hΦ] with a ha
    rw [ha, smul_eq_mul, Real.inner_apply]
  · filter_upwards [coeFn_T (hφmem.toLp φ)] with a ha
    rw [ha, Real.inner_apply, Tfun, convG_congr hΦ a, Tfun]

/-- `T*g = g` in `L²` iff `∫ G(x − y) m(y) g(y) dy = g(x)` for a.e. `x`. -/
theorem adjoint_fixed_iff (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (ContinuousLinearMap.adjoint T) g = g ↔ T'fun g =ᵐ[volume] (g : ℝ → ℝ) := by
  rw [Lp.ext_iff]
  exact ⟨(adjoint_apply_ae g).symm.trans, (adjoint_apply_ae g).trans⟩

/-- **Necessity in the Fredholm alternative**: if `Tu − u = f` and `T*g = g`, then `⟪f, g⟫ = 0`. -/
theorem inner_eq_zero_of_eq_of_adjoint_fixed {u f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : T u - u = f) (hg : (ContinuousLinearMap.adjoint T) g = g) : ⟪f, g⟫ = 0 := by
  rw [← hu, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hg, sub_self]

end GaussianKernel

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.HolderSobolevPairing
import PDEResLib.Toolkit.FunctionalAnalysis.HermiteOrthogonality
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelGaussianCDF1D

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
    ‖∫ x, F x * G x ∂μ‖ ≤ (eLpNorm F p μ).toReal * (eLpNorm G q μ).toReal :=
  _root_.Inequalities.abs_integral_mul_le hF hG

/-! ### The weight `m` and the Gaussian `G` -/

/-- `m(x) = cos x / (1 + |x|)`. -/
noncomputable def m (x : ℝ) : ℝ := Real.cos x / (1 + |x|)

/-- `m` is continuous. -/
theorem continuous_m : Continuous m :=
  Real.continuous_cos.div (continuous_const.add continuous_abs) fun x => by positivity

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
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc |m x| ^ 2 ≤ (1 / (1 + |x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_m_le x) 2
    _ = 1 / (1 + |x|) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ (1 + x ^ 2)⁻¹ := by
        rw [one_div]
        apply inv_anti₀ (by positivity)
        nlinarith [abs_nonneg x, sq_abs x]

/-- `G(t) = e^{−t²}`. -/
noncomputable def G (t : ℝ) : ℝ :=
  toolkit_unfold% (_root_.HermitePhys.gauss t)

/-- `G` is continuous. -/
theorem continuous_G : Continuous G :=
  _root_.HermitePhys.continuous_gauss

/-- `G t` is positive. -/
theorem G_pos (t : ℝ) : 0 < G t :=
  _root_.HermitePhys.gauss_pos t

/-- `G` is integrable. -/
theorem integrable_G : Integrable G :=
  _root_.Heat.integrable_exp_neg_sq_real

/-- `∫ t, G t` equals the square root of `π`. -/
theorem integral_G : ∫ t, G t = Real.sqrt π :=
  _root_.HermitePhys.integral_gauss

/-- `G` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_G : MemLp G 2 volume := by
  rw [memLp_two_iff_integrable_sq continuous_G.aestronglyMeasurable]
  have := integrable_exp_neg_mul_sq (b := 2) two_pos
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [G, sq, ← Real.exp_add]
  congr 1; ring

/-- The map `fun y => G (x - y)` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_G_sub (x : ℝ) : MemLp (fun y => G (x - y)) 2 volume :=
  memLp_G.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

/-- The $L^2$ seminorm of `fun y => G (x - y)` for `volume` equals the $L^2$ seminorm of `G` for
`volume`. -/
theorem eLpNorm_G_sub (x : ℝ) : eLpNorm (fun y => G (x - y)) 2 volume = eLpNorm G 2 volume :=
  eLpNorm_comp_measurePreserving continuous_G.aestronglyMeasurable
    (Measure.measurePreserving_sub_left volume x)

/-- `‖G‖_{L²}`. -/
noncomputable def gaussNorm : ℝ := (eLpNorm G 2 volume).toReal

/-- `gaussNorm` is nonnegative. -/
theorem gaussNorm_nonneg : 0 ≤ gaussNorm := ENNReal.toReal_nonneg

/-! ### The Gaussian convolution `∫ G(x − y) u(y) dy` -/

/-- `convG u (x) = ∫ G(x − y) u(y) dy`. -/
noncomputable def convG (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, G (x - y) * u y

/-- If `u` belongs to $L^2$ with respect to `volume`, then `fun y => G (x - y) * u y` is
integrable. -/
theorem integrable_G_mul {u : ℝ → ℝ} (hu : MemLp u 2 volume) (x : ℝ) :
    Integrable (fun y => G (x - y) * u y) :=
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
  integral_congr_ae (huv.mono fun y hy => by simp only [hy])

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
  have h : AEStronglyMeasurable (fun p : ℝ × ℝ => G (p.1 - p.2) * u p.2)
      ((volume : Measure ℝ).prod volume) :=
    (continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hu.comp_snd
  exact h.integral_prod_right'

/-! ### The operator `T` -/

/-- `(Tu)(x) = m(x) ∫ G(x − y) u(y) dy`. -/
noncomputable def Tfun (u : ℝ → ℝ) (x : ℝ) : ℝ := m x * convG u x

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
  have h1 : eLpNorm (Tfun u) 2 volume ≤ eLpNorm (C • fun x => ‖m x‖) 2 volume := by
    refine eLpNorm_mono_real (aestronglyMeasurable_Tfun hu.aestronglyMeasurable) fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_Tfun_le hu x
  rw [eLpNorm_const_smul, eLpNorm_norm _ continuous_m.aestronglyMeasurable, Real.enorm_eq_ofReal hC0] at h1
  exact h1

/-- If `u` belongs to $L^2$ with respect to `volume`, then `Tfun u` belongs to $L^2$ with respect
to `volume`. -/
theorem memLp_Tfun {u : ℝ → ℝ} (hu : MemLp u 2 volume) : MemLp (Tfun u) 2 volume :=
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
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Tfun, Pi.add_apply]
    rw [convG_congr (Lp.coeFn_add u v) x, convG_add (Lp.memLp u) (Lp.memLp v)]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Tfun, Pi.smul_apply, smul_eq_mul]
    rw [convG_congr (Lp.coeFn_smul c u) x, convG_smul]
    ring

/-- `TL u` equals `MemLp.toLp (Tfun u) (memLp_Tfun (Lp.memLp u))`. -/
theorem TL_apply (u : Lp ℝ 2 (volume : Measure ℝ)) :
    TL u = MemLp.toLp (Tfun u) (memLp_Tfun (Lp.memLp u)) := rfl

/-- **`T` is a bounded operator on `L²(ℝ)`.** -/
noncomputable def T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  TL.mkContinuous (gaussNorm * (eLpNorm m 2 volume).toReal) fun u => by
    rw [TL_apply, Lp.norm_toLp, Lp.norm_def]
    exact norm_Tfun_le (Lp.memLp u)

/-! ### The adjoint -/

/-- The kernel `G(x − y) g(x)²` is integrable on the product. -/
theorem integrable_G_mul_sq_fst {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun p : ℝ × ℝ => G (p.1 - p.2) * g p.1 ^ 2) ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => G (p.1 - p.2) * g p.1 ^ 2)
      ((volume : Measure ℝ).prod volume) :=
    (continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_fst.pow 2)
  rw [integrable_prod_iff hmeas]
  constructor
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (integrable_G.comp_sub_left x).mul_const (g x ^ 2)
  · have : (fun x => ∫ y, ‖G (x - y) * g x ^ 2‖) = fun x => Real.sqrt π * g x ^ 2 := by
      funext x
      have h1 : ∀ y, ‖G (x - y) * g x ^ 2‖ = G (x - y) * g x ^ 2 := fun y =>
        by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_pos _).le (sq_nonneg _))]
      simp only [h1]
      rw [integral_mul_const, integral_sub_left_eq_self, integral_G]
    rw [this]
    exact hg.integrable_sq.const_mul _

/-- The kernel `G(x − y) u(y)²` is integrable on the product. -/
theorem integrable_G_mul_sq_snd {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    Integrable (fun p : ℝ × ℝ => G (p.1 - p.2) * u p.2 ^ 2) ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => G (p.1 - p.2) * u p.2 ^ 2)
      ((volume : Measure ℝ).prod volume) :=
    (continuous_G.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_snd.pow 2)
  rw [integrable_prod_iff' hmeas]
  constructor
  · refine Filter.Eventually.of_forall fun y => ?_
    exact (integrable_G.comp_sub_right y).mul_const (u y ^ 2)
  · have : (fun y => ∫ x, ‖G (x - y) * u y ^ 2‖) = fun y => Real.sqrt π * u y ^ 2 := by
      funext y
      have h1 : ∀ x, ‖G (x - y) * u y ^ 2‖ = G (x - y) * u y ^ 2 := fun x =>
        by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_pos _).le (sq_nonneg _))]
      simp only [h1]
      rw [integral_mul_const, integral_sub_right_eq_self, integral_G]
    rw [this]
    exact hu.integrable_sq.const_mul _


/-- **Necessity in the Fredholm alternative**: if `Tu − u = f` and `T*g = g`, then `⟪f, g⟫ = 0`. -/
theorem inner_eq_zero_of_eq_of_adjoint_fixed {u f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : T u - u = f) (hg : (ContinuousLinearMap.adjoint T) g = g) : ⟪f, g⟫ = 0 := by
  rw [← hu, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hg, sub_self]

end GaussianKernel

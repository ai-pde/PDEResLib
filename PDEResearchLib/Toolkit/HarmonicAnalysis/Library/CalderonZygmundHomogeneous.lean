import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.MeasureTheory.DyadicCubes.Library.DyadicCubes
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundLaplacian

/-! ## L503: Calderón–Zygmund multipliers with `0`-homogeneous symbols; the Hölder estimate for singular integrals with vanishing spherical means -/

/-!
On `ℝⁿ` (Mathlib's Fourier convention):

* removing the annular cutoff `Ψ_ε` of `AnnularCutoff.cutoff` pointwise:
  `𝓕⁻(Ψ_ε g h)(x) → 𝓕⁻(g h)(x)` as `ε → 0⁺` (`AnnularCutoff.tendsto_fourierInv_cutoff_mul`);
* the Calderón–Zygmund multiplier theorem for bounded real symbols `g`, `C^∞` off `0` and
  homogeneous of degree `0`: `‖𝓕⁻(g 𝓕f)‖_{L^p} ≤ C ‖f‖_{L^p}` for Schwartz `f`, `1 < p < ∞`
  (`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le_of_homogeneous`);
* the Hölder estimate `|K ∗ f(x) − K ∗ f(y)| ≤ C(n, α) A M |x − y|^α` for an integrable
  differentiable kernel with `|K| ≤ A|x|^{−n}`, `‖∇K‖ ≤ A|x|^{−n−1}` and vanishing spherical means,
  and `α`-Hölder bounded `f` (`SingularIntegralHolder.norm_conv_sub_conv_le_of_sphere`), with the
  explicit constant `SingularIntegralHolder.holderConst`.

The `…_ref` / `…Ref` declarations are the reference port the headlines are proved from
(`PDE/Background/HarmonicAnalysis/CutoffMultiplierPointwiseLimit.lean`,
`RieszKernelWeakGradient.lean`, `SingularIntegralHolderWholeSpace.lean`).
-/

noncomputable section

namespace Library
open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform SchwartzMap ENNReal
namespace AnnularCutoff
variable {V : Type*} [NormedAddCommGroup V]
variable {η : ℝ → ℝ}
/-- Assume `IsProfile η`, `0 < ε`, `ε < ‖w‖`, and `‖w‖ < ε⁻¹`. Then `cutoff η ε w` equals one. -/
theorem cutoff_eq_one (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V} (h1 : ε < ‖w‖)
    (h2 : ‖w‖ < ε⁻¹) : cutoff η ε w = 1 := by
  have hw : 0 < ‖w‖ := hε.trans h1
  unfold cutoff
  rw [hη.eq_one _ (by rw [le_div_iff₀ hε]; linarith),
    hη.eq_one _ (by
      rw [le_div_iff₀ (by positivity), one_mul]
      calc ε * ‖w‖ ≤ ε * ε⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hε.ne'), mul_one]
end AnnularCutoff
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/CutoffMultiplierPointwiseLimit.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace
set_option linter.unusedSectionVars false
namespace AnnularCutoff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → ℝ}
/-- `Ψ_ε(w) = 1` for all sufficiently small `ε > 0`, when `w ≠ 0`. -/
theorem eventually_cutoff_eq_one (hη : IsProfile η) {w : V} (hw : w ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cutoff η ε w = 1 := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hδ : 0 < min ‖w‖ ‖w‖⁻¹ := lt_min hw' (inv_pos.2 hw')
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have h1 : ε < ‖w‖ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have h2 : ε < ‖w‖⁻¹ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  refine cutoff_eq_one hη hε.1 h1 ?_
  rw [← inv_inv ‖w‖]
  exact (inv_lt_inv₀ (inv_pos.2 hw') hε.1).2 h2
/-- **Removing the cutoff**: `𝓕⁻ (Ψ_ε g h)(x) → 𝓕⁻ (g h)(x)` as `ε → 0⁺`, for a bounded
measurable real symbol `g` and an integrable `h`. -/
theorem tendsto_fourierInv_cutoff_mul_ref [Nontrivial V] (hη : IsProfile η) {g : V → ℝ}
    (hgm : Measurable g)
    {B : ℝ} (hgB : ∀ w, |g w| ≤ B) {h : V → ℂ} (hh : Integrable h) (x : V) :
    Tendsto (fun ε : ℝ => 𝓕⁻ (fun w => ((cutoff η ε w * g w : ℝ) : ℂ) * h w) x) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun w => ((g w : ℝ) : ℂ) * h w) x)) := by
  obtain ⟨Bc, hBc1, hBc⟩ := abs_cutoff_le (V := V) hη
  simp only [Real.fourierInv_eq]
  have hcont : Continuous fun w : V => ((𝐞 ⟪w, x⟫ : Circle) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hmeas_cut : ∀ ε : ℝ, Measurable fun w : V => cutoff η ε w := by
    intro ε
    unfold cutoff
    exact (hη.smooth.continuous.measurable.comp (measurable_norm.div_const ε)).mul
      (hη.smooth.continuous.measurable.comp (measurable_const.div (measurable_const.mul measurable_norm)))
  refine tendsto_integral_filter_of_dominated_convergence (fun w => Bc * B * ‖h w‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => ?_
    refine hcont.aestronglyMeasurable.smul (AEStronglyMeasurable.mul ?_ hh.aestronglyMeasurable)
    exact (Complex.continuous_ofReal.measurable.comp ((hmeas_cut ε).mul hgm)).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun w => ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    gcongr
    · exact hBc ε w
    · exact hgB w
  · exact hh.norm.const_mul _
  · have h0 : ∀ᵐ w : V ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one hη hw] with ε hε
    rw [hε, one_mul]
end AnnularCutoff
end Library

namespace Library

section
open MeasureTheory Set Filter Topology Metric SchwartzMap
open scoped ContDiff FourierTransform ENNReal RealInnerProductSpace

noncomputable section

namespace AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V] {η : ℝ → ℝ}

variable [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

end AnnularCutoff

end

end

end Library

namespace Library

section
open MeasureTheory Metric ConvolutionL2
open scoped FourierTransform ENNReal ContDiff

noncomputable section

namespace CZKernel

section Euclidean

variable {n : ℕ}

end Euclidean

end CZKernel

end

end

end Library

/-! ### From `PDE/Background/HarmonicAnalysis/RieszKernelWeakGradient.lean` -/
namespace Library
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace RieszKernelWeakGradient
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- `‖· − y‖^{-a}` is integrable on `B(y, R)` for `a < n`. -/
theorem integrableOn_norm_sub_rpow_neg_ball [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    (y : V) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : V => ‖x - y‖ ^ (-a)) (ball y R) := by
  have h := (measurePreserving_sub_right (volume : Measure V) y).integrableOn_comp_preimage
    (measurableEmbedding_subRight y) (f := fun z : V => ‖z‖ ^ (-a)) (s := ball (0 : V) R)
  have hpre : (fun x : V => x - y) ⁻¹' ball (0 : V) R = ball y R := by
    ext x
    simp [dist_eq_norm]
  rw [hpre] at h
  exact h.mpr (RieszPotentialFT.integrableOn_norm_rpow_neg_ball ha hR)
end RieszKernelWeakGradient
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SingularIntegralHolderWholeSpace.lean` -/
namespace Library
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace SingularIntegralHolderRef
section Polar
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- Translation of a set integral: `∫_{(·−h)⁻¹ s} g(w − h) dw = ∫_s g`. -/
theorem setIntegral_preimage_sub_right (g : V → ℂ) (h : V) {s : Set V} (hs : MeasurableSet s) :
    ∫ w in (fun w => w - h) ⁻¹' s, g (w - h) = ∫ v in s, g v := by
  rw [← integral_indicator hs, ← integral_indicator (measurableSet_preimage (measurable_sub_const h) hs)]
  have : ((fun w => w - h) ⁻¹' s).indicator (fun w => g (w - h)) =
      fun w => s.indicator g (w - h) := by
    funext w
    exact Set.indicator_comp_right (fun w => w - h) (g := g) (s := s)
  rw [this]
  exact integral_sub_right_eq_self (s.indicator g) h
/-- Real-valued version of `setIntegral_ball_sub_right`. -/
theorem setIntegral_ball_sub_right_real (g : V → ℝ) (h : V) (r : ℝ) :
    ∫ w in ball h r, g (w - h) = ∫ v in ball 0 r, g v := by
  have hpre : (fun w => w - h) ⁻¹' ball (0 : V) r = ball h r := by
    ext w; simp [mem_ball, dist_eq_norm]
  rw [← hpre, ← integral_indicator measurableSet_ball,
    ← integral_indicator (measurableSet_preimage (measurable_sub_const h) measurableSet_ball)]
  have : ((fun w => w - h) ⁻¹' ball (0 : V) r).indicator (fun w => g (w - h)) =
      fun w => (ball (0 : V) r).indicator g (w - h) := by
    funext w
    exact Set.indicator_comp_right (fun w => w - h) (g := g) (s := ball (0 : V) r)
  rw [this]
  exact integral_sub_right_eq_self ((ball (0 : V) r).indicator g) h
variable [Nontrivial V]
/-- `∫_{B(0,R)} ‖y‖^{α−d} = σ R^α/α` for `α > 0`, `R > 0`. -/
theorem setIntegral_rpow_norm_ball {α : ℝ} (hα : 0 < α) {R : ℝ} (hR : 0 < R) :
    ∫ y in ball (0 : V) R, ‖y‖ ^ (α - Module.finrank ℝ V) =
      (volume : Measure V).toSphere.real univ * (R ^ α / α) := by
  have hd : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  rw [← integral_indicator measurableSet_ball]
  have h1 : (ball (0 : V) R).indicator (fun y : V => ‖y‖ ^ (α - Module.finrank ℝ V)) =
      fun y : V => (Iio R).indicator (fun r : ℝ => r ^ (α - Module.finrank ℝ V)) ‖y‖ := by
    funext y
    by_cases hy : ‖y‖ < R
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hy), indicator_of_mem (mem_Iio.2 hy)]
    · rw [indicator_of_notMem (fun h => hy (mem_ball_zero_iff.1 h)),
        indicator_of_notMem (fun h => hy (mem_Iio.1 h))]
  rw [h1, integral_fun_norm_addHaar (volume : Measure V)
    (fun r : ℝ => (Iio R).indicator (fun r : ℝ => r ^ (α - Module.finrank ℝ V)) r),
    Measure.toSphere_real_apply_univ, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ V - 1) •
      (Iio R).indicator (fun r : ℝ => r ^ (α - Module.finrank ℝ V)) y =
      ∫ y in Ioi (0 : ℝ), (Iio R).indicator (fun r : ℝ => r ^ (α - 1)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : 0 < y := hy
    by_cases hmem : y ∈ Iio R
    · simp only [indicator_of_mem hmem, smul_eq_mul]
      rw [← Real.rpow_natCast y (Module.finrank ℝ V - 1), ← Real.rpow_add hy', Nat.cast_sub hd,
        Nat.cast_one]
      congr 1; ring
    · simp [indicator_of_notMem hmem]
  rw [h2, setIntegral_indicator measurableSet_Iio]
  have hI : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := rfl
  rw [hI, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
/-- `‖y‖^{α−d}` is integrable on `B(c, R)` as a function of `‖y − c‖` (`α > 0`). -/
theorem integrableOn_rpow_norm_sub_ball {α : ℝ} (hα : 0 < α) (c : V) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : V => ‖y - c‖ ^ (α - Module.finrank ℝ V)) (ball c R) := by
  have := RieszKernelWeakGradient.integrableOn_norm_sub_rpow_neg_ball
    (V := V) (a := (Module.finrank ℝ V : ℝ) - α) (by linarith) c hR
  refine this.congr_fun (fun y _ => ?_) measurableSet_ball
  simp only [neg_sub]
/-- **Vanishing spherical means ⇒ vanishing ball integrals.** If `∫_{S^{d−1}} K(rθ) dσ(θ) = 0`
for every `r > 0` and `K` is integrable, then `∫_{B̄(0,R)} K = 0` for every `R`. -/
theorem setIntegral_closedBall_eq_zero_of_sphere {K : V → ℂ} (hK : Integrable K)
    (hS : ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : V) 1, K (r • (θ : V)) ∂((volume : Measure V).toSphere) = 0)
    (R : ℝ) : ∫ z in closedBall (0 : V) R, K z = 0 := by
  set G : V → ℂ := (closedBall (0 : V) R).indicator K with hGdef
  have hGi : Integrable G := hK.indicator measurableSet_closedBall
  -- the function on the product space
  set F : sphere (0 : V) 1 × Ioi (0 : ℝ) → ℂ := fun p => G (p.2.1 • (p.1 : V)) with hFdef
  have hcomp : ∀ x : ({(0 : V)}ᶜ : Set V), F (homeomorphUnitSphereProd V x) = G x.1 := by
    intro x
    simp only [hFdef]
    have := congrArg Subtype.val ((homeomorphUnitSphereProd V).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at this
    rw [this]
  have hFi : Integrable F
      ((volume : Measure V).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) := by
    rw [← (volume : Measure V).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _)]
    have : (F ∘ homeomorphUnitSphereProd V) = fun x : ({(0 : V)}ᶜ : Set V) => G x.1 := by
      funext x; exact hcomp x
    rw [this]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hGi.integrableOn
  calc ∫ z in closedBall (0 : V) R, K z = ∫ z, G z := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ x : ({(0 : V)}ᶜ : Set V), G x.1 ∂((volume : Measure V).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
    _ = ∫ p, F p ∂((volume : Measure V).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) := by
        rw [← (volume : Measure V).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) F]
        exact integral_congr_ae (Eventually.of_forall fun x => (hcomp x).symm)
    _ = ∫ r : Ioi (0 : ℝ), ∫ u : sphere (0 : V) 1, F (u, r) ∂((volume : Measure V).toSphere)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ V - 1)) := integral_prod_symm F hFi
    _ = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
        simp only [Pi.zero_apply, hFdef]
        have hr : (0 : ℝ) < r.1 := r.2
        by_cases hrR : r.1 ≤ R
        · have hmem : ∀ u : sphere (0 : V) 1, r.1 • (u : V) ∈ closedBall (0 : V) R := by
            intro u
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
              mem_sphere_zero_iff_norm.1 u.2, mul_one]
            exact hrR
          simp only [hGdef]
          simp_rw [indicator_of_mem (hmem _)]
          exact hS r.1 hr
        · have hmem : ∀ u : sphere (0 : V) 1, r.1 • (u : V) ∉ closedBall (0 : V) R := by
            intro u hu
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
              mem_sphere_zero_iff_norm.1 u.2, mul_one] at hu
            exact hrR hu
          simp only [hGdef]
          simp_rw [indicator_of_notMem (hmem _)]
          exact integral_zero _ _
end Polar
section Estimate
open Heat HomogeneousKernelAnnulus
variable {n : ℕ}
/-- `ℝⁿ` is nontrivial for `n ≥ 1`. -/
theorem nontrivial_E (hn : 1 ≤ n) : Nontrivial (E n) := by
  have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) : E n) ≠ 0 := by
    intro h
    have := congrArg (fun v : E n => v ⟨0, by omega⟩) h
    simp at this
  exact nontrivial_of_ne _ _ h
/-- **Near-field bound.** If `‖K(z)‖ ≤ A ‖z‖^{−n}` and `‖φ(w)‖ ≤ M ‖w − c‖^α`, then
`‖∫_s K(w − c) φ(w) dw‖ ≤ A M σ_n R^α/α` for every `s ⊆ B(c, R)`. -/
theorem norm_setIntegral_near_le (hn : 1 ≤ n) {K : E n → ℂ} {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n) {α : ℝ} (hα : 0 < α)
    {M : ℝ} (hM0 : 0 ≤ M) {c : E n} {φ : E n → ℂ} (hφ : ∀ w, ‖φ w‖ ≤ M * ‖w - c‖ ^ α)
    {s : Set (E n)} {R : ℝ} (hR : 0 < R) (hs : s ⊆ ball c R) :
    ‖∫ w in s, K (w - c) * φ w‖ ≤ A * M * (unitSphereArea n * (R ^ α / α)) := by
  haveI := nontrivial_E hn
  have hfr : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hpt : ∀ w, ‖K (w - c) * φ w‖ ≤ A * M * ‖w - c‖ ^ (α - n) := by
    intro w
    by_cases hw : w - c = 0
    · have h0 : ‖φ w‖ ≤ 0 := by
        have := hφ w
        rwa [hw, norm_zero, Real.zero_rpow hα.ne', mul_zero] at this
      rw [norm_mul, norm_le_zero_iff.1 h0, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA0 hM0) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hw' : 0 < ‖w - c‖ := norm_pos_iff.2 hw
      rw [norm_mul, Real.rpow_sub hw', Real.rpow_natCast]
      calc ‖K (w - c)‖ * ‖φ w‖ ≤ (A / ‖w - c‖ ^ n) * (M * ‖w - c‖ ^ α) :=
            mul_le_mul (hK1 _ hw) (hφ w) (norm_nonneg _) (by positivity)
        _ = A * M * (‖w - c‖ ^ α / ‖w - c‖ ^ n) := by ring
  have hball : IntegrableOn (fun w : E n => A * M * ‖w - c‖ ^ (α - n)) (ball c R) := by
    have := (integrableOn_rpow_norm_sub_ball hα c hR).const_mul (A * M)
    rwa [hfr] at this
  have hbint : IntegrableOn (fun w : E n => A * M * ‖w - c‖ ^ (α - n)) s := hball.mono_set hs
  calc ‖∫ w in s, K (w - c) * φ w‖ ≤ ∫ w in s, A * M * ‖w - c‖ ^ (α - n) :=
        norm_integral_le_of_norm_le hbint (Eventually.of_forall hpt)
    _ ≤ ∫ w in ball c R, A * M * ‖w - c‖ ^ (α - n) :=
        setIntegral_mono_set hball
          (Eventually.of_forall fun w =>
            mul_nonneg (mul_nonneg hA0 hM0) (Real.rpow_nonneg (norm_nonneg _) _))
          (Eventually.of_forall fun w hw => hs hw)
    _ = A * M * ∫ w in ball c R, ‖w - c‖ ^ (α - n) := integral_const_mul _ _
    _ = A * M * ∫ v in ball (0 : E n) R, ‖v‖ ^ (α - n) := by
        rw [setIntegral_ball_sub_right_real (fun v : E n => ‖v‖ ^ (α - n)) c R]
    _ = A * M * (unitSphereArea n * (R ^ α / α)) := by
        have := setIntegral_rpow_norm_ball (V := E n) hα hR
        rw [hfr] at this
        rw [this]
        rfl
/-- **Cancellation on shifted balls.** For `‖h‖ ≤ d`,
`‖∫_{‖w‖ ≤ 2d} K(w − h) dw‖ ≤ A 3^n vol(B(0,1))`. -/
theorem norm_setIntegral_closedBall_shift_le {K : E n → ℂ} (hKi : Integrable K) {A : ℝ}
    (hA0 : 0 ≤ A) (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK0 : ∀ R : ℝ, 0 < R → ∫ z in closedBall (0 : E n) R, K z = 0)
    {h : E n} {d : ℝ} (hd : 0 < d) (hh : ‖h‖ ≤ d) :
    ‖∫ w in closedBall (0 : E n) (2 * d), K (w - h)‖ ≤
      A * 3 ^ n * volume.real (ball (0 : E n) 1) := by
  set T : Set (E n) := closedBall (-h) (2 * d) with hTdef
  have hpre : closedBall (0 : E n) (2 * d) = (fun w => w - h) ⁻¹' T := by
    ext w
    simp [hTdef, mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
  rw [hpre, setIntegral_preimage_sub_right K h measurableSet_closedBall]
  have hTsub : T ⊆ closedBall (0 : E n) (3 * d) := by
    intro v hv
    rw [hTdef, mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hv
    rw [mem_closedBall_zero_iff]
    calc ‖v‖ = ‖(v + h) - h‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖v + h‖ + ‖h‖ := norm_sub_le _ _
      _ ≤ 2 * d + d := add_le_add hv hh
      _ = 3 * d := by ring
  have hsd := setIntegral_sdiff (f := K) (μ := volume) measurableSet_closedBall
    hKi.integrableOn hTsub
  rw [hK0 (3 * d) (by positivity), zero_sub] at hsd
  rw [← norm_neg, ← hsd]
  have hpt : ∀ v ∈ closedBall (0 : E n) (3 * d) \ T, ‖K v‖ ≤ A / d ^ n := by
    rintro v ⟨-, hvT⟩
    have hv : d < ‖v‖ := by
      rw [hTdef, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le] at hvT
      have := norm_add_le v h
      linarith
    have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; linarith
    calc ‖K v‖ ≤ A / ‖v‖ ^ n := hK1 v hv0
      _ ≤ A / d ^ n :=
          div_le_div_of_nonneg_left hA0 (pow_pos hd n) (pow_le_pow_left₀ hd.le hv.le n)
  have hfin : volume (closedBall (0 : E n) (3 * d) \ T) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  calc ‖∫ v in closedBall (0 : E n) (3 * d) \ T, K v‖
      ≤ (A / d ^ n) * volume.real (closedBall (0 : E n) (3 * d) \ T) :=
        norm_setIntegral_le_of_norm_le_const hfin hpt
    _ ≤ (A / d ^ n) * volume.real (closedBall (0 : E n) (3 * d)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset measure_closedBall_lt_top.ne)
          (by positivity)
    _ = (A / d ^ n) * ((3 * d) ^ n * volume.real (ball (0 : E n) 1)) := by
        rw [Measure.addHaar_real_closedBall volume 0 (by positivity), finrank_euclideanSpace_fin]
    _ = A * 3 ^ n * volume.real (ball (0 : E n) 1) := by
        rw [mul_pow]
        field_simp
/-- **Far-field bound.** For `‖h‖ ≤ d` and `‖g(w)‖ ≤ M ‖w‖^α`,
`‖∫_{‖w‖>2d} (K(w) − K(w − h)) g(w) dw‖ ≤ 2^{n+1} A M σ_n (2d)^{α−1}/(1−α) · d`. -/
theorem norm_setIntegral_far_le (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K) {A : ℝ}
    (hA0 : 0 ≤ A) (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1)) {α : ℝ}
    (hα1 : α < 1) {M : ℝ} {g : E n → ℂ} (hg : ∀ w, ‖g w‖ ≤ M * ‖w‖ ^ α)
    {h : E n} {d : ℝ} (hd : 0 < d) (hh : ‖h‖ ≤ d) :
    ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖ ≤
      2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d := by
  have hmeas : MeasurableSet {w : E n | 2 * d < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  have hpt : ∀ w ∈ {w : E n | 2 * d < ‖w‖},
      ‖(K w - K (w - h)) * g w‖ ≤ 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1) := by
    intro w hw
    have hw : 2 * d < ‖w‖ := hw
    have hw0 : 0 < ‖w‖ := by linarith
    have h1 : ‖K w - K (w - h)‖ ≤ 2 ^ (n + 1) * A * d / ‖w‖ ^ (n + 1) := by
      rw [norm_sub_rev]
      calc ‖K (w - h) - K w‖ ≤ 2 ^ (n + 1) * A * ‖h‖ / ‖w‖ ^ (n + 1) :=
            CZKernel.norm_sub_le_of_fderiv_bound hKd hA0 hK2 (by linarith)
        _ ≤ 2 ^ (n + 1) * A * d / ‖w‖ ^ (n + 1) := by gcongr
    rw [norm_mul]
    calc ‖K w - K (w - h)‖ * ‖g w‖
        ≤ (2 ^ (n + 1) * A * d / ‖w‖ ^ (n + 1)) * (M * ‖w‖ ^ α) :=
          mul_le_mul h1 (hg w) (norm_nonneg _) (by positivity)
      _ = 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1) := by
          rw [show α - n - 1 = α - ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub hw0,
            Real.rpow_natCast]
          ring
  have hbint : IntegrableOn (fun w : E n => 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1))
      {w : E n | 2 * d < ‖w‖} :=
    (integrableOn_rpow_norm_gtNorm_E hn hα1 (by positivity)).const_mul _
  calc ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖
      ≤ ∫ w in {w : E n | 2 * d < ‖w‖}, 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1) :=
        norm_integral_le_of_norm_le hbint (ae_restrict_of_forall_mem hmeas hpt)
    _ = 2 ^ (n + 1) * A * d * M * ∫ w in {w : E n | 2 * d < ‖w‖}, ‖w‖ ^ (α - n - 1) :=
        integral_const_mul _ _
    _ = 2 ^ (n + 1) * A * d * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) := by
        rw [setIntegral_rpow_norm_gtNorm_eq_E hn hα1 (by positivity)]
    _ = _ := by ring
/-- The constant of the whole-space singular-integral Hölder estimate
(`σ_n = |S^{n−1}|`, `ω_n = |B(0,1)|`):
`σ_n (3^α + 4^α)/α + 3^n ω_n + 2^{n+1} 2^{α−1} σ_n/(1−α)`. -/
def holderConst (n : ℕ) (α : ℝ) : ℝ :=
  unitSphereArea n * (3 ^ α / α + 4 ^ α / α) + 3 ^ n * volume.real (ball (0 : E n) 1) +
    2 ^ (n + 1) * 2 ^ (α - 1) * unitSphereArea n / (1 - α)
/-- **Hölder estimate for singular integrals on `ℝⁿ`** (`n ≥ 1`). Let `K` be integrable and
differentiable with `‖K(x)‖ ≤ A‖x‖^{−n}`, `‖∇K(x)‖ ≤ A‖x‖^{−n−1}` (`x ≠ 0`) and
`∫_{B̄(0,R)} K = 0` for all `R > 0`. If `f` is bounded, measurable and
`‖f(x) − f(y)‖ ≤ M‖x − y‖^α` (`0 < α < 1`), then
`‖K ∗ f (x) − K ∗ f (y)‖ ≤ holderConst n α · A · M · ‖x − y‖^α`. -/
theorem norm_conv_sub_conv_le (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K)
    (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hK0 : ∀ R : ℝ, 0 < R → ∫ z in closedBall (0 : E n) R, K z = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α)
    (x y : E n) :
    ‖ConvolutionL2.conv K f x - ConvolutionL2.conv K f y‖ ≤
      holderConst n α * A * M * ‖x - y‖ ^ α := by
  haveI := nontrivial_E hn
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow hα.ne']
  set h : E n := x - y with hhdef
  have hd : 0 < ‖h‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set d : ℝ := ‖h‖ with hddef
  have hM0 : 0 ≤ M := by
    have h1 := hM x y
    have h2 : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos hd α
    by_contra hneg
    have hneg' : M < 0 := lt_of_not_ge hneg
    have := mul_neg_of_neg_of_pos hneg' h2
    linarith [norm_nonneg (f x - f y)]
  -- the measurable translate of `f`
  have hfx : AEStronglyMeasurable (fun w : E n => f (x - w)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  set g : E n → ℂ := fun w => f (x - w) - f x with hgdef
  have hg : ∀ w, ‖g w‖ ≤ M * ‖w‖ ^ α := fun w => by
    have := hM (x - w) x
    rwa [sub_sub_cancel_left, norm_neg] at this
  have hgm : AEStronglyMeasurable g volume := hfx.sub aestronglyMeasurable_const
  have hgB : ∀ w, ‖g w‖ ≤ B + B := fun w => (norm_sub_le _ _).trans (add_le_add (hfB _) (hfB _))
  have hKh : Integrable (fun w : E n => K (w - h)) := hKi.comp_sub_right h
  -- integrability of the pieces
  have hI1 : Integrable (fun w => K w * g w) := hKi.mul_bdd hgm (Eventually.of_forall hgB)
  have hI2 : Integrable (fun w => K (w - h) * g w) := hKh.mul_bdd hgm (Eventually.of_forall hgB)
  have hI2a : Integrable (fun w => K (w - h) * (f (x - w) - f y)) :=
    hKh.mul_bdd (hfx.sub aestronglyMeasurable_const)
      (Eventually.of_forall fun w => (norm_sub_le _ _).trans (add_le_add (hfB _) (hfB _)))
  have hI2b : Integrable (fun w => K (w - h) * (f y - f x)) := hKh.mul_const _
  -- Step 0: the difference of the convolutions as a single integral
  have hrep : ConvolutionL2.conv K f x - ConvolutionL2.conv K f y =
      ∫ w, (K w - K (w - h)) * g w := by
    have e1 : ConvolutionL2.conv K f x = ∫ w, K w * f (x - w) := by
      unfold ConvolutionL2.conv
      rw [← integral_sub_left_eq_self (fun z => K (x - z) * f z) volume x]
      simp only [sub_sub_cancel]
    have e2 : ConvolutionL2.conv K f y = ∫ w, K (w - h) * f (x - w) := by
      unfold ConvolutionL2.conv
      rw [← integral_sub_left_eq_self (fun z => K (y - z) * f z) volume x]
      congr 1
      funext w
      congr 2
      rw [hhdef]
      abel
    have e3 : ∫ w, K (w - h) = ∫ w, K w := integral_sub_right_eq_self K h
    have hKx : Integrable (fun w => K w * f (x - w)) :=
      hKi.mul_bdd hfx (Eventually.of_forall fun w => hfB _)
    have hKy : Integrable (fun w => K (w - h) * f (x - w)) :=
      hKh.mul_bdd hfx (Eventually.of_forall fun w => hfB _)
    have hKxc : Integrable (fun w => K w * f x) := hKi.mul_const _
    have hKyc : Integrable (fun w => K (w - h) * f x) := hKh.mul_const _
    calc ConvolutionL2.conv K f x - ConvolutionL2.conv K f y
        = (∫ w, K w * f (x - w)) - ∫ w, K (w - h) * f (x - w) := by rw [e1, e2]
      _ = ((∫ w, K w * f (x - w)) - ∫ w, K w * f x) -
          ((∫ w, K (w - h) * f (x - w)) - ∫ w, K (w - h) * f x) := by
          rw [integral_mul_const, integral_mul_const, e3]
          ring
      _ = (∫ w, K w * g w) - ∫ w, K (w - h) * g w := by
          rw [← integral_sub hKx hKxc, ← integral_sub hKy hKyc]
          simp only [hgdef, mul_sub]
      _ = ∫ w, (K w - K (w - h)) * g w := by
          rw [← integral_sub hI1 hI2]
          simp only [sub_mul]
  rw [hrep]
  -- Step 1: split at the closed ball `S = {‖w‖ ≤ 2d}`
  set S : Set (E n) := closedBall (0 : E n) (2 * d) with hSdef
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hSc : Sᶜ = {w : E n | 2 * d < ‖w‖} := by
    ext w
    simp [hSdef, not_le]
  have hF : Integrable (fun w => (K w - K (w - h)) * g w) := by
    refine (hI1.sub hI2).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, sub_mul]
  rw [← integral_add_compl hSm hF, hSc]
  have hnear : ∫ w in S, (K w - K (w - h)) * g w =
      (∫ w in S, K w * g w) - ((∫ w in S, K (w - h) * (f (x - w) - f y)) +
        (∫ w in S, K (w - h)) * (f y - f x)) := by
    have e : (fun w => (K w - K (w - h)) * g w) =
        fun w => K w * g w - (K (w - h) * (f (x - w) - f y) + K (w - h) * (f y - f x)) := by
      funext w
      simp only [hgdef]
      ring
    have hsum : IntegrableOn
        (fun w => K (w - h) * (f (x - w) - f y) + K (w - h) * (f y - f x)) S :=
      (hI2a.add hI2b).integrableOn
    rw [e, integral_sub hI1.integrableOn hsum,
      integral_add hI2a.integrableOn hI2b.integrableOn, integral_mul_const]
  rw [hnear]
  -- Step 2: the four bounds
  have b1 : ‖∫ w in S, K w * g w‖ ≤ A * M * (unitSphereArea n * ((3 * d) ^ α / α)) := by
    have hs : S ⊆ ball (0 : E n) (3 * d) := closedBall_subset_ball (by linarith)
    have := norm_setIntegral_near_le hn hA0 hK1 hα hM0 (c := 0) (φ := g)
      (fun w => by simpa using hg w) (by positivity) hs
    simpa using this
  have b2a : ‖∫ w in S, K (w - h) * (f (x - w) - f y)‖ ≤
      A * M * (unitSphereArea n * ((4 * d) ^ α / α)) := by
    have hs : S ⊆ ball h (4 * d) := by
      intro w hw
      rw [hSdef, mem_closedBall_zero_iff] at hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - h‖ ≤ ‖w‖ + ‖h‖ := norm_sub_le _ _
        _ ≤ 2 * d + d := add_le_add hw le_rfl
        _ < 4 * d := by linarith
    have hφ : ∀ w, ‖f (x - w) - f y‖ ≤ M * ‖w - h‖ ^ α := fun w => by
      have := hM (x - w) y
      rwa [show x - w - y = -(w - h) by rw [hhdef]; abel, norm_neg] at this
    exact norm_setIntegral_near_le hn hA0 hK1 hα hM0 hφ (by positivity) hs
  have b2b : ‖(∫ w in S, K (w - h)) * (f y - f x)‖ ≤
      A * 3 ^ n * volume.real (ball (0 : E n) 1) * (M * d ^ α) := by
    rw [norm_mul]
    refine mul_le_mul (norm_setIntegral_closedBall_shift_le hKi hA0 hK1 hK0 hd le_rfl) ?_
      (norm_nonneg _) (by positivity)
    have := hM y x
    rwa [norm_sub_rev y x] at this
  have b3 : ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖ ≤
      2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d :=
    norm_setIntegral_far_le hn hKd hA0 hK2 hα1 hg hd le_rfl
  -- Step 3: assemble
  have h3 : (3 * d) ^ α = 3 ^ α * d ^ α := Real.mul_rpow (by norm_num) hd.le
  have h4 : (4 * d) ^ α = 4 ^ α * d ^ α := Real.mul_rpow (by norm_num) hd.le
  have h2 : (2 * d) ^ (α - 1) * d = 2 ^ (α - 1) * d ^ α := by
    rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_sub_one hd.ne']
    field_simp
  calc ‖(∫ w in S, K w * g w) - ((∫ w in S, K (w - h) * (f (x - w) - f y)) +
          (∫ w in S, K (w - h)) * (f y - f x)) +
        ∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖
      ≤ ‖∫ w in S, K w * g w‖ + (‖∫ w in S, K (w - h) * (f (x - w) - f y)‖ +
          ‖(∫ w in S, K (w - h)) * (f y - f x)‖) +
        ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖ := by
        have t1 := norm_add_le ((∫ w in S, K w * g w) -
          ((∫ w in S, K (w - h) * (f (x - w) - f y)) + (∫ w in S, K (w - h)) * (f y - f x)))
          (∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w)
        have t2 := norm_sub_le (∫ w in S, K w * g w)
          ((∫ w in S, K (w - h) * (f (x - w) - f y)) + (∫ w in S, K (w - h)) * (f y - f x))
        have t3 := norm_add_le (∫ w in S, K (w - h) * (f (x - w) - f y))
          ((∫ w in S, K (w - h)) * (f y - f x))
        linarith
    _ ≤ A * M * (unitSphereArea n * ((3 * d) ^ α / α)) +
          (A * M * (unitSphereArea n * ((4 * d) ^ α / α)) +
            A * 3 ^ n * volume.real (ball (0 : E n) 1) * (M * d ^ α)) +
          2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d :=
        add_le_add (add_le_add b1 (add_le_add b2a b2b)) b3
    _ = holderConst n α * A * M * d ^ α := by
        rw [h3, h4, show 2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d
          = 2 ^ (n + 1) * A * M * unitSphereArea n / (1 - α) * ((2 * d) ^ (α - 1) * d) by ring, h2]
        unfold holderConst
        ring
/-- The Hölder estimate with the cancellation hypothesis in the form of **vanishing spherical
means** at every radius. -/
theorem norm_conv_sub_conv_le_of_sphere (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K)
    (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hS : ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : E n) 1, K (r • (θ : E n)) ∂((volume : Measure (E n)).toSphere) = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α)
    (x y : E n) :
    ‖ConvolutionL2.conv K f x - ConvolutionL2.conv K f y‖ ≤
      holderConst n α * A * M * ‖x - y‖ ^ α := by
  haveI := nontrivial_E hn
  exact norm_conv_sub_conv_le hn hKd hKi hA0 hK1 hK2
    (fun R _ => setIntegral_closedBall_eq_zero_of_sphere hKi hS R) hα hα1 hf hfB hM x y
end Estimate
end SingularIntegralHolderRef
end Library

namespace Library

section
open MeasureTheory Metric ConvolutionL2
open scoped FourierTransform ENNReal ContDiff

noncomputable section

namespace SingularIntegralHolder

variable {n : ℕ}

/-- The constant of the whole-space singular-integral Hölder estimate (`σ_n = |S^{n−1}|`,
`ω_n = |B(0,1)|`): `σ_n (3^α + 4^α)/α + 3^n ω_n + 2^{n+1} 2^{α−1} σ_n/(1−α)`; it depends only on
`n` and `α`.
Reference: `SingularIntegralHolder.holderConst`
(`PDE/Background/HarmonicAnalysis/SingularIntegralHolderWholeSpace.lean`, lines 343–345). -/
def holderConst (n : ℕ) (α : ℝ) : ℝ :=
  HomogeneousKernelAnnulus.unitSphereArea n * (3 ^ α / α + 4 ^ α / α) +
    3 ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) +
    2 ^ (n + 1) * 2 ^ (α - 1) * HomogeneousKernelAnnulus.unitSphereArea n / (1 - α)

/-- [tbnode: ref:0964ee90979a86a1e6b67d1f] **Hölder estimate for singular integrals with vanishing
spherical means** on `ℝⁿ`, `n ≥ 1`: let `K ∈ L¹(ℝⁿ; ℂ)` be differentiable with
`|K(x)| ≤ A|x|^{−n}`, `‖∇K(x)‖ ≤ A|x|^{−n−1}` (`x ≠ 0`, `A ≥ 0`) and
`∫_{S^{n−1}} K(rθ) dσ(θ) = 0` for every `r > 0`. If `f` is a.e.-strongly measurable, bounded and
`|f(x) − f(y)| ≤ M|x − y|^α` with `0 < α < 1`, then
`|K ∗ f(x) − K ∗ f(y)| ≤ holderConst n α · A · M · |x − y|^α` for all `x, y`
(`K ∗ f(x) = ∫ K(x − z) f(z) dz`, the Library's `ConvolutionL2.conv`).
Reference: `SingularIntegralHolder.norm_conv_sub_conv_le_of_sphere`
(`PDE/Background/HarmonicAnalysis/SingularIntegralHolderWholeSpace.lean`, lines 524–537).
[uses: Library.SingularIntegralHolderRef.norm_conv_sub_conv_le_of_sphere, Library.instFact] -/
theorem norm_conv_sub_conv_le_of_sphere (hn : 1 ≤ n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hKd : Differentiable ℝ K) (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hS : ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ}
    (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖conv K f x - conv K f y‖ ≤ holderConst n α * A * M * ‖x - y‖ ^ α := by
  exact SingularIntegralHolderRef.norm_conv_sub_conv_le_of_sphere hn hKd hKi hA0 hK1 hK2 hS hα
    hα1 hf hfB hM x y

end SingularIntegralHolder

end

end

end Library

end

namespace Library

open MeasureTheory Set Filter Topology Metric SchwartzMap
open scoped FourierTransform ContDiff ENNReal Real RealInnerProductSpace LineDeriv SchwartzMap

noncomputable section

namespace CZLaplacianSchwartz

end CZLaplacianSchwartz

end

end Library

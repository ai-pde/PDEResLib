import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Semicontinuous
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Continuity of `I v` for translation invariant nonlocal operators
 For a translation invariant elliptic operator `I` and a function `v` which is `C²` near `x₀` and
integrable against `(1 + |y|)^{−d−σ}`, the function `I v` is continuous at `x₀`. No continuity of
`v` away from `x₀` is needed. This is the passage to the limit in viscosity arguments: it replaces
the stability of the class of test functions used for local equations.

## Main definitions

* `PreservesContinuity σ I Ω`: `I v` is continuous at every point of `Ω` near which `v` is `C²`.

## Main results

* `IntegrableWeighted.tendsto_setIntegral_compl_ball`: translations are continuous in `L¹` with
  respect to `|z|^{−d−σ}` away from the origin.
* `tendsto_integral_abs_secondDiff_sub`: `∫ |δ(v, x, z) − δ(v, x₀, z)| |z|^{−d−σ} dz → 0`.
* `IsNonlocalElliptic.preservesContinuity`: translation invariant elliptic operators preserve
  continuity.
* `IsNonlocalElliptic.preservesContinuity_of_modulus`: the same for operators which almost commute
  with translations.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The operator `I` maps functions which are `C²` near a point of `Ω`, and integrable against
`(1 + |y|)^{−d−σ}`, to functions continuous at that point. -/
def PreservesContinuity (σ : ℝ) (I : (E → ℝ) → E → ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∀ v : E → ℝ, IsNonlocalAdmissible σ v x → ContinuousAt (I v) x

/-- Translations are continuous in `L¹(ℝᵈ)`. -/
theorem tendsto_integral_abs_comp_add_sub {g : E → ℝ} (hg : Integrable g) (x₀ : E) :
    Tendsto (fun x ↦ ∫ z, |g (x + z) - g (x₀ + z)|) (𝓝 x₀) (𝓝 0) := by
  have h1 := PDEResLib.tendsto_eLpNorm_comp_sub_sub (μ := (volume : Measure E)) le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 hg)
  have h2 : Tendsto (fun x : E ↦ x₀ - x) (𝓝 x₀) (𝓝 0) := by
    have : ContinuousAt (fun x : E ↦ x₀ - x) x₀ := by fun_prop
    simpa [ContinuousAt] using this
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp h2)
  rw [ENNReal.toReal_zero] at h3
  refine h3.congr fun x ↦ ?_
  have hi : Integrable fun y ↦ g (y - (x₀ - x)) - g y := (hg.comp_sub_right _).sub hg
  simp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← integral_add_left_eq_self _ x₀]
  · refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [show x₀ + z - (x₀ - x) = x + z by abel]
  · exact hi.aestronglyMeasurable

/-- **Translations are continuous in `L¹` with respect to the kernel away from the origin**. -/
theorem IntegrableWeighted.tendsto_setIntegral_compl_ball (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun x ↦ ∫ z in (ball (0 : E) ρ)ᶜ, |u (x + z) - u (x₀ + z)| * nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
  set ω : E → ℝ := fun y ↦ (1 + ‖y‖) ^ (-((d : ℝ) + σ)) with hωdef
  have hω : ∀ y, 0 < ω y := weight_pos σ
  have hωc : Continuous ω := continuous_weight _
  set g : E → ℝ := fun y ↦ u y * ω y with hgdef
  have hg : Integrable g := hu.integrable
  have hug : ∀ y, u y = g y * (ω y)⁻¹ := fun y ↦ by
    rw [hgdef]
    field_simp [(hω y).ne']
  set C : ℝ := ((1 + (‖x₀‖ + 1) + ρ) / ρ) ^ ((d : ℝ) + σ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hratio : ∀ x ∈ ball x₀ 1, ∀ z ∈ (ball (0 : E) ρ)ᶜ,
      |nlKernel d σ z * (ω (x + z))⁻¹| ≤ C := fun x hx z hz ↦ by
    have hz' : ρ ≤ ‖z‖ := by simpa using hz
    have hx' : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x₀
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    rw [abs_of_nonneg (mul_nonneg (nlKernel_nonneg σ z) (inv_nonneg.2 (hω _).le)),
      ← div_eq_mul_inv, div_le_iff₀ (hω _)]
    refine (nlKernel_le_weight hσ hρ x hz' (norm_add_le x z)).trans
      (mul_le_mul_of_nonneg_right ?_ (hω _).le)
    exact Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
  have hg₀ : Integrable fun z ↦ g (x₀ + z) := hg.comp_add_left x₀
  have h1 : Tendsto (fun x ↦ C * ∫ z, |g (x + z) - g (x₀ + z)|) (𝓝 x₀) (𝓝 0) := by
    simpa using (tendsto_integral_abs_comp_add_sub hg x₀).const_mul C
  have hmk : ∀ x, AEStronglyMeasurable (fun z ↦ nlKernel d σ z * (ω (x + z))⁻¹) volume := fun x ↦
    ((measurable_nlKernel σ).mul
      ((hωc.comp (continuous_const.add continuous_id)).measurable.inv)).aestronglyMeasurable
  set F : E → E → ℝ := fun x z ↦ |g (x₀ + z)| *
    |nlKernel d σ z * (ω (x + z))⁻¹ - nlKernel d σ z * (ω (x₀ + z))⁻¹| with hF
  have hFm : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (ball (0 : E) ρ)ᶜ) := fun x ↦
    (hg₀.aestronglyMeasurable.norm.mul ((hmk x).sub (hmk x₀)).norm).restrict
  have hFb : ∀ x ∈ ball x₀ 1, ∀ z ∈ (ball (0 : E) ρ)ᶜ, ‖F x z‖ ≤ 2 * C * |g (x₀ + z)| :=
    fun x hx z hz ↦ by
      have a1 := hratio x hx z hz
      have a2 := hratio x₀ (mem_ball_self one_pos) z hz
      have a3 := (abs_sub _ _).trans (add_le_add a1 a2)
      rw [hF]
      beta_reduce
      rw [Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left a3 (abs_nonneg (g (x₀ + z)))
      linarith
  have h2 : Tendsto (fun x ↦ ∫ z in (ball (0 : E) ρ)ᶜ, F x z) (𝓝 x₀) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 x₀)
      (μ := volume.restrict (ball (0 : E) ρ)ᶜ) (F := F) (f := fun _ ↦ 0)
      (fun z ↦ 2 * C * |g (x₀ + z)|) (.of_forall hFm)
      (eventually_of_mem (ball_mem_nhds x₀ one_pos) fun x hx ↦
        (ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall (hFb x hx)))
      ((hg₀.abs.const_mul _).restrict) (.of_forall fun z ↦ ?_)
    · simpa using this
    · have hc : ContinuousAt (F · z) x₀ := by
        have : Continuous fun x ↦ (ω (x + z))⁻¹ :=
          (hωc.comp (continuous_id.add continuous_const)).inv₀ fun x ↦ (hω _).ne'
        exact (continuous_const.mul
          ((continuous_const.mul this).sub continuous_const).abs).continuousAt
      have e : F x₀ z = 0 := by simp [hF]
      simpa [ContinuousAt, e] using hc
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero' (.of_forall fun x ↦ setIntegral_nonneg measurableSet_ball.compl fun z _ ↦
    mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ z)) (eventually_of_mem
      (ball_mem_nhds x₀ one_pos) fun x hx ↦ ?_) h3
  have i1 : Integrable fun z ↦ C * |g (x + z) - g (x₀ + z)| :=
    ((hg.comp_add_left x).sub hg₀).abs.const_mul C
  have i2 : IntegrableOn (F x) (ball (0 : E) ρ)ᶜ :=
    ((hg₀.abs.const_mul (2 * C)).integrableOn).mono' (hFm x)
      ((ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall (hFb x hx)))
  have hle : ∀ z ∈ (ball (0 : E) ρ)ᶜ, |u (x + z) - u (x₀ + z)| * nlKernel d σ z ≤
      C * |g (x + z) - g (x₀ + z)| + F x z := fun z hz ↦ by
    have e : (u (x + z) - u (x₀ + z)) * nlKernel d σ z =
        (g (x + z) - g (x₀ + z)) * (nlKernel d σ z * (ω (x + z))⁻¹) + g (x₀ + z) *
          (nlKernel d σ z * (ω (x + z))⁻¹ - nlKernel d σ z * (ω (x₀ + z))⁻¹) := by
      rw [hug (x + z), hug (x₀ + z)]
      ring
    rw [← abs_of_nonneg (nlKernel_nonneg σ z), ← abs_mul, e, hF]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hratio x hx z hz) (abs_nonneg _)
  calc _ ≤ ∫ z in (ball (0 : E) ρ)ᶜ, (C * |g (x + z) - g (x₀ + z)| + F x z) := by
        refine integral_mono_of_nonneg (.of_forall fun z ↦
          mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ z)) (i1.integrableOn.add i2)
          ((ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall hle))
    _ = (∫ z in (ball (0 : E) ρ)ᶜ, C * |g (x + z) - g (x₀ + z)|) +
        ∫ z in (ball (0 : E) ρ)ᶜ, F x z := integral_add i1.integrableOn i2
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        rw [← integral_const_mul]
        exact setIntegral_le_integral i1 (.of_forall fun z ↦ by positivity)

/-- The integral against the kernel outside a ball is invariant under reflection. -/
theorem setIntegral_compl_ball_comp_neg (g : E → ℝ) (ρ : ℝ) :
    ∫ z in (ball (0 : E) ρ)ᶜ, g (-z) * nlKernel d σ z =
      ∫ z in (ball (0 : E) ρ)ᶜ, g z * nlKernel d σ z := by
  rw [← integral_indicator measurableSet_ball.compl, ← integral_indicator measurableSet_ball.compl,
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : E) ρ
  · simp_all [indicator]
  · simp_all [indicator, nlKernel_neg]

/-- Far from the origin, `|u(x + s z) − u(x₀ + s z)| |z|^{−d−σ}` is integrable for `s = ±1`. -/
theorem IntegrableWeighted.integrableOn_abs_sub (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : |s| = 1) :
    IntegrableOn (fun z ↦ |u (x + s • z) - u (x₀ + s • z)| * nlKernel d σ z) (ball 0 ρ)ᶜ := by
  refine ((hu.integrableOn_compl_ball hσ x hρ s hs).sub
    (hu.integrableOn_compl_ball hσ x₀ hρ s hs)).abs.congr (.of_forall fun z ↦ ?_)
  simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ z)]

/-- **Continuity of second differences in `L¹` with respect to the kernel**: if `v` is admissible at
`x₀`, then `∫ |δ(v, x, z) − δ(v, x₀, z)| |z|^{−d−σ} dz → 0` as `x → x₀`. -/
theorem tendsto_integral_abs_secondDiff_sub (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) {v : E → ℝ}
    {x₀ : E} (hv : IsNonlocalAdmissible σ v x₀) :
    Tendsto (fun x ↦ ∫ z, |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
  obtain ⟨N, hN, hxN, hvN⟩ := hv.contDiff
  obtain ⟨C, η, hC, hη, hηN, hle⟩ := exists_abs_secondDiff_le_of_mem_ball hN hxN hvN
  have hcont : ∀ y ∈ ball x₀ (2 * η), ContinuousAt v y := fun y hy ↦
    hvN.continuousOn.continuousAt (hN.mem_nhds (hηN hy))
  have hKfar : IntegrableOn (nlKernel d σ) (ball (0 : E) η)ᶜ :=
    integrableOn_compl_ball_kernel hd hσ0 hη
  have hsm : ∀ x, AEStronglyMeasurable
      (fun z ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) volume := fun x ↦
    ((aestronglyMeasurable_secondDiff hv.weighted.aestronglyMeasurable x).sub
      (aestronglyMeasurable_secondDiff hv.weighted.aestronglyMeasurable x₀)).norm.mul
        (measurable_nlKernel σ).aestronglyMeasurable
  have hnn : ∀ x z, 0 ≤ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z := fun x z ↦
    mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ z)
  -- the part near the origin
  have hnb : ∀ x ∈ ball x₀ η, ∀ z ∈ ball (0 : E) η,
      ‖|secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z‖ ≤
        2 * C * (‖z‖ ^ 2 * nlKernel d σ z) := fun x hx z hz ↦ by
    have hz' : ‖z‖ < η := by simpa using hz
    rw [Real.norm_of_nonneg (hnn x z), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (nlKernel_nonneg σ z)
    linarith [hle x hx z hz', hle x₀ (mem_ball_self hη) z hz']
  have hnear : Tendsto (fun x ↦ ∫ z in ball (0 : E) η,
      |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) (𝓝 x₀) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 x₀)
      (μ := volume.restrict (ball (0 : E) η)) (f := fun _ ↦ (0 : ℝ))
      (F := fun x z ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z)
      (fun z ↦ 2 * C * (‖z‖ ^ 2 * nlKernel d σ z)) (.of_forall fun x ↦ (hsm x).restrict)
      (eventually_of_mem (ball_mem_nhds x₀ hη) fun x hx ↦
        (ae_restrict_iff' measurableSet_ball).2 (.of_forall (hnb x hx)))
      ((integrableOn_ball_kernel_sq hd hσ hη).const_mul _)
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz ↦ ?_))
    · simpa using this
    · have hz' : ‖z‖ < η := by simpa using hz
      have c1 : ContinuousAt (fun x ↦ v (x + z)) x₀ :=
        ContinuousAt.comp (f := fun x ↦ x + z) (hcont _ (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)) (by fun_prop)
      have c2 : ContinuousAt (fun x ↦ v (x - z)) x₀ :=
        ContinuousAt.comp (f := fun x ↦ x - z) (hcont _ (by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)) (by fun_prop)
      have c3 : ContinuousAt v x₀ := hcont _ (mem_ball_self (by positivity))
      have c4 : ContinuousAt (fun x ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) x₀ :=
        (((c1.add c2).sub (c3.const_mul 2)).sub continuousAt_const).abs.mul continuousAt_const
      simpa [ContinuousAt] using c4
  -- the part away from the origin
  have hs1 := hv.weighted.tendsto_setIntegral_compl_ball hσ0.le x₀ hη
  have hs2 : Tendsto (fun x ↦ ∫ z in (ball (0 : E) η)ᶜ, |v (x - z) - v (x₀ - z)| * nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
    refine hs1.congr fun x ↦ ?_
    rw [← setIntegral_compl_ball_comp_neg (fun z ↦ |v (x + z) - v (x₀ + z)|)]
    simp only [← sub_eq_add_neg]
  have hs3 : Tendsto (fun x ↦ 2 * |v x - v x₀| * ∫ z in (ball (0 : E) η)ᶜ, nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
    have c3 : ContinuousAt v x₀ := hcont _ (mem_ball_self (by positivity))
    have : ContinuousAt (fun x ↦ 2 * |v x - v x₀| * ∫ z in (ball (0 : E) η)ᶜ, nlKernel d σ z) x₀ :=
      (((c3.sub continuousAt_const).abs).const_mul 2).mul_const _
    simpa [ContinuousAt] using this
  have j1 : ∀ x, IntegrableOn (fun z ↦ |v (x + z) - v (x₀ + z)| * nlKernel d σ z) (ball 0 η)ᶜ :=
    fun x ↦ by simpa using hv.weighted.integrableOn_abs_sub hσ0.le x x₀ hη (s := 1) (by simp)
  have j2 : ∀ x, IntegrableOn (fun z ↦ |v (x - z) - v (x₀ - z)| * nlKernel d σ z) (ball 0 η)ᶜ :=
    fun x ↦ by
      simpa [← sub_eq_add_neg] using
        hv.weighted.integrableOn_abs_sub hσ0.le x x₀ hη (s := -1) (by simp)
  have j3 : ∀ x, IntegrableOn (fun z ↦ 2 * |v x - v x₀| * nlKernel d σ z) (ball 0 η)ᶜ :=
    fun x ↦ hKfar.const_mul _
  have hfle : ∀ x z, |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z ≤
      |v (x + z) - v (x₀ + z)| * nlKernel d σ z + |v (x - z) - v (x₀ - z)| * nlKernel d σ z +
        2 * |v x - v x₀| * nlKernel d σ z := fun x z ↦ by
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ z)
    have e : secondDiff v x z - secondDiff v x₀ z =
        (v (x + z) - v (x₀ + z)) + (v (x - z) - v (x₀ - z)) + (-2) * (v x - v x₀) := by
      simp only [secondDiff]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_neg, abs_two]
  have hfar : Tendsto (fun x ↦ ∫ z in (ball (0 : E) η)ᶜ,
      |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) (𝓝 x₀) (𝓝 0) := by
    have h3 := (hs1.add hs2).add hs3
    simp only [add_zero] at h3
    refine squeeze_zero (fun x ↦ integral_nonneg (hnn x)) (fun x ↦ ?_) h3
    have e := integral_add ((j1 x).add (j2 x)) (j3 x)
    simp only [Pi.add_apply] at e
    rw [← integral_const_mul, ← integral_add (j1 x) (j2 x), ← e]
    exact integral_mono_of_nonneg (.of_forall (hnn x)) (((j1 x).add (j2 x)).add (j3 x))
      (.of_forall (hfle x))
  have h := hnear.add hfar
  rw [add_zero] at h
  refine h.congr' (eventually_of_mem (ball_mem_nhds x₀ hη) fun x hx ↦ ?_)
  refine integral_add_compl measurableSet_ball ((integrableOn_iff_integrable_of_support_subset
    (subset_univ _)).1 ?_)
  rw [← union_compl_self (ball (0 : E) η)]
  refine IntegrableOn.union ?_ ?_
  · exact ((integrableOn_ball_kernel_sq hd hσ hη).const_mul (2 * C)).mono' (hsm x).restrict
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall (hnb x hx)))
  · refine (((j1 x).add (j2 x)).add (j3 x)).mono' (hsm x).restrict (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hnn x z)]
    exact hfle x z

/-- **Elliptic operators which almost commute with translations preserve continuity**: `I v` is
continuous at every point of the open set `Ω` near which `v` is `C²`. -/
theorem IsNonlocalElliptic.preservesContinuity_of_modulus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) (hΩ : IsOpen Ω)
    {ω : ℝ → ℝ} (hI : HasTranslationModulus σ I Ω ω) : PreservesContinuity σ I Ω := by
  intro x₀ hx₀ v hv
  have hω : Tendsto (fun x ↦ ω ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    refine hI.1.comp ?_
    have : Continuous fun x : E ↦ ‖x - x₀‖ := by fun_prop
    simpa using this.tendsto x₀
  have hlim := ((tendsto_integral_abs_secondDiff_sub hd hσ0 hσ hv).const_mul
    ((2 - σ) * Lam)).add hω
  rw [mul_zero, add_zero] at hlim
  obtain ⟨N, hN, hxN, hvN⟩ := hv.contDiff
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun x ↦ dist_nonneg)
    (eventually_of_mem ((hN.inter hΩ).mem_nhds ⟨hxN, hx₀⟩) fun x ⟨hx, hxΩ⟩ ↦ ?_) hlim)
  have hvx : IsNonlocalAdmissible σ v x := ⟨hv.weighted, N, hN, hx, hvN⟩
  have e1 : x₀ + (x - x₀) = x := add_sub_cancel _ _
  have hw : IsNonlocalAdmissible σ (fun y ↦ v (y + (x - x₀))) x₀ :=
    IsNonlocalAdmissible.comp_add hσ0.le (by rwa [e1])
  have hIw : |I (fun y ↦ v (y + (x - x₀))) x₀ - I v x| ≤ ω ‖x - x₀‖ := by
    have := hI.2 x₀ hx₀ (x - x₀) (by rwa [e1]) v (by rwa [e1])
    rwa [e1] at this
  have hsd : ∀ z, secondDiff (fun y ↦ v (y + (x - x₀))) x₀ z = secondDiff v x z := fun z ↦ by
    rw [secondDiff_comp_add, e1]
  have hint : Integrable fun z ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z := by
    refine ((hvx.integrable hd hσ0 hσ).sub (hv.integrable hd hσ0 hσ)).abs.congr
      (.of_forall fun z ↦ ?_)
    simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ z)]
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx₀ hw hv hint (fun _ ↦ abs_nonneg _) fun z ↦ by
    rw [hsd]
    exact le_abs_self _
  have h2 := h.sub_le_integral hd hσ0 hσ hl hlL hx₀ hv hw hint (fun _ ↦ abs_nonneg _) fun z ↦ by
    rw [hsd, abs_sub_comm]
    exact le_abs_self _
  rw [Real.dist_eq]
  have h3 := abs_le.1 hIw
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Translation invariant operators which are elliptic at one point are elliptic everywhere. -/
theorem IsNonlocalElliptic.of_isTranslationInvariant (hσ : 0 ≤ σ)
    (h : IsNonlocalElliptic σ lam Lam Ω I) (hI : IsTranslationInvariant I) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (Ω' : Set E) : IsNonlocalElliptic σ lam Lam Ω' I := by
  intro x _ v w hv hw
  have e1 : x₀ + (x - x₀) = x := add_sub_cancel _ _
  have h1 := h x₀ hx₀ (fun y ↦ v (y + (x - x₀))) (fun y ↦ w (y + (x - x₀)))
    (IsNonlocalAdmissible.comp_add hσ (by rwa [e1]))
    (IsNonlocalAdmissible.comp_add hσ (by rwa [e1]))
  have h2 := isTranslationInvariant_nonlocalPucciPlus σ lam Lam (fun y ↦ v y - w y) (x - x₀) x₀
  rw [hI v, hI w, h2, e1] at h1
  exact h1

/-- **Translation invariant elliptic operators preserve continuity**: `I v` is continuous at every
point of `Ω` near which `v` is `C²`. -/
theorem IsNonlocalElliptic.preservesContinuity (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I)
    (hI : IsTranslationInvariant I) : PreservesContinuity σ I Ω := fun x hx ↦
  (h.of_isTranslationInvariant hσ0.le hI hx univ).preservesContinuity_of_modulus hd hσ0 hσ hl hlL
    isOpen_univ (hI.hasTranslationModulus σ univ) x (mem_univ x)

/-- Adding a function of `x` which is continuous on the open set `Ω` keeps the preservation of
continuity. -/
theorem PreservesContinuity.add_fun (h : PreservesContinuity σ I Ω) (hΩ : IsOpen Ω) {g : E → ℝ}
    (hg : ContinuousOn g Ω) : PreservesContinuity σ (fun v x ↦ I v x + g x) Ω :=
  fun x hx v hv ↦ (h x hx v hv).add (hg.continuousAt (hΩ.mem_nhds hx))

/-- The reflected operator `v ↦ −I(−v)` preserves continuity if `I` does. -/
theorem PreservesContinuity.neg (h : PreservesContinuity σ I Ω) :
    PreservesContinuity σ (fun v x ↦ -I (fun y ↦ -v y) x) Ω :=
  fun x hx _ hv ↦ (h x hx _ hv.neg).neg

end EllipticRegularity

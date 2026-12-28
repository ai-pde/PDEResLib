import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The Local Morrey Estimate

For `v ∈ C¹(ℝⁿ)`, `x ∈ ℝⁿ` and `r > 0`,

`∫_{B(x,r)} |v(y) − v(x)| dy ≤ (rⁿ/n) ∫_{B(x,r)} |Dv(z)| / |x − z|^{n−1} dz`

(`integral_abs_sub_le_of_contDiff`): write `v(y) − v(x) = ∫₀¹ Dv(x + t(y − x))·(y − x) dt`
(fundamental theorem of calculus along the segment), integrate over the ball, interchange the
integrals (Tonelli) and rescale `z = x + t(y − x)` (`dy = t^{−n} dz`), which gives the weight
`∫_{|z−x|/r}^1 t^{−n−1} dt = (1/n)(rⁿ/|z−x|ⁿ − 1) ≤ rⁿ/(n |z−x|ⁿ)`.

This is the pointwise ingredient of Morrey's inequality; the passage from `C¹` to `W^{1,p}`
(`p > n`) uses smooth approximation and Hölder's inequality and is recorded separately in the
problem files.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral

namespace Morrey

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 400000 in
/-- **Segment fundamental theorem of calculus**: `|v(y) − v(x)| ≤ |y − x| ∫₀¹ ‖Dv(x + t(y−x))‖ dt`. -/
theorem abs_sub_le_integral_segment {v : E → ℝ} (hv : ContDiff ℝ 1 v) (x y : E) :
    |v y - v x| ≤ ‖y - x‖ * ∫ t in (0:ℝ)..1, ‖fderiv ℝ v (x + t • (y - x))‖ := by
  set d := y - x with hd
  set φ : ℝ → E := fun t ↦ x + t • d with hφ_def
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id'.smul continuous_const)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ d t := fun t ↦
    (hasDerivAt_iff_hasFDerivAt.mpr
      (ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt).const_add x
  have hdiff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hg_deriv : ∀ t : ℝ, HasDerivAt (v ∘ φ) (fderiv ℝ v (φ t) d) t :=
    fun t ↦ (hdiff (φ t)).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
  have hcont_fderiv : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  have hg'_cont : Continuous (fun t ↦ fderiv ℝ v (φ t) d) :=
    (hcont_fderiv.comp hφ_cont).clm_apply continuous_const
  have hFTC : ∫ t in (0:ℝ)..1, fderiv ℝ v (φ t) d = (v ∘ φ) 1 - (v ∘ φ) 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hφ1 : (v ∘ φ) 1 = v y := by
    simp only [Function.comp, hφ_def, one_smul, hd, add_sub_cancel]
  have hφ0 : (v ∘ φ) 0 = v x := by
    simp only [Function.comp, hφ_def, zero_smul, add_zero]
  rw [show v y - v x = ∫ t in (0:ℝ)..1, fderiv ℝ v (φ t) d from by rw [hFTC, hφ1, hφ0]]
  have hle01 : (0:ℝ) ≤ 1 := by norm_num
  calc |∫ t in (0:ℝ)..1, fderiv ℝ v (φ t) d|
      ≤ ∫ t in (0:ℝ)..1, ‖fderiv ℝ v (φ t) d‖ := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm hle01
    _ ≤ ∫ t in (0:ℝ)..1, ‖fderiv ℝ v (φ t)‖ * ‖d‖ := by
        apply intervalIntegral.integral_mono_on hle01
        · exact hg'_cont.norm.intervalIntegrable 0 1
        · exact ((hcont_fderiv.comp hφ_cont).norm.mul_const _).intervalIntegrable 0 1
        · intro t _; exact (fderiv ℝ v (φ t)).le_opNorm d
    _ = ‖d‖ * ∫ t in (0:ℝ)..1, ‖fderiv ℝ v (φ t)‖ := by
        rw [intervalIntegral.integral_mul_const]; ring

/-- Ball translation for set integrals (Haar measure is translation-invariant). -/
private lemma setIntegral_ball_translate (x : E) {r : ℝ} (f : E → ℝ) :
    ∫ y in Metric.ball x r, f y = ∫ w in Metric.ball (0 : E) r, f (x + w) := by
  conv_rhs =>
    rw [← show (x + ·) ⁻¹' Metric.ball x r = Metric.ball (0 : E) r from
      by ext w; simp [Metric.mem_ball]]
  exact (MeasurePreserving.setIntegral_preimage_emb (measurePreserving_add_left volume x)
    (measurableEmbedding_addLeft x) f (Metric.ball x r)).symm

/-- A continuous function is integrable on a ball (via the compact closure). -/
private lemma integrableOn_of_continuous {f : E → ℝ} (hf : Continuous f) (c : E) (r : ℝ) :
    IntegrableOn f (Metric.ball c r) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall c r) |>.mono
    Metric.ball_subset_closedBall le_rfl

/-- **Hardy inequality** (integration by parts):
`∫₀ʳ ρ^{n-1} (∫₀ˢ g) dρ ≤ (rⁿ/n) ∫₀ʳ g`. -/
private lemma hardy_integral_le (hn : 0 < n) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nn : ∀ s, 0 ≤ g s) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ρ in (0:ℝ)..r, ρ ^ (n - 1 : ℕ) * ∫ s in (0:ℝ)..ρ, g s ≤
      (r ^ n / ↑n) * ∫ s in (0:ℝ)..r, g s := by
  set G : ℝ → ℝ := fun ρ ↦ ∫ s in (0:ℝ)..ρ, g s
  have hG_deriv : ∀ ρ : ℝ, HasDerivAt G (g ρ) ρ := fun ρ ↦
    integral_hasDerivAt_right (hg.intervalIntegrable 0 ρ)
      (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr (fun x ↦ (hG_deriv x).continuousAt)
  -- Product derivative: d/dρ [(ρ^n/n) G(ρ)] = ρ^{n-1} G(ρ) + (ρ^n/n) g(ρ)
  set f1 : ℝ → ℝ := fun ρ ↦ ρ ^ (n - 1 : ℕ) * G ρ
  set f2 : ℝ → ℝ := fun ρ ↦ ρ ^ n / ↑n * g ρ
  have hn_ne : (↑n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp_deriv : ∀ ρ : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ n / ↑n) (ρ ^ (n-1:ℕ)) ρ := by
    intro ρ
    have hd := (differentiableAt_pow (𝕜 := ℝ) n (x := ρ)).div_const (↑n : ℝ)
    have hdr : deriv (fun x : ℝ ↦ x ^ n / (↑n : ℝ)) ρ = ρ ^ (n - 1) := by
      simp [hn_ne]
    rw [← hdr]; exact hd.hasDerivAt
  have hprod_deriv : ∀ ρ : ℝ, HasDerivAt (fun ρ ↦ (ρ ^ n / ↑n) * G ρ)
      (f1 ρ + f2 ρ) ρ :=
    fun ρ ↦ (hp_deriv ρ).mul (hG_deriv ρ)
  have hsum_cont : Continuous (fun ρ ↦ f1 ρ + f2 ρ) :=
    ((continuous_pow _).mul hG_cont).add (((continuous_pow n).div_const _).mul hg)
  -- FTC: (r^n/n) G(r) = ∫₀^r [f1 + f2]
  have hFTC0 : r ^ n / ↑n * G r - 0 ^ n / ↑n * G 0 =
      ∫ y in (0:ℝ)..r, (f1 y + f2 y) :=
    (integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hprod_deriv ρ)
      (hsum_cont.intervalIntegrable 0 r)).symm
  simp only [zero_pow hn.ne', zero_div, zero_mul, sub_zero] at hFTC0
  have hFTC := hFTC0
  -- Split integral
  have hf1_int : IntervalIntegrable f1 volume 0 r :=
    ((continuous_pow _).mul hG_cont).intervalIntegrable 0 r
  have hf2_int : IntervalIntegrable f2 volume 0 r :=
    (((continuous_pow n).div_const _).mul hg).intervalIntegrable 0 r
  have hsplit : ∫ y in (0:ℝ)..r, (f1 y + f2 y) =
      (∫ y in (0:ℝ)..r, f1 y) + ∫ y in (0:ℝ)..r, f2 y :=
    intervalIntegral.integral_add hf1_int hf2_int
  rw [hsplit] at hFTC
  -- Nonneg remainder
  have hf2_nn : 0 ≤ ∫ y in (0:ℝ)..r, f2 y :=
    intervalIntegral.integral_nonneg hr (fun ρ hρ ↦
      mul_nonneg (div_nonneg (pow_nonneg hρ.1 n) (Nat.cast_nonneg n)) (hg_nn ρ))
  linarith

-- Fubini swap: interval integral × set integral swap for continuous functions on compact support.
private lemma fubini_swap {F : E → ℝ} (hF : Continuous F) {r : ℝ} (hr : 0 < r) :
    ∫ w in Metric.ball (0 : E) r, ∫ t in (0:ℝ)..1, ‖w‖ * F (t • w) =
      ∫ t in (0:ℝ)..1, ∫ w in Metric.ball (0 : E) r, ‖w‖ * F (t • w) := by
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le h01]
  set B := Metric.ball (0 : E) r
  set I := Ioc (0 : ℝ) 1
  -- g : E × ℝ → ℝ, g(w, t) = ‖w‖ * F(tw)
  set g : E × ℝ → ℝ := fun p ↦ ‖p.1‖ * F (p.2 • p.1)
  have hg_cont : Continuous g :=
    (continuous_norm.comp continuous_fst).mul
      (hF.comp (continuous_snd.smul continuous_fst))
  -- Integrability on B ×ˢ I (compact superset: closedBall ×ˢ Icc)
  have hg_int : IntegrableOn g (B ×ˢ I)
      ((volume : Measure E).prod volume) :=
    (hg_cont.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : E) r).prod isCompact_Icc)).mono
      (Set.prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self) le_rfl
  -- Integrability of g ∘ swap on I ×ˢ B
  have hgs_int : IntegrableOn (g ∘ Prod.swap) (I ×ˢ B)
      ((volume : Measure ℝ).prod volume) :=
    ((hg_cont.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ r))).mono
      (Set.prod_mono Ioc_subset_Icc_self Metric.ball_subset_closedBall) le_rfl
  calc ∫ w in B, ∫ t in I, g (w, t)
      = ∫ p in B ×ˢ I, g p ∂(volume : Measure E).prod volume :=
        (setIntegral_prod g hg_int).symm
    _ = ∫ p in I ×ˢ B, (g ∘ Prod.swap) p ∂(volume : Measure ℝ).prod volume :=
        (setIntegral_prod_swap B I g).symm
    _ = ∫ t in I, ∫ w in B, (g ∘ Prod.swap) (t, w) ∂volume :=
        setIntegral_prod (g ∘ Prod.swap) hgs_int

-- Substitution: ρ * ∫₀¹ g(ρt) dt = ∫₀^ρ g(s) ds
private lemma subst_integral_mul' (g : ℝ → ℝ) (ρ : ℝ) :
    ρ * ∫ t in (0:ℝ)..1, g (ρ * t) = ∫ s in (0:ℝ)..ρ, g s := by
  have h := smul_integral_comp_mul_left g ρ (a := (0:ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h; exact h

-- Pointwise LHS: ‖ρσ‖ * ∫₀¹ F(tρσ) dt = ∫₀^ρ F(sσ) ds  (for ρ ≥ 0)
set_option maxHeartbeats 800000 in
private lemma pointwise_LHS_eq {F : E → ℝ} (σ : sphere (0 : E) 1) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖ρ • (σ : E)‖ * ∫ t in (0:ℝ)..1, F (t • (ρ • (σ : E))) =
      ∫ s in (0:ℝ)..ρ, F (s • (σ : E)) := by
  rcases eq_or_lt_of_le hρ with hρ0 | hρ_pos
  · rw [← hρ0, zero_smul, norm_zero, zero_mul, intervalIntegral.integral_same]
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hσ, mul_one]
  have hpt : ∀ t : ℝ, F (t • ρ • (σ : E)) = F ((ρ * t) • (σ : E)) :=
    fun t ↦ by rw [smul_smul, mul_comm t ρ]
  simp only [hpt]
  exact subst_integral_mul' (fun s ↦ F (s • ↑σ)) ρ

-- Polar decomposition for continuous f on a ball
set_option maxHeartbeats 6400000 in
private lemma ball_integral_eq_polar (hn : 0 < n) {f : E → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) :
    ∫ w in Metric.ball (0 : E) r, f w =
      ∫ σ : sphere (0 : E) 1,
        (∫ ρ in (0:ℝ)..r, ρ ^ (n - 1 : ℕ) * f (ρ • ↑σ))
        ∂(volume : Measure E).toSphere := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E = n from finrank_euclideanSpace_fin] at hmp
  rw [← MeasureTheory.integral_indicator measurableSet_ball]
  set g : E → ℝ := (Metric.ball (0:E) r).indicator f
  have h_sub : ∫ x : ({(0:E)}ᶜ : Set E), g x.1 ∂(μ.comap Subtype.val) = ∫ x, g x ∂μ := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  set h : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun p ↦ g (p.2.1 • (p.1 : E))
  have h_eq : (fun x : ({(0:E)}ᶜ : Set E) ↦ g x.1) = h ∘ homeomorphUnitSphereProd E := by
    ext x; simp only [Function.comp, h, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  have h_intble : Integrable h (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have hg : Integrable g μ :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r) |>.mono
          Metric.ball_subset_closedBall le_rfl)
    have hg' : IntegrableOn g {(0:E)}ᶜ μ := hg.integrableOn
    rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at hg'
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), ← h_eq]; exact hg'
  have h_prod : ∫ x : ({(0:E)}ᶜ : Set E), g x.1 ∂(μ.comap Subtype.val) =
      ∫ p, h p ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [h_eq]; exact hmp.integral_comp (Homeomorph.measurableEmbedding _) h
  rw [← h_sub, h_prod, integral_prod h h_intble]
  congr 1; ext σ
  show ∫ ρ : Ioi (0:ℝ), g ((ρ:ℝ) • ↑σ) ∂(Measure.volumeIoiPow (n-1)) =
    ∫ ρ in (0:ℝ)..r, ρ ^ (n-1:ℕ) * f (ρ • ↑σ)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const _).real_toNNReal]
  simp_rw [fun ρ : Ioi (0:ℝ) ↦ show
      (Real.toNNReal ((ρ:ℝ) ^ (n-1:ℕ))) • g ((ρ:ℝ) • ↑σ) =
        (ρ:ℝ) ^ (n-1:ℕ) * g ((ρ:ℝ) • ↑σ) from by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt ρ.2) _), smul_eq_mul]]
  rw [integral_subtype_comap measurableSet_Ioi (fun ρ : ℝ ↦ ρ ^ (n-1:ℕ) * g (ρ • ↑σ))]
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
  rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ ↦ by
    have h_norm : ‖ρ • (σ : E)‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hσ, mul_one]
    show ρ ^ (n-1:ℕ) * g (ρ • ↑σ) = (Iio r).indicator (fun ρ ↦ ρ ^ (n-1:ℕ) * f (ρ • ↑σ)) ρ
    simp only [g, indicator, mem_ball_zero_iff, h_norm, mem_Iio]
    split_ifs with hlt
    · rfl
    · simp [mul_zero]),
    setIntegral_indicator measurableSet_Iio,
    show Ioi (0:ℝ) ∩ Iio r = Ioo 0 r from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hr.le]

-- Integrability of F(z)/‖z‖^{n-1} on a ball via `integrableOn_fun_norm_addHaar`
set_option maxHeartbeats 3200000 in
private lemma integrableOn_div_norm_pow (hn : 0 < n) {F : E → ℝ} (hF : Continuous F)
    (hF_nn : ∀ z, 0 ≤ F z) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : E ↦ F z / ‖z‖ ^ (n - 1 : ℕ)) (Metric.ball (0 : E) r) volume := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have h_recip : IntegrableOn (fun z : E ↦ (1:ℝ) / ‖z‖ ^ (n - 1 : ℕ))
      (Metric.ball (0 : E) r) volume := by
    have key := (integrableOn_fun_norm_addHaar (μ := (volume : Measure E))
      (f := fun y : ℝ ↦ (1:ℝ) / y ^ (n - 1 : ℕ)) (r := r)).mpr
    simp only [finrank_euclideanSpace_fin] at key; apply key
    exact (integrableOn_const (C := (1:ℝ)) (μ := volume) (s := Ioo (0:ℝ) r)
      measure_Ioo_lt_top.ne).congr_fun
      (fun y hy ↦ by
        simp only [mem_Ioo] at hy
        show (1 : ℝ) = y ^ (n - 1 : ℕ) • ((1 : ℝ) / y ^ (n - 1 : ℕ))
        rw [smul_eq_mul, div_eq_mul_inv, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hy.1.ne')])
      measurableSet_Ioo
  obtain ⟨w, _, hmax⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ hF.continuousOn
  set C := F w
  exact (Integrable.smul C h_recip).mono'
    ((hF.measurable.div (measurable_norm.pow_const _)).aestronglyMeasurable.restrict)
    (ae_restrict_of_forall_mem measurableSet_ball (fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF_nn z) (pow_nonneg (norm_nonneg z) _))]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (hmax (Metric.ball_subset_closedBall hz))
        (pow_nonneg (norm_nonneg z) _)))

-- Polar decomposition for RHS: ∫_B F(z)/‖z‖^{n-1} = ∫_S ∫₀ʳ F(ρσ) dρ dσ
set_option maxHeartbeats 6400000 in
private lemma rhs_polar_eq (hn : 0 < n) {F : E → ℝ} (hF : Continuous F)
    (hF_nn : ∀ z, 0 ≤ F z) {r : ℝ} (hr : 0 < r)
    (h_int : IntegrableOn (fun z : E ↦ F z / ‖z‖ ^ (n - 1 : ℕ)) (Metric.ball (0 : E) r) volume) :
    ∫ z in Metric.ball (0 : E) r, F z / ‖z‖ ^ (n - 1) =
      ∫ σ : sphere (0 : E) 1,
        (∫ ρ in (0:ℝ)..r, F (ρ • ↑σ))
        ∂(volume : Measure E).toSphere := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E = n from finrank_euclideanSpace_fin] at hmp
  rw [← MeasureTheory.integral_indicator measurableSet_ball]
  set g : E → ℝ := (Metric.ball (0:E) r).indicator (fun z ↦ F z / ‖z‖ ^ (n-1))
  have h_sub : ∫ x : ({(0:E)}ᶜ : Set E), g x.1 ∂(μ.comap Subtype.val) = ∫ x, g x ∂μ := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  set h : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun p ↦ g (p.2.1 • (p.1 : E))
  have h_eq : (fun x : ({(0:E)}ᶜ : Set E) ↦ g x.1) = h ∘ homeomorphUnitSphereProd E := by
    ext x; simp only [Function.comp, h, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  have h_intble : Integrable h (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have hg : Integrable g μ := (integrable_indicator_iff measurableSet_ball).mpr h_int
    have hg' : IntegrableOn g {(0:E)}ᶜ μ := hg.integrableOn
    rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at hg'
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), ← h_eq]; exact hg'
  have h_prod : ∫ x : ({(0:E)}ᶜ : Set E), g x.1 ∂(μ.comap Subtype.val) =
      ∫ p, h p ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [h_eq]; exact hmp.integral_comp (Homeomorph.measurableEmbedding _) h
  rw [← h_sub, h_prod, integral_prod h h_intble]
  congr 1; ext σ
  show ∫ ρ : Ioi (0:ℝ), g ((ρ:ℝ) • ↑σ) ∂(Measure.volumeIoiPow (n-1)) =
    ∫ ρ in (0:ℝ)..r, F (ρ • ↑σ)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const _).real_toNNReal]
  simp_rw [fun ρ : Ioi (0:ℝ) ↦ show
      (Real.toNNReal ((ρ:ℝ) ^ (n-1:ℕ))) • g ((ρ:ℝ) • ↑σ) =
        (ρ:ℝ) ^ (n-1:ℕ) * g ((ρ:ℝ) • ↑σ) from by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt ρ.2) _), smul_eq_mul]]
  rw [integral_subtype_comap measurableSet_Ioi (fun ρ : ℝ ↦ ρ ^ (n-1:ℕ) * g (ρ • ↑σ))]
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
  conv_lhs =>
    rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ (hρ : ρ ∈ Ioi (0:ℝ)) ↦ show
        ρ ^ (n-1:ℕ) * g (ρ • ↑σ) = (Iio r).indicator (fun ρ ↦ F (ρ • ↑σ)) ρ from by
      have h_norm : ‖ρ • (σ : E)‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hσ, mul_one]
      simp only [g, indicator, mem_ball_zero_iff, h_norm, mem_Iio]
      split_ifs with hlt
      · exact mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hρ))
      · simp [mul_zero])]
  rw [setIntegral_indicator measurableSet_Iio,
    show Ioi (0:ℝ) ∩ Iio r = Ioo 0 r from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hr.le]

-- Core integral inequality: polar coordinates + Hardy.
set_option maxHeartbeats 6400000 in
private lemma core_inequality (hn : 0 < n) {F : E → ℝ} (hF : Continuous F) (hF_nn : ∀ z, 0 ≤ F z)
    {r : ℝ} (hr : 0 < r) :
    ∫ w in Metric.ball (0 : E) r, ‖w‖ * ∫ t in (0:ℝ)..1, F (t • w) ≤
      (r ^ n / ↑n) * ∫ z in Metric.ball (0 : E) r, F z / ‖z‖ ^ (n - 1) := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set μ : Measure E := volume
  -- Continuity of LHS integrand
  set fLHS : E → ℝ → ℝ := fun w t ↦ F (t • w)
  have hfLHS : Continuous (Function.uncurry fLHS) :=
    hF.comp (continuous_snd.smul continuous_fst)
  have hLHS_cont : Continuous (fun w : E ↦ ‖w‖ * ∫ t in (0:ℝ)..1, F (t • w)) :=
    continuous_norm.mul (continuous_parametric_intervalIntegral_of_continuous' hfLHS 0 1)
  -- Convert LHS to polar coordinates
  rw [ball_integral_eq_polar hn hLHS_cont hr]
  conv_lhs =>
    arg 2; ext σ
    rw [show ∫ ρ in (0:ℝ)..r, ρ ^ (n-1:ℕ) * (‖ρ • (σ:E)‖ * ∫ t in (0:ℝ)..1, F (t • (ρ • (σ:E)))) =
        ∫ ρ in (0:ℝ)..r, ρ ^ (n-1:ℕ) * ∫ s in (0:ℝ)..ρ, F (s • (σ:E)) from
      intervalIntegral.integral_congr (fun ρ hρ ↦ by
        rw [uIcc_of_le hr.le] at hρ; congr 1; exact pointwise_LHS_eq σ ρ hρ.1)]
  -- Convert RHS to polar coordinates
  rw [rhs_polar_eq hn hF hF_nn hr (integrableOn_div_norm_pow hn hF hF_nn hr)]
  -- Continuity of the per-angle function ∫₀ʳ F(ρ•σ) dρ
  set fRHS : sphere (0:E) 1 → ℝ → ℝ := fun σ ρ ↦ F (ρ • (σ:E))
  have hfRHS : Continuous (Function.uncurry fRHS) :=
    hF.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hg_cont : Continuous (fun σ : sphere (0:E) 1 ↦ ∫ ρ in (0:ℝ)..r, F (ρ • (σ:E))) :=
    continuous_parametric_intervalIntegral_of_continuous' hfRHS 0 r
  have hg_int : Integrable (fun σ : sphere (0:E) 1 ↦ ∫ ρ in (0:ℝ)..r, F (ρ • (σ:E))) μ.toSphere := by
    rw [← integrableOn_univ]
    exact hg_cont.continuousOn.integrableOn_compact (μ := μ.toSphere) isCompact_univ
  rw [show r ^ n / ↑n * ∫ σ, (∫ ρ in (0:ℝ)..r, F (ρ • ↑σ)) ∂μ.toSphere =
    ∫ σ, (r ^ n / ↑n * ∫ ρ in (0:ℝ)..r, F (ρ • ↑σ)) ∂μ.toSphere from
      (MeasureTheory.integral_const_mul _ _).symm]
  -- Apply integral_mono_of_nonneg + Hardy per angle
  apply integral_mono_of_nonneg
  · filter_upwards with σ
    apply intervalIntegral.integral_nonneg hr.le
    intro ρ hρ
    exact mul_nonneg (pow_nonneg hρ.1 _) (intervalIntegral.integral_nonneg hρ.1 (fun s _ ↦ hF_nn _))
  · exact hg_int.const_mul _
  · filter_upwards with σ
    exact hardy_integral_le hn (hF.comp (continuous_id'.smul continuous_const)) (fun s ↦ hF_nn _) hr.le

set_option maxHeartbeats 1600000 in
/-- **Local Morrey estimate** for `C¹` functions (`n ≥ 1`). -/
theorem integral_abs_sub_le_of_contDiff (hn : 0 < n) {v : E → ℝ} (hv : ContDiff ℝ 1 v) (x : E)
    {r : ℝ} (hr : 0 < r) :
    ∫ y in Metric.ball x r, |v y - v x| ≤
      (r ^ n / n) * ∫ z in Metric.ball x r, ‖fderiv ℝ v z‖ / ‖x - z‖ ^ (n - 1) := by
  set F : E → ℝ := fun z ↦ ‖fderiv ℝ v z‖
  have hF_cont : Continuous F := (hv.continuous_fderiv (by norm_num)).norm
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ norm_nonneg _
  have h_abs_cont : Continuous (fun y : E ↦ |v y - v x|) :=
    continuous_abs.comp (hv.continuous.sub continuous_const)
  have h_seg_cont : Continuous (fun y : E ↦
      ‖y - x‖ * ∫ t in (0:ℝ)..1, F (x + t • (y - x))) := by
    apply Continuous.mul (continuous_norm.comp (continuous_id.sub continuous_const))
    apply continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    exact hF_cont.comp
      (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  set F' : E → ℝ := fun z ↦ F (x + z)
  have hF'_cont : Continuous F' := hF_cont.comp (continuous_const.add continuous_id)
  have hF'_nn : ∀ z, 0 ≤ F' z := fun z ↦ hF_nn (x + z)
  have hcore := core_inequality hn hF'_cont hF'_nn hr
  calc ∫ y in Metric.ball x r, |v y - v x|
      ≤ ∫ y in Metric.ball x r,
          (‖y - x‖ * ∫ t in (0:ℝ)..1, F (x + t • (y - x))) := by
        apply setIntegral_mono_on
          (hf := integrableOn_of_continuous h_abs_cont x r)
          (hg := integrableOn_of_continuous h_seg_cont x r)
          isOpen_ball.measurableSet
        intro y _; exact abs_sub_le_integral_segment hv x y
    _ = ∫ w in Metric.ball (0 : E) r, ‖w‖ * ∫ t in (0:ℝ)..1, F' (t • w) := by
        rw [setIntegral_ball_translate x]; congr 1; ext w; simp [add_sub_cancel_left, F']
    _ ≤ (r ^ n / ↑n) * ∫ z in Metric.ball (0 : E) r, F' z / ‖z‖ ^ (n - 1) := hcore
    _ = (r ^ n / ↑n) * ∫ z in Metric.ball x r, F z / ‖x - z‖ ^ (n - 1) := by
        congr 1
        rw [setIntegral_ball_translate x (fun z ↦ F z / ‖x - z‖ ^ (n - 1))]
        congr 1; ext z; show F' z / ‖z‖ ^ (n - 1) = F (x + z) / ‖x - (x + z)‖ ^ (n - 1)
        simp only [F']
        congr 1
        have : x - (x + z) = -z := by abel
        rw [this, norm_neg]


/-- Public form of `core_inequality` (for use in `MorreyHolderEstimate`): for continuous
nonnegative `F`, `∫_{B(0,r)} ‖w‖ ∫₀¹ F(tw) dt dw ≤ (rⁿ/n) ∫_{B(0,r)} F(z)/‖z‖^{n−1} dz`. -/
theorem core_inequality_pub (hn : 0 < n) {F : E → ℝ} (hF : Continuous F) (hF_nn : ∀ z, 0 ≤ F z)
    {r : ℝ} (hr : 0 < r) :
    ∫ w in Metric.ball (0 : E) r, ‖w‖ * ∫ t in (0:ℝ)..1, F (t • w) ≤
      (r ^ n / ↑n) * ∫ z in Metric.ball (0 : E) r, F z / ‖z‖ ^ (n - 1) :=
  core_inequality hn hF hF_nn hr

/-- Public form of `integrableOn_div_norm_pow`: `F(z)/‖z‖^{n−1}` is integrable on `B(0,r)` for
continuous nonnegative `F`. -/
theorem integrableOn_div_norm_pow_pub (hn : 0 < n) {F : E → ℝ} (hF : Continuous F)
    (hF_nn : ∀ z, 0 ≤ F z) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : E ↦ F z / ‖z‖ ^ (n - 1 : ℕ)) (Metric.ball (0 : E) r) volume :=
  integrableOn_div_norm_pow hn hF hF_nn hr

end Morrey

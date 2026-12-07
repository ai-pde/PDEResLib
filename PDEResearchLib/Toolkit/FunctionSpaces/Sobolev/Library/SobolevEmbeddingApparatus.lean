import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus

/-!
# Internal apparatus of the Morrey and Lipschitz-domain embeddings

The helper chains behind the Library's Morrey theorems
(`Morrey.exists_holder_bound_Wkp_euclidean`, `Morrey.exists_continuous_representative_of_test_approx`)
and the embedding `W^{1,p}(Ω) ↪ L^q(Ω)` on bounded Lipschitz domains
(`Sobolev.exists_eLpNorm_le_enorm_W1p_of_hasLipschitzBoundary`), all in
`Library.FunctionSpaces.SobolevEmbeddings`:

* Morrey's `C¹` core on `EuclideanSpace ℝ (Fin n)` (segment estimate, polar coordinates on balls,
  the potential estimate, Hölder and sup bounds) and its transfer to `W^{1,p}(Fin d → ℝ)`;
* Lipschitz-chart geometry (cones in charts, the finite cone cover of a bounded Lipschitz
  domain), the cone condition, cone averages, and the `W^{1,p}` segment translation estimate.

Adapted from the reference snapshot (sources cited per declaration).
-/

namespace Library

/-! ## L27: Internal apparatus of the Morrey and Lipschitz-domain Sobolev embeddings (L21) -/

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Morrey

/-! ### Morrey's estimates: the `C¹` core on `EuclideanSpace ℝ (Fin n)` and the transfer to
`W^{1,p}(ℝᵈ)`

Adapted from the reference snapshot `PDE/Inequalities/MorreyLocalEstimate.lean`,
`MorreyInequalityCc.lean`, `MorreyHolderEstimate.lean`, `MorreyInequalityWkp.lean` and
`MorreyLocalEstimateWkp.lean` (sources cited per declaration). -/

section MorreyCore
open Metric intervalIntegral

section Euclid
variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 400000 in
/-- **Segment fundamental theorem of calculus**: `|v(y) − v(x)| ≤ |y − x| ∫₀¹ ‖Dv(x + t(y−x))‖ dt`.
Reference: `Morrey.abs_sub_le_integral_segment` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: the segment form of the fundamental theorem of calculus is the pointwise input of every potential estimate (Morrey, Poincaré on convex sets). -/
theorem abs_sub_le_integral_segment {v : E → ℝ} (hv : ContDiff ℝ 1 v) (x y : E) :
    |v y - v x| ≤ ‖y - x‖ * ∫ t in (0:ℝ)..1, ‖fderiv ℝ v (x + t • (y - x))‖ := by
  set d := y - x with hd
  set φ : ℝ → E := fun t => x + t • d with hφ_def
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id'.smul continuous_const)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ d t := fun t =>
    (hasDerivAt_iff_hasFDerivAt.mpr
      (ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt).const_add x
  have hdiff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hg_deriv : ∀ t : ℝ, HasDerivAt (v ∘ φ) (fderiv ℝ v (φ t) d) t :=
    fun t => (hdiff (φ t)).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
  have hcont_fderiv : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  have hg'_cont : Continuous (fun t => fderiv ℝ v (φ t) d) :=
    (hcont_fderiv.comp hφ_cont).clm_apply continuous_const
  have hFTC : ∫ t in (0:ℝ)..1, fderiv ℝ v (φ t) d = (v ∘ φ) 1 - (v ∘ φ) 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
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

/-- **Hardy inequality** (integration by parts):
`∫₀ʳ ρ^{n-1} (∫₀ˢ g) dρ ≤ (rⁿ/n) ∫₀ʳ g`.
Reference: `Morrey.hardy_integral_le` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: the one-dimensional Hardy-type integration by parts used for the radial part of polar-coordinate estimates. -/
theorem hardy_integral_le (hn : 0 < n) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nn : ∀ s, 0 ≤ g s) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ρ in (0:ℝ)..r, ρ ^ (n - 1 : ℕ) * ∫ s in (0:ℝ)..ρ, g s ≤
      (r ^ n / ↑n) * ∫ s in (0:ℝ)..r, g s := by
  set G : ℝ → ℝ := fun ρ => ∫ s in (0:ℝ)..ρ, g s
  have hG_deriv : ∀ ρ : ℝ, HasDerivAt G (g ρ) ρ := fun ρ =>
    integral_hasDerivAt_right (hg.intervalIntegrable 0 ρ)
      (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr (fun x => (hG_deriv x).continuousAt)
  -- Product derivative: d/dρ [(ρ^n/n) G(ρ)] = ρ^{n-1} G(ρ) + (ρ^n/n) g(ρ)
  set f1 : ℝ → ℝ := fun ρ => ρ ^ (n - 1 : ℕ) * G ρ
  set f2 : ℝ → ℝ := fun ρ => ρ ^ n / ↑n * g ρ
  have hn_ne : (↑n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp_deriv : ∀ ρ : ℝ, HasDerivAt (fun x : ℝ => x ^ n / ↑n) (ρ ^ (n-1:ℕ)) ρ := by
    intro ρ
    have hd := (differentiableAt_pow (𝕜 := ℝ) n (x := ρ)).div_const (↑n : ℝ)
    have hdr : deriv (fun x : ℝ => x ^ n / (↑n : ℝ)) ρ = ρ ^ (n - 1) := by
      simp [hn_ne]
    rw [← hdr]; exact hd.hasDerivAt
  have hprod_deriv : ∀ ρ : ℝ, HasDerivAt (fun ρ => (ρ ^ n / ↑n) * G ρ)
      (f1 ρ + f2 ρ) ρ :=
    fun ρ => (hp_deriv ρ).mul (hG_deriv ρ)
  have hsum_cont : Continuous (fun ρ => f1 ρ + f2 ρ) :=
    ((continuous_pow _).mul hG_cont).add (((continuous_pow n).div_const _).mul hg)
  -- FTC: (r^n/n) G(r) = ∫₀^r [f1 + f2]
  have hFTC0 : r ^ n / ↑n * G r - 0 ^ n / ↑n * G 0 =
      ∫ y in (0:ℝ)..r, (f1 y + f2 y) :=
    (integral_eq_sub_of_hasDerivAt (fun ρ _ => hprod_deriv ρ)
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
    intervalIntegral.integral_nonneg hr (fun ρ hρ =>
      mul_nonneg (div_nonneg (pow_nonneg hρ.1 n) (Nat.cast_nonneg n)) (hg_nn ρ))
  linarith

/-- Substitution: `ρ ∫₀¹ g(ρt) dt = ∫₀^ρ g(s) ds`.
Reference: `Morrey.subst_integral_mul'` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: the linear change of variables on `[0, ρ]` used in radial integrals. -/
theorem subst_integral_mul' (g : ℝ → ℝ) (ρ : ℝ) :
    ρ * ∫ t in (0:ℝ)..1, g (ρ * t) = ∫ s in (0:ℝ)..ρ, g s := by
  have h := smul_integral_comp_mul_left g ρ (a := (0:ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h; exact h

set_option maxHeartbeats 800000 in
/-- Radial form of the segment integral: `‖ρσ‖ ∫₀¹ F(tρσ) dt = ∫₀^ρ F(sσ) ds` for `ρ ≥ 0`.
Reference: `Morrey.pointwise_LHS_eq` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: the radial reparametrization of segment integrals in polar coordinates. -/
theorem pointwise_LHS_eq {F : E → ℝ} (σ : sphere (0 : E) 1) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖ρ • (σ : E)‖ * ∫ t in (0:ℝ)..1, F (t • (ρ • (σ : E))) =
      ∫ s in (0:ℝ)..ρ, F (s • (σ : E)) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hσ, mul_one]
  simp_rw [show ∀ t : ℝ, F (t • ρ • (σ : E)) = F ((ρ * t) • (σ : E)) from
    fun t => by congr 1; rw [smul_smul]; ring_nf]
  exact subst_integral_mul' (fun s => F (s • ↑σ)) ρ

set_option maxHeartbeats 6400000 in
/-- Polar decomposition of `∫_{B(0,r)} f` for continuous `f`.
Reference: `Morrey.ball_integral_eq_polar` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: polar coordinates on Euclidean balls for continuous integrands, the basic tool of kernel estimates. -/
theorem ball_integral_eq_polar (hn : 0 < n) {f : E → ℝ} (hf : Continuous f)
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
  set h : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun p => g (p.2.1 • (p.1 : E))
  have h_eq : (fun x : ({(0:E)}ᶜ : Set E) => g x.1) = h ∘ homeomorphUnitSphereProd E := by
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
  simp_rw [fun ρ : Ioi (0:ℝ) => show
      (Real.toNNReal ((ρ:ℝ) ^ (n-1:ℕ))) • g ((ρ:ℝ) • ↑σ) =
        (ρ:ℝ) ^ (n-1:ℕ) * g ((ρ:ℝ) • ↑σ) from by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt ρ.2) _), smul_eq_mul]]
  rw [integral_subtype_comap measurableSet_Ioi (fun ρ : ℝ => ρ ^ (n-1:ℕ) * g (ρ • ↑σ))]
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
  rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => by
    have h_norm : ‖ρ • (σ : E)‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hσ, mul_one]
    show ρ ^ (n-1:ℕ) * g (ρ • ↑σ) = (Iio r).indicator (fun ρ => ρ ^ (n-1:ℕ) * f (ρ • ↑σ)) ρ
    simp only [g, indicator, mem_ball_zero_iff, h_norm, mem_Iio]
    split_ifs with hlt
    · rfl
    · simp [mul_zero]),
    setIntegral_indicator measurableSet_Iio,
    show Ioi (0:ℝ) ∩ Iio r = Ioo 0 r from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hr.le]

set_option maxHeartbeats 3200000 in
/-- Integrability of `F(z)/‖z‖^{n−1}` on `B(0,r)` for continuous `F ≥ 0`
(via `integrableOn_fun_norm_addHaar`).
Reference: `Morrey.integrableOn_div_norm_pow` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: integrability of the Morrey/Riesz kernel `|z|^{1−n}` against continuous weights. -/
theorem integrableOn_div_norm_pow (hn : 0 < n) {F : E → ℝ} (hF : Continuous F)
    (hF_nn : ∀ z, 0 ≤ F z) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : E => F z / ‖z‖ ^ (n - 1 : ℕ)) (Metric.ball (0 : E) r) volume := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have h_recip : IntegrableOn (fun z : E => (1:ℝ) / ‖z‖ ^ (n - 1 : ℕ))
      (Metric.ball (0 : E) r) volume := by
    have key := (integrableOn_fun_norm_addHaar (μ := (volume : Measure E))
      (f := fun y : ℝ => (1:ℝ) / y ^ (n - 1 : ℕ)) (r := r)).mpr
    simp only [finrank_euclideanSpace_fin] at key; apply key
    exact (integrableOn_const (C := (1:ℝ)) (μ := volume) (s := Ioo (0:ℝ) r)
      measure_Ioo_lt_top.ne).congr_fun
      (fun y hy => by
        simp only [mem_Ioo] at hy
        show (1 : ℝ) = y ^ (n - 1 : ℕ) • ((1 : ℝ) / y ^ (n - 1 : ℕ))
        rw [smul_eq_mul, div_eq_mul_inv, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hy.1.ne')])
      measurableSet_Ioo
  obtain ⟨w, _, hmax⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ hF.continuousOn
  set C := F w
  exact (Integrable.smul C h_recip).mono'
    ((hF.measurable.div (measurable_norm.pow_const _)).aestronglyMeasurable.restrict)
    (ae_restrict_of_forall_mem measurableSet_ball (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF_nn z) (pow_nonneg (norm_nonneg z) _))]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (hmax (Metric.ball_subset_closedBall hz))
        (pow_nonneg (norm_nonneg z) _)))

set_option maxHeartbeats 6400000 in
/-- Polar decomposition `∫_{B(0,r)} F(z)/‖z‖^{n−1} = ∫_S ∫₀ʳ F(ρσ) dρ dσ`.
Reference: `Morrey.rhs_polar_eq` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: polar coordinates for the Riesz-kernel integral `∫_B F(z)/|z|^{n−1}`. -/
theorem rhs_polar_eq (hn : 0 < n) {F : E → ℝ} (hF : Continuous F)
    (hF_nn : ∀ z, 0 ≤ F z) {r : ℝ} (hr : 0 < r)
    (h_int : IntegrableOn (fun z : E => F z / ‖z‖ ^ (n - 1 : ℕ)) (Metric.ball (0 : E) r) volume) :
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
  set g : E → ℝ := (Metric.ball (0:E) r).indicator (fun z => F z / ‖z‖ ^ (n-1))
  have h_sub : ∫ x : ({(0:E)}ᶜ : Set E), g x.1 ∂(μ.comap Subtype.val) = ∫ x, g x ∂μ := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  set h : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun p => g (p.2.1 • (p.1 : E))
  have h_eq : (fun x : ({(0:E)}ᶜ : Set E) => g x.1) = h ∘ homeomorphUnitSphereProd E := by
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
  simp_rw [fun ρ : Ioi (0:ℝ) => show
      (Real.toNNReal ((ρ:ℝ) ^ (n-1:ℕ))) • g ((ρ:ℝ) • ↑σ) =
        (ρ:ℝ) ^ (n-1:ℕ) * g ((ρ:ℝ) • ↑σ) from by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt ρ.2) _), smul_eq_mul]]
  rw [integral_subtype_comap measurableSet_Ioi (fun ρ : ℝ => ρ ^ (n-1:ℕ) * g (ρ • ↑σ))]
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
  conv_lhs =>
    rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ (hρ : ρ ∈ Ioi (0:ℝ)) => show
        ρ ^ (n-1:ℕ) * g (ρ • ↑σ) = (Iio r).indicator (fun ρ => F (ρ • ↑σ)) ρ from by
      have h_norm : ‖ρ • (σ : E)‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hσ, mul_one]
      simp only [g, indicator, mem_ball_zero_iff, h_norm, mem_Iio]
      split_ifs with hlt
      · exact mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hρ))
      · simp [mul_zero])]
  rw [setIntegral_indicator measurableSet_Iio,
    show Ioi (0:ℝ) ∩ Iio r = Ioo 0 r from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hr.le]

set_option maxHeartbeats 6400000 in
/-- **Core potential inequality** (polar coordinates and Hardy): for continuous `F ≥ 0`,
`∫_{B(0,r)} ‖w‖ ∫₀¹ F(tw) dt dw ≤ (rⁿ/n) ∫_{B(0,r)} F(z)/‖z‖^{n−1} dz`.
Reference: `Morrey.core_inequality` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: the centred potential estimate behind Morrey and Poincaré inequalities on balls. -/
theorem core_inequality (hn : 0 < n) {F : E → ℝ} (hF : Continuous F) (hF_nn : ∀ z, 0 ≤ F z)
    {r : ℝ} (hr : 0 < r) :
    ∫ w in Metric.ball (0 : E) r, ‖w‖ * ∫ t in (0:ℝ)..1, F (t • w) ≤
      (r ^ n / ↑n) * ∫ z in Metric.ball (0 : E) r, F z / ‖z‖ ^ (n - 1) := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set μ : Measure E := volume
  -- Continuity of LHS integrand
  set fLHS : E → ℝ → ℝ := fun w t => F (t • w)
  have hfLHS : Continuous (Function.uncurry fLHS) :=
    hF.comp (continuous_snd.smul continuous_fst)
  have hLHS_cont : Continuous (fun w : E => ‖w‖ * ∫ t in (0:ℝ)..1, F (t • w)) :=
    continuous_norm.mul (continuous_parametric_intervalIntegral_of_continuous' hfLHS 0 1)
  -- Convert LHS to polar coordinates
  rw [ball_integral_eq_polar hn hLHS_cont hr]
  conv_lhs =>
    arg 2; ext σ
    rw [show ∫ ρ in (0:ℝ)..r, ρ ^ (n-1:ℕ) * (‖ρ • (σ:E)‖ * ∫ t in (0:ℝ)..1, F (t • (ρ • (σ:E)))) =
        ∫ ρ in (0:ℝ)..r, ρ ^ (n-1:ℕ) * ∫ s in (0:ℝ)..ρ, F (s • (σ:E)) from
      intervalIntegral.integral_congr (fun ρ hρ => by
        rw [uIcc_of_le hr.le] at hρ; congr 1; exact pointwise_LHS_eq σ ρ hρ.1)]
  -- Convert RHS to polar coordinates
  rw [rhs_polar_eq hn hF hF_nn hr (integrableOn_div_norm_pow hn hF hF_nn hr)]
  -- Continuity of the per-angle function ∫₀ʳ F(ρ•σ) dρ
  set fRHS : sphere (0:E) 1 → ℝ → ℝ := fun σ ρ => F (ρ • (σ:E))
  have hfRHS : Continuous (Function.uncurry fRHS) :=
    hF.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hg_cont : Continuous (fun σ : sphere (0:E) 1 => ∫ ρ in (0:ℝ)..r, F (ρ • (σ:E))) :=
    continuous_parametric_intervalIntegral_of_continuous' hfRHS 0 r
  have hg_int : Integrable (fun σ : sphere (0:E) 1 => ∫ ρ in (0:ℝ)..r, F (ρ • (σ:E))) μ.toSphere := by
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
    exact mul_nonneg (pow_nonneg hρ.1 _) (intervalIntegral.integral_nonneg hρ.1 (fun s _ => hF_nn _))
  · exact hg_int.const_mul _
  · filter_upwards with σ
    exact hardy_integral_le hn (hF.comp (continuous_id'.smul continuous_const)) (fun s => hF_nn _) hr.le


/-- [tbnode: ref:8a65c1ea3835cc98f18ab0d1] Ball translation for set integrals (Haar measure is translation-invariant).
Reference: `Morrey.setIntegral_ball_translate` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: translation invariance of ball integrals, used whenever estimates are recentred. -/
theorem setIntegral_ball_translate (x : E) {r : ℝ} (f : E → ℝ) :
    ∫ y in Metric.ball x r, f y = ∫ w in Metric.ball (0 : E) r, f (x + w) := by
  conv_rhs =>
    rw [← show (x + ·) ⁻¹' Metric.ball x r = Metric.ball (0 : E) r from
      by ext w; simp [Metric.mem_ball]]
  exact (MeasurePreserving.setIntegral_preimage_emb (measurePreserving_add_left volume x)
    (measurableEmbedding_addLeft x) f (Metric.ball x r)).symm

/-- A continuous function is integrable on a ball (via the compact closure).
Reference: `Morrey.integrableOn_ball_of_continuous` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: integrability of continuous functions on balls, used throughout the Morrey estimates. -/
theorem integrableOn_ball_of_continuous {f : E → ℝ} (hf : Continuous f) (c : E) (r : ℝ) :
    IntegrableOn f (Metric.ball c r) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall c r) |>.mono
    Metric.ball_subset_closedBall le_rfl

set_option maxHeartbeats 1600000 in
/-- [tbnode: ref:67fb54cee61d259f44ca4e1c] **Local Morrey estimate** for `C¹` functions:
for `n ≥ 1`, `v ∈ C¹(ℝⁿ)` (Euclidean), `x ∈ ℝⁿ` and `r > 0`,
`∫_{B(x,r)} |v(y) − v(x)| dy ≤ (rⁿ/n) ∫_{B(x,r)} ‖Dv(z)‖ / |x − z|^{n−1} dz`.
Reference: `Morrey.integral_abs_sub_le_of_contDiff` (`PDE/Inequalities/MorreyLocalEstimate.lean`).
Reuse rationale: the centred local Morrey estimate, the input of the sup bound `exists_sup_bound`. -/
theorem integral_abs_sub_le_of_contDiff (hn : 0 < n) {v : E → ℝ} (hv : ContDiff ℝ 1 v) (x : E)
    {r : ℝ} (hr : 0 < r) :
    ∫ y in Metric.ball x r, |v y - v x| ≤
      (r ^ n / n) * ∫ z in Metric.ball x r, ‖fderiv ℝ v z‖ / ‖x - z‖ ^ (n - 1) := by
  set F : E → ℝ := fun z => ‖fderiv ℝ v z‖
  have hF_cont : Continuous F := (hv.continuous_fderiv (by norm_num)).norm
  have hF_nn : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have h_abs_cont : Continuous (fun y : E => |v y - v x|) :=
    continuous_abs.comp (hv.continuous.sub continuous_const)
  have h_seg_cont : Continuous (fun y : E =>
      ‖y - x‖ * ∫ t in (0:ℝ)..1, F (x + t • (y - x))) := by
    apply Continuous.mul (continuous_norm.comp (continuous_id.sub continuous_const))
    apply continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    exact hF_cont.comp
      (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  set F' : E → ℝ := fun z => F (x + z)
  have hF'_cont : Continuous F' := hF_cont.comp (continuous_const.add continuous_id)
  have hF'_nn : ∀ z, 0 ≤ F' z := fun z => hF_nn (x + z)
  have hcore := core_inequality hn hF'_cont hF'_nn hr
  calc ∫ y in Metric.ball x r, |v y - v x|
      ≤ ∫ y in Metric.ball x r,
          (‖y - x‖ * ∫ t in (0:ℝ)..1, F (x + t • (y - x))) := by
        apply setIntegral_mono_on
          (hf := integrableOn_ball_of_continuous h_abs_cont x r)
          (hg := integrableOn_ball_of_continuous h_seg_cont x r)
          isOpen_ball.measurableSet
        intro y _; exact abs_sub_le_integral_segment hv x y
    _ = ∫ w in Metric.ball (0 : E) r, ‖w‖ * ∫ t in (0:ℝ)..1, F' (t • w) := by
        rw [setIntegral_ball_translate x]; congr 1; ext w; simp [add_sub_cancel_left, F']
    _ ≤ (r ^ n / ↑n) * ∫ z in Metric.ball (0 : E) r, F' z / ‖z‖ ^ (n - 1) := hcore
    _ = (r ^ n / ↑n) * ∫ z in Metric.ball x r, F z / ‖x - z‖ ^ (n - 1) := by
        congr 1
        rw [setIntegral_ball_translate x (fun z => F z / ‖x - z‖ ^ (n - 1))]
        congr 1; ext z; show F' z / ‖z‖ ^ (n - 1) = F (x + z) / ‖x - (x + z)‖ ^ (n - 1)
        simp only [F']
        congr 1
        have : x - (x + z) = -z := by abel
        rw [this, norm_neg]
/-- [tbnode: ref:690ef20bde24eb0853c8ce10] `integrableOn_norm_rpow_neg_ball`.
Reference: `Morrey.integrableOn_norm_rpow_neg_ball` (`PDE/Inequalities/MorreyInequalityCc.lean`).
Reuse rationale: integrability of `|z|^{−a}` (`a < n`) on the unit ball, the weight of Hölder steps in Morrey estimates. -/
theorem integrableOn_norm_rpow_neg_ball (hn : 0 < n) {a : ℝ} (ha : a < n) :
    IntegrableOn (fun z : E => ‖z‖ ^ (-a)) (ball (0 : E) 1) := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y => y ^ (-a))]
  have hrank : Module.finrank ℝ E = n := by simp
  rw [hrank]
  have h1 : IntegrableOn (fun y : ℝ => y ^ (((n : ℝ) - 1) - a)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy.1, Nat.cast_sub hn, Nat.cast_one]
  ring_nf

/-- The unit ball has positive finite volume.
Reference: `Morrey.volume_ball_pos_lt_top` (`PDE/Inequalities/MorreyInequalityCc.lean`).
Reuse rationale: positivity/finiteness of the unit-ball volume, the normalisation of ball averages. -/
theorem volume_ball_pos_lt_top (hn : 0 < n) :
    0 < (volume (ball (0 : E) 1)).toReal := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne

/-- [tbnode: ref:1dc6558667421b48972a1f6d] `p > n` makes `(n−1) p' < n` for the conjugate exponent `p' = p/(p−1)`.
Reference: `Morrey.conj_bound` (`PDE/Inequalities/MorreyInequalityCc.lean`).
Reuse rationale: the exponent inequality `(n−1)p' < n ⟺ p > n` that makes the Morrey kernel `L^{p'}`. -/
theorem conj_bound (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ((n : ℝ) - 1) * p.conjExponent < n := by
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp1' : 0 < p - 1 := by linarith
  rw [Real.conjExponent, ← mul_div_assoc, div_lt_iff₀ hp1']
  nlinarith


/-! ### A continuous cutoff decreasing to the indicator of a closed ball -/


/-! ### Translation of set integrals over balls
Reference: `Morrey.setIntegral_ball_translate'` (`PDE/Inequalities/MorreyHolderEstimate.lean`).
Reuse rationale: translation of ball integrals to an arbitrary centre. -/

/-! ### The local Morrey estimate at an arbitrary point of the ball -/


/-! ### Morrey's Hölder estimate for `C¹` functions -/



/-- **Morrey's `L^∞` bound for `C¹_c` functions, pointwise form**: for `p > n ≥ 1` there is
`C = C(n,p)` with `|u(x)| ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p})` for all `u ∈ C¹_c(ℝⁿ)` and all `x`.
Reference: `Morrey.exists_sup_bound` (`PDE/Inequalities/MorreyInequalityCc.lean`).
Reuse rationale: Morrey's sup bound for `C¹_c` functions, the source of the continuous representative of `W^{1,p}`, `p > n`. -/
theorem exists_sup_bound (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → ∀ x : E,
      |u x| ≤ C * ((∫ y, |u y| ^ p) ^ (1 / p) + (∫ y, ‖fderiv ℝ u y‖ ^ p) ^ (1 / p)) := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := by linarith
  set q : ℝ := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  set a : ℝ := ((n : ℝ) - 1) * q with ha
  have ha_lt : a < n := conj_bound hn hp
  have ha0 : 0 ≤ a := mul_nonneg (by simp [Nat.one_le_cast.mpr hn]) hq0.le
  -- the weight constant
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal with hω
  have hω_pos : 0 < ω := volume_ball_pos_lt_top hn
  set K : ℝ := (∫ z in ball (0 : E) 1, ‖z‖ ^ (-a)) ^ (1 / q) with hK
  have hK_nonneg : 0 ≤ K := Real.rpow_nonneg (integral_nonneg fun z => by positivity) _
  set C : ℝ := ω⁻¹ * max ((1 / n) * K) (ω ^ (1 / q)) + 1 with hC
  have hC_pos : 0 < C := by
    have : 0 ≤ ω⁻¹ * max ((1 / n) * K) (ω ^ (1 / q)) :=
      mul_nonneg (inv_nonneg.mpr hω_pos.le) (le_max_of_le_right (Real.rpow_nonneg hω_pos.le _))
    linarith
  refine ⟨C, hC_pos, fun u hu huc x => ?_⟩
  set B : Set E := ball x 1 with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hvolB : (volume B).toReal = ω := by rw [hB, Measure.addHaar_ball_center]
  haveI : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- integrability facts
  have hu_cont : Continuous u := hu.continuous
  have hDu_cont : Continuous fun z => ‖fderiv ℝ u z‖ := (hu.continuous_fderiv one_ne_zero).norm
  have hDu_cs : HasCompactSupport fun z => ‖fderiv ℝ u z‖ := (huc.fderiv (𝕜 := ℝ)).norm
  have hu_Lp : MemLp u (ENNReal.ofReal p) volume := hu_cont.memLp_of_hasCompactSupport huc
  have hDu_Lp : MemLp (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume :=
    hDu_cont.memLp_of_hasCompactSupport hDu_cs
  have hu_p_int : Integrable (fun y => |u y| ^ p) volume := by
    have := hu_Lp.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using this
  have hDu_p_int : Integrable (fun y => ‖fderiv ℝ u y‖ ^ p) volume := by
    have := hDu_Lp.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le] using this
  -- the two `L^p` norms
  set Np : ℝ := (∫ y, |u y| ^ p) ^ (1 / p) with hNp
  set Dp : ℝ := (∫ y, ‖fderiv ℝ u y‖ ^ p) ^ (1 / p) with hDp
  have hNp_nonneg : 0 ≤ Np := Real.rpow_nonneg (integral_nonneg fun y => by positivity) _
  have hDp_nonneg : 0 ≤ Dp := Real.rpow_nonneg (integral_nonneg fun y => by positivity) _
  -- Step A: `ω |u x| ≤ ∫_B |u y - u x| + ∫_B |u y|`
  have hint_ball : ∀ g : E → ℝ, Continuous g → IntegrableOn g B := fun g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall
  have hA : ω * |u x| ≤ (∫ y in B, |u y - u x|) + ∫ y in B, |u y| := by
    have h1 : ω * |u x| = ∫ _y in B, |u x| := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvolB]
    rw [h1, ← MeasureTheory.integral_add]
    · refine setIntegral_mono_on ?_ ?_ hBm fun y _ => ?_
      · exact (integrableOn_const measure_ball_lt_top.ne)
      · exact (hint_ball _ (hu_cont.sub continuous_const).abs).add (hint_ball _ hu_cont.abs)
      · have := abs_sub_abs_le_abs_sub (u x) (u y)
        rw [abs_sub_comm (u y) (u x)]; linarith
    · exact hint_ball _ (hu_cont.sub continuous_const).abs
    · exact hint_ball _ hu_cont.abs
  -- Step B: Hölder for `∫_B |u|`
  have hB2 : ∫ y in B, |u y| ≤ ω ^ (1 / q) * Np := by
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) hpq
      (Eventually.of_forall fun y => abs_nonneg (u y)) (Eventually.of_forall fun _ => zero_le_one)
      (hu_Lp.norm.mono_measure Measure.restrict_le_self) (memLp_const (1 : ℝ))
    simp only [mul_one, Real.one_rpow] at hH
    have h1int : ∫ _y in B, (1 : ℝ) = ω := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hvolB]
    rw [h1int] at hH
    refine hH.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hω_pos.le _)
    refine Real.rpow_le_rpow (integral_nonneg fun y => by positivity) ?_ (by positivity)
    exact setIntegral_le_integral hu_p_int (Eventually.of_forall fun y => by positivity)
  -- Step C: local Morrey + Hölder for `∫_B |u y - u x|`
  have hB1 : ∫ y in B, |u y - u x| ≤ (1 / n) * K * Dp := by
    have hM := integral_abs_sub_le_of_contDiff hn hu x one_pos
    rw [one_pow, show ((1 : ℝ) / n) = (1 / n : ℝ) from rfl] at hM
    refine hM.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- rewrite the weight as an rpow
    have hweight : ∀ z : E, ‖fderiv ℝ u z‖ / ‖x - z‖ ^ (n - 1)
        = ‖fderiv ℝ u z‖ * ‖x - z‖ ^ (-((n : ℝ) - 1)) := by
      intro z
      rw [div_eq_mul_inv, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_neg (norm_nonneg _)]
    simp_rw [hweight]
    -- the weight is in `L^q(B)`
    have hw_meas : AEStronglyMeasurable (fun z : E => ‖x - z‖ ^ (-((n : ℝ) - 1))) (volume.restrict B) :=
      (Measurable.aestronglyMeasurable (by fun_prop))
    have hpre : (fun z : E => z - x) ⁻¹' ball (0 : E) 1 = B := by
      ext z; simp [hB, mem_ball, dist_eq_norm]
    have hmp : MeasurePreserving (fun z : E => z - x) volume volume :=
      measurePreserving_sub_right volume x
    have hemb : MeasurableEmbedding (fun z : E => z - x) :=
      (MeasurableEquiv.subRight x).measurableEmbedding
    have hw_int : IntegrableOn (fun z : E => ‖x - z‖ ^ (-a)) B := by
      have := (hmp.integrableOn_comp_preimage hemb (f := fun w : E => ‖w‖ ^ (-a))
        (s := ball (0 : E) 1)).mpr (integrableOn_norm_rpow_neg_ball hn ha_lt)
      rw [hpre] at this
      refine this.congr_fun (fun z _ => ?_) hBm
      simp only [Function.comp, norm_sub_rev]
    have hw_Lq : MemLp (fun z : E => ‖x - z‖ ^ (-((n : ℝ) - 1))) (ENNReal.ofReal q) (volume.restrict B) := by
      rw [← integrable_norm_rpow_iff hw_meas (by simpa using hq0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le]
      refine hw_int.congr_fun (fun z _ => ?_) hBm
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ha]
      ring_nf
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) hpq
      (Eventually.of_forall fun z => norm_nonneg (fderiv ℝ u z))
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (hDu_Lp.mono_measure Measure.restrict_le_self) hw_Lq
    refine hH.trans ?_
    -- identify the weight integral with `K`
    have hKeq : (∫ z in B, (‖x - z‖ ^ (-((n : ℝ) - 1))) ^ q) ^ (1 / q) = K := by
      rw [hK]
      congr 1
      have h1 : ∀ z : E, (‖x - z‖ ^ (-((n : ℝ) - 1))) ^ q = ‖z - x‖ ^ (-a) := by
        intro z
        rw [← Real.rpow_mul (norm_nonneg _), ha, norm_sub_rev]; ring_nf
      simp_rw [h1]
      have := hmp.setIntegral_preimage_emb hemb (fun w : E => ‖w‖ ^ (-a)) (ball (0 : E) 1)
      rw [hpre] at this
      exact this
    rw [hKeq, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK_nonneg
    refine Real.rpow_le_rpow (integral_nonneg fun z => by positivity) ?_ (by positivity)
    exact setIntegral_le_integral hDu_p_int (Eventually.of_forall fun z => by positivity)
  -- combine
  have hmax1 : (1 / n) * K ≤ max ((1 / n) * K) (ω ^ (1 / q)) := le_max_left _ _
  have hmax2 : ω ^ (1 / q) ≤ max ((1 / n) * K) (ω ^ (1 / q)) := le_max_right _ _
  have hM_nonneg : 0 ≤ max ((1 / n) * K) (ω ^ (1 / q)) := le_trans (by positivity) hmax1
  have key : ω * |u x| ≤ max ((1 / n) * K) (ω ^ (1 / q)) * (Np + Dp) := by
    calc ω * |u x| ≤ (∫ y in B, |u y - u x|) + ∫ y in B, |u y| := hA
      _ ≤ (1 / n) * K * Dp + ω ^ (1 / q) * Np := add_le_add hB1 hB2
      _ ≤ max ((1 / n) * K) (ω ^ (1 / q)) * Dp + max ((1 / n) * K) (ω ^ (1 / q)) * Np :=
          add_le_add (mul_le_mul_of_nonneg_right hmax1 hDp_nonneg)
            (mul_le_mul_of_nonneg_right hmax2 hNp_nonneg)
      _ = max ((1 / n) * K) (ω ^ (1 / q)) * (Np + Dp) := by ring
  have hfinal : |u x| ≤ ω⁻¹ * max ((1 / n) * K) (ω ^ (1 / q)) * (Np + Dp) := by
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hω_pos, mul_comm]
    exact key
  refine hfinal.trans ?_
  rw [hC]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith


end Euclid

section Transfer

variable {d : ℕ+}

/-- The identification `ℝᵈ ≃ EuclideanSpace ℝ (Fin d)` (as a continuous linear equivalence,
`⇑L = WithLp.ofLp`).
Reference: `Morrey.eucl` (`PDE/Inequalities/MorreyInequalityWkp.lean`).
Reuse rationale: the coordinate identification between `EuclideanSpace` (where the Morrey estimates live) and the Library's `Fin d → ℝ`. -/
noncomputable abbrev eucl (d : ℕ+) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- The Euclidean operator norm of `D(φ ∘ L)` is at most the sum of the partial derivatives.
Reference: `Morrey.norm_fderiv_comp_eucl_le` (`PDE/Inequalities/MorreyInequalityWkp.lean`).
Reuse rationale: transfers Euclidean gradient norms to the Library's partial derivatives. -/
theorem norm_fderiv_comp_eucl_le (φ : (Fin d → ℝ) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (φ ∘ eucl d) z‖ ≤ ∑ i, |fderiv ℝ φ (eucl d z) (Pi.single i 1)| := by
  rw [(eucl d).comp_right_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun w => ?_
  rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
  set y := eucl d z
  have hexp : fderiv ℝ φ y ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w)
      = ∑ i, ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i *
          fderiv ℝ φ y (Pi.single i 1) := by
    conv_lhs => rw [show ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w)
      = ∑ i : Fin d, ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i • Pi.single i (1 : ℝ)
      from by ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hexp]
  calc |∑ i, ((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i * fderiv ℝ φ y (Pi.single i 1)|
      ≤ ∑ i, |((eucl d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) w) i * fderiv ℝ φ y (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |fderiv ℝ φ y (Pi.single i 1)| * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := PiLp.norm_apply_le w i
        simpa [Real.norm_eq_abs] using this
    _ = (∑ i, |fderiv ℝ φ y (Pi.single i 1)|) * ‖w‖ := by rw [Finset.sum_mul]

/-- [tbnode: ref:f20cc9747eaa1cdbdda064ed] `Morrey.exists_sup_bound` with the `L^p` norms written as `eLpNorm`s.
Reference: `Morrey.exists_sup_bound_eLpNorm` (`PDE/Inequalities/MorreyInequalityWkp.lean`).
Reuse rationale: the sup bound in `eLpNorm` form. -/
theorem exists_sup_bound_eLpNorm {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      ∀ x, |u x| ≤ C * ((eLpNorm u (ENNReal.ofReal p) volume).toReal +
        (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume).toReal) := by
  obtain ⟨C, hC0, hC⟩ := exists_sup_bound hn hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  refine ⟨C, hC0, fun u hu huc x => ?_⟩
  have h := hC u hu huc x
  have hconv : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Continuous g → HasCompactSupport g →
      (eLpNorm g (ENNReal.ofReal p) volume).toReal = (∫ y, |g y| ^ p) ^ (1 / p) := by
    intro g hg hgc
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top
      (hg.memLp_of_hasCompactSupport hgc), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hp0.le, one_div]
    simp only [Real.norm_eq_abs]
  rw [hconv u hu.continuous huc, hconv _ (hu.continuous_fderiv one_ne_zero).norm
    (huc.fderiv (𝕜 := ℝ)).norm]
  simpa [abs_norm] using h

/-- **Morrey's bound for test functions on `ℝᵈ`**: for `p > d` there is `C = C(d,p)` with
`|φ x| ≤ C (‖φ‖_p + ∑ᵢ ‖∂ᵢφ‖_p)` for all `φ ∈ C_c^∞(ℝᵈ)` and all `x`.
Reference: `Morrey.exists_abs_le_of_test` (`PDE/Inequalities/MorreyInequalityWkp.lean`).
Reuse rationale: Morrey's sup bound for test functions on `Fin d → ℝ`. -/
theorem exists_abs_le_of_test {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ ∈ Cc_infty d, ∀ x : Fin d → ℝ,
      |φ x| ≤ C * ((eLpNorm φ (ENNReal.ofReal p) volume).toReal +
        ∑ i, (eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume).toReal) := by
  obtain ⟨C, hC0, hC⟩ := exists_sup_bound_eLpNorm d.pos hp
  refine ⟨C, hC0, fun φ hφ x => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  set v : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ eucl d with hv
  have hv1 : ContDiff ℝ 1 v := hφ1.comp (eucl d).contDiff
  have hvc : HasCompactSupport v := hφ.1.comp_homeomorph (eucl d).toHomeomorph
  have hmp : MeasurePreserving (eucl d) volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hx : φ x = v (WithLp.toLp 2 x) := rfl
  have h := hC v hv1 hvc (WithLp.toLp 2 x)
  rw [← hx] at h
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  have hcont : ∀ i : Fin d, Continuous fun y => fderiv ℝ φ y (Pi.single i 1) :=
    fun i => (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ i : Fin d, HasCompactSupport fun y => fderiv ℝ φ y (Pi.single i 1) :=
    fun i => (hφ.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) rfl
  have hfin : ∀ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun i => ((hcont i).memLp_of_hasCompactSupport (hcs i)).eLpNorm_ne_top
  -- first term: the `L^p` norms agree
  have h1 : eLpNorm v (ENNReal.ofReal p) volume = eLpNorm φ (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hφ1.continuous.aestronglyMeasurable hmp
  -- second term: `‖Dv‖ ≤ ∑ |∂ᵢφ ∘ L|`
  have h2 : eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume
      ≤ ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_trans (by exact_mod_cast d.pos) hp.le)
    calc eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume
        ≤ eLpNorm (∑ i, fun z => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono fun z => ?_
          rw [Finset.sum_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
            abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
          exact norm_fderiv_comp_eucl_le φ z
      _ ≤ ∑ i, eLpNorm (fun z => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|) (ENNReal.ofReal p) volume :=
          eLpNorm_sum_le (fun i _ => ((hcont i).comp (eucl d).continuous).abs.aestronglyMeasurable) hp1
      _ = ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have habs : (fun z : EuclideanSpace ℝ (Fin d) => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|)
              = fun z => ‖((fun y => fderiv ℝ φ y (Pi.single i 1)) ∘ eucl d) z‖ := by
            funext z; simp [Real.norm_eq_abs]
          rw [habs, eLpNorm_norm]
          exact eLpNorm_comp_measurePreserving (hcont i).aestronglyMeasurable hmp
  rw [h1]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.toReal_sum (fun i _ => hfin i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) h2

/-- For `f ∈ W^{1,p}(U)` a.e. equal to a test function `φ`, the weak derivatives of `f` are the
classical partial derivatives of `φ`.
Reference: `Morrey.weakDeriv_ae_eq_of_ae_eq_test` (`PDE/Inequalities/MorreyInequalityWkp.lean`).
Reuse rationale: identifies weak and classical derivatives of Sobolev elements represented by test functions, needed in every density argument. -/
theorem weakDeriv_ae_eq_of_ae_eq_test {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : WkpU d 1 p U hU) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (hf : ⇑f =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv f 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hfeq : f = Sobolev.testElem p hφ :=
    Sobolev.WkpU.ext_ae (hf.trans (Sobolev.testElem_coe p hφ).symm)
  subst hfeq
  exact Sobolev.weakDeriv_testElem_ae p hφ i

/-- **Morrey's bound for Sobolev elements represented by test functions**: for `p > d` there is
`C = C(d,p)` such that `|φ x| ≤ C ‖f‖_{W^{1,p}}` whenever `f ∈ W^{1,p}(ℝᵈ)` is a.e. equal to
`φ ∈ C_c^∞(ℝᵈ)`.
Reference: `Morrey.exists_abs_le_norm_of_ae_eq_test` (`PDE/Inequalities/MorreyInequalityWkp.lean`).
Reuse rationale: Morrey's sup bound `|φ| ≤ C ‖φ‖_{W^{1,p}}`, which makes test approximations uniformly Cauchy. -/
theorem exists_abs_le_norm_of_ae_eq_test {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (d : ℝ) < p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : WkpU d 1 p Set.univ isOpen_univ, ∀ φ ∈ Cc_infty d,
      ⇑f =ᵐ[μU d Set.univ] φ → ∀ x, |φ x| ≤ C * ‖f‖ := by
  have hpt : p ≠ ⊤ := by
    intro h; rw [h, ENNReal.toReal_top] at hp
    exact absurd hp (not_lt.mpr (Nat.cast_nonneg _))
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_test (d := d) hp
  refine ⟨C * (1 + d), by positivity, fun f φ hφ hf x => ?_⟩
  have hφp : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have h := hC φ hφ x
  rw [hφp] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  have hμ : μU d Set.univ = volume := Measure.restrict_univ
  have hμ' : ∀ g : (Fin d → ℝ) → ℝ, eLpNorm g p (μU d Set.univ) = eLpNorm g p volume :=
    fun g => by rw [hμ]
  have h1 : (eLpNorm φ p volume).toReal ≤ ‖f‖ := by
    have := ENNReal.toReal_mono (WkpU.eNorm_ne_top f) (WkpU.derivELpNorm_zero_le_eNorm f)
    rwa [WkpU.derivELpNorm, eLpNorm_congr_ae hf, hμ' φ] at this
  have h2 : ∀ i, (eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) p volume).toReal ≤ ‖f‖ := by
    intro i
    have h' := ENNReal.toReal_mono (WkpU.eNorm_ne_top f)
      (WkpU.derivELpNorm_le_eNorm f 1 le_rfl (fun _ => i))
    rw [← WkpU.eLpNorm_weakDeriv_eq f 1 le_rfl (fun _ => i)] at h'
    rwa [eLpNorm_congr_ae (weakDeriv_ae_eq_of_ae_eq_test f hφ hf i), hμ' _] at h'
  calc (eLpNorm φ p volume).toReal +
        ∑ i, (eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) p volume).toReal
      ≤ ‖f‖ + ∑ _i : Fin d, ‖f‖ := add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
    _ = (1 + d) * ‖f‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

end Transfer

end MorreyCore

end Morrey

/-! ### `W^{1,p}(Ω) ↪ L^q(Ω)` on bounded Lipschitz domains: cones, segments, cone averages

Adapted from the reference snapshot `PDE/FunctionSpaces/SobolevSpace/` files
`ConeAveragingEmbedding.lean`, `ConeAveragingEmbeddingLp.lean`, `SegmentTranslationEstimateH1.lean`,
`SegmentTranslationEstimateW1p.lean`, `LipschitzChartCones.lean`, `LipschitzBoundaryStrip.lean`,
`LipschitzChartPaths.lean`, `RellichKondrachovLipschitzDomain.lean`, `H1LqLipschitz.lean`
(sources cited per declaration). -/

namespace Sobolev

section LipschitzGeometry
open GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- `norm_sq_eq_horiz_vert`.
Reference: `Sobolev.norm_sq_eq_horiz_vert` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`).
Reuse rationale: Pythagoras for the horizontal/vertical splitting of `EN m`. -/
theorem norm_sq_eq_horiz_vert (x : EN m) : ‖x‖ ^ 2 = ‖horiz x‖ ^ 2 + vert x ^ 2 := by
  have := WithLp.prod_norm_sq_eq_of_L2 x
  simpa [horiz, vert] using this

/-- `norm_horiz_le`.
Reference: `Sobolev.norm_horiz_le` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`).
Reuse rationale: the horizontal component is no longer than the vector. -/
theorem norm_horiz_le (x : EN m) : ‖horiz x‖ ≤ ‖x‖ := by
  have h := norm_sq_eq_horiz_vert x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by nlinarith [sq_nonneg (vert x)])

/-- `abs_vert_le`.
Reference: `Sobolev.abs_vert_le` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`).
Reuse rationale: the vertical component is no longer than the vector. -/
theorem abs_vert_le (x : EN m) : |vert x| ≤ ‖x‖ := by
  have h := norm_sq_eq_horiz_vert x
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖horiz x‖])

end LipschitzGeometry

end Sobolev

section LipschitzChartCone
open GeneralizedDivergenceStandalone Metric
variable {m : ℕ}

namespace GeneralizedDivergenceStandalone.LipschitzCylinderChart

variable {Ω : Set (EN m)} (c : LipschitzCylinderChart Ω)

end GeneralizedDivergenceStandalone.LipschitzCylinderChart

end LipschitzChartCone

namespace Sobolev

open GeneralizedDivergenceStandalone Bornology

section LipschitzEmbedding
open Metric
open scoped NNReal

variable {d : ℕ+}

/-! ### Auxiliary material: `rpow` versions of Jensen and algebra -/

/-! ### The three basic estimates -/

/-! ### Interpolation, exponent algebra -/

/-- `‖D^s u‖_{L^p(U)} ≤ ‖u‖_{W^{k,p}(U)}` (extended reals).
Reference: `Sobolev.WkpU.eLpNorm_weakDeriv_le_enorm_Lp` (`PDE/FunctionSpaces/SobolevSpace/SegmentTranslationEstimateW1p.lean`).
Reuse rationale: `‖Dˢu‖_{L^p} ≤ ‖u‖_{W^{k,p}}` in `ℝ≥0∞` form. -/
theorem WkpU.eLpNorm_weakDeriv_le_enorm_Lp {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    eLpNorm (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) p (μU d U) ≤ ‖f‖ₑ := by
  have h1 : eLpNorm (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) p (μU d U) =
      ENNReal.ofReal ‖WkpU.derivtoLp f n hn s‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact (eLpNorm_congr_ae (WkpU.weakDeriv_memLp f n hn s).coeFn_toLp).symm
  rw [h1, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (WkpU.norm_derivtoLp_le f n hn s)

variable {m : ℕ}

end LipschitzEmbedding

end Sobolev
end

section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Morrey

end Morrey

end

end Library

namespace Library

/-! ### Cone averages are equi-Lipschitz; finite discretization of `W^{1,p}`-bounded families
(the total-boundedness core of Rellich–Kondrachov on cone-condition domains) -/

section
open MeasureTheory Set Filter Topology Metric Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace Morrey

section Euclid

variable {n : ℕ}

end Euclid

end Morrey

end

end Library

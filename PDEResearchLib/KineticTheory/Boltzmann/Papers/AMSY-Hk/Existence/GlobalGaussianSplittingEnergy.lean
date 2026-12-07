import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianTimeEstimate

/-! # The Gaussian energy inequality of the splitting proof -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace

/-- Assume `u` belongs to $L^2$ with respect to `ν`, `f` belongs to $L^2$ with respect to `ν`, `0
≤ C`, and `eLpNorm u 2 ν ≤ ENNReal.ofReal C * eLpNorm f 2 ν`. Then `(∫ t, ‖u t‖ ^ 2 ∂ν)` is
bounded above by `C ^ 2 * ∫ t, ‖f t‖ ^ 2 ∂ν`. -/
private theorem integral_sq_le_of_eLpNorm_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {ν : Measure ℝ}
    {u : ℝ → X} {f : ℝ → Y} (hu : MemLp u 2 ν) (hf : MemLp f 2 ν)
    {C : ℝ} (hC : 0 ≤ C) (h : eLpNorm u 2 ν ≤ ENNReal.ofReal C * eLpNorm f 2 ν) :
    (∫ t, ‖u t‖ ^ 2 ∂ν) ≤ C ^ 2 * ∫ t, ‖f t‖ ^ 2 ∂ν := by
  rw [L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hu,
    L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hf, ← mul_pow]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hb

/-- The norm of `a • L x` is bounded above by `‖L‖ * ‖a • x‖`. -/
private theorem norm_weighted_apply_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) {a : ℝ} (x : X) :
    ‖a • L x‖ ≤ ‖L‖ * ‖a • x‖ := by
  rw [← show L (a • x) = a • L x from (L.restrictScalars ℝ).map_smul a x]
  exact L.le_opNorm (a • x)

/-- Assume the map `fun t => Real.exp (lam * t) • f t` belongs to $L^2$ with respect to `μ` and
the map `fun t => Real.exp (lam * t) • L (f t)` belongs to $L^2$ with respect to `μ`. Then `(∫ t,
‖Real.exp (lam * t) • L (f t)‖ ^ 2 ∂μ)` is bounded above by `‖L‖ ^ 2 * ∫ t, ‖Real.exp (lam * t) •
f t‖ ^ 2 ∂μ`. -/
private theorem integral_sq_weighted_apply_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {μ : Measure ℝ} {lam : ℝ} (L : X →L[ℂ] Y) (f : ℝ → X)
    (hf : MemLp (fun t => Real.exp (lam * t) • f t) 2 μ)
    (hY : MemLp (fun t => Real.exp (lam * t) • L (f t)) 2 μ) :
    (∫ t, ‖Real.exp (lam * t) • L (f t)‖ ^ 2 ∂μ) ≤
      ‖L‖ ^ 2 * ∫ t, ‖Real.exp (lam * t) • f t‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono
  · exact (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).1 hY
  · exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).const_mul _
  · intro t
    change ‖Real.exp (lam * t) • L (f t)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖Real.exp (lam * t) • f t‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_weighted_apply_le L (f t)) 2

/-- If `0 ≤ t`, then `(∫ r in (0 : ℝ)..t, v r)` is the integral `∫ r in Ioo 0 t, v r`. -/
private theorem intervalDuhamel_eq_Ioo {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ} (ht : 0 ≤ t) (v : ℝ → X) :
    (∫ r in (0 : ℝ)..t, v r) = ∫ r in Ioo 0 t, v r := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian part of the splitting has (E2), uniformly on finite
horizons. The velocity norm of the source only uses the polynomial
energy norm, and the Gaussian part has any fixed polynomial weight. -/
theorem exists_gaussian_splitting_energy
    {K : CollisionKernel 3} {s γ a c lam rate k : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hlam : 0 ≤ lam) (hRate : lam < rate)
    (hMicro : ∀ r ≥ 0, ‖((1 : G₂ →L[ℂ] G₂) - gaussianSpatialMacroProj).comp
      (gaussianSpatialSemigroup S hS r)‖ ≤ 2 * Real.exp (-rate * r))
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (L : WeightedJet 0 m₀ k →L[ℂ] G₂) (l : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {T : ℝ} (hT : 0 < T)
      (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂),
      let μ := volume.restrict (Ioo 0 T)
      let Z (t : ℝ) := Real.exp (lam * t) • f t
      let U (t : ℝ) := Real.exp (lam * t) • u t
      let F (t : ℝ) := L (f t)
      MemLp f 2 μ → MemLp Z 2 μ → AEStronglyMeasurable u μ →
      (∀ᵐ t ∂μ, (f t + gaussianSpatialEmbedding m₀ k (u t)).HasZeroHydroMoments) →
      (∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (F r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (F r)) →
      ∃ z : ℝ → WeightedJet s m₀ l, MemLp z 2 μ ∧
        (∀ᵐ t ∂μ, ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
          ((z t).component a x).toDistribution =
            ((gaussianSpatialEmbedding m₀ l (U t)).component a x).toDistribution) ∧
        (∫ t, ‖z t‖ ^ 2 ∂μ) ≤ C * ∫ t, ‖Z t‖ ^ 2 ∂μ := by
  let hBase := @exists_gaussianSpatial_weighted_dissipation K s γ a c lam B
    hK hs₀ hs hγ hγ₁ ha haπ hc hkm hkin hang S hGen hS hlam m₀ l
  let D := Classical.choose hBase
  have hD := (Classical.choose_spec hBase).1
  let E := 2 * (rate - lam)⁻¹ * ‖L‖ + ‖weightedMacroPart hk‖
  have hE : 0 ≤ E :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (inv_nonneg.mpr (sub_nonneg.mpr hRate.le))) (norm_nonneg L))
      (norm_nonneg (weightedMacroPart hk))
  refine ⟨D * (E ^ 2 + ‖L‖ ^ 2), mul_nonneg hD (add_nonneg (sq_nonneg E) (sq_nonneg ‖L‖)),
    fun {T} hT f u => ?_⟩
  intro μ Z U F hf₀ hf hu hZero hDuh
  let A := gaussianSpatialSemigroup S hS
  have hi (t : ℝ) (ht : t ∈ Ioo 0 T) :
      IntegrableOn (fun r => A (t - r) (F r)) (Ioo 0 t) := by
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1
      (hDuh t (Ioo_subset_Icc_self ht)).1)
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) : u t = ∫ r in Ioo 0 t, A (t - r) (F r) := by
    exact (hDuh t (Ioo_subset_Icc_self ht)).2.trans
      (intervalDuhamel_eq_Ioo ht.1.le (fun r => A (t - r) (F r)))
  have h4 := eLpNorm_weighted_gaussianPart_le (m₀ := m₀) (k := k) (T := T)
    hk hRate A hMicro L f u hf hu hZero hi he
  have hU : MemLp U 2 μ := h4.1
  have hUb := h4.2
  let Y (t : ℝ) := Real.exp (lam * t) • F t
  have hY' (t : ℝ) : Y t = L (Z t) := ((L.restrictScalars ℝ).map_smul _ _).symm
  have hY : MemLp Y 2 μ := (L.comp_memLp' hf).ae_eq (ae_of_all _ fun t => (hY' t).symm)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hF : IntegrableOn F (Ioo 0 T) :=
    (L.comp_memLp' hf₀).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let hOut := (Classical.choose_spec hBase).2 (T := T) hT u F hF hU hY hDuh
  let z := Classical.choose hOut
  have hz := (Classical.choose_spec hOut).1
  have hdist := (Classical.choose_spec hOut).2.1
  have hzB := (Classical.choose_spec hOut).2.2
  refine ⟨z, hz, ae_gaussianSpatial_sobolev_eq_distribution hs₀.le U z hdist, ?_⟩
  have hUb' : eLpNorm U 2 μ ≤ ENNReal.ofReal E * eLpNorm Z 2 μ := by
    have hr : 0 ≤ (rate - lam)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hRate.le)
    simpa only [E, ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) (norm_nonneg L))
      (norm_nonneg (weightedMacroPart hk)), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)] using hUb
  have hYb : (∫ t, ‖Y t‖ ^ 2 ∂μ) ≤ ‖L‖ ^ 2 * ∫ t, ‖Z t‖ ^ 2 ∂μ :=
    integral_sq_weighted_apply_le L f hf hY
  have hU₂ : (∫ t, ‖U t‖ ^ 2 ∂μ) ≤ E ^ 2 * ∫ t, ‖Z t‖ ^ 2 ∂μ :=
    integral_sq_le_of_eLpNorm_bound hU hf hE hUb'
  let I := ∫ t, ‖Z t‖ ^ 2 ∂μ
  calc
    _ ≤ D * ((∫ t, ‖U t‖ ^ 2 ∂μ) + ∫ t, ‖Y t‖ ^ 2 ∂μ) := hzB
    _ ≤ D * (E ^ 2 * I + ‖L‖ ^ 2 * I) := mul_le_mul_of_nonneg_left (add_le_add hU₂ hYb) hD
    _ = _ := by
      change D * (E ^ 2 * I + ‖L‖ ^ 2 * I) = (D * (E ^ 2 + ‖L‖ ^ 2)) * I
      ring

end KineticTheory.Boltzmann.AMSY

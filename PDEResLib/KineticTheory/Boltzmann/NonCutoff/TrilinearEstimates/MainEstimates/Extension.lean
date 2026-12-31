import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.MainEstimates.SharpUpperBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.MainEstimates.SoftPotentials
import PDEResLib.Toolkit.FunctionalAnalysis.Operators.TrilinearExtension
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real
import PDEResLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-!
# The weighted Sobolev extension of the sharp trilinear bound

He (2018), Theorem 1.1 on the full real input spaces. The extended operator
takes values in the continuous dual of the test space.
-/

open MeasureTheory PDEResLib
open scoped SchwartzMap ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Real Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℝ)

/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule (Vel 3)`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule (Vel 3)

/-- The linear embedding of real Schwartz velocity tests into the weighted Sobolev space. -/
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := Vel 3)

/-- Local notation for `SchwartzMap.postcompCLM (E := Vel 3) Complex.ofRealCLM`. -/
local notation "cS" => SchwartzMap.postcompCLM (E := Vel 3) Complex.ofRealCLM

/-- Assume `HasAngularTailBound K s C`, `0 ≤ s`, `s < 1`, `-3 < γ`, and `∀ r ≥ 0, K.kin r = r ^
γ`. Then there exists `A : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℂ` such that for every `g h f`, `A g h f`
equals `weakCollision K g h (cS f)`. -/
private theorem exists_weakCollision_schwartz_trilinear
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -3 < γ) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ A : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℂ, ∀ g h f, A g h f = weakCollision K g h (cS f) := by
  let Φ (r : ℝ) := |r| ^ γ
  have hΦ : Measurable Φ := continuous_abs.measurable.pow_const _
  have hp (r : ℝ) (hr : 0 ≤ r) : Φ r = r ^ γ := by simp only [Φ, abs_of_nonneg hr]
  obtain ⟨L, hL⟩ := exists_signedWeakCollision_schwartz_trilinear
    (h.hasFiniteMomentumTransfer (by decide) hs) hΦ (fun g H ↦
      h.integrable_schwartz_remainderWeight_rpow (by decide) hs₀ hs hγ hΦ hp g H)
  let A : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun g H ↦ (L g H).comp (cS).toLinearMap)
      (fun g₁ g₂ H ↦ by ext f; simp)
      (fun r g H ↦ by ext f; simp)
      (fun g H₁ H₂ ↦ by ext f; simp)
      (fun r g H ↦ by ext f; simp)
  refine ⟨A, fun g H T ↦ ?_⟩
  change L g H (cS T) = weakCollision K g H (cS T)
  rw [hL, weakCollision_eq_signedWeakCollision]
  unfold signedWeakCollision
  refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun vs ↦ ?_))
  dsimp only
  rw [hp _ (norm_nonneg _), hkin _ (norm_nonneg _)]

/-- `(cS g v).im` vanishes. -/
private theorem imag_cS (g : S) (v : Vel 3) : (cS g v).im = 0 := by
  simp [SchwartzMap.postcompCLM_apply]

/-- The $L^{p}$ seminorm of `fun v ↦ bracket v ^ w * g v` for `volume` is finite. -/
private theorem eLpNorm_weighted_schwartz_ne_top (w : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : S) :
    eLpNorm (fun v ↦ bracket v ^ w * g v) p volume ≠ ⊤ :=
  (MemLp.ae_eq (coeFn_weightedSchwartzToLp w p g)
    (Lp.memLp (weightedSchwartzToLp w p g))).eLpNorm_ne_top

/-- He (1.24)–(1.26) for the continuous Boltzmann operator on the full weighted spaces.
The Schwartz pairing determines this extension. The first input has the sum of the weighted
L¹ and L² norms, and the other inputs are the real weighted Sobolev spaces. -/
theorem HasAngularTailBound.exists_weakCollision_weighted_extension
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {w₁ w₂ δ : ℝ} (hδ : 0 < δ) (hw : w₁ + w₂ = γ + 2 * s) :
    let β := γ + 2 * s
    let u := max (β + max (-w₁) 0 + max (-w₂) 0)
      (if 0 < β then 0 else if β = 0 then δ else -β)
    let v := max (-β) 0
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ Q : weightedLpIntersection (Vel 3) volume u v →L[ℝ] Hᵣ a w₁ →L[ℝ] Hᵣ b w₂ →L[ℝ] ℂ,
        (∀ g h f, ‖Q g h f‖ ≤ B * ‖g‖ * ‖h‖ * ‖f‖) ∧
        ∀ g h f : S, Q (weightedSchwartzToIntersection u v g) (jH a w₁ h) (jH b w₂ f) =
          weakCollision K g h (cS f) := by
  dsimp only
  have hobt :=
    h.exists_enorm_weakCollision_power_weighted_le hfwd hs₀ hs hβ ha hb hab hkin hδ hw
  obtain ⟨B, hB, hbound⟩ := hobt
  have hobt := exists_weakCollision_schwartz_trilinear h hs₀.le hs (by linarith) hkin
  obtain ⟨A, hA⟩ := hobt
  let β := γ + 2 * s
  let u := max (β + max (-w₁) 0 + max (-w₂) 0)
    (if 0 < β then 0 else if β = 0 then δ else -β)
  let v := max (-β) 0
  have hnorm (g h f : S) :
      ‖A g h f‖ ≤ B.toReal * ‖weightedSchwartzToIntersection u v g‖ *
        ‖jH a w₁ h‖ * ‖jH b w₂ f‖ := by
    rw [hA, norm_weightedSchwartzToIntersection]
    have hh := hbound (cS g) (cS h) (cS f) (imag_cS g) (imag_cS h) (imag_cS f)
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hh
    have hh' := ENNReal.toReal_mono (by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr ?_)) ?_
      · exact ⟨eLpNorm_weighted_schwartz_ne_top u 1 g, eLpNorm_weighted_schwartz_ne_top v 2 g⟩
      · exact ENNReal.mul_ne_top (by simp) (by simp)) hh
    simp only [ENNReal.toReal_mul, toReal_eNorm] at hh'
    rw [ENNReal.toReal_add (eLpNorm_weighted_schwartz_ne_top u 1 g)
      (eLpNorm_weighted_schwartz_ne_top v 2 g)] at hh'
    simpa only [mul_assoc, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ] using hh'
  have hobt := exists_extend_trilinear_of_bound A
    (weightedSchwartzToIntersection u v) (jH a w₁) (jH b w₂)
    (denseRange_weightedSchwartzToIntersection u v)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ a w₁)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ b w₂)
    ENNReal.toReal_nonneg hnorm
  obtain ⟨Q, hQ, he⟩ := hobt
  exact ⟨B.toReal, ENNReal.toReal_nonneg, Q, hQ, fun g h f ↦ (he g h f).trans (hA g h f)⟩

/-- He (1.27) for Maxwell molecules on the full weighted spaces. The first input is
represented by its weighted L¹ class and the Sobolev orders can be arbitrary real numbers. -/
theorem HasAngularTailBound.exists_weakCollision_maxwell_extension
    {K : CollisionKernel 3} {s a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hab : a + b = 2 * s)
    (hkin : ∀ r ≥ 0, K.kin r = 1)
    {w₁ w₂ : ℝ} (hw : w₁ + w₂ = 2 * s) :
    let u := 2 * s + max (-w₁) 0 + max (-w₂) 0
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ Q : Lp ℝ 1 (volume : Measure (Vel 3)) →L[ℝ] Hᵣ a w₁ →L[ℝ] Hᵣ b w₂ →L[ℝ] ℂ,
        (∀ g h f, ‖Q g h f‖ ≤ B * ‖g‖ * ‖h‖ * ‖f‖) ∧
        ∀ g h f : S, Q (weightedSchwartzToLp u 1 g) (jH a w₁ h) (jH b w₂ f) =
          weakCollision K g h (cS f) := by
  dsimp only
  have hobt := h.exists_enorm_weakCollision_maxwell_le hfwd hs₀ hs hab hkin hw
  obtain ⟨B, hB, hbound⟩ := hobt
  have hp : ∀ r ≥ 0, K.kin r = r ^ (0 : ℝ) := by simpa only [Real.rpow_zero] using hkin
  have hobt := exists_weakCollision_schwartz_trilinear h hs₀.le hs (by norm_num) hp
  obtain ⟨A, hA⟩ := hobt
  let u := 2 * s + max (-w₁) 0 + max (-w₂) 0
  have hnorm (g h f : S) :
      ‖A g h f‖ ≤ B.toReal * ‖weightedSchwartzToLp u 1 g‖ * ‖jH a w₁ h‖ * ‖jH b w₂ f‖ := by
    rw [hA, norm_weightedSchwartzToLp]
    have hh := hbound (cS g) (cS h) (cS f) (imag_cS g) (imag_cS h) (imag_cS f)
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hh
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB (eLpNorm_weighted_schwartz_ne_top u 1 g))
        (ENNReal.mul_ne_top (by simp) (by simp))) hh
    simpa only [ENNReal.toReal_mul, toReal_eNorm, mul_assoc,
      WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ] using hh'
  have hobt := exists_extend_trilinear_of_bound A
    (weightedSchwartzToLp u 1) (jH a w₁) (jH b w₂)
    (denseRange_weightedSchwartzToLp u 1 (by norm_num))
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ a w₁)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ b w₂)
    ENNReal.toReal_nonneg hnorm
  obtain ⟨Q, hQ, he⟩ := hobt
  exact ⟨B.toReal, ENNReal.toReal_nonneg, Q, hQ, fun g h f ↦ (he g h f).trans (hA g h f)⟩

/-- The zero-weight case of AMUXY (2011), Proposition 2.9, on the full Sobolev
spaces. The second input has order `s + m` all the way down to `m = s - 1`. -/
theorem HasAngularTailBound.exists_weakCollision_soft_unweighted_extension
    {K : CollisionKernel 3} {s γ m : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s ≤ -1)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ Q : weightedLpIntersection (Vel 3) volume 0 0 →L[ℝ]
          Hᵣ (s + m) 0 →L[ℝ] Hᵣ (s - m) 0 →L[ℝ] ℂ,
        (∀ g h f, ‖Q g h f‖ ≤ B * ‖g‖ * ‖h‖ * ‖f‖) ∧
        ∀ g h f : S,
          Q (weightedSchwartzToIntersection 0 0 g) (jH (s + m) 0 h) (jH (s - m) 0 f) =
            weakCollision K g h (cS f) := by
  have hobt := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨ρ, hρ⟩ := hobt
  have hobt := Besov.Cutoff.exists_radial (V := Vel 3) hρ
  obtain ⟨χ, hχ⟩ := hobt
  have hobt := h.exists_enorm_weakCollision_soft_unweighted_le
    hfwd hs₀ hs hγ hβ₀ (by linarith) hkin (a := s + m) (b := s - m)
    (by linarith) (by ring) (by linarith) χ hχ hρ
  obtain ⟨B, hB, hbound⟩ := hobt
  have hobt := exists_weakCollision_schwartz_trilinear h hs₀.le hs hγ hkin
  obtain ⟨A, hA⟩ := hobt
  have hnorm (g H T : S) :
      ‖A g H T‖ ≤ B.toReal * ‖weightedSchwartzToIntersection 0 0 g‖ *
        ‖jH (s + m) 0 H‖ * ‖jH (s - m) 0 T‖ := by
    rw [hA, norm_weightedSchwartzToIntersection]
    have hh := hbound (cS g) (cS H) (cS T) (imag_cS g) (imag_cS H) (imag_cS T)
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hh
    have he (p : ℝ≥0∞) :
        eLpNorm (cS g) p volume = eLpNorm (fun v ↦ bracket v ^ (0 : ℝ) * g v) p volume := by
      have hcont : Continuous (fun v ↦ bracket v ^ (0 : ℝ) * g v) :=
        (continuous_bracket_rpow 0).mul g.continuous
      refine eLpNorm_congr_norm_ae (cS g).continuous.aestronglyMeasurable
        hcont.aestronglyMeasurable (ae_of_all volume fun v ↦ ?_)
      change ‖cS g v‖ = ‖bracket v ^ (0 : ℝ) * g v‖
      rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
        Real.rpow_zero, one_mul]
    rw [he 1, he 2] at hh
    have hp₁ := eLpNorm_weighted_schwartz_ne_top 0 1 g
    have hp₂ := eLpNorm_weighted_schwartz_ne_top 0 2 g
    have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr ⟨hp₁, hp₂⟩))
      (ENNReal.mul_ne_top (by simp) (by simp))) hh
    simpa only [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_add hp₁ hp₂, mul_assoc,
      WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
      WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero rfl] using hh'
  have hobt := exists_extend_trilinear_of_bound A
    (weightedSchwartzToIntersection 0 0) (jH (s + m) 0) (jH (s - m) 0)
    (denseRange_weightedSchwartzToIntersection 0 0)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (s + m) 0)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (s - m) 0)
    ENNReal.toReal_nonneg hnorm
  obtain ⟨Q, hQ, he⟩ := hobt
  exact ⟨B.toReal, ENNReal.toReal_nonneg, Q, hQ, fun g H T ↦ (he g H T).trans (hA g H T)⟩

/-- Weighted soft-potential collision operator on the full real Sobolev spaces.
The bound uses the exact orders `s + m` and `s - m` at both endpoints. -/
theorem HasAngularTailBound.exists_weakCollision_soft_weighted_extension
    {K : CollisionKernel 3} {s γ m ℓ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s < 0)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    let w := max ℓ 0
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ Q : weightedLpIntersection (Vel 3) volume w 0 →L[ℝ]
          Hᵣ (s + m) w →L[ℝ] Hᵣ (s - m) (-ℓ) →L[ℝ] ℂ,
        (∀ g h f, ‖Q g h f‖ ≤ B * ‖g‖ * ‖h‖ * ‖f‖) ∧
        ∀ g h f : S,
          Q (weightedSchwartzToIntersection w 0 g) (jH (s + m) w h) (jH (s - m) (-ℓ) f) =
            weakCollision K g h (cS f) := by
  dsimp only
  let w := max ℓ 0
  have hobt :=
    h.exists_enorm_weakCollision_soft_weighted_le (ℓ := ℓ) hfwd hs₀ hs hγ hβ₀ hβ hm₀ hm₁ hkin
  obtain ⟨B, hB, hbound⟩ := hobt
  have hobt := exists_weakCollision_schwartz_trilinear h hs₀.le hs hγ hkin
  obtain ⟨A, hA⟩ := hobt
  have hnorm (g H T : S) :
      ‖A g H T‖ ≤ B.toReal * ‖weightedSchwartzToIntersection w 0 g‖ *
        ‖jH (s + m) w H‖ * ‖jH (s - m) (-ℓ) T‖ := by
    rw [hA, norm_weightedSchwartzToIntersection]
    have hh := hbound (cS g) (cS H) (cS T) (imag_cS g) (imag_cS H) (imag_cS T)
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hh
    have hp₁ := eLpNorm_weighted_schwartz_ne_top w 1 g
    have hp₂ := eLpNorm_weighted_schwartz_ne_top 0 2 g
    simp only [Real.rpow_zero, one_mul] at hp₂
    have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr ⟨hp₁, hp₂⟩))
      (ENNReal.mul_ne_top (by simp) (by simp))) hh
    simpa only [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_add hp₁ hp₂,
      Real.rpow_zero, one_mul, mul_assoc, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ]
      using hh'
  have hobt := exists_extend_trilinear_of_bound A
    (weightedSchwartzToIntersection w 0) (jH (s + m) w) (jH (s - m) (-ℓ))
    (denseRange_weightedSchwartzToIntersection w 0)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (s + m) w)
    (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (s - m) (-ℓ))
    ENNReal.toReal_nonneg hnorm
  obtain ⟨Q, hQ, he⟩ := hobt
  exact ⟨B.toReal, ENNReal.toReal_nonneg, Q, hQ, fun g H T ↦ (he g H T).trans (hA g H T)⟩

end KineticTheory.Boltzmann.NonCutoff

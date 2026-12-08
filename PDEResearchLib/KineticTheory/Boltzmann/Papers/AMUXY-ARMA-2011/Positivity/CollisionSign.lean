import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeakEquation

/-! # Sign parts of the collision form in Section 5 -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1

theorem signParts_sub_sq_add_le (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 + (min a 0 - min b 0) ^ 2 ≤ (a - b) ^ 2 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [max_eq_left ha, max_eq_left hb, min_eq_right ha, min_eq_right hb]
  · simp only [max_eq_left ha, max_eq_right (le_of_not_ge hb), min_eq_right ha,
      min_eq_left (le_of_not_ge hb), sub_zero, zero_sub, neg_sq]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hb)]
  · simp only [max_eq_right (le_of_not_ge ha), max_eq_left hb, min_eq_left (le_of_not_ge ha),
      min_eq_right hb, sub_zero, zero_sub, neg_sq]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge ha)]
  · simp [max_eq_right (le_of_not_ge ha), max_eq_right (le_of_not_ge hb),
      min_eq_left (le_of_not_ge ha), min_eq_left (le_of_not_ge hb)]

/-- Both sign parts belong to the non-isotropic form domain. -/
theorem nonIsotropicEnergy_signParts_add_le (K : CollisionKernel 3)
    {g : V → ℝ} (hg : Measurable g) :
    let gPlus := fun v => max (g v) 0
    let gMinus := fun v => min (g v) 0
    nonIsotropicEnergy K gPlus + nonIsotropicEnergy K gMinus ≤ nonIsotropicEnergy K g := by
  intro gPlus gMinus
  let d (f : V → ℝ) (z : Z) := f (postVel z.1.1 z.1.2 z.2) - f z.1.1
  let μ (z : Z) := stdMaxwellian 3 z.1.2
  let q (z : Z) := d (fun v => Real.sqrt (stdMaxwellian 3 v)) z
  let A (f : V → ℝ) (z : Z) := ENNReal.ofReal (μ z * d f z ^ 2)
  let B (f : V → ℝ) (z : Z) := ENNReal.ofReal (f z.1.2 ^ 2 * q z ^ 2)
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hA : Measurable (A gPlus) := by unfold A μ d gPlus; fun_prop
  have hB : Measurable (B gPlus) := by unfold B q d gPlus; fun_prop
  change (∫⁻ z, A gPlus z ∂K.collisionMeasure) + (∫⁻ z, B gPlus z ∂K.collisionMeasure) +
    ((∫⁻ z, A gMinus z ∂K.collisionMeasure) + (∫⁻ z, B gMinus z ∂K.collisionMeasure)) ≤ _
  rw [add_add_add_comm, ← lintegral_add_left hA, ← lintegral_add_left hB]
  apply add_le_add <;> apply lintegral_mono <;> intro z
  · change A gPlus z + A gMinus z ≤ A g z
    have hμ : 0 ≤ μ z := (stdMaxwellian_pos _).le
    dsimp only [A]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (signParts_sub_sq_add_le _ _)
      (stdMaxwellian_pos _).le)
  · change B gPlus z + B gMinus z ≤ B g z
    dsimp only [B]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    have h (a : ℝ) : max a 0 ^ 2 + min a 0 ^ 2 = a ^ 2 := by
      by_cases ha : 0 ≤ a
      · simp [max_eq_left ha, min_eq_right ha]
      · simp [max_eq_right (le_of_not_ge ha), min_eq_left (le_of_not_ge ha)]
    exact ENNReal.ofReal_le_ofReal (by rw [show gPlus z.1.2 ^ 2 + gMinus z.1.2 ^ 2 = _ from h _])

/-- For disjoint signs the loss term vanishes and the gain term is nonpositive. -/
theorem modifiedCutoffWeakCollision_disjoint_sign_le_zero (K : CollisionKernel 3) (ρ κ t : ℝ)
    {f g h : V → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : h ≤ 0)
    (hdisj : ∀ v, g v * h v = 0) : modifiedCutoffWeakCollision K ρ κ t f g h ≤ 0 := by
  rw [modifiedCutoffWeakCollision_eq_gain_loss]
  apply integral_nonpos
  intro v
  apply integral_nonpos
  intro u
  apply integral_nonpos
  intro σ
  dsimp only
  rcases mul_eq_zero.mp (hdisj v) with he | he
  · simp only [he, mul_zero, zero_mul, Pi.zero_apply, le_refl]
  · rw [he, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (K.B_nonneg _ _) (hf u)) (hg v))
      (mul_nonpos_of_nonneg_of_nonpos (muKappa_pos _ _ _ _).le (hh _))

/-- The pairing of the positive part with the weighted negative part. -/
theorem modifiedCutoffWeakCollision_signParts_le_zero (K : CollisionKernel 3) (ρ κ t : ℝ)
    {f g w : V → ℝ} (hf : 0 ≤ f) (hw : 0 ≤ w) :
    modifiedCutoffWeakCollision K ρ κ t f (fun v => max (g v) 0)
      (fun v => w v * min (g v) 0) ≤ 0 := by
  apply modifiedCutoffWeakCollision_disjoint_sign_le_zero K ρ κ t hf
    (fun _ => le_max_right _ _) (fun v => mul_nonpos_of_nonneg_of_nonpos (hw v) (min_le_right _ _))
  intro v
  rcases le_total (g v) 0 with h | h
  · simp [max_eq_right h]
  · simp [min_eq_right h]

/-- Pass the off-diagonal sign to any angular limit of the weighted pairing. -/
theorem modifiedWeakCollision_signParts_limit_le_zero (K : CollisionKernel 3) (ρ κ t : ℝ)
    {f g w : V → ℝ} (hf : 0 ≤ f) (hw : 0 ≤ w) {q : ℝ}
    (h : Tendsto (fun η => modifiedCutoffWeakCollision (K.angularTruncation η) ρ κ t f
      (fun v => max (g v) 0) (fun v => w v * min (g v) 0)) (𝓝[>] 0) (𝓝 q)) :
    q ≤ 0 :=
  le_of_tendsto h (Eventually.of_forall fun η =>
    modifiedCutoffWeakCollision_signParts_le_zero (K.angularTruncation η) ρ κ t hf hw)

end KineticTheory.Boltzmann.AMUXY.ARMA

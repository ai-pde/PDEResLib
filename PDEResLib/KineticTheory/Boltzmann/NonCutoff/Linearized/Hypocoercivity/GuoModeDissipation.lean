import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.GuoModeCoupling
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.GuoModeCollisionBounds

/-! # Linearized Boltzmann mode dissipation from the abstract entropy estimate -/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

open NonCutoff

/-- At nonzero frequency the normalized Guo correction controls all macroscopic coefficients. -/
theorem guoModeRate_pos {ξ : Vel 3} (hξ : ξ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    0 < guoModeRate ξ δ := by
  have hN : (∑ j : Fin 3, ξ j ^ 2) = ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  unfold guoModeRate
  rw [hN]
  exact mul_pos (guoModeWeight_pos ξ)
    (div_pos (mul_pos (pow_pos (norm_pos_iff.mpr hξ) _) (lt_min hδ zero_lt_one)) (by norm_num))

/-- The off-diagonal bound for the concrete linearized collision action and microscopic
transport. The collision and transport estimates use their respective Dirichlet and weighted
velocity norms. -/
theorem exists_guoModeCoupling_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ξ : Vel 3) (δ p : ℝ) (hp : p ≤ 0) :
    ∃ C₁ CM : ℝ, 0 ≤ C₁ ∧ 0 ≤ CM ∧ ∀ f : (modeTransport ξ).domain, ∀ {l},
      IsModeCollisionAction K f l →
      let P := modeMacroSpace.starProjection
      let g := modeTransport ξ f -
        modeTransport ξ ⟨P f, modeMacroSpace_le_transportDomain ξ
          (modeMacroSpace.starProjection_apply_mem f)⟩
      ‖guoModeMicro ξ δ (l - g)‖ + ‖(guoModeMacro ξ δ + (guoModeMacro ξ δ).adjoint) g‖ ≤
        C₁ * Real.sqrt (modeCollisionDissipation K f) + CM * modeMicroscopicSeminorm p hp f := by
  obtain ⟨C₁, hC₁, hC⟩ := exists_norm_guoModeInteraction_collision_le hK ξ δ
  obtain ⟨CM, hCM, hM⟩ := exists_guoModeTransportCoupling_le ξ δ p hp
  refine ⟨C₁, CM, hC₁, hCM, fun f l hl ↦ ?_⟩
  dsimp only
  let g := modeTransport ξ f -
    modeTransport ξ ⟨modeMacroSpace.starProjection f, modeMacroSpace_le_transportDomain ξ
      (modeMacroSpace.starProjection_apply_mem f)⟩
  have h₁ : guoModeMicro ξ δ l = guoModeInteraction ξ δ l := by
    simp only [guoModeMicro, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, hl.starProjection_eq_zero hK, sub_zero]
  have h₂ := norm_sub_le (guoModeMicro ξ δ l) (guoModeMicro ξ δ g)
  rw [h₁] at h₂
  have h₃ : ‖guoModeMicro ξ δ g‖ + ‖(guoModeMacro ξ δ + (guoModeMacro ξ δ).adjoint) g‖ ≤
      CM * modeMicroscopicSeminorm p hp f := hM f
  have h₄ := hC hl
  change ‖guoModeMicro ξ δ (l - g)‖ + ‖(guoModeMacro ξ δ + (guoModeMacro ξ δ).adjoint) g‖ ≤ _
  rw [map_sub, h₁]
  linarith only [h₂, h₃, h₄]

/-- If `x ≤ b / (a + 1)` with `a, b ≥ 0`, then `x a ≤ b`. -/
private theorem mul_le_of_le_div_succ {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ b / (a + 1)) : x * a ≤ b := by
  refine (mul_le_mul_of_nonneg_right h ha).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hb]

/-- For each nonzero frequency, the homogeneous linearized equation dissipates both
the weighted microscopic mode and the macroscopic projection in the modified energy of
the Guo rows. The entropy is equivalent to the ordinary velocity Hilbert norm squared. -/
theorem exists_guoMode_modifiedEntropy_dissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : γ + 2 * s ≤ 0) {ξ : Vel 3} (hξ : ξ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε lm : ℝ, 0 < ε ∧ 0 < lm ∧
      let Q := (guoModeMicro ξ δ).modifiedEntropyOperator (guoModeMacro ξ δ) ε
      (∀ f : VelocityMode, (1 / 4 : ℝ) * ‖f‖ ^ 2 ≤ ⟪Q f, f⟫ ∧
        ⟪Q f, f⟫ ≤ (3 / 4 : ℝ) * ‖f‖ ^ 2) ∧
      ∀ f : (modeTransport ξ).domain, ∀ {l},
        IsModeCollisionAction K f l →
        let g := l - modeTransport ξ f
        ⟪Q g, (f : VelocityMode)⟫ + ⟪Q f, g⟫ ≤
          -(lm * modeMicroscopicSeminorm ((γ + 2 * s) / 2)
              (div_nonpos_of_nonpos_of_nonneg hsoft zero_le_two) f ^ 2 +
            ε * (guoModeRate ξ δ / 2) * ‖modeMacroSpace.starProjection f‖ ^ 2) := by
  let p := (γ + 2 * s) / 2
  let hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsoft zero_le_two
  let A := guoModeMicro ξ δ
  let C := guoModeMacro ξ δ
  let m := modeMicroscopicSeminorm p hp
  let k := ‖guoModeInteraction ξ δ‖
  let b := ‖weightedModeMacroTransport ξ (-p)‖ * ‖weightedGuoModeInteraction ξ δ p‖
  let c := ‖weightedModeMacroTransport ξ 0‖ * ‖weightedGuoModeInteraction ξ δ p‖
  let LM := guoModeRate ξ δ
  have hLM : 0 < LM := guoModeRate_pos hξ hδ
  have hA := guoMode_isHypocoerciveCompensator ξ hδ.le p hp
  obtain ⟨lm₀, hlm, hMicro⟩ := exists_modeMicroscopicSeminorm_le_dissipation hK hsoft
  obtain ⟨C₁, CM, hC₁, hCM, hCoupling⟩ := exists_guoModeCoupling_le hK ξ δ p hp
  let Z := CM + c
  let r := (LM / 2) / (Z + 1)
  let r₁ := (LM / 2) / (C₁ + 1)
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZ : 0 ≤ Z := add_nonneg hCM hc
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  have hR : r * Z ≤ LM / 2 := mul_le_of_le_div_succ hZ (by positivity) le_rfl
  have hR₁ : r₁ * C₁ ≤ LM / 2 := mul_le_of_le_div_succ hC₁ (by positivity) le_rfl
  let B := lm₀ * C₁ / (2 * r₁) + (b + Z / (2 * r))
  have hB : 0 ≤ B := by dsimp only [B, b]; positivity
  let ε := min (r₁ / (C₁ + 1)) (min ((1 / 4) / (k + 1)) ((lm₀ / 2) / (B + 1)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₁ : ε * C₁ ≤ 2 * r₁ :=
    (mul_le_of_le_div_succ hC₁ hr₁.le (min_le_left _ _)).trans (by linarith only [hr₁])
  have hεk : ε * k ≤ 1 / 4 :=
    mul_le_of_le_div_succ (norm_nonneg _) (by norm_num)
      ((min_le_right _ _).trans (min_le_left _ _))
  have hεB : ε * B ≤ lm₀ / 2 :=
    mul_le_of_le_div_succ hB (by positivity) ((min_le_right _ _).trans (min_le_right _ _))
  let Q := A.modifiedEntropyOperator C ε
  refine ⟨ε, lm₀ / 2, hε, by positivity, ?_, ?_⟩
  · intro f
    have hL := hA.le_re_inner_modifiedEntropyOperator hε.le f
    have hU := hA.re_inner_modifiedEntropyOperator_le hε.le f
    change (1 / 2 - ε * k) * ‖f‖ ^ 2 ≤ ⟪Q f, f⟫ at hL
    change ⟪Q f, f⟫ ≤ (1 / 2 + ε * k) * ‖f‖ ^ 2 at hU
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hεk]) (sq_nonneg _)).trans hL,
      hU.trans (mul_le_mul_of_nonneg_right (by linarith only [hεk]) (sq_nonneg _))⟩
  · intro f l hl
    let d := modeCollisionDissipation K f
    let P := modeMacroSpace.starProjection
    have hP : P f ∈ (modeTransport ξ).domain :=
      modeMacroSpace_le_transportDomain ξ (modeMacroSpace.starProjection_apply_mem _)
    have hskew (u v : (modeTransport ξ).domain) :
        ⟪modeTransport ξ u, (v : VelocityMode)⟫ = -⟪(u : VelocityMode), modeTransport ξ v⟫ :=
      eq_neg_of_add_eq_zero_left (inner_modeTransport_add_eq_zero ξ u v)
    have hd : d ≤ -⟪l, (f : VelocityMode)⟫ := by
      rw [hl.inner_self, neg_neg]
    have h := hA.re_inner_modifiedEntropyOperator_add_le hskew hlm.le hc hC₁ hCM hε.le
      hr hr₁ hε₁ f hP (hl.starProjection_eq_zero hK) hd (hMicro hl) (hCoupling f hl)
    let g := l - modeTransport ξ f
    change ⟪Q g, (f : VelocityMode)⟫ + ⟪Q f, g⟫ ≤
      -((lm₀ * (1 - ε * C₁ / (2 * r₁)) - ε * (b + Z / (2 * r))) * m f ^ 2 +
        ε * (LM - Z * r / 2 - C₁ * r₁ / 2) * ‖P f‖ ^ 2) at h
    have hB₁ : lm₀ / 2 ≤ lm₀ * (1 - ε * C₁ / (2 * r₁)) - ε * (b + Z / (2 * r)) := by
      dsimp only [B] at hεB
      linarith only [hεB,
        show ε * (lm₀ * C₁ / (2 * r₁) + (b + Z / (2 * r))) =
          lm₀ * (ε * C₁ / (2 * r₁)) + ε * (b + Z / (2 * r)) by ring]
    have hB₂ : LM / 2 ≤ LM - Z * r / 2 - C₁ * r₁ / 2 := by
      nlinarith only [hR, hR₁]
    have hFinal := add_le_add (mul_le_mul_of_nonneg_right hB₁ (sq_nonneg (m f)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB₂ hε.le) (sq_nonneg ‖P f‖))
    exact h.trans (neg_le_neg hFinal)

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

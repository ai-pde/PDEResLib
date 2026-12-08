import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticWeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».SpatialWeight
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.SegmentGeometry

/-! # Weight estimates at the Taylor points of a collision -/

open PDEResLib Set
open scoped ContDiff RealInnerProductSpace

namespace KineticTheory.Boltzmann.AMUXY.ARMA

private theorem bracket_le_six_mul {E : Type*} [NormedAddCommGroup E]
    {x y a : E} (h : ‖x - a‖ ≤ 2 * ‖y - a‖) :
    bracket x ≤ (6 * bracket a) * bracket y := by
  have hx := norm_add_le (x - a) a
  rw [sub_add_cancel] at hx
  have hy := norm_sub_le y a
  have ha := one_le_bracket a
  have hb := one_le_bracket y
  have hpa := le_mul_of_one_le_right (show 0 ≤ bracket a by positivity) hb
  have hpy := le_mul_of_one_le_left (show 0 ≤ bracket y by positivity) ha
  calc
    _ ≤ 1 + ‖x‖ := bracket_le_one_add _
    _ ≤ 1 + 2 * bracket y + 3 * bracket a := by
      linarith [norm_le_bracket y, norm_le_bracket a]
    _ ≤ _ := by linarith

private theorem rpow_le_of_two_comparisons {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hxy : x ≤ c * y) (hyx : y ≤ c * x) (p : ℝ) :
    x ^ p ≤ c ^ |p| * y ^ p := by
  by_cases hp : 0 ≤ p
  · rw [abs_of_nonneg hp, ← Real.mul_rpow hc.le hy.le]
    exact Real.rpow_le_rpow hx.le hxy hp
  · have hyx' : y / c ≤ x := (div_le_iff₀ hc).2 (by linarith only [hyx])
    rw [abs_of_neg (lt_of_not_ge hp), Real.rpow_neg hc.le, mul_comm, ← div_eq_mul_inv,
      ← Real.div_rpow hy.le hc.le]
    exact Real.rpow_le_rpow_of_nonpos (div_pos hy hc) hyx' (le_of_not_ge hp)

private theorem norm_toLp_sub_zero (x v u : Vel 3) :
    ‖WithLp.toLp 2 (x, v) - WithLp.toLp 2 (0, u)‖ ^ 2 = ‖x‖ ^ 2 + ‖v - u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x - 0‖ ^ 2 + ‖v - u‖ ^ 2 = _
  rw [sub_zero]

private theorem bracket_toLp_zero (u : Vel 3) :
    bracket (WithLp.toLp 2 ((0 : Vel 3), u)) = bracket u := by
  unfold bracket
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change Real.sqrt (1 + (‖(0 : Vel 3)‖ ^ 2 + ‖u‖ ^ 2)) = Real.sqrt (1 + ‖u‖ ^ 2)
  simp

private theorem exists_norm_iteratedFDeriv_spatialVelocityWeight_of_relative
    (α ℓ : ℝ) (k : ℕ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v u w : Vel 3},
      ‖w - u‖ ≤ 2 * ‖v - u‖ → ‖v - u‖ ≤ 2 * ‖w - u‖ → ∀ x : Vel 3,
      ‖iteratedFDeriv ℝ k (spatialVelocityWeight α ℓ) (WithLp.toLp 2 (x, w))‖ ≤
        C * bracket u ^ (α + |ℓ - (k : ℝ)|) *
          (bracket v ^ (-(k : ℝ)) * spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))) := by
  obtain ⟨A, hA, hd⟩ := exists_norm_iteratedFDeriv_spatialVelocityWeight_le α ℓ k
  let p : ℝ := ℓ - (k : ℝ)
  refine ⟨A * (6 : ℝ) ^ (α + |p|), by positivity, fun {v u w} hvw hwv x => ?_⟩
  let z : HilbertPhase := WithLp.toLp 2 (x, v)
  let y : HilbertPhase := WithLp.toLp 2 (x, w)
  let a : HilbertPhase := WithLp.toLp 2 (0, u)
  have lift_le (v₁ v₂ : Vel 3) (h : ‖v₁ - u‖ ≤ 2 * ‖v₂ - u‖) :
      ‖WithLp.toLp 2 (x, v₁) - a‖ ≤ 2 * ‖WithLp.toLp 2 (x, v₂) - a‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    simp only [← sq]
    rw [mul_pow, norm_toLp_sub_zero, norm_toLp_sub_zero]
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [hs, sq_nonneg ‖x‖]
  have hc : 0 < 6 * bracket u := mul_pos (by norm_num) (bracket_pos u)
  have hv := rpow_le_of_two_comparisons (bracket_pos w) (bracket_pos v) hc
    (bracket_le_six_mul hvw) (bracket_le_six_mul hwv) p
  have hz : bracket y ^ (-α) ≤ (6 * bracket u) ^ α * bracket z ^ (-α) := by
    have hey : bracket y ≤ (6 * bracket u) * bracket z := by
      rw [← bracket_toLp_zero u]
      exact bracket_le_six_mul (lift_le w v hvw)
    have hez : bracket z ≤ (6 * bracket u) * bracket y := by
      rw [← bracket_toLp_zero u]
      exact bracket_le_six_mul (lift_le v w hwv)
    simpa only [abs_neg, abs_of_nonneg hα] using
      rpow_le_of_two_comparisons (bracket_pos y) (bracket_pos z) hc hey hez (-α)
  change ‖iteratedFDeriv ℝ k (spatialVelocityWeight α ℓ) y‖ ≤ _
  refine (hd y).trans ?_
  change A * bracket w ^ (-(k : ℝ)) * (bracket w ^ ℓ * bracket y ^ (-α)) ≤
    A * 6 ^ (α + |p|) * bracket u ^ (α + |p|) *
      (bracket v ^ (-(k : ℝ)) * (bracket v ^ ℓ * bracket z ^ (-α)))
  have hcombine (b : Vel 3) (d : ℝ) :
      bracket b ^ (-(k : ℝ)) * (bracket b ^ ℓ * d) = bracket b ^ p * d := by
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos b), neg_add_eq_sub]
  rw [mul_assoc A, hcombine w, hcombine v]
  calc
    _ ≤ A * ((6 * bracket u) ^ |p| * bracket v ^ p *
        ((6 * bracket u) ^ α * bracket z ^ (-α))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hv hz (bracket_rpow_nonneg y _) (by
          exact mul_nonneg (Real.rpow_nonneg hc.le _) (bracket_rpow_nonneg v _))) hA
    _ = A * ((6 * bracket u) ^ α * (6 * bracket u) ^ |p|) *
        (bracket v ^ p * bracket z ^ (-α)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (bracket_pos u).le]
      ring

/-- Lemma 4.8, (4.13), on the angular support of the kernel. The estimate in phase operator norm
also controls the velocity Hessian. -/
theorem exists_norm_secondFDeriv_spatialVelocityWeight_on_collision_segment
    (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v u σ w : Vel 3}, ‖σ‖ = 1 → 0 ≤ ⟪v - u, σ⟫ →
      w ∈ segment ℝ v (postVel v u σ) → ∀ x : Vel 3,
      ‖iteratedFDeriv ℝ 2 (spatialVelocityWeight α ℓ) (WithLp.toLp 2 (x, w))‖ ≤
        C * bracket u ^ (α + |ℓ - 2|) *
          (bracket v ^ (-2 : ℝ) * spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_spatialVelocityWeight_of_relative α ℓ 2 hα
  refine ⟨C, hC, fun {v u σ w} hσ hfw hw x => ?_⟩
  have h₁ := norm_sub_le_of_mem_segment_postVel hσ.le hw
  have h₂ := norm_sub_sq_le_two_mul_of_mem_segment_postVel hσ hw hfw
  simpa only [Nat.cast_ofNat] using h (v := v) (u := u) (w := w)
    (by linarith [norm_nonneg (v - u)])
    (nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith only [h₂, sq_nonneg ‖w -
      u‖])) x

private theorem norm_postVel_sub_eq_mul_sin (v u σ : Vel 3) (hσ : ‖σ‖ = 1) :
    ‖postVel v u σ - v‖ = ‖v - u‖ * Real.sin (deviationAngle (v - u) σ / 2) := by
  have hθ : 0 ≤ deviationAngle (v - u) σ := Real.arccos_nonneg _
  have hθ' : deviationAngle (v - u) σ ≤ Real.pi := Real.arccos_le_pi _
  have hs : 0 ≤ Real.sin (deviationAngle (v - u) σ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hs)).1
  rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ, mul_pow,
    Real.sin_sq_eq_half_sub, show 2 * (deviationAngle (v - u) σ / 2) =
      deviationAngle (v - u) σ by ring]
  have hc := abs_le.1 (abs_inner_div_norm_le_one (v - u) hσ)
  rw [deviationAngle, Real.cos_arccos hc.1 hc.2]
  ring

private theorem norm_sub_postVelStar_comparable {v u σ w : Vel 3}
    (hσ : ‖σ‖ = 1) (hfw : 0 ≤ ⟪v - u, σ⟫) (hw : w ∈ segment ℝ v (postVel v u σ)) :
    ‖w - postVelStar v u σ‖ ≤ 2 * ‖v - postVelStar v u σ‖ ∧
      ‖v - postVelStar v u σ‖ ≤ ‖w - postVelStar v u σ‖ := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨τ, hτ, rfl⟩ := hw
  rw [AffineMap.lineMap_apply_module']
  let a := postVel (v - u) 0 σ
  let b := postVelStar (v - u) 0 σ
  have he : τ • (postVel v u σ - v) + v - postVelStar v u σ = a - τ • b := by
    rw [postVel_sub_self_eq_neg, smul_neg, add_comm, ← sub_eq_add_neg, sub_right_comm,
      sub_postVelStar]
  rw [he, sub_postVelStar]
  change ‖a - τ • b‖ ≤ 2 * ‖a‖ ∧ ‖a‖ ≤ ‖a - τ • b‖
  have hb : ‖b‖ ≤ ‖a‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_postVelStar_zero_sq _ hσ,
      norm_postVel_zero_sq _ hσ]
    nlinarith only [mul_nonneg (norm_nonneg (v - u)) hfw]
  have hab : ⟪a, b⟫ = 0 := inner_postVel_zero_postVelStar_zero _ hσ
  refine ⟨(norm_sub_le _ _).trans ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hτ.1]
    linarith only [mul_le_of_le_one_left (norm_nonneg b) hτ.2, hb]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      real_inner_smul_right, hab, mul_zero, mul_zero, sub_zero]
    linarith only [sq_nonneg ‖τ • b‖]

/-- The first weight increment, with the polynomial factor at
either endpoint of the partner velocity. -/
theorem exists_abs_spatialVelocityWeight_postVel_sub_le_either (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {v u σ : Vel 3}, ‖σ‖ = 1 → 0 ≤ ⟪v - u, σ⟫ → ∀ (o : Bool) (x : Vel 3),
      |spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, postVel v u σ)) -
        spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))| ≤
        C * Real.sin (deviationAngle (v - u) σ / 2) * ‖v - u‖ *
          bracket (if o then postVelStar v u σ else u) ^ (α + |ℓ - 1|) *
          (bracket v ^ (-1 : ℝ) * spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))) := by
  obtain ⟨C, hC, hd⟩ :=
    exists_norm_iteratedFDeriv_spatialVelocityWeight_of_relative α ℓ 1 hα
  refine ⟨C, hC, fun {v u σ} hσ hfw o x => ?_⟩
  let z : HilbertPhase := WithLp.toLp 2 (x, v)
  let p : HilbertPhase := WithLp.toLp 2 (x, postVel v u σ)
  let W := spatialVelocityWeight α ℓ
  let U := if o then postVelStar v u σ else u
  let R := bracket U ^ (α + |ℓ - 1|) * (bracket v ^ (-1 : ℝ) * W z)
  have hW : Differentiable ℝ W := by
    have hV := (contDiff_bracket_rpow (E := Vel 3) ℓ).comp
      (WithLp.sndL 2 ℝ (Vel 3) (Vel 3)).contDiff
    exact (hV.mul (contDiff_bracket_rpow (E := HilbertPhase) (-α))).differentiable (by simp)
  have hb (y : HilbertPhase) (hy : y ∈ segment ℝ z p) : ‖fderiv ℝ W y‖ ≤ C * R := by
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨τ, hτ, rfl⟩ := hy
    let w := AffineMap.lineMap v (postVel v u σ) τ
    have hw : w ∈ segment ℝ v (postVel v u σ) := lineMap_mem_segment ℝ v _ hτ
    have hcompare : ‖w - U‖ ≤ 2 * ‖v - U‖ ∧ ‖v - U‖ ≤ 2 * ‖w - U‖ := by
      cases o
      · change ‖w - u‖ ≤ 2 * ‖v - u‖ ∧ ‖v - u‖ ≤ 2 * ‖w - u‖
        have h₁ := norm_sub_le_of_mem_segment_postVel hσ.le hw
        have h₂ := norm_sub_sq_le_two_mul_of_mem_segment_postVel hσ hw hfw
        exact ⟨by linarith [norm_nonneg (v - u)],
          nonneg_le_nonneg_of_sq_le_sq (by positivity)
            (by nlinarith only [h₂, sq_nonneg ‖w - u‖])⟩
      · change ‖w - postVelStar v u σ‖ ≤ 2 * ‖v - postVelStar v u σ‖ ∧
          ‖v - postVelStar v u σ‖ ≤ 2 * ‖w - postVelStar v u σ‖
        obtain ⟨h₁, h₂⟩ := norm_sub_postVelStar_comparable hσ hfw hw
        exact ⟨h₁, h₂.trans (by linarith [norm_nonneg (w - postVelStar v u σ)])⟩
    have he : AffineMap.lineMap z p τ = WithLp.toLp 2 (x, w) := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change (AffineMap.lineMap z p τ).fst = x
        rw [AffineMap.lineMap_apply_module']
        change τ • (x - x) + x = x
        simp
      · change (AffineMap.lineMap z p τ).snd = w
        rw [AffineMap.lineMap_apply_module']
        exact (AffineMap.lineMap_apply_module' v _ τ).symm
    rw [he, ← norm_iteratedFDeriv_one]
    simpa only [R, W, z, Nat.cast_one, mul_assoc] using
      hd hcompare.1 hcompare.2 x
  have hmean := (convex_segment z p).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hW y) hb (left_mem_segment ℝ z p) (right_mem_segment ℝ z p)
  have hnorm : ‖p - z‖ = ‖postVel v u σ - v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x - x‖ ^ 2 + ‖postVel v u σ - v‖ ^ 2 = _
    simp
  rw [Real.norm_eq_abs, hnorm, norm_postVel_sub_eq_mul_sin _ _ _ hσ] at hmean
  exact hmean.trans_eq (by dsimp only [R, W, U, z]; ring)

/-- Lemma 4.8, (4.12), with the partner weight at the outgoing velocity. -/
theorem exists_abs_spatialVelocityWeight_postVel_sub_le (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {v u σ : Vel 3}, ‖σ‖ = 1 → 0 ≤ ⟪v - u, σ⟫ → ∀ x : Vel 3,
      |spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, postVel v u σ)) -
        spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))| ≤
        C * Real.sin (deviationAngle (v - u) σ / 2) * ‖v - postVelStar v u σ‖ *
          bracket (postVelStar v u σ) ^ (α + |ℓ - 1|) *
          (bracket v ^ (-1 : ℝ) * spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_spatialVelocityWeight_postVel_sub_le_either α ℓ hα
  refine ⟨2 * C, by positivity, fun {v u σ} hσ hfw x => ?_⟩
  have hrelative : ‖v - u‖ ≤ 2 * ‖v - postVelStar v u σ‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sub_postVelStar,
      norm_postVel_zero_sq _ hσ]
    nlinarith only [sq_nonneg ‖v - u‖, mul_nonneg (norm_nonneg (v - u)) hfw]
  have hθ : 0 ≤ Real.sin (deviationAngle (v - u) σ / 2) := by
    have h₁ : 0 ≤ deviationAngle (v - u) σ := Real.arccos_nonneg _
    have h₂ : deviationAngle (v - u) σ ≤ Real.pi := Real.arccos_le_pi _
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h := hbound hσ hfw true x
  simp only [if_true] at h
  refine h.trans ?_
  rw [show 2 * C * Real.sin (deviationAngle (v - u) σ / 2) * ‖v - postVelStar v u σ‖ =
      C * Real.sin (deviationAngle (v - u) σ / 2) * (2 * ‖v - postVelStar v u σ‖) by ring]
  gcongr
  all_goals first
    | exact bracket_rpow_nonneg _ _
    | exact mul_nonneg (bracket_rpow_nonneg _ _)
        (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))
    | assumption

/-- The relative bracket weight increment is clipped at unit displacement.
The remaining polynomial loss can be placed at either collision partner. -/
theorem exists_abs_bracket_increment_clipped (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {v u σ : Vel 3}, ‖σ‖ = 1 → 0 ≤ ⟪v - u, σ⟫ → ∀ o : Bool,
      let w := postVel v u σ
      let y := if o then postVelStar v u σ else u
      |bracket w ^ β - bracket v ^ β| ≤
        C * bracket y ^ max |β - 1| |β| * bracket v ^ β * min ‖w - v‖ 1 := by
  obtain ⟨A, hA, hout⟩ := exists_abs_spatialVelocityWeight_postVel_sub_le 0 β le_rfl
  let D := max (|β| * (6 : ℝ) ^ |β - 1|) A
  let C := max D ((6 : ℝ) ^ |β| + 1)
  refine ⟨C, by dsimp only [C]; positivity, fun {v u σ} hσ hfw o => ?_⟩
  let w := postVel v u σ
  let y := if o then postVelStar v u σ else u
  let p := max |β - 1| |β|
  let R := bracket y ^ p * bracket v ^ β
  have hR : 0 ≤ R := mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
  have hB : 0 ≤ D := le_trans hA (le_max_right _ _)
  have hC : D ≤ C := le_max_left _ _
  have hnorm (a : Vel 3) : bracket a ^ (β - 1) ≤ bracket a ^ β :=
    bracket_rpow_mono (by linarith)
  have hlinear : |bracket w ^ β - bracket v ^ β| ≤ C * R * ‖w - v‖ := by
    have hgain (l : ℝ) (hl : 0 ≤ l) (hld : l ≤ D) :
        l * bracket y ^ |β - 1| * bracket v ^ (β - 1) * ‖w - v‖ ≤ C * R * ‖w - v‖ := by
      have hy := bracket_rpow_mono (ξ := y) (le_max_left |β - 1| |β|)
      have hc := hld.trans hC
      calc
        _ ≤ C * bracket y ^ p * bracket v ^ β * ‖w - v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hc hy (bracket_rpow_nonneg _ _) (hB.trans hC))
              (hnorm v) (bracket_rpow_nonneg _ _)
              (mul_nonneg (hB.trans hC) (bracket_rpow_nonneg _ _))) (norm_nonneg _)
        _ = _ := by ring
    cases o
    · exact (abs_bracket_rpow_postVel_sub_le hσ hfw β).trans
        (hgain (|β| * (6 : ℝ) ^ |β - 1|) (by positivity) (le_max_left _ _))
    · have hout' := hout hσ hfw (0 : Vel 3)
      have he (z : Vel 3) : spatialVelocityWeight 0 β (WithLp.toLp 2 ((0 : Vel 3), z)) =
          bracket z ^ β := by
        simp only [spatialVelocityWeight, spatialWeight, neg_zero, Real.rpow_zero, mul_one]
        rfl
      simp only [he, zero_add] at hout'
      have hθ₀ : 0 ≤ deviationAngle (v - u) σ := Real.arccos_nonneg _
      have hθ₁ : deviationAngle (v - u) σ ≤ Real.pi := Real.arccos_le_pi _
      have hsin : 0 ≤ Real.sin (deviationAngle (v - u) σ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hd : Real.sin (deviationAngle (v - u) σ / 2) *
          ‖v - postVelStar v u σ‖ ≤ ‖w - v‖ := by
        rw [sub_postVelStar, norm_postVel_sub_eq_mul_sin v u σ hσ, mul_comm ‖v - u‖]
        exact mul_le_mul_of_nonneg_left (norm_postVel_zero_le hσ) hsin
      have hweight : bracket v ^ (-1 : ℝ) * bracket v ^ β = bracket v ^ (β - 1) := by
        rw [← Real.rpow_add (bracket_pos _)]
        congr 1
        ring
      rw [hweight] at hout'
      refine hout'.trans (?_ : _ ≤ _)
      refine le_trans ?_ (hgain A hA (le_max_right _ _))
      change A * Real.sin (deviationAngle (v - u) σ / 2) * ‖v - postVelStar v u σ‖ *
        bracket y ^ |β - 1| * bracket v ^ (β - 1) ≤ _
      calc
        _ = (A * bracket y ^ |β - 1| * bracket v ^ (β - 1)) *
            (Real.sin (deviationAngle (v - u) σ / 2) * ‖v - postVelStar v u σ‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd
          (mul_nonneg (mul_nonneg hA (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _))
  have h₁ : ‖w - y‖ ≤ 2 * ‖v - y‖ := by
    cases o
    · change ‖w - u‖ ≤ 2 * ‖v - u‖
      rw [show w - u = postVel (v - u) 0 σ by rw [← postVel_sub]]
      exact (norm_postVel_zero_le hσ).trans (by linarith [norm_nonneg (v - u)])
    · exact (norm_sub_postVelStar_comparable hσ hfw (right_mem_segment ℝ v w)).1
  have h₂ : ‖v - y‖ ≤ 2 * ‖w - y‖ := by
    cases o
    · change ‖v - u‖ ≤ 2 * ‖w - u‖
      rw [show w - u = postVel (v - u) 0 σ by rw [← postVel_sub]]
      linarith [half_norm_le_norm_postVel_zero hσ hfw]
    · change ‖v - postVelStar v u σ‖ ≤ 2 * ‖w - postVelStar v u σ‖
      exact (norm_sub_postVelStar_comparable hσ hfw (right_mem_segment ℝ v w)).2.trans
        (by linarith [norm_nonneg (w - postVelStar v u σ)])
  have hw : bracket w ≤ (6 * bracket y) * bracket v :=
    bracket_le_six_mul (by linarith [norm_le_norm_sub_add w y, norm_sub_le v y])
  have hv : bracket v ≤ (6 * bracket y) * bracket w :=
    bracket_le_six_mul (by linarith [norm_le_norm_sub_add v y, norm_sub_le w y])
  have hp₁ := rpow_le_of_two_comparisons (bracket_pos w) (bracket_pos v)
    (mul_pos (by norm_num) (bracket_pos y)) hw hv β
  have hbound : |bracket w ^ β - bracket v ^ β| ≤ C * R := by
    have hy := bracket_rpow_mono (ξ := y) (le_max_right |β - 1| |β|)
    have hy₁ := Real.one_le_rpow (one_le_bracket y)
      ((abs_nonneg _).trans (le_max_right |β - 1| |β|))
    rw [Real.mul_rpow (by norm_num) (bracket_pos _).le] at hp₁
    calc
      _ ≤ bracket w ^ β + bracket v ^ β := by
        simpa only [abs_of_nonneg (bracket_rpow_nonneg _ _)] using
          abs_sub (bracket w ^ β) (bracket v ^ β)
      _ ≤ (6 : ℝ) ^ |β| * R + R := add_le_add
        (hp₁.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (by norm_num) _))
          (bracket_rpow_nonneg _ _)).trans_eq (by dsimp only [R]; ring)))
        (le_mul_of_one_le_left (bracket_rpow_nonneg _ _) hy₁)
      _ = ((6 : ℝ) ^ |β| + 1) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR
  calc
    |bracket w ^ β - bracket v ^ β| ≤ min (C * R * ‖w - v‖) (C * R) :=
      le_min hlinear hbound
    _ = C * R * min ‖w - v‖ 1 := by
      rw [mul_min_of_nonneg _ _ (mul_nonneg (hB.trans hC) hR), mul_one]
    _ = C * bracket y ^ p * bracket v ^ β * min ‖w - v‖ 1 := by
      dsimp only [R]
      ring

end KineticTheory.Boltzmann.AMUXY.ARMA

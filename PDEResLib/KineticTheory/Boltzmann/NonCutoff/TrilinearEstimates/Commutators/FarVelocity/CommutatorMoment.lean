import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.Estimate.WeightCommutator

/-! # Angular moment with a polynomial weight and a Gaussian partner -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- AMUXY JFA 2012, Proposition 3.13. A Gaussian at an incoming or
outgoing partner controls the clipped angular displacement. For negative
`γ + 2s` the Gaussian can transfer the decay to either incoming velocity. -/
theorem exists_lintegral_gaussian_clippedWeightMoment_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hs₀ : 0 ≤ s) (hs : s < 1)
    (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (v u : V) (R : ℝ), 0 < R → ∀ y : S → V,
      (∀ σ, ‖v - y σ‖ ≤ ‖v - u‖ ∧ ‖u - y σ‖ ≤ ‖v - u‖) →
      (∫⁻ σ : S, ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        bracket (v - u) ^ γ * M (y σ) ^ ρ *
        min (‖postVelStar (v - u) 0 σ‖ ^ 2) (R ^ 2)) ∂sphereMeasure 3) ≤
        D * ENNReal.ofReal ((R ^ (2 - 2 * s)) *
          if 0 ≤ β then bracket v ^ β * bracket u ^ β
          else min (bracket v ^ β) (bracket u ^ β)) := by
  intro β
  let W (v u : V) := if 0 ≤ β then bracket v ^ β * bracket u ^ β
    else min (bracket v ^ β) (bracket u ^ β)
  have hW (v u : V) : 0 ≤ W v u := by
    unfold W
    split_ifs
    · exact mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
    · exact le_min (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
  have hpt : ∃ A : ℝ, 0 ≤ A ∧ ∀ v u y : V, ‖v - y‖ ≤ ‖v - u‖ → ‖u - y‖ ≤ ‖v - u‖ →
      bracket (v - u) ^ β * M y ^ ρ ≤ A * W v u := by
    by_cases hβ : 0 ≤ β
    · obtain ⟨A, hA, hb⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 0 hρ
      refine ⟨2 ^ (β / 2) * A, by positivity, fun v u y _ _ ↦ ?_⟩
      have hm : M y ^ ρ ≤ A := by simpa using hb 0 y
      have h := rpow_bracket_le_mul (v - u) v β
      rw [sub_sub_cancel_left, bracket_neg, abs_of_nonneg hβ] at h
      simp only [W, ite_eq_left hβ]
      refine (mul_le_mul h hm (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
        (mul_nonneg (mul_nonneg (by positivity) (bracket_rpow_nonneg _ _))
          (bracket_rpow_nonneg _ _))).trans_eq ?_
      ring
    · obtain ⟨A, hA, hb⟩ := exists_bracket_rpow_mul_maxwellian_rpow_le_of_norm_sub_le
        3 (le_of_not_ge hβ) hρ
      refine ⟨A, hA, fun v u y hv hu ↦ ?_⟩
      simp only [W, ite_eq_right hβ, mul_min_of_nonneg _ _ hA]
      exact le_min (hb v y (v - u) hv) (hb u y (v - u) hu)
  obtain ⟨A, hA, hb⟩ := hpt
  let E := angularMomentConst 3 s
  have hE : 0 ≤ E := angularMomentConst_nonneg hs
  refine ⟨C * ENNReal.ofReal (A * E), by finiteness, fun v u R hR y hy ↦ ?_⟩
  let z := v - u
  let b (σ : S) := K.ang (⟪z, (σ : V)⟫ / ‖z‖)
  let m (σ : S) := min (‖postVelStar z 0 σ‖ ^ 2) (R ^ 2)
  let P := A * W v u * bracket z ^ (-(2 * s))
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hA (hW v u)) (bracket_rpow_nonneg _ _)
  have hm : Measurable (fun σ ↦ ENNReal.ofReal (b σ * m σ)) :=
    ((hK.measurable_ang.comp (by fun_prop)).mul (by unfold m; fun_prop)).ennreal_ofReal
  change (∫⁻ σ : S, ENNReal.ofReal (b σ * bracket z ^ γ * M (y σ) ^ ρ * m σ)
    ∂sphereMeasure 3) ≤ _
  refine (lintegral_mono (g := fun σ ↦ ENNReal.ofReal P * ENNReal.ofReal (b σ * m σ))
    fun σ ↦ ?_).trans ?_
  · have h := mul_le_mul_of_nonneg_right (hb v u (y σ) (hy σ).1 (hy σ).2)
      (bracket_rpow_nonneg z (-(2 * s)))
    rw [mul_right_comm, ← Real.rpow_add (bracket_pos z),
      show β + -(2 * s) = γ by dsimp only [β]; ring] at h
    change _ ≤ ENNReal.ofReal P * ENNReal.ofReal (b σ * m σ)
    rw [← ENNReal.ofReal_mul hP]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (bracket z ^ γ * M (y σ) ^ ρ) * (b σ * m σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_nonneg (K.ang_nonneg _)
        (le_min (sq_nonneg _) (sq_nonneg _)))
  · rw [lintegral_const_mul _ hm]
    refine (mul_le_mul_right
      (hK.lintegral_sphere_min_postVelStar_le (by decide) hs z hR) _).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul hP, mul_assoc (C : ℝ≥0∞),
      ← ENNReal.ofReal_mul (mul_nonneg hA hE)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    change P * (E * R ^ (2 - 2 * s) * ‖z‖ ^ (2 * s)) ≤ A * E * (R ^ (2 - 2 * s) * W v u)
    have hnorm : bracket z ^ (-(2 * s)) * ‖z‖ ^ (2 * s) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg z) (norm_le_bracket z) (by linarith))
        (bracket_rpow_nonneg _ _)).trans_eq ?_
      rw [← Real.rpow_add (bracket_pos z), neg_add_cancel, Real.rpow_zero]
    calc
      _ = (A * E * (R ^ (2 - 2 * s) * W v u)) *
          (bracket z ^ (-(2 * s)) * ‖z‖ ^ (2 * s)) := by dsimp only [P]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hA hE)
        (mul_nonneg (Real.rpow_nonneg hR.le _) (hW v u))) hnorm

/-- Pointwise bound for the Gaussian times the squared increment of the weight. -/
private theorem gaussian_weightIncrement_sq_pointwise {K : CollisionKernel 3}
    (hfwd : IsForwardSupported K) {γ ℓ ρ A E : ℝ} (hE : 0 ≤ E)
    (hAbsorb : ∀ y : V, bracket y ^ (2 * max |ℓ - 1| ℓ) * M y ^ (ρ / 2) ≤ E)
    (v u : V) (o : Bool) (σ : S)
    (hweightBound : 0 ≤ ⟪v - u, (σ : V)⟫ →
      |bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ| ≤
        A * bracket (if o then postVelStar v u σ else u) ^ (max |ℓ - 1| ℓ) *
          bracket v ^ (ℓ - 1) * min ‖postVel v u σ - v‖ (bracket v)) :
    let z := v - u
    let y := fun σ : S ↦ if o then postVelStar v u σ else u
    let b := fun σ : S ↦ K.ang (⟪z, (σ : V)⟫ / ‖z‖)
    let w := postVel v u
    let m := fun σ : S ↦ min (‖postVelStar z 0 σ‖ ^ 2) (bracket v ^ 2)
    let Q := fun σ : S ↦ b σ * bracket z ^ γ * M (y σ) ^ (ρ / 2) * m σ
    let P := A ^ 2 * E
    let B := P * bracket v ^ (2 * (ℓ - 1))
    ENNReal.ofReal (b σ * bracket z ^ γ * M (y σ) ^ ρ *
      (bracket (w σ) ^ ℓ - bracket v ^ ℓ) ^ 2) ≤ ENNReal.ofReal B * ENNReal.ofReal (Q σ) := by
  intro z y b w m Q P B
  let T (σ : S) := ENNReal.ofReal (Q σ)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg _) hE) (bracket_rpow_nonneg _ _)
  change _ ≤ ENNReal.ofReal B * T σ
  by_cases hf : 0 ≤ ⟪z, (σ : V)⟫
  · let p := max |ℓ - 1| ℓ
    have hweight := hweightBound hf
    have hδ : ‖w σ - v‖ = ‖postVelStar z 0 σ‖ := by
      dsimp only [w]
      rw [postVel_sub_self_eq_neg, norm_neg]
    have hmin : min ‖w σ - v‖ (bracket v) ^ 2 = m σ := by
      rw [hδ]
      dsimp only [m]
      rcases le_total ‖postVelStar z 0 σ‖ (bracket v) with h | h
      · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
      · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (bracket_pos _).le h 2)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hweight 2
    rw [sq_abs, mul_pow, mul_pow, mul_pow, hmin] at hsq
    have hp₂ : (bracket (y σ) ^ p) ^ (2 : ℕ) = bracket (y σ) ^ (p * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos (y σ)).le]
      rfl
    have hℓ₂ : (bracket v ^ (ℓ - 1)) ^ (2 : ℕ) = bracket v ^ ((ℓ - 1) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
      rfl
    rw [hp₂, hℓ₂] at hsq
    have hE' : bracket (y σ) ^ (p * 2) * M (y σ) ^ (ρ / 2) ≤ E := by
      simpa only [p, mul_comm] using hAbsorb (y σ)
    have hq (a : ℝ) : 0 ≤ M (y σ) ^ a := Real.rpow_nonneg (stdMaxwellian_pos _).le _
    have hQ : 0 ≤ Q σ := mul_nonneg (mul_nonneg
      (mul_nonneg (K.ang_nonneg _) (bracket_rpow_nonneg _ _)) (hq _))
      (le_min (sq_nonneg _) (sq_nonneg _))
    have hsplit : M (y σ) ^ ρ = M (y σ) ^ (ρ / 2) * M (y σ) ^ (ρ / 2) := by
      rw [← Real.rpow_add (stdMaxwellian_pos _), show ρ / 2 + ρ / 2 = ρ by ring]
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal (Q σ)
    rw [← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ b σ * bracket z ^ γ * M (y σ) ^ ρ *
          (A ^ 2 * bracket (y σ) ^ (p * 2) * bracket v ^ ((ℓ - 1) * 2) * m σ) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg
          (mul_nonneg (K.ang_nonneg _) (bracket_rpow_nonneg _ _)) (hq _))
      _ = (bracket (y σ) ^ (p * 2) * M (y σ) ^ (ρ / 2)) *
          (A ^ 2 * bracket v ^ (2 * (ℓ - 1)) * Q σ) := by
        rw [hsplit, mul_comm 2 (ℓ - 1)]
        unfold Q
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hE' (mul_nonneg
        (mul_nonneg (sq_nonneg _) (bracket_rpow_nonneg _ _)) hQ)).trans_eq (by unfold B P; ring)
  · have hz : 0 < ‖z‖ := norm_pos_iff.mpr (by intro hz; simp [hz] at hf)
    have ht := (abs_le.mp (abs_inner_div_norm_le_one z (norm_eq_of_mem_sphere σ))).1
    have hb : b σ = 0 := hfwd.ang_eq_zero ⟨ht, div_neg_of_neg_of_pos (lt_of_not_ge hf) hz⟩
    simp only [hb, zero_mul, ENNReal.ofReal_zero]
    exact bot_le

/-- AMUXY JFA 2012, Proposition 3.13. With a Gaussian at either partner,
one angularly integrated weight increment loses `s` powers of the bracket
in the second input. The sign of `γ + 2s` selects the product or the minimum. -/
theorem exists_lintegral_gaussian_weightIncrement_sq_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1) (γ ℓ : ℝ) (hℓ : 0 ≤ ℓ) {ρ : ℝ} (hρ : 0 < ρ) :
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (v u : V) (outgoing : Bool),
      (∫⁻ σ : S, ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        bracket (v - u) ^ γ * M (if outgoing then postVelStar v u σ else u) ^ ρ *
        (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ^ 2) ∂sphereMeasure 3) ≤
        D * ENNReal.ofReal (bracket v ^ (2 * (ℓ - s)) *
          if 0 ≤ β then bracket v ^ β * bracket u ^ β
          else min (bracket v ^ β) (bracket u ^ β)) := by
  intro β
  obtain ⟨A₀, hA₀, hIn⟩ := exists_bracket_postVel_sub_le_min ℓ hℓ
  obtain ⟨A₁, hA₁, hOut⟩ := exists_bracket_postVel_sub_le_min_outgoing ℓ hℓ
  obtain ⟨E, hE, hAbsorb⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le
    3 (2 * max |ℓ - 1| ℓ) (show 0 < ρ / 2 by positivity)
  obtain ⟨D, hD, hm⟩ := exists_lintegral_gaussian_clippedWeightMoment_le hK hs₀ hs γ
    (show 0 < ρ / 2 by positivity)
  let A := max A₀ A₁
  let P := A ^ 2 * E
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) hE
  refine ⟨ENNReal.ofReal P * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, fun v u o ↦ ?_⟩
  let z := v - u
  let y (σ : S) := if o then postVelStar v u σ else u
  let b (σ : S) := K.ang (⟪z, (σ : V)⟫ / ‖z‖)
  let w (σ : S) := postVel v u σ
  let m (σ : S) := min (‖postVelStar z 0 σ‖ ^ 2) (bracket v ^ 2)
  let Q (σ : S) := b σ * bracket z ^ γ * M (y σ) ^ (ρ / 2) * m σ
  let T (σ : S) := ENNReal.ofReal (Q σ)
  let B := P * bracket v ^ (2 * (ℓ - 1))
  have hB : 0 ≤ B := mul_nonneg hP (bracket_rpow_nonneg _ _)
  have hy₀ : Continuous y := by
    cases o
    · exact continuous_const
    · change Continuous (fun σ : S ↦ postVelStar v u σ)
      unfold postVelStar
      fun_prop
  have hm₀ : Measurable T := by
    have hb : Measurable b := hK.measurable_ang.comp (by unfold z; fun_prop)
    have hy : Continuous (fun σ ↦ M (y σ) ^ (ρ / 2)) := (continuous_maxwellian.comp hy₀).rpow_const
      (fun σ ↦ Or.inl (stdMaxwellian_pos (y σ)).ne')
    unfold T Q m
    exact ((hb.mul_const _).mul hy.measurable
      |>.mul (by unfold postVelStar; fun_prop)).ennreal_ofReal
  change (∫⁻ σ : S, ENNReal.ofReal
    (b σ * bracket z ^ γ * M (y σ) ^ ρ * (bracket (w σ) ^ ℓ - bracket v ^ ℓ) ^ 2)
    ∂sphereMeasure 3) ≤ _
  refine (lintegral_mono (g := fun σ ↦ ENNReal.ofReal B * T σ) fun σ ↦ ?_).trans ?_
  · have hAbs (y : V) : bracket y ^ (2 * max |ℓ - 1| ℓ) * M y ^ (ρ / 2) ≤ E := by
      simpa only [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hAbsorb 0 y
    refine gaussian_weightIncrement_sq_pointwise (γ := γ) (A := A) hfwd hE hAbs v u o σ ?_
    intro hf
    let p := max |ℓ - 1| ℓ
    have hstep (k : ℝ) (hk : k ≤ A) : k * bracket (y σ) ^ p * bracket v ^ (ℓ - 1) *
          min ‖w σ - v‖ (bracket v) ≤
        A * bracket (y σ) ^ p * bracket v ^ (ℓ - 1) * min ‖w σ - v‖ (bracket v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
        (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _))
        (le_min (norm_nonneg _) (bracket_pos _).le)
    cases o
    · exact (hIn v u σ hf).trans (hstep A₀ (le_max_left _ _))
    · exact (hOut v u σ hf).trans (hstep A₁ (le_max_right _ _))
  · have hdist (σ : S) : ‖v - y σ‖ ≤ ‖z‖ ∧ ‖u - y σ‖ ≤ ‖z‖ := by
      cases o
      · exact ⟨le_rfl, by simp only [y, Bool.false_eq_true, ite_false,
        sub_self, norm_zero, norm_nonneg]⟩
      · change ‖v - postVelStar v u σ‖ ≤ ‖z‖ ∧ ‖u - postVelStar v u σ‖ ≤ ‖z‖
        refine ⟨?_, ?_⟩
        · rw [sub_postVelStar]
          exact norm_postVel_zero_le (norm_eq_of_mem_sphere σ)
        · rw [norm_sub_rev, postVelStar_sub_self, norm_neg, postVel_sub_self_eq_neg, norm_neg]
          exact norm_postVelStar_zero_le _ (norm_eq_of_mem_sphere σ)
    rw [lintegral_const_mul _ hm₀]
    refine (mul_le_mul_right (hm v u (bracket v) (bracket_pos _) y hdist) _).trans_eq ?_
    let W := if 0 ≤ β then bracket v ^ β * bracket u ^ β else min (bracket v ^ β) (bracket u ^ β)
    change ENNReal.ofReal B * (D * ENNReal.ofReal (bracket v ^ (2 - 2 * s) * W)) =
      ENNReal.ofReal P * D * ENNReal.ofReal (bracket v ^ (2 * (ℓ - s)) * W)
    have he : B * (bracket v ^ (2 - 2 * s) * W) = P * (bracket v ^ (2 * (ℓ - s)) * W) := by
      dsimp only [B]
      rw [mul_assoc P, ← mul_assoc (bracket v ^ _), ← Real.rpow_add (bracket_pos v)]
      congr 3
      ring
    rw [mul_left_comm, ← ENNReal.ofReal_mul hB, he, ENNReal.ofReal_mul hP]
    ac_rfl

/-- Integrate an incoming product against an angular moment bound. -/
private theorem lintegral_incoming_product_mul_le {B : Z → ℝ≥0∞} (hB : Measurable B)
    {f g F G : V → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hF : Measurable F) (hG : Measurable G) {A : ℝ≥0∞}
    (h : ∀ v u : V, f u * g v * (∫⁻ σ : S, B ((v, u), σ) ∂sphereMeasure 3) ≤ A * (F u * G v)) :
    (∫⁻ x : Z, f x.1.2 * g x.1.1 * B x ∂((volume.prod volume).prod (sphereMeasure 3))) ≤
      A * ((∫⁻ u, F u) * ∫⁻ v, G v) := by
  have he : Measurable (fun x : Z ↦ f x.1.2 * g x.1.1 * B x) :=
    ((hf.comp (measurable_snd.comp measurable_fst)).mul
      (hg.comp (measurable_fst.comp measurable_fst))).mul hB
  rw [lintegral_prod _ he.aemeasurable, lintegral_prod _ he.lintegral_prod_right'.aemeasurable]
  have hc (v u : V) : Measurable (fun σ : S ↦ B ((v, u), σ)) :=
    hB.comp (measurable_const.prodMk measurable_id)
  simp_rw [lintegral_const_mul _ (hc _ _)]
  refine (lintegral_mono fun v ↦ lintegral_mono (h v)).trans_eq ?_
  have hv (v : V) : (∫⁻ u, A * (F u * G v)) = A * (∫⁻ u, F u) * G v := by
    simp_rw [mul_comm (F _) (G v), ← mul_assoc A]
    rw [lintegral_const_mul _ hF]
    ac_rfl
  simp_rw [hv]
  rw [lintegral_const_mul _ hG, mul_assoc]

/-- The integral of the squared weight increment with the regularized kernel, as an integral over
all velocities. -/
private theorem lintegral_regularized_weightIncrement_density
    {K : CollisionKernel 3} (hb : Measurable K.ang) (γ ℓ ρ : ℝ) (o : Bool)
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let R := K.regularizedPower γ
    let B (x : Z) := ENNReal.ofReal (K.ang (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
      bracket (x.1.1 - x.1.2) ^ γ * M (if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) ^ 2)
    (∫⁻ x : Z, ENNReal.ofReal (M (if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) ^ 2 *
      (f x.1.2 ^ 2 * g x.1.1 ^ 2)) ∂ R.collisionMeasure) =
      ∫⁻ x : Z, ENNReal.ofReal (f x.1.2 ^ 2) * ENNReal.ofReal (g x.1.1 ^ 2) * B x
        ∂((volume.prod volume).prod (sphereMeasure 3)) := by
  intro R B
  have hR : Measurable R.kin := by
    change Measurable (fun t : ℝ ↦ (1 + t ^ 2) ^ (γ / 2))
    fun_prop
  have hy : Measurable (fun x : Z ↦ if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) := by
    cases o
    · exact measurable_snd.comp measurable_fst
    · change Measurable (fun x : Z ↦ postVelStar x.1.1 x.1.2 x.2)
      unfold postVelStar
      fun_prop
  have hM : Measurable (M : V → ℝ) := continuous_maxwellian.measurable
  have hw : Measurable (fun x : Z ↦ bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) :=
    ((continuous_bracket_rpow ℓ).measurable.comp (by unfold postVel; fun_prop)).sub
      ((continuous_bracket_rpow ℓ).measurable.comp (measurable_fst.comp measurable_fst))
  let T (x : Z) := ENNReal.ofReal (M (if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) ^ ρ *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) ^ 2 *
      (f x.1.2 ^ 2 * g x.1.1 ^ 2))
  have hT : Measurable T := by
    have hfg : Measurable (fun x : Z ↦ f x.1.2 ^ 2 * g x.1.1 ^ 2) :=
      ((hf.comp (measurable_snd.comp measurable_fst)).pow_const 2).mul
        ((hg.comp (measurable_fst.comp measurable_fst)).pow_const 2)
    exact ((((hM.comp hy).pow_const _).mul (hw.pow_const 2)).mul hfg).ennreal_ofReal
  have hKt : Measurable (fun x : Z ↦ ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2)) :=
    (R.measurable_B_comp hR hb
    (show Measurable (fun x : Z ↦ x.1.1 - x.1.2) by fun_prop)
    (continuous_subtypeVal.measurable.comp measurable_snd)).ennreal_ofReal
  unfold CollisionKernel.collisionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hKt hT]
  apply lintegral_congr
  intro x
  have hkin : R.kin ‖x.1.1 - x.1.2‖ = bracket (x.1.1 - x.1.2) ^ γ := by
    simp only [R, CollisionKernel.regularizedPower, bracket_rpow_eq]
  simp only [Pi.mul_apply, T, B,
    ← ENNReal.ofReal_mul (R.B_nonneg _ _), ← ENNReal.ofReal_mul (sq_nonneg (f _)),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (f _)) (sq_nonneg (g _)))]
  rw [CollisionKernel.B, hkin]
  change ENNReal.ofReal (_ : ℝ) = ENNReal.ofReal (_ : ℝ)
  simp only [R, CollisionKernel.regularizedPower, div_eq_mul_inv]
  congr 1
  ring

/-- AMUXY JFA 2012, Proposition 3.13, the square of the input factor of
the regular-velocity gain term. The polynomial weight acts on `g` at its
incoming velocity. -/
theorem exists_lintegral_regularized_gaussian_weightIncrement_sq_mul_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs₀ : 0 ≤ s) (hs : s < 1) (γ ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (o : Bool) {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (M (if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) ^ ρ *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) ^ 2 *
        (f x.1.2 ^ 2 * g x.1.1 ^ 2)) ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (if 0 ≤ β then weightedVelocityEnergy β f * weightedVelocityEnergy (a + β) g
          else min (weightedVelocityEnergy 0 f * weightedVelocityEnergy (a + β) g)
            (weightedVelocityEnergy β f * weightedVelocityEnergy a g)) := by
  intro β a
  obtain ⟨D, hD, hAng⟩ := exists_lintegral_gaussian_weightIncrement_sq_le hK hfwd hs₀ hs γ ℓ hℓ hρ
  refine ⟨D, hD, fun o {f g} hf hg ↦ ?_⟩
  let B (x : Z) := ENNReal.ofReal (K.ang (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
    bracket (x.1.1 - x.1.2) ^ γ * M (if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) ^ ρ *
    (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) ^ 2)
  let F (p : ℝ) (u : V) := ENNReal.ofReal (bracket u ^ p * f u ^ 2)
  let G (p : ℝ) (v : V) := ENNReal.ofReal (bracket v ^ p * g v ^ 2)
  have hF (p : ℝ) : Measurable (F p) :=
    ((continuous_bracket_rpow _).measurable.mul (hf.pow_const 2)).ennreal_ofReal
  have hG (p : ℝ) : Measurable (G p) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  have hy : Measurable (fun x : Z ↦ if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2) := by
    cases o
    · exact measurable_snd.comp measurable_fst
    · change Measurable (fun x : Z ↦ postVelStar x.1.1 x.1.2 x.2)
      unfold postVelStar
      fun_prop
  have hM : Measurable (M : V → ℝ) := continuous_maxwellian.measurable
  have hw : Measurable (fun x : Z ↦ bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) :=
    ((continuous_bracket_rpow ℓ).measurable.comp (by unfold postVel; fun_prop)).sub
      ((continuous_bracket_rpow ℓ).measurable.comp (measurable_fst.comp measurable_fst))
  have hB : Measurable B := by
    have hb := hK.measurable_ang.comp (show Measurable (fun x : Z ↦
      ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) by fun_prop)
    have hz := (continuous_bracket_rpow (E := V) γ).measurable.comp
      (show Measurable (fun x : Z ↦ x.1.1 - x.1.2) by fun_prop)
    exact (((hb.mul hz).mul ((hM.comp hy).pow_const _)).mul (hw.pow_const 2)).ennreal_ofReal
  rw [lintegral_regularized_weightIncrement_density hK.measurable_ang γ ℓ ρ o hf hg]
  have hzeroF (v : V) : ENNReal.ofReal (f v ^ 2) = F 0 v := by simp [F]
  have hzeroG (v : V) : ENNReal.ofReal (g v ^ 2) = G 0 v := by simp [G]
  simp_rw [hzeroF, hzeroG]
  have hbound (b c : ℝ) (h : ∀ v u : V, (∫⁻ σ : S, B ((v, u), σ) ∂sphereMeasure 3) ≤
      D * ENNReal.ofReal (bracket v ^ (a + b) * bracket u ^ c)) :
      (∫⁻ x : Z, F 0 x.1.2 * G 0 x.1.1 * B x ∂((volume.prod volume).prod (sphereMeasure 3))) ≤
        D * (weightedVelocityEnergy c f * weightedVelocityEnergy (a + b) g) := by
    refine lintegral_incoming_product_mul_le hB (hF 0) (hG 0) (hF c) (hG (a + b)) ?_
    intro v u
    refine (mul_le_mul_right (h v u) _).trans_eq ?_
    simp only [F, G, Real.rpow_zero, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
      ENNReal.ofReal_one, one_mul]
    ac_rfl
  by_cases hβ : 0 ≤ β
  · rw [ite_eq_left hβ]
    apply hbound β β
    intro v u
    have h := hAng v u o
    simpa only [B, a, β, ite_eq_left hβ, ← mul_assoc, ← Real.rpow_add (bracket_pos v)] using h
  · rw [ite_eq_right hβ, mul_min]
    have h₁ (v u : V) : (∫⁻ σ : S, B ((v, u), σ) ∂sphereMeasure 3) ≤
        D * ENNReal.ofReal (bracket v ^ a * min (bracket v ^ β) (bracket u ^ β)) := by
      simpa only [β, ite_eq_right hβ] using hAng v u o
    apply le_min
    · apply hbound β 0
      intro v u
      refine (h₁ v u).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) D)
      rw [Real.rpow_zero, mul_one, show bracket v ^ (a + β) = bracket v ^ a * bracket v ^ β from
        Real.rpow_add (bracket_pos v) a β]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (bracket_rpow_nonneg _ _)
    · have hb : ∀ v u : V, (∫⁻ σ : S, B ((v, u), σ) ∂sphereMeasure 3) ≤
          D * ENNReal.ofReal (bracket v ^ (a + 0) * bracket u ^ β) := by
        intro v u
        rw [add_zero]
        exact (h₁ v u).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (bracket_rpow_nonneg _ _))) D)
      simpa only [add_zero] using hbound 0 β hb

end KineticTheory.Boltzmann.AMUXY.JFA

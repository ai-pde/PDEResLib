import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent

/-!
# Semilinear problems `u' = A u + F(u)` with locally Lipschitz `F`

A **mild solution** on `[0, τ]` is a continuous `u` with

  `u(t) = T t x + ∫₀ᵗ T (t − s) F(u(s)) ds`,   `t ∈ [0, τ]`.

`F` is assumed Lipschitz on every ball (`LipschitzOnWith` on `closedBall 0 R`).

## Main statements

* `C0Semigroup.exists_isMildSolution`: local existence, with an existence time uniform over
  initial data in a ball;
* `C0Semigroup.IsMildSolution.eqOn`: uniqueness;
* `C0Semigroup.exists_maximal`: the maximal solution and the **blowup alternative**: if the
  maximal time is finite, `‖u(t)‖` is unbounded on `[0, T_max)`.

The existence step reduces to pde_ai's Picard–Duhamel theorem
`exists_mildSolution_td` (`PDE/Methods/Semigroup/DuhamelMildSolutionTimeDependent.lean`) for a
truncated nonlinearity and a rescaled, clamped operator family.
-/

open Filter Topology Set MeasureTheory Metric

open scoped NNReal ENNReal

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

variable (T : C0Semigroup 𝕜 X)

/-- `u` is a mild solution of `u' = A u + F(u)`, `u(0) = x`, on `[0, τ]`. -/
def IsMildSolution (F : X → X) (x : X) (τ : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ, u t = T t x + ∫ s in (0 : ℝ)..t, T (t - s) (F (u s))

/-! ### Auxiliary constructions -/

section Aux

variable {T}

/-- Radial retraction of `X` onto `closedBall 0 ρ`. -/
private def retr (ρ : ℝ) (v : X) : X := if ‖v‖ ≤ ρ then v else (ρ / ‖v‖) • v

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The retraction is the identity on the ball of radius `ρ`. -/
private theorem retr_of_norm_le {ρ : ℝ} {v : X} (hv : ‖v‖ ≤ ρ) : retr ρ v = v := ite_eq_left hv

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The retraction takes values in the ball of radius `ρ`. -/
private theorem norm_retr_le {ρ : ℝ} (hρ : 0 ≤ ρ) (v : X) : ‖retr ρ v‖ ≤ ρ := by
  unfold retr
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖v‖ := hρ.trans_lt (not_le.1 h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hpos.le),
      div_mul_cancel₀ _ hpos.ne']

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The distance from a point outside the ball to its retraction. -/
private theorem norm_retr_out_sub {ρ : ℝ} (hρ : 0 ≤ ρ) {v : X} (hv : ρ < ‖v‖) :
    ‖(ρ / ‖v‖) • v - v‖ = ‖v‖ - ρ := by
  have hpos : 0 < ‖v‖ := hρ.trans_lt hv
  have hle : ρ / ‖v‖ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hpos]; exact hv.le
  rw [show (ρ / ‖v‖) • v - v = (ρ / ‖v‖ - 1) • v by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, abs_of_nonpos hle, neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- Lipschitz bound for the retraction with one point outside and one inside the ball. -/
private theorem norm_retr_mixed {ρ : ℝ} (hρ : 0 ≤ ρ) {v w : X} (hv : ρ < ‖v‖) (hw : ‖w‖ ≤ ρ) :
    ‖(ρ / ‖v‖) • v - w‖ ≤ 2 * ‖v - w‖ := by
  calc ‖(ρ / ‖v‖) • v - w‖ = ‖((ρ / ‖v‖) • v - v) + (v - w)‖ := by congr 1; abel
    _ ≤ ‖(ρ / ‖v‖) • v - v‖ + ‖v - w‖ := norm_add_le _ _
    _ = (‖v‖ - ρ) + ‖v - w‖ := by rw [norm_retr_out_sub hρ hv]
    _ ≤ 2 * ‖v - w‖ := by have := norm_sub_norm_le v w; linarith

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The radial retraction is Lipschitz with constant `2`. -/
private theorem norm_retr_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (v w : X) :
    ‖retr ρ v - retr ρ w‖ ≤ 2 * ‖v - w‖ := by
  unfold retr
  split_ifs with hv hw hw
  · linarith [norm_nonneg (v - w)]
  · rw [norm_sub_rev, norm_sub_rev v]; exact norm_retr_mixed hρ (not_le.1 hw) hv
  · exact norm_retr_mixed hρ (not_le.1 hv) hw
  · have hv' := not_le.1 hv
    have hw' := not_le.1 hw
    set a := ‖v‖
    set b := ‖w‖
    have ha : 0 < a := hρ.trans_lt hv'
    have hb : 0 < b := hρ.trans_lt hw'
    have hra : ρ / a ≤ 1 := (div_le_one ha).2 hv'.le
    have hra0 : 0 ≤ ρ / a := div_nonneg hρ ha.le
    have hsplit : (ρ / a) • v - (ρ / b) • w = (ρ / a) • (v - w) + (ρ / a - ρ / b) • w := by
      rw [smul_sub, sub_smul]; abel
    have hcoef : |ρ / a - ρ / b| * b = ρ / a * |b - a| := by
      have : ρ / a - ρ / b = ρ / a * ((b - a) / b) := by field_simp
      rw [this, abs_mul, abs_of_nonneg hra0, abs_div, abs_of_pos hb, mul_assoc,
        div_mul_cancel₀ _ hb.ne']
    have hba : |b - a| ≤ ‖v - w‖ := by
      have := abs_norm_sub_norm_le w v
      rwa [norm_sub_rev] at this
    rw [hsplit]
    calc ‖(ρ / a) • (v - w) + (ρ / a - ρ / b) • w‖
        ≤ ‖(ρ / a) • (v - w)‖ + ‖(ρ / a - ρ / b) • w‖ := norm_add_le _ _
      _ = ρ / a * ‖v - w‖ + ρ / a * |b - a| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hra0,
            hcoef]
      _ ≤ 1 * ‖v - w‖ + 1 * ‖v - w‖ := by
          gcongr
      _ = 2 * ‖v - w‖ := by ring

omit [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- A map that is Lipschitz on every ball is continuous. -/
private theorem continuous_of_lipschitzOnBalls {F : X → X}
    (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  obtain ⟨L, hL⟩ := hF (‖z‖ + 1)
  refine hL.continuousOn.continuousAt ?_
  refine Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
  rw [mem_ball_zero_iff]; linarith

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The truncated nonlinearity `v ↦ K F(retr ρ v)` is globally `2KL`-Lipschitz. -/
private theorem norm_trunc_sub_le {F : X → X} {ρ K : ℝ} {L : ℝ≥0} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hL : LipschitzOnWith L F (closedBall 0 ρ)) (a b : X) :
    ‖K • F (retr ρ a) - K • F (retr ρ b)‖ ≤ K * (2 * L) * ‖a - b‖ := by
  have hmem : ∀ v : X, retr ρ v ∈ closedBall (0 : X) ρ := fun v ↦
    mem_closedBall_zero_iff.2 (norm_retr_le hρ v)
  have h := hL.dist_le_mul _ (hmem a) _ (hmem b)
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK, mul_assoc]
  gcongr
  calc ‖F (retr ρ a) - F (retr ρ b)‖ ≤ L * ‖retr ρ a - retr ρ b‖ := h
    _ ≤ L * (2 * ‖a - b‖) := by gcongr; exact norm_retr_sub_le hρ a b
    _ = 2 * L * ‖a - b‖ := by ring

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The truncated nonlinearity is continuous. -/
private theorem continuous_trunc' {F : X → X} {ρ K : ℝ} {L : ℝ≥0} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hL : LipschitzOnWith L F (closedBall 0 ρ)) :
    Continuous fun v : X ↦ K • F (retr ρ v) := by
  have hlip : LipschitzWith (Real.toNNReal (K * (2 * L))) fun v : X ↦ K • F (retr ρ v) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact norm_trunc_sub_le hρ hK hL a b
  exact hlip.continuous

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- The truncated nonlinearity is continuous as a function of time and state. -/
private theorem continuous_trunc {F : X → X} {ρ K : ℝ} {L : ℝ≥0} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hL : LipschitzOnWith L F (closedBall 0 ρ)) :
    Continuous fun p : ℝ × X ↦ K • F (retr ρ p.2) :=
  (continuous_trunc' hρ hK hL).comp continuous_snd

variable [CompleteSpace X]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- A bound for `‖T t‖` on `[0, τ]`. -/
private theorem exists_bound_Icc (T : C0Semigroup 𝕜 X) (τ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Icc 0 τ, ‖T t‖ ≤ K := by
  obtain ⟨M, ω, hM, hω, hb⟩ := T.exists_isBound
  refine ⟨M * Real.exp (ω * |τ|), ?_, fun t ht ↦ (hb t ht.1).trans ?_⟩
  · have : 1 ≤ Real.exp (ω * |τ|) := Real.one_le_exp (mul_nonneg hω (abs_nonneg τ))
    nlinarith
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self τ)) hω))
      (by linarith)

/-- The rescaled operator family `s ↦ K⁻¹ T(clamp s)`, clamped to `[0, τ]`. -/
private def clampOp (T : C0Semigroup 𝕜 X) (τ K : ℝ) (s : ℝ) : X →L[ℝ] X :=
  K⁻¹ • (T (max 0 (min s τ))).restrictScalars ℝ

omit [CompleteSpace X] in
/-- Formula for the clamped, normalized semigroup. -/
private theorem clampOp_apply (T : C0Semigroup 𝕜 X) (τ K s : ℝ) (v : X) :
    clampOp T τ K s v = K⁻¹ • T (max 0 (min s τ)) v := rfl

omit [CompleteSpace X] in
/-- The clamped, normalized semigroup is a contraction for each time. -/
private theorem norm_clampOp_le (T : C0Semigroup 𝕜 X) {τ K : ℝ} (hτ : 0 ≤ τ) (hK : 0 < K)
    (hTK : ∀ t ∈ Icc 0 τ, ‖T t‖ ≤ K) (s : ℝ) : ‖clampOp T τ K s‖ ≤ 1 := by
  rw [clampOp, norm_smul, ContinuousLinearMap.norm_restrictScalars, norm_inv,
    Real.norm_of_nonneg hK.le]
  calc K⁻¹ * ‖T (max 0 (min s τ))‖ ≤ K⁻¹ * K :=
        mul_le_mul_of_nonneg_left (hTK _ ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩)
          (inv_nonneg.2 hK.le)
    _ = 1 := inv_mul_cancel₀ hK.ne'

/-- The clamped semigroup is jointly continuous in time and state. -/
private theorem continuous_clampOp (T : C0Semigroup 𝕜 X) (τ K : ℝ) :
    Continuous fun p : ℝ × X ↦ clampOp T τ K p.1 p.2 := by
  have h := T.continuousOn_uncurry.comp_continuous
    (f := fun p : ℝ × X ↦ (max 0 (min p.1 τ), p.2)) (by fun_prop)
    (fun p ↦ Set.mk_mem_prod (Set.mem_Ici.2 (le_max_left _ _)) (mem_univ _))
  exact (h.const_smul K⁻¹).congr fun p ↦ rfl

omit [CompleteSpace X] in
/-- On `[0, τ]` the clamped semigroup applied to `K y` is `T s y`. -/
private theorem clampOp_smul_apply (T : C0Semigroup 𝕜 X) {τ K s : ℝ} (hK : K ≠ 0)
    (hs : s ∈ Icc 0 τ) (y : X) : clampOp T τ K s (K • y) = T s y := by
  rw [clampOp_apply, min_eq_left hs.2, max_eq_right hs.1,
    ContinuousLinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ hK, one_smul]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Continuity of the Duhamel integrand `s ↦ T (t − s) g(s)` on `[0, t]`. -/
private theorem continuousOn_integrand (T : C0Semigroup 𝕜 X) {g : ℝ → X} {t : ℝ}
    (hg : ContinuousOn g (Icc 0 t)) : ContinuousOn (fun s ↦ T (t - s) (g s)) (Icc 0 t) :=
  T.continuousOn_uncurry.comp (f := fun s ↦ (t - s, g s))
    ((continuousOn_const.sub continuousOn_id).prodMk hg)
    fun _ hs ↦ ⟨sub_nonneg.2 hs.2, mem_univ _⟩

omit [CompleteSpace X] in
/-- On the region where the truncation is inactive, the clamped Duhamel integral is the
genuine one. -/
private theorem integral_clampOp_eq (T : C0Semigroup 𝕜 X) {F : X → X} {τ K ρ t : ℝ}
    (hK : K ≠ 0) (ht : t ∈ Icc 0 τ) {u : ℝ → X} (hu : ∀ r ∈ Icc 0 t, ‖u r‖ ≤ ρ) :
    ∫ r in (0 : ℝ)..t, clampOp T τ K (t - r) (K • F (retr ρ (u r))) =
      ∫ r in (0 : ℝ)..t, T (t - r) (F (u r)) := by
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le ht.1] at hr
  rw [clampOp_smul_apply T hK ⟨sub_nonneg.2 hr.2, by linarith [hr.1, ht.2]⟩,
    retr_of_norm_le (hu r hr)]

end Aux

variable [CompleteSpace X] {F : X → X}

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A mild solution on `[0, τ']` is a mild solution on every shorter interval. -/
theorem IsMildSolution.mono {x : X} {τ τ' : ℝ} {u : ℝ → X} (h : T.IsMildSolution F x τ' u)
    (hle : τ ≤ τ') : T.IsMildSolution F x τ u :=
  ⟨h.1.mono (Icc_subset_Icc_right hle), fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hle⟩⟩

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A function that equals a mild solution on `[0, τ]` is a mild solution there. -/
private theorem IsMildSolution.congr' {x : X} {τ : ℝ} {u v : ℝ → X}
    (h : T.IsMildSolution F x τ v) (heq : EqOn u v (Icc 0 τ)) : T.IsMildSolution F x τ u := by
  refine ⟨h.1.congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, h.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [heq ⟨hs.1, hs.2.trans ht.2⟩]

/-- **Local existence**, uniform over initial data in a ball. -/
theorem exists_isMildSolution (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R))
    (R : ℝ) : ∃ τ > 0, ∀ x : X, ‖x‖ ≤ R → ∃ u : ℝ → X, T.IsMildSolution F x τ u := by
  obtain ⟨K, hK1, hKb⟩ := exists_bound_Icc T 1
  have hK : 0 < K := by linarith
  set ρ : ℝ := K * |R| + 1 with hρdef
  have hρ : 0 ≤ ρ := by positivity
  obtain ⟨L, hL⟩ := hF ρ
  set B : ℝ := ‖F 0‖ + L * ρ with hBdef
  have hB : 0 ≤ B := by positivity
  have hFb : ∀ v : X, ‖v‖ ≤ ρ → ‖F v‖ ≤ B := fun v hv ↦ by
    have h := hL.dist_le_mul v (mem_closedBall_zero_iff.2 hv) 0
      (mem_closedBall_zero_iff.2 (by simpa using hρ))
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    calc ‖F v‖ = ‖(F v - F 0) + F 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖F v - F 0‖ + ‖F 0‖ := norm_add_le _ _
      _ ≤ L * ρ + ‖F 0‖ := by gcongr; exact h.trans (by gcongr)
      _ = B := by ring
  set τ : ℝ := min 1 (1 / (K * B + 1)) with hτdef
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτB : K * B * τ ≤ 1 := by
    have h1 : τ ≤ 1 / (K * B + 1) := min_le_right _ _
    have hKB : 0 ≤ K * B := by positivity
    calc K * B * τ ≤ K * B * (1 / (K * B + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨τ, hτ0, fun x hx ↦ ?_⟩
  have hS1 : ∀ s, ‖clampOp T 1 K s‖ ≤ 1 := norm_clampOp_le T zero_le_one hK hKb
  have hN : ∀ (r : ℝ) (a b : X), ‖K • F (retr ρ a) - K • F (retr ρ b)‖ ≤
      K * (2 * L) * ‖a - b‖ := fun _ a b ↦ norm_trunc_sub_le hρ hK.le hL a b
  have hw : ContinuousOn (fun t ↦ T t x) (Icc 0 τ) :=
    (T.continuousOn_apply x).mono Icc_subset_Ici_self
  obtain ⟨u, huc, -, hueq⟩ := Duhamel.TimeDependent.exists_mildSolution_td hτ0.le
    (clampOp T 1 K) (continuous_clampOp T 1 K) (fun _ v ↦ K • F (retr ρ v))
    (continuous_trunc hρ hK.le hL) hN (fun t ↦ T t x) hw hS1 (by positivity)
  have hbd : ∀ t ∈ Icc 0 τ, ‖u t‖ ≤ ρ := by
    intro t ht
    rw [hueq t ht]
    have h1 : ‖T t x‖ ≤ K * |R| :=
      calc ‖T t x‖ ≤ ‖T t‖ * ‖x‖ := (T t).le_opNorm x
        _ ≤ K * |R| := mul_le_mul (hKb t ⟨ht.1, ht.2.trans hτ1⟩)
            (hx.trans (le_abs_self R)) (norm_nonneg _) hK.le
    have h2 : ‖∫ r in (0 : ℝ)..t, clampOp T 1 K (t - r) (K • F (retr ρ (u r)))‖ ≤
        K * B * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ ?_
      calc ‖clampOp T 1 K (t - r) (K • F (retr ρ (u r)))‖
          ≤ ‖clampOp T 1 K (t - r)‖ * ‖K • F (retr ρ (u r))‖ := (clampOp T 1 K _).le_opNorm _
        _ ≤ 1 * (K * B) := by
          refine mul_le_mul (hS1 _) ?_ (norm_nonneg _) zero_le_one
          rw [norm_smul, Real.norm_of_nonneg hK.le]
          exact mul_le_mul_of_nonneg_left (hFb _ (norm_retr_le hρ _)) hK.le
        _ = K * B := one_mul _
    have h3 : K * B * |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hτB
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨u, huc.continuousOn, fun t ht ↦ ?_⟩
  rw [hueq t ht]
  exact congrArg (T t x + ·) (integral_clampOp_eq T hK.ne' ⟨ht.1, ht.2.trans hτ1⟩
    fun r hr ↦ hbd r ⟨hr.1, hr.2.trans ht.2⟩)

/-- **Uniqueness** of mild solutions. -/
theorem IsMildSolution.eqOn (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R))
    {x : X} {τ : ℝ} {u v : ℝ → X} (hu : T.IsMildSolution F x τ u)
    (hv : T.IsMildSolution F x τ v) : EqOn u v (Icc 0 τ) := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hτ)
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  set ρ : ℝ := max (max Cu Cv) 0 with hρdef
  have hρ : 0 ≤ ρ := le_max_right _ _
  have hbu : ∀ t ∈ Icc 0 τ, ‖u t‖ ≤ ρ := fun t ht ↦
    (hCu t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hbv : ∀ t ∈ Icc 0 τ, ‖v t‖ ≤ ρ := fun t ht ↦
    (hCv t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨L, hL⟩ := hF ρ
  obtain ⟨K, hK1, hKb⟩ := exists_bound_Icc T τ
  have hK : 0 < K := by linarith
  have hSc := continuous_clampOp T τ K
  have hNc := continuous_trunc' hρ hK.le hL
  have hint : ∀ {w : ℝ → X}, ContinuousOn w (Icc 0 τ) → ∀ t ∈ Icc 0 τ,
      IntervalIntegrable (fun r ↦ clampOp T τ K (t - r) (K • F (retr ρ (w r)))) volume 0 t := by
    intro w hw t ht
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    have h1 : ContinuousOn (fun r ↦ K • F (retr ρ (w r))) (Icc 0 t) :=
      hNc.comp_continuousOn (hw.mono (Icc_subset_Icc_right ht.2))
    have h2 : ContinuousOn (fun r : ℝ ↦ ((t - r, K • F (retr ρ (w r))) : ℝ × X)) (Icc 0 t) :=
      (continuousOn_const.sub continuousOn_id).prodMk h1
    exact (hSc.comp_continuousOn h2).congr fun r _ ↦ rfl
  have heq : ∀ {w : ℝ → X}, T.IsMildSolution F x τ w → (∀ t ∈ Icc 0 τ, ‖w t‖ ≤ ρ) →
      ∀ t ∈ Icc 0 τ, w t = T t x + ∫ r in (0 : ℝ)..t, clampOp T τ K (t - r)
        (K • F (retr ρ (w r))) := by
    intro w hw hb t ht
    rw [hw.2 t ht]
    exact congrArg (T t x + ·) (integral_clampOp_eq T hK.ne' ht
      fun r hr ↦ hb r ⟨hr.1, hr.2.trans ht.2⟩).symm
  intro t ht
  exact Duhamel.TimeDependent.eqOn_of_eq_add_integral (by positivity : 0 ≤ K * (2 * (L : ℝ)))
    (clampOp T τ K) (norm_clampOp_le T hτ hK hKb) (fun _ w ↦ K • F (retr ρ w))
    (fun _ a b ↦ norm_trunc_sub_le hρ hK.le hL a b) (fun t ↦ T t x) hu.1 hv.1 (hint hu.1)
    (hint hv.1) (heq hu hbu) (heq hv hbv) t ht

omit [IsScalarTower ℝ 𝕜 X] in
/-- **Concatenation.** A mild solution on `[0, t₀]` followed by the mild solution from `u(t₀)`
on `[0, δ]` is a mild solution on `[0, t₀ + δ]` (semigroup law). -/
private theorem IsMildSolution.concat (hFc : Continuous F) {x : X} {t0 δ : ℝ} {u v : ℝ → X}
    (ht0 : 0 ≤ t0) (hδ : 0 ≤ δ) (hu : T.IsMildSolution F x t0 u)
    (hv : T.IsMildSolution F (u t0) δ v) :
    T.IsMildSolution F x (t0 + δ) (fun s ↦ if s ≤ t0 then u s else v (s - t0)) := by
  set w : ℝ → X := fun s ↦ if s ≤ t0 then u s else v (s - t0) with hwdef
  have hv0 : v 0 = u t0 := by
    have h := hv.2 0 ⟨le_rfl, hδ⟩
    simpa using h
  have hw1 : EqOn w u (Icc 0 t0) := fun s hs ↦ ite_eq_left hs.2
  have hw2 : EqOn w (fun s ↦ v (s - t0)) (Icc t0 (t0 + δ)) := by
    intro s hs
    by_cases h : s ≤ t0
    · have hst : s = t0 := le_antisymm h hs.1
      rw [hst]
      simp [hwdef, hv0]
    · simp only [hwdef, ite_eq_right h]
  have hwc : ContinuousOn w (Icc 0 (t0 + δ)) := by
    rw [← Icc_union_Icc_eq_Icc ht0 (le_add_of_nonneg_right hδ)]
    refine ContinuousOn.union_of_isClosed (hu.1.congr hw1) ?_ isClosed_Icc isClosed_Icc
    refine ContinuousOn.congr ?_ hw2
    exact hv.1.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
      ⟨sub_nonneg.2 hs.1, by linarith [hs.2]⟩
  refine ⟨hwc, fun t ht ↦ ?_⟩
  have hGc : ContinuousOn (fun s ↦ T (t - s) (F (w s))) (Icc 0 t) :=
    continuousOn_integrand T (hFc.comp_continuousOn (hwc.mono (Icc_subset_Icc_right ht.2)))
  by_cases htt : t ≤ t0
  · rw [hw1 ⟨ht.1, htt⟩, hu.2 t ⟨ht.1, htt⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hw1 ⟨hs.1, hs.2.trans htt⟩]
  · push Not at htt
    have hts : t - t0 ∈ Icc 0 δ := ⟨by linarith, by linarith [ht.2]⟩
    have hwt : w t = v (t - t0) := ite_eq_right (not_le.2 htt)
    have hI0 : IntervalIntegrable (fun s ↦ T (t0 - s) (F (u s))) volume 0 t0 :=
      (continuousOn_integrand T (hFc.comp_continuousOn hu.1)).intervalIntegrable_of_Icc ht0
    have h1 : T (t - t0) (u t0) = T t x + ∫ s in (0 : ℝ)..t0, T (t - s) (F (w s)) := by
      rw [hu.2 t0 ⟨ht0, le_rfl⟩, _root_.map_add,
        ← T.map_add_apply (s := t - t0) (t := t0) (by linarith) ht0 x, sub_add_cancel,
        ← (T (t - t0)).intervalIntegral_comp_comm hI0]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht0] at hs
      rw [← T.map_add_apply (s := t - t0) (t := t0 - s) (by linarith) (by linarith [hs.2]),
        sub_add_sub_cancel, hw1 hs]
    have h2 : ∫ σ in (0 : ℝ)..(t - t0), T (t - t0 - σ) (F (v σ)) =
        ∫ s in t0..t, T (t - s) (F (w s)) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun σ ↦ T (t - t0 - σ) (F (v σ))) t0 (a := t0) (b := t)
      rw [sub_self] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le htt.le] at hs
      rw [show t - t0 - (s - t0) = t - s by ring, hw2 ⟨hs.1, by linarith [hs.2, ht.2]⟩]
    have hA : IntervalIntegrable (fun s ↦ T (t - s) (F (w s))) volume 0 t0 :=
      (hGc.mono (Icc_subset_Icc_right htt.le)).intervalIntegrable_of_Icc ht0
    have hB : IntervalIntegrable (fun s ↦ T (t - s) (F (w s))) volume t0 t :=
      (hGc.mono (Icc_subset_Icc_left ht0)).intervalIntegrable_of_Icc htt.le
    rw [hwt, hv.2 _ hts, h1, h2, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hA hB]

/-- **Maximal solution and blowup alternative.** -/
theorem exists_maximal (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R)) (x : X) :
    ∃ (Tmax : ℝ≥0∞) (u : ℝ → X), 0 < Tmax ∧
      (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → T.IsMildSolution F x τ u) ∧
      (Tmax < ⊤ → ∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < Tmax ∧ C < ‖u t‖) := by
  classical
  have hFc : Continuous F := continuous_of_lipschitzOnBalls hF
  set Sset : Set ℝ := {τ | 0 ≤ τ ∧ ∃ u, T.IsMildSolution F x τ u} with hSdef
  have hex : ∀ τ ∈ Sset, ∃ u, T.IsMildSolution F x τ u := fun τ h ↦ h.2
  choose! sol hsol using hex
  have hagree : ∀ τ₁ ∈ Sset, ∀ τ₂ ∈ Sset, EqOn (sol τ₁) (sol τ₂) (Icc 0 (min τ₁ τ₂)) :=
    fun τ₁ h₁ τ₂ h₂ ↦ IsMildSolution.eqOn T hF ((hsol τ₁ h₁).mono T (min_le_left _ _))
      ((hsol τ₂ h₂).mono T (min_le_right _ _))
  set Tmax : ℝ≥0∞ := ⨆ τ ∈ Sset, ENNReal.ofReal τ with hTdef
  have hle_T : ∀ τ ∈ Sset, ENNReal.ofReal τ ≤ Tmax := fun τ hτ ↦
    le_iSup₂ (f := fun τ (_ : τ ∈ Sset) ↦ ENNReal.ofReal τ) τ hτ
  let u : ℝ → X := fun t ↦ if h : ∃ τ ∈ Sset, t ≤ τ then sol (Classical.choose h) t else 0
  have hu_eq : ∀ τ ∈ Sset, EqOn u (sol τ) (Icc 0 τ) := by
    intro τ hτ t ht
    have h : ∃ τ ∈ Sset, t ≤ τ := ⟨τ, hτ, ht.2⟩
    have hs := Classical.choose_spec h
    change (if h : ∃ τ ∈ Sset, t ≤ τ then sol (Classical.choose h) t else 0) = sol τ t
    rw [dite_eq_left h]
    exact hagree _ hs.1 τ hτ ⟨ht.1, le_min hs.2 ht.2⟩
  have hu_mild : ∀ τ ∈ Sset, T.IsMildSolution F x τ u := fun τ hτ ↦
    IsMildSolution.congr' T (hsol τ hτ) (hu_eq τ hτ)
  have hlt : ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → T.IsMildSolution F x τ u := by
    intro τ _ hlt
    rw [hTdef, lt_iSup_iff] at hlt
    obtain ⟨τ', hτ'⟩ := hlt
    rw [lt_iSup_iff] at hτ'
    obtain ⟨hmem, hlt'⟩ := hτ'
    exact (hu_mild τ' hmem).mono T (ENNReal.ofReal_lt_ofReal_iff'.1 hlt').1.le
  have hTpos : 0 < Tmax := by
    obtain ⟨τ0, hτ0, hsol0⟩ := exists_isMildSolution T hF ‖x‖
    obtain ⟨u0, hu0⟩ := hsol0 x le_rfl
    exact (ENNReal.ofReal_pos.2 hτ0).trans_le (hle_T τ0 ⟨hτ0.le, u0, hu0⟩)
  refine ⟨Tmax, u, hTpos, hlt, fun htop C ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hδsol⟩ := exists_isMildSolution T hF C
  set Ts : ℝ := Tmax.toReal with hTsdef
  have hTeq : Tmax = ENNReal.ofReal Ts := (ENNReal.ofReal_toReal htop.ne).symm
  have hTs : 0 < Ts := ENNReal.toReal_pos hTpos.ne' htop.ne
  set t0 : ℝ := max 0 (Ts - δ / 2) with ht0def
  have ht0 : 0 ≤ t0 := le_max_left _ _
  have ht0T : t0 < Ts := max_lt hTs (by linarith)
  have ht0lt : ENNReal.ofReal t0 < Tmax := by
    rw [hTeq]; exact (ENNReal.ofReal_lt_ofReal_iff hTs).2 ht0T
  have hu0 := hlt t0 ht0 ht0lt
  obtain ⟨v, hv⟩ := hδsol (u t0) (hcon t0 ht0 ht0lt)
  have hw := IsMildSolution.concat T hFc ht0 hδ.le hu0 hv
  have hle := hle_T (t0 + δ) ⟨by linarith, _, hw⟩
  rw [hTeq, ENNReal.ofReal_le_ofReal_iff hTs.le] at hle
  have : Ts - δ / 2 ≤ t0 := le_max_right _ _
  linarith

end C0Semigroup

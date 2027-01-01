import PDEResLib.Toolkit.FunctionalAnalysis.FixedPoint.Schaefer.Schaefer
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent

/-!
# Semilinear problems `u' = A u + F(u)` with locally Lipschitz `F`

A **mild solution** on `[0, τ]` is a continuous `u` with

  `u(t) = T t x + ∫₀ᵗ T (t − s) F(u(s)) ds`,   `t ∈ [0, τ]`.

`F` is assumed Lipschitz on every ball (`LipschitzOnWith` on `closedBall 0 R`).

## Main statements

* `C0Semigroup.exists_isMildSolution_of_lipschitzWith`: existence on `[0, τ]` for every `τ` when
  `F` is globally Lipschitz;
* `C0Semigroup.exists_isMildSolution`: local existence, with an existence time uniform over
  initial data in a ball;
* `C0Semigroup.IsMildSolution.eqOn`: uniqueness;
* `C0Semigroup.exists_maximal`: the maximal solution and the **blowup alternative**: if the
  maximal time is finite, `‖u(t)‖` is unbounded on `[0, T_max)`.

The existence step for globally Lipschitz `F` reduces to pde_ai's Picard–Duhamel theorem
`exists_mildSolution_td` (`PDE/Methods/Semigroup/DuhamelMildSolutionTimeDependent.lean`) for a
rescaled, clamped operator family. Locally Lipschitz `F` are composed with the radial retraction
onto a ball, which is Lipschitz with constant `2`.
-/

open Filter Topology Set MeasureTheory Metric

open scoped NNReal ENNReal

open FixedPoint.Schaefer

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

variable (T : C0Semigroup 𝕜 X)

/-- `u` is a mild solution of `u' = A u + F(u)`, `u(0) = x`, on `[0, τ]`. -/
def IsMildSolution (F : X → X) (x : X) (τ : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ, u t = T t x + ∫ s in (0 : ℝ)..t, T (t - s) (F (u s))

variable [CompleteSpace X]

/-- On `[0, τ]` the semigroup is a multiple `K S` of a jointly continuous family `S` of
contractions. -/
private theorem exists_contraction_eqOn_Icc {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (K : ℝ) (S : ℝ → X →L[ℝ] X), 0 < K ∧ (Continuous fun p : ℝ × X ↦ S p.1 p.2) ∧
      (∀ s, ‖S s‖ ≤ 1) ∧ ∀ s ∈ Icc 0 τ, ∀ y, S s (K • y) = T s y := by
  obtain ⟨M, ω, hM, hω, hb⟩ := T.exists_isBound
  have hK : 0 < M * Real.exp (ω * τ) := by positivity
  refine ⟨_, fun s ↦ (M * Real.exp (ω * τ))⁻¹ • (T (max (min s τ) 0)).restrictScalars ℝ, hK,
    (T.continuous_uncurry_max.comp (f := fun p : ℝ × X ↦ (min p.1 τ, p.2)) (by fun_prop)).const_smul
      _, fun s ↦ ?_, fun s hs y ↦ ?_⟩
  · rw [norm_smul, ContinuousLinearMap.norm_restrictScalars, norm_inv, Real.norm_of_nonneg hK.le,
      inv_mul_le_one₀ hK]
    refine (hb _ (le_max_right _ _)).trans ?_
    gcongr
    exact max_le (min_le_right _ _) hτ
  · simp only [min_eq_left hs.2, max_eq_left hs.1, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.map_smul_of_tower]
    rw [inv_smul_smul₀ hK.ne']

variable {F : X → X}

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A mild solution on `[0, τ']` is a mild solution on every shorter interval. -/
theorem IsMildSolution.mono {x : X} {τ τ' : ℝ} {u : ℝ → X} (h : T.IsMildSolution F x τ' u)
    (hle : τ ≤ τ') : T.IsMildSolution F x τ u :=
  ⟨h.1.mono (Icc_subset_Icc_right hle), fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hle⟩⟩

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A function that equals a mild solution on `[0, τ]` is a mild solution there. -/
theorem IsMildSolution.congr {x : X} {τ : ℝ} {u v : ℝ → X}
    (h : T.IsMildSolution F x τ v) (heq : EqOn u v (Icc 0 τ)) : T.IsMildSolution F x τ u := by
  refine ⟨h.1.congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, h.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [heq ⟨hs.1, hs.2.trans ht.2⟩]

/-- **Existence for globally Lipschitz `F`**: the equation `u(t) = T t x + ∫₀ᵗ T (t − s) F(u(s)) ds`
has a continuous solution on every interval `[0, τ]`. -/
theorem exists_isMildSolution_of_lipschitzWith {L : ℝ≥0} (hF : LipschitzWith L F) (x : X) {τ : ℝ}
    (hτ : 0 ≤ τ) : ∃ u : ℝ → X, T.IsMildSolution F x τ u := by
  obtain ⟨K, S, hK, hSc, hS, hST⟩ := T.exists_contraction_eqOn_Icc hτ
  obtain ⟨u, huc, -, hu⟩ := Duhamel.TimeDependent.exists_mildSolution_td (M := ‖K‖ * L) hτ S hSc
    (fun _ v ↦ K • F v) ((hF.continuous.comp continuous_snd).const_smul K)
    (fun _ a b ↦ by simpa [dist_eq_norm] using ((lipschitzWith_smul K).comp hF).dist_le_mul a b)
    (fun t ↦ T t x) ((T.continuousOn_apply x).mono Icc_subset_Ici_self) hS (by positivity)
  refine ⟨u, huc.continuousOn, fun t ht ↦ (hu t ht).trans ?_⟩
  refine congrArg _ (intervalIntegral.integral_congr fun r hr ↦ ?_)
  rw [uIcc_of_le ht.1] at hr
  exact hST _ ⟨sub_nonneg.2 hr.2, (sub_le_self t hr.1).trans ht.2⟩ _

/-- Uniqueness of mild solutions for globally Lipschitz `F`. -/
private theorem IsMildSolution.eqOn_of_lipschitzWith {L : ℝ≥0} (hF : LipschitzWith L F) {x : X}
    {τ : ℝ} {u v : ℝ → X} (hu : T.IsMildSolution F x τ u) (hv : T.IsMildSolution F x τ v) :
    EqOn u v (Icc 0 τ) := fun t ht ↦ by
  obtain ⟨K, S, hK, hSc, hS, hST⟩ := T.exists_contraction_eqOn_Icc (ht.1.trans ht.2)
  have key : ∀ {w : ℝ → X}, T.IsMildSolution F x τ w → ∀ t ∈ Icc 0 τ,
      IntervalIntegrable (fun r ↦ S (t - r) (K • F (w r))) volume 0 t ∧
        w t = T t x + ∫ r in (0 : ℝ)..t, S (t - r) (K • F (w r)) := fun {w} hw t ht ↦ by
    have heq : EqOn (fun r ↦ S (t - r) (K • F (w r))) (fun r ↦ T (t - r) (F (w r))) (Icc 0 t) :=
      fun r hr ↦ hST _ ⟨sub_nonneg.2 hr.2, (sub_le_self t hr.1).trans ht.2⟩ _
    refine ⟨((T.continuousOn_sub_apply (hF.continuous.comp_continuousOn (hw.1.mono
      (Icc_subset_Icc_right ht.2)))).congr heq).intervalIntegrable_of_Icc ht.1, ?_⟩
    rw [hw.2 t ht]
    exact congrArg _ (intervalIntegral.integral_congr fun r hr ↦
      (heq (uIcc_of_le ht.1 ▸ hr)).symm)
  exact Duhamel.TimeDependent.eqOn_of_eq_add_integral (M := ‖K‖ * L) (by positivity) S hS
    (fun _ v ↦ K • F v)
    (fun _ a b ↦ by simpa [dist_eq_norm] using ((lipschitzWith_smul K).comp hF).dist_le_mul a b)
    (fun t ↦ T t x) hu.1 hv.1 (fun t ht ↦ (key hu t ht).1) (fun t ht ↦ (key hv t ht).1)
    (fun t ht ↦ (key hu t ht).2) (fun t ht ↦ (key hv t ht).2) t ht

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- The truncation `F ∘ radialRetraction ρ` is globally `2L`-Lipschitz if `F` is `L`-Lipschitz on
the ball of radius `ρ`. -/
private theorem lipschitzWith_trunc {ρ : ℝ} {L : ℝ≥0} (hρ : 0 < ρ)
    (hL : LipschitzOnWith L F (closedBall 0 ρ)) :
    LipschitzWith (L * 2) fun v ↦ F (radialRetraction ρ v) :=
  lipschitzOnWith_univ.1 (hL.comp (lipschitzWith_radialRetraction hρ).lipschitzOnWith fun v _ ↦
    mem_closedBall_zero_iff.2 (norm_radialRetraction_le hρ v))

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Truncating `F` outside a ball that contains the trajectory does not change the equation. -/
private theorem isMildSolution_trunc_iff {ρ τ : ℝ} (hρ : 0 < ρ) {x : X} {u : ℝ → X}
    (hu : ∀ t ∈ Icc 0 τ, ‖u t‖ ≤ ρ) :
    T.IsMildSolution (fun v ↦ F (radialRetraction ρ v)) x τ u ↔ T.IsMildSolution F x τ u := by
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [intervalIntegral.integral_congr fun r hr ↦ ?_]
  rw [uIcc_of_le ht.1] at hr
  simp only [radialRetraction, max_eq_right (hu r ⟨hr.1, hr.2.trans ht.2⟩), div_self hρ.ne',
    one_smul]

/-- **Local existence**, uniform over initial data in a ball. -/
theorem exists_isMildSolution (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R))
    (R : ℝ) : ∃ τ > 0, ∀ x : X, ‖x‖ ≤ R → ∃ u : ℝ → X, T.IsMildSolution F x τ u := by
  obtain ⟨M, ω, hM, hω, hT⟩ := T.exists_isBound
  set K : ℝ := M * Real.exp ω
  have hKb : ∀ t ∈ Icc (0 : ℝ) 1, ‖T t‖ ≤ K := fun t ht ↦ (hT t ht.1).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_right hω ht.2)) (by positivity)
  set ρ : ℝ := K * |R| + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨L, hL⟩ := hF ρ
  have hG := lipschitzWith_trunc hρ hL
  -- a bound for the truncated nonlinearity, and the existence time
  set B : ℝ := ‖F 0‖ + L * ρ
  have hB : ∀ v, ‖F (radialRetraction ρ v)‖ ≤ B := fun v ↦ by
    have hv := norm_radialRetraction_le hρ v
    have h := hL.norm_sub_le (mem_closedBall_zero_iff.2 hv) (mem_closedBall_self hρ.le)
    rw [sub_zero] at h
    linarith [norm_le_norm_sub_add (F (radialRetraction ρ v)) (F 0),
      mul_le_mul_of_nonneg_left hv L.coe_nonneg, show B = ‖F 0‖ + L * ρ from rfl]
  have hB0 : 0 ≤ B := by positivity
  refine ⟨min 1 (1 / (K * B + 1)), by positivity, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := T.exists_isMildSolution_of_lipschitzWith hG x (τ := min 1 (1 / (K * B + 1)))
    (by positivity)
  refine ⟨u, (T.isMildSolution_trunc_iff hρ fun t ht ↦ ?_).1 hu⟩
  have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
  have htB : K * B * t ≤ 1 := by
    have := ht.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith [ht.1]
  have h1 : ‖T t x‖ ≤ K * |R| := (T t).le_of_opNorm_le_of_le (hKb t ⟨ht.1, ht1⟩)
    (hx.trans (le_abs_self R))
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := K * B)
    (f := fun s ↦ T (t - s) (F (radialRetraction ρ (u s)))) fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      exact (T _).le_of_opNorm_le_of_le (hKb _ ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩) (hB _)
  rw [sub_zero, abs_of_nonneg ht.1] at h2
  rw [hu.2 t ht]
  exact (norm_add_le _ _).trans (add_le_add h1 (h2.trans htB))

/-- **Uniqueness** of mild solutions. -/
theorem IsMildSolution.eqOn (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R))
    {x : X} {τ : ℝ} {u v : ℝ → X} (hu : T.IsMildSolution F x τ u)
    (hv : T.IsMildSolution F x τ v) : EqOn u v (Icc 0 τ) := by
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  obtain ⟨ρ, hρ⟩ := exists_gt (max (max Cu Cv) 0)
  obtain ⟨hC, hρ⟩ := max_lt_iff.1 hρ
  obtain ⟨L, hL⟩ := hF ρ
  exact IsMildSolution.eqOn_of_lipschitzWith T (lipschitzWith_trunc hρ hL)
    ((T.isMildSolution_trunc_iff hρ fun t ht ↦
      (hCu t ht).trans ((le_max_left _ _).trans hC.le)).2 hu)
    ((T.isMildSolution_trunc_iff hρ fun t ht ↦
      (hCv t ht).trans ((le_max_right _ _).trans hC.le)).2 hv)

omit [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A map that is Lipschitz on every ball is continuous. -/
private theorem continuous_of_lipschitzOnBalls
    (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  obtain ⟨L, hL⟩ := hF (‖z‖ + 1)
  exact hL.continuousOn.continuousAt (closedBall_mem_nhds_of_mem (by simp))

omit [IsScalarTower ℝ 𝕜 X] in
/-- **Concatenation.** A mild solution on `[0, t₀]` followed by the mild solution from `u(t₀)`
on `[0, δ]` is a mild solution on `[0, t₀ + δ]` (semigroup law). -/
theorem IsMildSolution.concat (hFc : Continuous F) {x : X} {t0 δ : ℝ} {u v : ℝ → X}
    (ht0 : 0 ≤ t0) (hδ : 0 ≤ δ) (hu : T.IsMildSolution F x t0 u)
    (hv : T.IsMildSolution F (u t0) δ v) :
    T.IsMildSolution F x (t0 + δ) (fun s ↦ if s ≤ t0 then u s else v (s - t0)) := by
  set w : ℝ → X := fun s ↦ if s ≤ t0 then u s else v (s - t0) with hwdef
  have hw1 : EqOn w u (Icc 0 t0) := fun s hs ↦ ite_eq_left hs.2
  have hw2 : EqOn w (fun s ↦ v (s - t0)) (Icc t0 (t0 + δ)) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | h
    · simpa [hwdef] using (hv.2 0 ⟨le_rfl, hδ⟩).symm
    · exact ite_eq_right h.not_ge
  have hwc : ContinuousOn w (Icc 0 (t0 + δ)) := by
    rw [← Icc_union_Icc_eq_Icc ht0 (le_add_of_nonneg_right hδ)]
    refine ContinuousOn.union_of_isClosed (hu.1.congr hw1) (ContinuousOn.congr ?_ hw2)
      isClosed_Icc isClosed_Icc
    exact hv.1.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
      ⟨sub_nonneg.2 hs.1, by linarith [hs.2]⟩
  refine ⟨hwc, fun t ht ↦ ?_⟩
  rcases le_total t t0 with htt | htt
  · rw [hw1 ⟨ht.1, htt⟩, hu.2 t ⟨ht.1, htt⟩]
    refine congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht.1] at hs
    simp only [hw1 ⟨hs.1, hs.2.trans htt⟩]
  have hGc : ContinuousOn (fun s ↦ T (t - s) (F (w s))) (Icc 0 t) :=
    T.continuousOn_sub_apply (hFc.comp_continuousOn (hwc.mono (Icc_subset_Icc_right ht.2)))
  have hI0 : IntervalIntegrable (fun s ↦ T (t0 - s) (F (u s))) volume 0 t0 :=
    (T.continuousOn_sub_apply (hFc.comp_continuousOn hu.1)).intervalIntegrable_of_Icc ht0
  refine (hw2 ⟨htt, ht.2⟩).trans ((hv.2 _ ⟨sub_nonneg.2 htt, by linarith [ht.2]⟩).trans ?_)
  rw [hu.2 t0 ⟨ht0, le_rfl⟩,
    _root_.map_add, ← T.map_add_apply (sub_nonneg.2 htt) ht0, sub_add_cancel,
    ← (T (t - t0)).intervalIntegral_comp_comm hI0, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hGc.mono (Icc_subset_Icc_right htt)).intervalIntegrable_of_Icc ht0)
      ((hGc.mono (Icc_subset_Icc_left ht0)).intervalIntegrable_of_Icc htt)]
  congr 2
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht0] at hs
    rw [← T.map_add_apply (sub_nonneg.2 htt) (sub_nonneg.2 hs.2), sub_add_sub_cancel, hw1 hs]
  · rw [← sub_self t0, ← intervalIntegral.integral_comp_sub_right]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le htt] at hs
    rw [sub_sub_sub_cancel_right, hw2 ⟨hs.1, hs.2.trans ht.2⟩]

/-- **Maximal solution and blowup alternative.** -/
theorem exists_maximal (hF : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall 0 R)) (x : X) :
    ∃ (Tmax : ℝ≥0∞) (u : ℝ → X), 0 < Tmax ∧
      (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → T.IsMildSolution F x τ u) ∧
      (Tmax < ⊤ → ∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < Tmax ∧ C < ‖u t‖) := by
  classical
  -- `u t` is the value at `t` of a solution on `[0, t]`; it solves on every interval of existence
  let u : ℝ → X := fun t ↦ if h : ∃ v, T.IsMildSolution F x t v then h.choose t else 0
  have hu : ∀ {τ v}, T.IsMildSolution F x τ v → T.IsMildSolution F x τ u := fun {τ v} hv ↦
    IsMildSolution.congr T hv fun t ht ↦ by
      have h : ∃ v, T.IsMildSolution F x t v := ⟨v, hv.mono T ht.2⟩
      simp only [u, dite_eq_left h]
      exact h.choose_spec.eqOn T hF (hv.mono T ht.2) ⟨ht.1, le_rfl⟩
  set Tmax : ℝ≥0∞ := ⨆ (τ : ℝ) (_ : ∃ v, T.IsMildSolution F x τ v), ENNReal.ofReal τ
  have hle : ∀ {τ v}, T.IsMildSolution F x τ v → ENNReal.ofReal τ ≤ Tmax := fun {τ v} hv ↦
    le_iSup₂ (f := fun (τ : ℝ) (_ : ∃ v, T.IsMildSolution F x τ v) ↦ ENNReal.ofReal τ) τ ⟨v, hv⟩
  have hlt : ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → T.IsMildSolution F x τ u := by
    intro τ _ hlt
    obtain ⟨τ', ⟨v, hv⟩, hlt'⟩ := by simpa only [Tmax, lt_iSup_iff] using hlt
    exact (hu hv).mono T (ENNReal.ofReal_lt_ofReal_iff'.1 hlt').1.le
  have hTpos : 0 < Tmax := by
    obtain ⟨τ, hτ, h⟩ := T.exists_isMildSolution hF ‖x‖
    exact (ENNReal.ofReal_pos.2 hτ).trans_le (hle (h x le_rfl).choose_spec)
  refine ⟨Tmax, u, hTpos, hlt, fun htop C ↦ ?_⟩
  -- otherwise the solution extends from a time close to `Tmax` by a fixed time `δ`
  by_contra! hcon
  obtain ⟨δ, hδ, h⟩ := T.exists_isMildSolution hF C
  obtain ⟨t, htl, htT⟩ := exists_between
    (max_lt (ENNReal.toReal_pos hTpos.ne' htop.ne) (sub_lt_self Tmax.toReal hδ))
  obtain ⟨ht0, htδ⟩ := max_lt_iff.1 htl
  have htT' := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le htop.ne).2 htT
  obtain ⟨v, hv⟩ := h (u t) (hcon t ht0.le htT')
  have := (ENNReal.ofReal_le_iff_le_toReal htop.ne).1 (hle (IsMildSolution.concat T
    (continuous_of_lipschitzOnBalls hF) ht0.le hδ.le (hlt t ht0.le htT') hv))
  linarith

end C0Semigroup

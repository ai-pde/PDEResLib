import PDEResLib.Toolkit.ODE.Existence.LipschitzGlobalExistence
import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicFlow2D

/-!
# `C¹` dependence of ODE solutions on the initial point

For a `C¹` vector field `F : E → E` on a finite-dimensional real normed space we construct the
local flow `α x t` near a point `x₀` (Picard–Lindelöf on the ball `closedBall x₀ 2`, times
`|t| ≤ ε`) and prove that `(x, t) ↦ α x t` is jointly `C¹` — the classical **differentiability of
the flow** / **variational equation** theorem (Hartman, Coddington–Levinson).

* `ODEFlow.norm_le_of_norm_deriv_le_Icc` — a two-sided Grönwall estimate on `[-ε, ε]`.
* `ODEFlow.FlowSetup` — the data of the construction: constants `C` (bound of `‖DF‖` on the ball),
  `M` (bound of `‖F‖`), the time `ε`, the flow `α`, and the solution `Y x` of the **variational
  equation** `Y' = DF(α x t) ∘ Y`, `Y 0 = id`; `ODEFlow.exists_flowSetup` constructs it.
* `ODEFlow.FlowSetup.norm_flow_sub_flow_le` — Lipschitz dependence on the initial point.
* `ODEFlow.FlowSetup.exists_forall_norm_flow_sub_sub_le` — the `o(‖h‖)` estimate
  `‖α (x + h) t - α x t - Y x t h‖ ≤ c ‖h‖`, uniformly in `t` (Grönwall on the difference).
* `ODEFlow.FlowSetup.hasFDerivAt_flow` — the joint derivative `(v, τ) ↦ Y x t v + τ F (α x t)`.
* `ODEFlow.FlowSetup.contDiffOn_flow` — joint `C¹` regularity on `ball x₀ 1 ×ˢ Ioo (-ε) ε`.
* `Characteristics.hasC1LocalFlow_of_contDiff` — every `C¹` field has a `C¹` local flow.
* `Characteristics.QuasilinearFirstOrder2D.localCauchy` — the **unconditional local Cauchy
  theorem** for quasilinear first-order equations in the plane.
-/

open Set Filter Topology Metric Real
open scoped NNReal

namespace ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### A two-sided Grönwall estimate -/

/-- Grönwall on `[0, ε]` for a function differentiable within `[-ε, ε]`. -/
theorem norm_le_gronwallBound_of_norm_deriv_le_Icc_nonneg {f f' : ℝ → E} {ε δ K η : ℝ}
    (hf : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt f (f' t) (Icc (-ε) ε) t)
    (h0 : ‖f 0‖ ≤ δ) (bound : ∀ t ∈ Icc (-ε) ε, ‖f' t‖ ≤ K * ‖f t‖ + η) :
    ∀ t ∈ Icc 0 ε, ‖f t‖ ≤ gronwallBound δ K η t := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc (-ε) ε := Icc_subset_Icc (by linarith [ht.1, ht.2]) ht.2
  have hcont : ContinuousOn f (Icc 0 t) := (HasDerivWithinAt.continuousOn hf).mono hsub
  have hf' : ∀ s ∈ Ico 0 t, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs ↦
    (hf s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨by linarith [hs.1, ht.1, ht.2], hs.2.trans_le ht.2⟩)
  have := norm_le_gronwallBound_of_norm_deriv_right_le hcont hf' h0
    (fun s hs ↦ bound s (hsub (Ico_subset_Icc_self hs))) t ⟨ht.1, le_rfl⟩
  simpa using this

/-- Two-sided Grönwall on `[-ε, ε]`. -/
theorem norm_le_gronwallBound_of_norm_deriv_le_Icc {f f' : ℝ → E} {ε δ K η : ℝ}
    (hf : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt f (f' t) (Icc (-ε) ε) t)
    (h0 : ‖f 0‖ ≤ δ) (bound : ∀ t ∈ Icc (-ε) ε, ‖f' t‖ ≤ K * ‖f t‖ + η) :
    ∀ t ∈ Icc (-ε) ε, ‖f t‖ ≤ gronwallBound δ K η |t| := by
  intro t ht
  rcases le_or_gt 0 t with h0t | h0t
  · rw [abs_of_nonneg h0t]
    exact norm_le_gronwallBound_of_norm_deriv_le_Icc_nonneg hf h0 bound t ⟨h0t, ht.2⟩
  · rw [abs_of_neg h0t]
    have hneg : MapsTo (fun s : ℝ ↦ -s) (Icc (-ε) ε) (Icc (-ε) ε) := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hg : ∀ s ∈ Icc (-ε) ε,
        HasDerivWithinAt (fun s ↦ f (-s)) ((-1 : ℝ) • f' (-s)) (Icc (-ε) ε) s := fun s hs ↦
      HasDerivWithinAt.scomp s (hf (-s) (hneg hs)) (hasDerivWithinAt_neg s _) hneg
    have h0' : ‖(fun s ↦ f (-s)) 0‖ ≤ δ := by simpa using h0
    have bound' : ∀ s ∈ Icc (-ε) ε, ‖(-1 : ℝ) • f' (-s)‖ ≤ K * ‖(fun s ↦ f (-s)) s‖ + η := by
      intro s hs
      simpa using bound (-s) (hneg hs)
    have := norm_le_gronwallBound_of_norm_deriv_le_Icc_nonneg hg h0' bound' (-t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa using this

/-- Two-sided Grönwall on `[-ε, ε]` with the explicit bound `(δ + η / K) * exp (K * ε)`. -/
theorem norm_le_of_norm_deriv_le_Icc {f f' : ℝ → E} {ε δ K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η)
    (hf : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt f (f' t) (Icc (-ε) ε) t)
    (h0 : ‖f 0‖ ≤ δ) (bound : ∀ t ∈ Icc (-ε) ε, ‖f' t‖ ≤ K * ‖f t‖ + η) :
    ∀ t ∈ Icc (-ε) ε, ‖f t‖ ≤ (δ + η / K) * exp (K * ε) := by
  intro t ht
  have h1 := norm_le_gronwallBound_of_norm_deriv_le_Icc hf h0 bound t ht
  refine h1.trans ?_
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have habs : |t| ≤ ε := abs_le.mpr ⟨ht.1, ht.2⟩
  have hexp : exp (K * |t|) ≤ exp (K * ε) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK.le)
  have hηK : 0 ≤ η / K := div_nonneg hη hK.le
  have hpos := exp_pos (K * |t|)
  calc δ * exp (K * |t|) + η / K * (exp (K * |t|) - 1)
      ≤ δ * exp (K * ε) + η / K * exp (K * ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp hδ)
          (mul_le_mul_of_nonneg_left (by linarith) hηK)
    _ = (δ + η / K) * exp (K * ε) := by ring

/-! ### The flow and the variational equation -/

/-- The data of the local flow construction near `x₀` for the `C¹` field `F`: `‖fderiv ℝ F‖ ≤ C`
and `‖F‖ ≤ M` on `closedBall x₀ 2`; for every initial point `x ∈ closedBall x₀ 1` the flow
`α x : ℝ → E` solves `α' = F α`, `α 0 = x` on `[-ε, ε]` staying in `closedBall x₀ 2`, and
`Y x : ℝ → (E →L[ℝ] E)` solves the variational equation `Y' = DF (α x t) ∘ Y`, `Y 0 = id`. -/
structure FlowSetup (F : E → E) (x₀ : E) (C M ε : ℝ) (α : E → ℝ → E)
    (Y : E → ℝ → E →L[ℝ] E) : Prop where
  /-- The field is `C¹`. -/
  contDiff : ContDiff ℝ 1 F
  /-- The bound of the derivative is positive. -/
  C_pos : 0 < C
  /-- The bound of the field is nonnegative. -/
  M_nonneg : 0 ≤ M
  /-- The existence time is positive. -/
  ε_pos : 0 < ε
  /-- The field is bounded by `M` on the ball of radius `2`. -/
  normF : ∀ p ∈ closedBall x₀ 2, ‖F p‖ ≤ M
  /-- The derivative of the field is bounded by `C` on the ball of radius `2`. -/
  normDF : ∀ p ∈ closedBall x₀ 2, ‖fderiv ℝ F p‖ ≤ C
  /-- The flow starts at the initial point. -/
  init : ∀ x ∈ closedBall x₀ 1, α x 0 = x
  /-- The flow solves the differential equation on `[-ε, ε]`. -/
  deriv : ∀ x ∈ closedBall x₀ 1, ∀ t ∈ Icc (-ε) ε,
    HasDerivWithinAt (α x) (F (α x t)) (Icc (-ε) ε) t
  /-- The flow stays in the ball of radius `2`. -/
  mem : ∀ x ∈ closedBall x₀ 1, ∀ t ∈ Icc (-ε) ε, α x t ∈ closedBall x₀ 2
  /-- The solution of the variational equation starts at the identity. -/
  Yinit : ∀ x ∈ closedBall x₀ 1, Y x 0 = ContinuousLinearMap.id ℝ E
  /-- `Y` solves the variational equation along the flow. -/
  Yderiv : ∀ x ∈ closedBall x₀ 1, ∀ t ∈ Icc (-ε) ε,
    HasDerivWithinAt (Y x) ((fderiv ℝ F (α x t)).comp (Y x t)) (Icc (-ε) ε) t

section Construction

variable [FiniteDimensional ℝ E]

/-- **Construction of the local flow and of the variational solution** (Picard–Lindelöf). -/
theorem exists_flowSetup {F : E → E} (hF : ContDiff ℝ 1 F) (x₀ : E) :
    ∃ (C M ε : ℝ) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E), FlowSetup F x₀ C M ε α Y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hFc : Continuous F := hF.continuous
  have hDc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn hDc.continuousOn
  set M : ℝ := max M₀ 0 with hM
  set C : ℝ := max C₀ 0 + 1 with hC
  have hM0 : 0 ≤ M := le_max_right _ _
  have hC0 : 0 < C := by
    have := le_max_right C₀ 0
    linarith
  have hMF : ∀ p ∈ closedBall x₀ 2, ‖F p‖ ≤ M := fun p hp ↦ (hM₀ p hp).trans (le_max_left _ _)
  have hCF : ∀ p ∈ closedBall x₀ 2, ‖fderiv ℝ F p‖ ≤ C := fun p hp ↦
    (hC₀ p hp).trans (by linarith [le_max_left C₀ 0])
  set ε : ℝ := (M + 2 * C + 1)⁻¹ with hε
  have hden : 0 < M + 2 * C + 1 := by linarith
  have hε0 : 0 < ε := inv_pos.mpr hden
  have hMε : M * ε ≤ 1 := by
    rw [hε, mul_inv_le_iff₀ hden]
    linarith
  have hCε : 2 * C * ε ≤ 1 := by
    rw [hε, mul_inv_le_iff₀ hden]
    linarith
  have h0mem : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε0.le⟩
  -- `F` is `C`-Lipschitz on the ball
  have hLip : LipschitzOnWith (Real.toNNReal C) F (closedBall x₀ 2) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [Real.coe_toNNReal C hC0.le, dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x₀ 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hF.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt) hCF hq hp
  -- Picard–Lindelöf for the flow
  have hPL : IsPicardLindelof (fun _ : ℝ ↦ F) (tmin := -ε) (tmax := ε) ⟨0, h0mem⟩ x₀ 2 1
      (Real.toNNReal M) (Real.toNNReal C) := by
    refine IsPicardLindelof.of_time_independent (fun p hp ↦ ?_) hLip ?_
    · rw [Real.coe_toNNReal M hM0]
      exact hMF p hp
    · simp only [sub_zero, zero_sub, neg_neg, max_self, Real.coe_toNNReal M hM0]
      norm_num
      exact hMε
  have hsol : ∀ x, ∃ αx : ℝ → E, x ∈ closedBall x₀ 1 → αx 0 = x ∧
      (∀ t ∈ Icc (-ε) ε, HasDerivWithinAt αx (F (αx t)) (Icc (-ε) ε) t) ∧
      ∀ t ∈ Icc (-ε) ε, αx t ∈ closedBall x₀ 2 := by
    intro x
    by_cases hx : x ∈ closedBall x₀ 1
    · obtain ⟨αx, h0, hd, hm⟩ :=
        hPL.exists_forall_hasDerivWithinAt_Icc_mem_closedBall (x := x) (by simpa using hx)
      exact ⟨αx, fun _ ↦ ⟨h0, hd, fun t _ ↦ by simpa using hm t⟩⟩
    · exact ⟨fun _ ↦ x, fun h ↦ absurd h hx⟩
  choose α hα using hsol
  have hα0 : ∀ x ∈ closedBall x₀ 1, α x 0 = x := fun x hx ↦ (hα x hx).1
  have hαd : ∀ x ∈ closedBall x₀ 1, ∀ t ∈ Icc (-ε) ε,
      HasDerivWithinAt (α x) (F (α x t)) (Icc (-ε) ε) t := fun x hx ↦ (hα x hx).2.1
  have hαm : ∀ x ∈ closedBall x₀ 1, ∀ t ∈ Icc (-ε) ε, α x t ∈ closedBall x₀ 2 :=
    fun x hx ↦ (hα x hx).2.2
  -- Picard–Lindelöf for the variational equation
  have hvar : ∀ x, ∃ Yx : ℝ → E →L[ℝ] E, x ∈ closedBall x₀ 1 →
      Yx 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc (-ε) ε,
        HasDerivWithinAt Yx ((fderiv ℝ F (α x t)).comp (Yx t)) (Icc (-ε) ε) t := by
    intro x
    by_cases hx : x ∈ closedBall x₀ 1
    · have hPL' : IsPicardLindelof (fun t (Z : E →L[ℝ] E) ↦ (fderiv ℝ F (α x t)).comp Z)
          (tmin := -ε) (tmax := ε) ⟨0, h0mem⟩ 0 2 1 (Real.toNNReal (2 * C)) (Real.toNNReal C) :=
        { lipschitzOnWith := fun t ht ↦ by
            refine LipschitzOnWith.of_dist_le_mul fun Z _ W _ ↦ ?_
            rw [Real.coe_toNNReal C hC0.le, dist_eq_norm, dist_eq_norm,
              ← ContinuousLinearMap.comp_sub]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hCF _ (hαm x hx t ht)) (norm_nonneg _))
          continuousOn := fun Z _ ↦ by
            have hc : ContinuousOn (α x) (Icc (-ε) ε) := HasDerivWithinAt.continuousOn (hαd x hx)
            exact (hDc.comp_continuousOn hc).clm_comp continuousOn_const
          norm_le := fun t ht Z hZ ↦ by
            rw [Real.coe_toNNReal (2 * C) (by linarith)]
            have hZ' : ‖Z‖ ≤ 2 := by simpa using hZ
            calc ‖(fderiv ℝ F (α x t)).comp Z‖ ≤ ‖fderiv ℝ F (α x t)‖ * ‖Z‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ C * 2 := mul_le_mul (hCF _ (hαm x hx t ht)) hZ' (norm_nonneg _) hC0.le
              _ = 2 * C := by ring
          mul_max_le := by
            simp only [sub_zero, zero_sub, neg_neg, max_self,
              Real.coe_toNNReal (2 * C) (by linarith)]
            norm_num
            exact hCε }
      obtain ⟨Yx, h0, hd, -⟩ := hPL'.exists_forall_hasDerivWithinAt_Icc_mem_closedBall
        (x := ContinuousLinearMap.id ℝ E) (by simpa using ContinuousLinearMap.norm_id_le)
      exact ⟨Yx, fun _ ↦ ⟨h0, hd⟩⟩
    · exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, fun h ↦ absurd h hx⟩
  choose Y hY using hvar
  exact ⟨C, M, ε, α, Y,
    { contDiff := hF, C_pos := hC0, M_nonneg := hM0, ε_pos := hε0, normF := hMF, normDF := hCF,
      init := hα0, deriv := hαd, mem := hαm, Yinit := fun x hx ↦ (hY x hx).1,
      Yderiv := fun x hx ↦ (hY x hx).2 }⟩

end Construction

namespace FlowSetup

variable {F : E → E} {x₀ : E} {C M ε : ℝ} {α : E → ℝ → E} {Y : E → ℝ → E →L[ℝ] E}

/-- `F` is `C`-Lipschitz on `closedBall x₀ 2`. -/
theorem norm_F_sub_le (S : FlowSetup F x₀ C M ε α Y) {p q : E} (hp : p ∈ closedBall x₀ 2)
    (hq : q ∈ closedBall x₀ 2) : ‖F p - F q‖ ≤ C * ‖p - q‖ := by
  have hd : ∀ z ∈ closedBall x₀ 2, HasFDerivWithinAt F (fderiv ℝ F z) (closedBall x₀ 2) z :=
    fun z _ ↦ (S.contDiff.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt
  exact (convex_closedBall x₀ 2).norm_image_sub_le_of_norm_hasFDerivWithin_le hd S.normDF hq hp

/-- Uniform continuity of `DF` on `closedBall x₀ 2`. -/
theorem exists_forall_norm_fderiv_sub_lt [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ > 0, ∀ p ∈ closedBall x₀ 2, ∀ q ∈ closedBall x₀ 2, dist p q < θ →
      ‖fderiv ℝ F p - fderiv ℝ F q‖ < η := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc : ContinuousOn (fderiv ℝ F) (closedBall x₀ 2) :=
    (S.contDiff.continuous_fderiv one_ne_zero).continuousOn
  have hu := (isCompact_closedBall x₀ 2).uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨θ, hθ, h⟩ := hu η hη
  exact ⟨θ, hθ, fun p hp q hq hpq ↦ by rw [← dist_eq_norm]; exact h p hp q hq hpq⟩

/-- Lipschitz dependence on the initial point: `‖α x t - α y t‖ ≤ ‖x - y‖ exp (C ε)`. -/
theorem norm_flow_sub_flow_le (S : FlowSetup F x₀ C M ε α Y) {x y : E}
    (hx : x ∈ closedBall x₀ 1) (hy : y ∈ closedBall x₀ 1) {t : ℝ} (ht : t ∈ Icc (-ε) ε) :
    ‖α x t - α y t‖ ≤ ‖x - y‖ * exp (C * ε) := by
  have hf : ∀ s ∈ Icc (-ε) ε,
      HasDerivWithinAt (fun s ↦ α x s - α y s) (F (α x s) - F (α y s)) (Icc (-ε) ε) s :=
    fun s hs ↦ (S.deriv x hx s hs).sub (S.deriv y hy s hs)
  have h0 : ‖α x 0 - α y 0‖ ≤ ‖x - y‖ := by rw [S.init x hx, S.init y hy]
  have bound : ∀ s ∈ Icc (-ε) ε, ‖F (α x s) - F (α y s)‖ ≤ C * ‖α x s - α y s‖ + 0 := by
    intro s hs
    rw [add_zero]
    exact S.norm_F_sub_le (S.mem x hx s hs) (S.mem y hy s hs)
  have := norm_le_of_norm_deriv_le_Icc S.C_pos le_rfl hf h0 bound t ht
  simpa using this

/-- The flow is `M`-Lipschitz in time. -/
theorem norm_flow_sub_flow_le_time (S : FlowSetup F x₀ C M ε α Y) {x : E}
    (hx : x ∈ closedBall x₀ 1) {s t : ℝ} (hs : s ∈ Icc (-ε) ε) (ht : t ∈ Icc (-ε) ε) :
    ‖α x t - α x s‖ ≤ M * ‖t - s‖ :=
  (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le (S.deriv x hx)
    (fun s hs ↦ S.normF _ (S.mem x hx s hs)) hs ht

/-- The variational solution is bounded: `‖Y x t‖ ≤ exp (C ε)`. -/
theorem norm_Y_le (S : FlowSetup F x₀ C M ε α Y) {x : E} (hx : x ∈ closedBall x₀ 1) {t : ℝ}
    (ht : t ∈ Icc (-ε) ε) : ‖Y x t‖ ≤ exp (C * ε) := by
  have bound : ∀ s ∈ Icc (-ε) ε,
      ‖(fderiv ℝ F (α x s)).comp (Y x s)‖ ≤ C * ‖Y x s‖ + 0 := by
    intro s hs
    rw [add_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (S.normDF _ (S.mem x hx s hs)) (norm_nonneg _))
  have h0 : ‖Y x 0‖ ≤ 1 := by
    rw [S.Yinit x hx]
    exact ContinuousLinearMap.norm_id_le
  have := norm_le_of_norm_deriv_le_Icc S.C_pos le_rfl (S.Yderiv x hx) h0 bound t ht
  simpa using this

/-- The variational solution is Lipschitz in time. -/
theorem norm_Y_sub_Y_le_time (S : FlowSetup F x₀ C M ε α Y) {x : E} (hx : x ∈ closedBall x₀ 1)
    {s t : ℝ} (hs : s ∈ Icc (-ε) ε) (ht : t ∈ Icc (-ε) ε) :
    ‖Y x t - Y x s‖ ≤ C * exp (C * ε) * ‖t - s‖ := by
  refine (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le (S.Yderiv x hx)
    (fun s hs' ↦ ?_) hs ht
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (S.normDF _ (S.mem x hx s hs')) (S.norm_Y_le hx hs') (norm_nonneg _) S.C_pos.le)

/-- **The `o(‖h‖)` estimate**: `‖α y t - α x t - Y x t (y - x)‖ ≤ c ‖y - x‖` for `y` close to
`x`, uniformly in `t ∈ [-ε, ε]`. -/
theorem exists_forall_norm_flow_sub_sub_le [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y)
    {x : E} (hx : x ∈ closedBall x₀ 1) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ y ∈ closedBall x₀ 1, ‖y - x‖ < δ → ∀ t ∈ Icc (-ε) ε,
      ‖α y t - α x t - Y x t (y - x)‖ ≤ c * ‖y - x‖ := by
  set N : ℝ := exp (C * ε) with hN
  have hN0 : 0 < N := exp_pos _
  have hC0 : 0 < C := S.C_pos
  set η : ℝ := c * C / (N * N) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨θ, hθ, hθ'⟩ := S.exists_forall_norm_fderiv_sub_lt hη0
  refine ⟨θ / N, by positivity, fun y hy hyx t ht ↦ ?_⟩
  have hLip : ∀ s ∈ Icc (-ε) ε, ‖α y s - α x s‖ < θ := fun s hs ↦
    calc ‖α y s - α x s‖ ≤ ‖y - x‖ * N := S.norm_flow_sub_flow_le hy hx hs
      _ < θ / N * N := by gcongr
      _ = θ := div_mul_cancel₀ θ hN0.ne'
  -- the remainder in the Taylor expansion of `F`
  have hρ : ∀ s ∈ Icc (-ε) ε,
      ‖F (α y s) - F (α x s) - fderiv ℝ F (α x s) (α y s - α x s)‖ ≤ η * N * ‖y - x‖ := by
    intro s hs
    have hp : α x s ∈ closedBall x₀ 2 := S.mem x hx s hs
    have hq : α y s ∈ closedBall x₀ 2 := S.mem y hy s hs
    have hUc : Convex ℝ (closedBall x₀ 2 ∩ ball (α x s) θ) :=
      (convex_closedBall _ _).inter (convex_ball _ _)
    have hpU : α x s ∈ closedBall x₀ 2 ∩ ball (α x s) θ := ⟨hp, mem_ball_self hθ⟩
    have hqU : α y s ∈ closedBall x₀ 2 ∩ ball (α x s) θ :=
      ⟨hq, by rw [mem_ball, dist_eq_norm]; exact hLip s hs⟩
    have hd : ∀ z ∈ closedBall x₀ 2 ∩ ball (α x s) θ,
        HasFDerivWithinAt F (fderiv ℝ F z) (closedBall x₀ 2 ∩ ball (α x s) θ) z := fun z _ ↦
      (S.contDiff.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt
    have hb : ∀ z ∈ closedBall x₀ 2 ∩ ball (α x s) θ, ‖fderiv ℝ F z - fderiv ℝ F (α x s)‖ ≤ η :=
      fun z hz ↦ (hθ' z hz.1 _ hp (mem_ball.mp hz.2)).le
    calc ‖F (α y s) - F (α x s) - fderiv ℝ F (α x s) (α y s - α x s)‖
        ≤ η * ‖α y s - α x s‖ :=
          hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hb hpU hqU
      _ ≤ η * (‖y - x‖ * N) :=
          mul_le_mul_of_nonneg_left (S.norm_flow_sub_flow_le hy hx hs) hη0.le
      _ = η * N * ‖y - x‖ := by ring
  -- Grönwall for the difference `Δ`
  set Δ : ℝ → E := fun s ↦ α y s - α x s - Y x s (y - x) with hΔdef
  set Δ' : ℝ → E := fun s ↦
    F (α y s) - F (α x s) - ((fderiv ℝ F (α x s)).comp (Y x s)) (y - x) with hΔ'def
  have hΔ : ∀ s ∈ Icc (-ε) ε, HasDerivWithinAt Δ (Δ' s) (Icc (-ε) ε) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s ↦ α y s - α x s) (F (α y s) - F (α x s)) (Icc (-ε) ε) s :=
      (S.deriv y hy s hs).sub (S.deriv x hx s hs)
    have h2 : HasDerivWithinAt (fun s ↦ Y x s (y - x))
        (((fderiv ℝ F (α x s)).comp (Y x s)) (y - x)) (Icc (-ε) ε) s := by
      have := (S.Yderiv x hx s hs).clm_apply (hasDerivWithinAt_const s (Icc (-ε) ε) (y - x))
      simpa using this
    exact h1.sub h2
  have hΔ0 : ‖Δ 0‖ ≤ 0 := by
    simp only [hΔdef, S.init x hx, S.init y hy, S.Yinit x hx, ContinuousLinearMap.id_apply,
      sub_self, norm_zero, le_refl]
  have hbound : ∀ s ∈ Icc (-ε) ε, ‖Δ' s‖ ≤ C * ‖Δ s‖ + η * N * ‖y - x‖ := by
    intro s hs
    have heq : Δ' s = fderiv ℝ F (α x s) (Δ s) +
        (F (α y s) - F (α x s) - fderiv ℝ F (α x s) (α y s - α x s)) := by
      simp only [hΔdef, hΔ'def, map_sub, ContinuousLinearMap.comp_apply]
      abel
    rw [heq]
    calc ‖fderiv ℝ F (α x s) (Δ s) + (F (α y s) - F (α x s) - fderiv ℝ F (α x s) (α y s - α x s))‖
        ≤ ‖fderiv ℝ F (α x s) (Δ s)‖ +
          ‖F (α y s) - F (α x s) - fderiv ℝ F (α x s) (α y s - α x s)‖ := norm_add_le _ _
      _ ≤ C * ‖Δ s‖ + η * N * ‖y - x‖ :=
          add_le_add (ContinuousLinearMap.le_of_opNorm_le _ (S.normDF _ (S.mem x hx s hs)) _)
            (hρ s hs)
  have := norm_le_of_norm_deriv_le_Icc S.C_pos (by positivity) hΔ hΔ0 hbound t ht
  have hNne : N ≠ 0 := hN0.ne'
  have hCne : C ≠ 0 := hC0.ne'
  change ‖Δ t‖ ≤ c * ‖y - x‖
  calc ‖Δ t‖ ≤ (0 + η * N * ‖y - x‖ / C) * N := this
    _ = c * ‖y - x‖ := by
        rw [hη]
        field_simp
        ring

/-- Continuity of the variational solution in the initial point, uniformly in time. -/
theorem exists_forall_norm_Y_sub_Y_le [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y)
    {x : E} (hx : x ∈ closedBall x₀ 1) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ y ∈ closedBall x₀ 1, ‖y - x‖ < δ → ∀ t ∈ Icc (-ε) ε, ‖Y y t - Y x t‖ ≤ c := by
  set N : ℝ := exp (C * ε) with hN
  have hN0 : 0 < N := exp_pos _
  have hC0 : 0 < C := S.C_pos
  set η : ℝ := c * C / (N * N) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨θ, hθ, hθ'⟩ := S.exists_forall_norm_fderiv_sub_lt hη0
  refine ⟨θ / N, by positivity, fun y hy hyx t ht ↦ ?_⟩
  have hA : ∀ s ∈ Icc (-ε) ε, ‖fderiv ℝ F (α y s) - fderiv ℝ F (α x s)‖ ≤ η := by
    intro s hs
    refine (hθ' _ (S.mem y hy s hs) _ (S.mem x hx s hs) ?_).le
    rw [dist_eq_norm]
    calc ‖α y s - α x s‖ ≤ ‖y - x‖ * N := S.norm_flow_sub_flow_le hy hx hs
      _ < θ / N * N := by gcongr
      _ = θ := div_mul_cancel₀ θ hN0.ne'
  set D : ℝ → E →L[ℝ] E := fun s ↦ Y y s - Y x s with hDdef
  set D' : ℝ → E →L[ℝ] E := fun s ↦
    (fderiv ℝ F (α y s)).comp (Y y s) - (fderiv ℝ F (α x s)).comp (Y x s) with hD'def
  have hD : ∀ s ∈ Icc (-ε) ε, HasDerivWithinAt D (D' s) (Icc (-ε) ε) s := fun s hs ↦
    (S.Yderiv y hy s hs).sub (S.Yderiv x hx s hs)
  have hD0 : ‖D 0‖ ≤ 0 := by
    simp only [hDdef, S.Yinit x hx, S.Yinit y hy, sub_self, norm_zero, le_refl]
  have hbound : ∀ s ∈ Icc (-ε) ε, ‖D' s‖ ≤ C * ‖D s‖ + η * N := by
    intro s hs
    have heq : D' s = (fderiv ℝ F (α x s)).comp (D s) +
        (fderiv ℝ F (α y s) - fderiv ℝ F (α x s)).comp (Y y s) := by
      simp only [hDdef, hD'def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel
    rw [heq]
    calc ‖(fderiv ℝ F (α x s)).comp (D s) + (fderiv ℝ F (α y s) - fderiv ℝ F (α x s)).comp (Y y s)‖
        ≤ ‖(fderiv ℝ F (α x s)).comp (D s)‖ +
          ‖(fderiv ℝ F (α y s) - fderiv ℝ F (α x s)).comp (Y y s)‖ := norm_add_le _ _
      _ ≤ C * ‖D s‖ + η * N := by
          refine add_le_add ?_ ?_
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (S.normDF _ (S.mem x hx s hs)) (norm_nonneg _))
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hA s hs) (S.norm_Y_le hy hs) (norm_nonneg _) hη0.le)
  have := norm_le_of_norm_deriv_le_Icc S.C_pos (by positivity) hD hD0 hbound t ht
  have hNne : N ≠ 0 := hN0.ne'
  have hCne : C ≠ 0 := hC0.ne'
  change ‖D t‖ ≤ c
  calc ‖D t‖ ≤ (0 + η * N / C) * N := this
    _ = c := by
        rw [hη]
        field_simp
        ring

/-- Joint continuity of `(x, t) ↦ Y x t`. -/
theorem continuousOn_Y [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y) :
    ContinuousOn (fun p : E × ℝ ↦ Y p.1 p.2) (closedBall x₀ 1 ×ˢ Icc (-ε) ε) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x, t⟩ ⟨hx, ht⟩ c hc
  obtain ⟨δ₁, hδ₁, h₁⟩ := S.exists_forall_norm_Y_sub_Y_le hx (c := c / 3) (by positivity)
  set N : ℝ := exp (C * ε) with hN
  have hN0 : 0 < N := exp_pos _
  have hC0 : 0 < C := S.C_pos
  have hK : 0 < C * N + 1 := by positivity
  refine ⟨min δ₁ (c / 3 / (C * N + 1)), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨y, s⟩ ⟨hy, hs⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have hyx : ‖y - x‖ < δ₁ := by
    rw [← dist_eq_norm]
    exact hd1.trans_le (min_le_left _ _)
  have hst : ‖s - t‖ ≤ c / 3 / (C * N + 1) := by
    rw [← dist_eq_norm]
    exact (hd2.trans_le (min_le_right _ _)).le
  have h1 : ‖Y y s - Y y t‖ ≤ c / 3 := by
    calc ‖Y y s - Y y t‖ ≤ C * N * ‖s - t‖ := S.norm_Y_sub_Y_le_time hy ht hs
      _ ≤ (C * N + 1) * ‖s - t‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C * N + 1) * (c / 3 / (C * N + 1)) := mul_le_mul_of_nonneg_left hst hK.le
      _ = c / 3 := mul_div_cancel₀ _ hK.ne'
  have h2 : ‖Y y t - Y x t‖ ≤ c / 3 := h₁ y hy hyx t ht
  rw [dist_eq_norm]
  calc ‖Y y s - Y x t‖ = ‖(Y y s - Y y t) + (Y y t - Y x t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Y y s - Y y t‖ + ‖Y y t - Y x t‖ := norm_add_le _ _
    _ ≤ c / 3 + c / 3 := add_le_add h1 h2
    _ < c := by linarith

/-- The joint derivative of the flow at `(x, t)`. -/
noncomputable def jointDeriv (F : E → E) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E)
    (p : E × ℝ) : E × ℝ →L[ℝ] E :=
  (Y p.1 p.2).comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F (α p.1 p.2))

/-- `jointDeriv F α Y p v` equals `Y p.1 p.2 v.1 + v.2 • F (α p.1 p.2)`. -/
theorem jointDeriv_apply (F : E → E) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E) (p : E × ℝ)
    (v : E × ℝ) : jointDeriv F α Y p v = Y p.1 p.2 v.1 + v.2 • F (α p.1 p.2) := by
  simp [jointDeriv]

/-- **Joint differentiability of the flow**: at `(x, t)` with `‖x - x₀‖ < 1`, `|t| < ε`, the map
`(x, t) ↦ α x t` has derivative `(v, τ) ↦ Y x t v + τ • F (α x t)`. -/
theorem hasFDerivAt_flow [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y) {x : E}
    (hx : x ∈ ball x₀ 1) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasFDerivAt (fun p : E × ℝ ↦ α p.1 p.2) (jointDeriv F α Y (x, t)) (x, t) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set N : ℝ := exp (C * ε) with hN
  have hN0 : 0 < N := exp_pos _
  have hC0 : 0 < C := S.C_pos
  have hM0 : 0 ≤ M := S.M_nonneg
  have hx' : x ∈ closedBall x₀ 1 := ball_subset_closedBall hx
  have ht' : t ∈ Icc (-ε) ε := Ioo_subset_Icc_self ht
  set c₁ : ℝ := c / 3 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := S.exists_forall_norm_flow_sub_sub_le hx' hc₁0
  have hxb : 0 < 1 - ‖x - x₀‖ := by
    rw [mem_ball, dist_eq_norm] at hx
    linarith
  have htb1 : 0 < t + ε := by linarith [ht.1]
  have htb2 : 0 < ε - t := by linarith [ht.2]
  have hKM : 0 < C * M + 1 := by positivity
  have hKN : 0 < C * N + 1 := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (min δ₁ (1 - ‖x - x₀‖)) (min (min (t + ε) (ε - t))
    (min (c₁ / (C * M + 1)) (c₁ / (C * N + 1)))), ?_, ?_⟩
  · exact lt_min (lt_min hδ₁ hxb)
      (lt_min (lt_min htb1 htb2) (lt_min (by positivity) (by positivity)))
  rintro ⟨h, τ⟩ hp
  rw [dist_zero_right] at hp
  simp only [lt_min_iff] at hp
  obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩, hp5, hp6⟩ := hp
  have hh : ‖h‖ ≤ ‖(h, τ)‖ := norm_fst_le (h, τ)
  have hτ : ‖τ‖ ≤ ‖(h, τ)‖ := norm_snd_le (h, τ)
  have hτabs : |τ| ≤ ‖(h, τ)‖ := by rw [← Real.norm_eq_abs]; exact hτ
  set y : E := x + h with hy
  have hyx : y - x = h := by rw [hy, add_sub_cancel_left]
  have hy1 : y ∈ closedBall x₀ 1 := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y - x₀‖ = ‖(x - x₀) + h‖ := by rw [hy]; congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖h‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hyxδ : ‖y - x‖ < δ₁ := by rw [hyx]; exact hh.trans_lt hp1
  have hs1 : t + τ ∈ Icc (-ε) ε := by
    constructor
    · linarith [neg_le_abs τ]
    · linarith [le_abs_self τ]
  -- `T1`: the time increment
  have hT1 : ‖α y (t + τ) - α y t - τ • F (α y t)‖ ≤ C * M * ‖τ‖ * ‖τ‖ := by
    have hUc : Convex ℝ (Icc (-ε) ε ∩ closedBall t ‖τ‖) :=
      (convex_Icc _ _).inter (convex_closedBall _ _)
    have htU : t ∈ Icc (-ε) ε ∩ closedBall t ‖τ‖ := ⟨ht', mem_closedBall_self (norm_nonneg _)⟩
    have hsU : t + τ ∈ Icc (-ε) ε ∩ closedBall t ‖τ‖ :=
      ⟨hs1, by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]⟩
    have hg : ∀ s ∈ Icc (-ε) ε ∩ closedBall t ‖τ‖, HasDerivWithinAt (fun s ↦ α y s - s • F (α y t))
        (F (α y s) - F (α y t)) (Icc (-ε) ε ∩ closedBall t ‖τ‖) s := by
      intro s hs
      have h1 : HasDerivWithinAt (α y) (F (α y s)) (Icc (-ε) ε ∩ closedBall t ‖τ‖) s :=
        (S.deriv y hy1 s hs.1).mono inter_subset_left
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ s • F (α y t)) ((1 : ℝ) • F (α y t))
          (Icc (-ε) ε ∩ closedBall t ‖τ‖) s :=
        (hasDerivWithinAt_id s _).smul_const (F (α y t))
      rw [one_smul] at h2
      exact h1.sub h2
    have hb : ∀ s ∈ Icc (-ε) ε ∩ closedBall t ‖τ‖, ‖F (α y s) - F (α y t)‖ ≤ C * M * ‖τ‖ := by
      intro s hs
      have hst : ‖s - t‖ ≤ ‖τ‖ := by rw [← dist_eq_norm]; exact hs.2
      calc ‖F (α y s) - F (α y t)‖ ≤ C * ‖α y s - α y t‖ :=
            S.norm_F_sub_le (S.mem y hy1 s hs.1) (S.mem y hy1 t ht')
        _ ≤ C * (M * ‖s - t‖) :=
            mul_le_mul_of_nonneg_left (S.norm_flow_sub_flow_le_time hy1 ht' hs.1) hC0.le
        _ ≤ C * (M * ‖τ‖) := by gcongr
        _ = C * M * ‖τ‖ := by ring
    have := hUc.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb htU hsU
    rw [add_sub_cancel_left] at this
    calc ‖α y (t + τ) - α y t - τ • F (α y t)‖
        = ‖(α y (t + τ) - (t + τ) • F (α y t)) - (α y t - t • F (α y t))‖ := by
          congr 1
          rw [add_smul]
          abel
      _ ≤ C * M * ‖τ‖ * ‖τ‖ := this
  -- `T2`: the field at the two base points
  have hT2 : ‖τ • (F (α y t) - F (α x t))‖ ≤ C * N * ‖h‖ * ‖τ‖ := by
    rw [norm_smul]
    have hF' : ‖F (α y t) - F (α x t)‖ ≤ C * (N * ‖h‖) := by
      calc ‖F (α y t) - F (α x t)‖ ≤ C * ‖α y t - α x t‖ :=
            S.norm_F_sub_le (S.mem y hy1 t ht') (S.mem x hx' t ht')
        _ ≤ C * (‖y - x‖ * N) :=
            mul_le_mul_of_nonneg_left (S.norm_flow_sub_flow_le hy1 hx' ht') hC0.le
        _ = C * (N * ‖h‖) := by rw [hyx]; ring
    calc ‖τ‖ * ‖F (α y t) - F (α x t)‖ ≤ ‖τ‖ * (C * (N * ‖h‖)) :=
          mul_le_mul_of_nonneg_left hF' (norm_nonneg _)
      _ = C * N * ‖h‖ * ‖τ‖ := by ring
  -- `T3`: the `o(‖h‖)` estimate
  have hT3 : ‖α y t - α x t - Y x t h‖ ≤ c₁ * ‖h‖ := by
    have := h₁ y hy1 hyxδ t ht'
    rwa [hyx] at this
  -- the decomposition
  have hdecomp : α (x + h) (t + τ) - α x t - jointDeriv F α Y (x, t) (h, τ) =
      (α y (t + τ) - α y t - τ • F (α y t)) + τ • (F (α y t) - F (α x t)) +
        (α y t - α x t - Y x t h) := by
    rw [jointDeriv_apply, smul_sub, hy]
    abel
  have hb1 : C * M * ‖τ‖ ≤ c₁ := by
    calc C * M * ‖τ‖ ≤ (C * M + 1) * ‖τ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C * M + 1) * (c₁ / (C * M + 1)) :=
          mul_le_mul_of_nonneg_left (hτ.trans hp5.le) hKM.le
      _ = c₁ := mul_div_cancel₀ _ hKM.ne'
  have hb2 : C * N * ‖h‖ ≤ c₁ := by
    calc C * N * ‖h‖ ≤ (C * N + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C * N + 1) * (c₁ / (C * N + 1)) :=
          mul_le_mul_of_nonneg_left (hh.trans hp6.le) hKN.le
      _ = c₁ := mul_div_cancel₀ _ hKN.ne'
  change ‖α (x + h) (t + τ) - α x t - jointDeriv F α Y (x, t) (h, τ)‖ ≤ c * ‖(h, τ)‖
  rw [hdecomp]
  calc ‖(α y (t + τ) - α y t - τ • F (α y t)) + τ • (F (α y t) - F (α x t)) +
        (α y t - α x t - Y x t h)‖
      ≤ ‖α y (t + τ) - α y t - τ • F (α y t)‖ + ‖τ • (F (α y t) - F (α x t))‖ +
        ‖α y t - α x t - Y x t h‖ := norm_add₃_le
    _ ≤ C * M * ‖τ‖ * ‖τ‖ + C * N * ‖h‖ * ‖τ‖ + c₁ * ‖h‖ := add_le_add (add_le_add hT1 hT2) hT3
    _ ≤ c₁ * ‖(h, τ)‖ + c₁ * ‖(h, τ)‖ + c₁ * ‖(h, τ)‖ := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul hb1 hτ (norm_nonneg _) hc₁0.le
        · exact mul_le_mul hb2 hτ (norm_nonneg _) hc₁0.le
        · exact mul_le_mul_of_nonneg_left hh hc₁0.le
    _ = c * ‖(h, τ)‖ := by rw [hc₁]; ring

/-- **Joint `C¹` regularity of the flow** on `ball x₀ 1 ×ˢ Ioo (-ε) ε`. -/
theorem contDiffOn_flow [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y) :
    ContDiffOn ℝ 1 (fun p : E × ℝ ↦ α p.1 p.2) (ball x₀ 1 ×ˢ Ioo (-ε) ε) := by
  have hU : IsOpen (ball x₀ 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  have hsub : ball x₀ 1 ×ˢ Ioo (-ε) ε ⊆ closedBall x₀ 1 ×ˢ Icc (-ε) ε :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hd : ∀ p ∈ ball x₀ 1 ×ˢ Ioo (-ε) ε,
      HasFDerivAt (fun p : E × ℝ ↦ α p.1 p.2) (jointDeriv F α Y p) p :=
    fun p hp ↦ S.hasFDerivAt_flow hp.1 hp.2
  have hcont : ContinuousOn (fun p : E × ℝ ↦ α p.1 p.2) (ball x₀ 1 ×ˢ Ioo (-ε) ε) :=
    fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt
  have hYc : ContinuousOn (fun p : E × ℝ ↦ Y p.1 p.2) (ball x₀ 1 ×ˢ Ioo (-ε) ε) :=
    S.continuousOn_Y.mono hsub
  have hLc : ContinuousOn (jointDeriv F α Y) (ball x₀ 1 ×ˢ Ioo (-ε) ε) := by
    unfold jointDeriv
    refine (hYc.clm_comp continuousOn_const).add ?_
    have : ContinuousOn (fun p : E × ℝ ↦ StrongDual.smulRightL ℝ (E × ℝ) E
        (ContinuousLinearMap.snd ℝ E ℝ) (F (α p.1 p.2))) (ball x₀ 1 ×ˢ Ioo (-ε) ε) :=
      (StrongDual.smulRightL ℝ (E × ℝ) E
        (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp_continuousOn
        (S.contDiff.continuous.comp_continuousOn hcont)
    exact this
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp ↦ (hd p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact hLc.congr fun p hp ↦ (hd p hp).fderiv

end FlowSetup

end ODEFlow

namespace Characteristics

/-- **`C¹` dependence on initial data**: a `C¹` vector field on a finite-dimensional space admits,
near every point, a local flow which is jointly `C¹` in the initial point and the time. -/
theorem hasC1LocalFlow_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F) (x₀ : E) : HasC1LocalFlow F x₀ := by
  obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF x₀
  have hU : IsOpen (ball x₀ 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  have hmem : (x₀, (0 : ℝ)) ∈ ball x₀ 1 ×ˢ Ioo (-ε) ε :=
    ⟨mem_ball_self one_pos, by simpa using S.ε_pos, S.ε_pos⟩
  refine ⟨fun p ↦ α p.1 p.2, S.contDiffOn_flow.contDiffAt (hU.mem_nhds hmem), ?_, ?_⟩
  · exact Filter.eventually_of_mem (closedBall_mem_nhds x₀ one_pos) fun x hx ↦ S.init x hx
  · refine Filter.eventually_of_mem (hU.mem_nhds hmem) fun p hp ↦ ?_
    exact (S.deriv p.1 (ball_subset_closedBall hp.1) p.2 (Ioo_subset_Icc_self hp.2)).hasDerivAt
      (Icc_mem_nhds hp.2.1 hp.2.2)

/-- **Local Cauchy theorem for quasilinear first-order equations in the plane** (unconditional):
with `C¹` coefficients and nonzero transversality, the Cauchy problem
`a u_x + b u_y = c`, `u ∘ γ = h` has a local `C¹` solution near `γ s₀`, unique among local `C¹`
solutions. -/
theorem QuasilinearFirstOrder2D.localCauchy (E : QuasilinearFirstOrder2D) :
    E.LocalCauchyFirstOrder2D := by
  intro γ h s₀ ha hb hc hγ hh htr
  exact QuasilinearFirstOrder2D.localCauchy_of_hasC1LocalFlow
    (fun x₀ ↦ hasC1LocalFlow_of_contDiff (E.contDiff_charField ha hb hc) x₀) γ h s₀ ha hb hc hγ hh
    htr

end Characteristics

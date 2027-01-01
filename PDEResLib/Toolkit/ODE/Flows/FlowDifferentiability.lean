import PDEResLib.Toolkit.ODE.Existence.ContinuationCriterion
import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicFlow2D
import Mathlib.Analysis.Calculus.FDeriv.Partial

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

omit [FiniteDimensional ℝ E] in
/-- Linear equations `Y' = A(t) Y`, `Y(0) = 1` with continuous bounded coefficients on `[-ε, ε]`
have solutions there. -/
private theorem exists_hasDerivWithinAt_comp [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {ε C : ℝ}
    (hε : 0 < ε) (hA : ContinuousOn A (Icc (-ε) ε)) (hC : ∀ t ∈ Icc (-ε) ε, ‖A t‖ ≤ C) :
    ∃ Y : ℝ → E →L[ℝ] E, Y 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt Y ((A t).comp (Y t)) (Icc (-ε) ε) t := by
  have hε' : -ε ≤ ε := by linarith
  set B : ℝ → E →L[ℝ] E := IccExtend hε' ((Icc (-ε) ε).domRestrict A)
  have hB : Continuous B := hA.domRestrict.Icc_extend'
  have hBC (t) : ‖B t‖ ≤ C := hC _ (projIcc (-ε) ε hε' t).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hBC 0)
  obtain ⟨Y, hY0, hY⟩ := ODEContinuation.exists_forall_hasDerivAt_of_linear_growth
    (F := fun t Z ↦ (B t).comp Z) (fun Z ↦ hB.clm_comp continuous_const)
    (fun _ _ ↦ ⟨C.toNNReal, fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun Z _ W _ ↦ by
      rw [Real.coe_toNNReal C hC0, dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hBC t)⟩)
    (fun _ ↦ ⟨0, C, le_rfl, hC0, fun t _ Z ↦ by
      rw [zero_add]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hBC t)⟩)
    0 (ContinuousLinearMap.id ℝ E)
  refine ⟨Y, hY0, fun t ht ↦ ?_⟩
  have h := (hY t).hasDerivWithinAt (s := Icc (-ε) ε)
  rwa [show B t = A t from IccExtend_of_mem hε' _ ht] at h

/-- **Construction of the local flow and of the variational solution** (Picard–Lindelöf). -/
theorem exists_flowSetup {F : E → E} (hF : ContDiff ℝ 1 F) (x₀ : E) :
    ∃ (C M ε : ℝ) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E), FlowSetup F x₀ C M ε α Y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hDc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  obtain ⟨M, hMF⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMF x₀ (mem_closedBall_self zero_le_two))
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn hDc.continuousOn
  set C : ℝ := max C₀ 1
  have hC0 : 0 < C := one_pos.trans_le (le_max_right _ _)
  have hCF : ∀ p ∈ closedBall x₀ 2, ‖fderiv ℝ F p‖ ≤ C := fun p hp ↦
    (hC₀ p hp).trans (le_max_left _ _)
  set ε : ℝ := (M + 1)⁻¹
  have hε0 : 0 < ε := by positivity
  have hMε : M * ε ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  have hLip : LipschitzOnWith C.toNNReal F (closedBall x₀ 2) :=
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ by
      rw [Real.coe_toNNReal C hC0.le, dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hF.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt) hCF hq hp
  have hPL : IsPicardLindelof (fun _ : ℝ ↦ F) (tmin := -ε) (tmax := ε)
      ⟨0, by linarith, hε0.le⟩ x₀ 2 1 M.toNNReal C.toNNReal := by
    refine IsPicardLindelof.of_time_independent (fun p hp ↦ ?_) hLip ?_
    · rw [Real.coe_toNNReal M hM0]
      exact hMF p hp
    · simp only [sub_zero, zero_sub, neg_neg, max_self, Real.coe_toNNReal M hM0]
      norm_num
      exact hMε
  have hsol (x) (hx : x ∈ closedBall x₀ 1) :=
    hPL.exists_forall_hasDerivWithinAt_Icc_mem_closedBall (x := x) (by simpa using hx)
  choose! α hα0 hαd hαm using hsol
  have hαm' : ∀ x ∈ closedBall x₀ 1, ∀ t ∈ Icc (-ε) ε, α x t ∈ closedBall x₀ 2 :=
    fun x hx t _ ↦ by simpa using hαm x hx t
  have hvar (x) (hx : x ∈ closedBall x₀ 1) :=
    exists_hasDerivWithinAt_comp hε0 (hDc.comp_continuousOn
      (HasDerivWithinAt.continuousOn (hαd x hx))) fun t ht ↦ hCF _ (hαm' x hx t ht)
  choose! Y hY0 hYd using hvar
  exact ⟨C, M, ε, α, Y,
    { contDiff := hF, C_pos := hC0, M_nonneg := hM0, ε_pos := hε0, normF := hMF, normDF := hCF,
      init := hα0, deriv := hαd, mem := hαm', Yinit := hY0, Yderiv := hYd }⟩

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

/-- The remainder in the Taylor expansion of `F` at `p`, if `DF` oscillates by at most `η` near
`p`. -/
private theorem norm_F_sub_sub_le (S : FlowSetup F x₀ C M ε α Y) {η θ : ℝ} (hθ : 0 < θ)
    (h : ∀ p ∈ closedBall x₀ 2, ∀ q ∈ closedBall x₀ 2, dist p q < θ →
      ‖fderiv ℝ F p - fderiv ℝ F q‖ < η) {p q : E} (hp : p ∈ closedBall x₀ 2)
    (hq : q ∈ closedBall x₀ 2) (hpq : ‖q - p‖ < θ) :
    ‖F q - F p - fderiv ℝ F p (q - p)‖ ≤ η * ‖q - p‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (s := closedBall x₀ 2 ∩ ball p θ)
    (fun z _ ↦ (S.contDiff.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (h z hz.1 p hp hz.2).le) ((convex_closedBall x₀ 2).inter (convex_ball p θ))
    ⟨hp, mem_ball_self hθ⟩
    ⟨hq, by rwa [mem_ball, dist_eq_norm]⟩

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
  -- Grönwall for the difference `Δ`
  set Δ : ℝ → E := fun s ↦ α y s - α x s - Y x s (y - x)
  have hΔ : ∀ s ∈ Icc (-ε) ε, HasDerivWithinAt Δ
      (F (α y s) - F (α x s) - ((fderiv ℝ F (α x s)).comp (Y x s)) (y - x)) (Icc (-ε) ε) s :=
    fun s hs ↦ ((S.deriv y hy s hs).sub (S.deriv x hx s hs)).sub (by
      simpa using (S.Yderiv x hx s hs).clm_apply (hasDerivWithinAt_const s _ (y - x)))
  have hΔ0 : ‖Δ 0‖ ≤ 0 := by simp [Δ, S.init x hx, S.init y hy, S.Yinit x hx]
  refine (norm_le_of_norm_deriv_le_Icc S.C_pos (η := η * N * ‖y - x‖) (by positivity) hΔ hΔ0
    (fun s hs ↦ ?_) t ht).trans_eq (by rw [hη]; field_simp; ring)
  have hp := S.mem x hx s hs
  rw [show F (α y s) - F (α x s) - ((fderiv ℝ F (α x s)).comp (Y x s)) (y - x) =
      fderiv ℝ F (α x s) (Δ s) +
        (F (α y s) - F (α x s) - fderiv ℝ F (α x s) (α y s - α x s)) by
    simp only [Δ, map_sub, ContinuousLinearMap.comp_apply]
    abel]
  refine norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (S.normDF _ hp) _)
    ((S.norm_F_sub_sub_le hθ hθ' hp (S.mem y hy s hs) (hLip s hs)).trans ?_)
  rw [mul_assoc, mul_comm N]
  gcongr
  exact S.norm_flow_sub_flow_le hy hx hs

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
  have hD : ∀ s ∈ Icc (-ε) ε, HasDerivWithinAt (fun s ↦ Y y s - Y x s)
      ((fderiv ℝ F (α y s)).comp (Y y s) - (fderiv ℝ F (α x s)).comp (Y x s)) (Icc (-ε) ε) s :=
    fun s hs ↦ (S.Yderiv y hy s hs).sub (S.Yderiv x hx s hs)
  refine (norm_le_of_norm_deriv_le_Icc S.C_pos (δ := 0) (η := η * N) (by positivity) hD
    (by simp [S.Yinit x hx, S.Yinit y hy]) (fun s hs ↦ ?_) t ht).trans_eq
      (by rw [hη]; field_simp; ring)
  rw [show (fderiv ℝ F (α y s)).comp (Y y s) - (fderiv ℝ F (α x s)).comp (Y x s) =
      (fderiv ℝ F (α x s)).comp (Y y s - Y x s) +
        (fderiv ℝ F (α y s) - fderiv ℝ F (α x s)).comp (Y y s) by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel]
  refine norm_add_le_of_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  · gcongr
    exact S.normDF _ (S.mem x hx s hs)
  · gcongr
    exacts [hA s hs, S.norm_Y_le hy hs]

/-- Joint continuity of `(x, t) ↦ Y x t`. -/
theorem continuousOn_Y [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y) :
    ContinuousOn (fun p : E × ℝ ↦ Y p.1 p.2) (closedBall x₀ 1 ×ˢ Icc (-ε) ε) := by
  have hK : 0 ≤ C * exp (C * ε) := mul_nonneg S.C_pos.le (exp_pos _).le
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ ⟨C * exp (C * ε), hK⟩
    (fun x hx ↦ LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_)
    fun t ht ↦ Metric.continuousOn_iff.2 fun x hx c hc ↦ ?_
  · rw [dist_eq_norm, dist_eq_norm]
    exact S.norm_Y_sub_Y_le_time hx hs ht
  · obtain ⟨δ, hδ, h⟩ := S.exists_forall_norm_Y_sub_Y_le hx (half_pos hc)
    refine ⟨δ, hδ, fun y hy hyx ↦ ?_⟩
    rw [dist_eq_norm] at hyx ⊢
    exact (h y hy hyx t ht).trans_lt (half_lt_self hc)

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
  have hU : ball x₀ 1 ×ˢ Ioo (-ε) ε ∈ 𝓝 (x, t) := (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩
  have hU' : closedBall x₀ 1 ×ˢ Icc (-ε) ε ∈ 𝓝 (x, t) :=
    mem_of_superset hU (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have hα : ContinuousOn (fun p : E × ℝ ↦ α p.1 p.2) (closedBall x₀ 1 ×ˢ Icc (-ε) ε) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨exp (C * ε), (exp_pos _).le⟩
      (fun y hy s hs ↦ (S.deriv y hy s hs).continuousWithinAt)
      fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact (S.norm_flow_sub_flow_le hy hz hs).trans_eq (mul_comm _ _)
  -- the partial derivatives exist near `(x, t)` and are continuous there
  have h := hasStrictFDerivAt_uncurry_coprod (u := (x, t)) (f := α) (f₁ := Y)
    (f₂ := fun y s ↦ ContinuousLinearMap.toSpanSingleton ℝ (F (α y s)))
    (by
      filter_upwards [hU] with v hv
      refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
      obtain ⟨δ, hδ, h⟩ := S.exists_forall_norm_flow_sub_sub_le (ball_subset_closedBall hv.1) hc
      filter_upwards [isOpen_ball.mem_nhds hv.1, ball_mem_nhds v.1 hδ] with y hy hyv
      exact h y (ball_subset_closedBall hy) (by rwa [← dist_eq_norm]) _ (Ioo_subset_Icc_self hv.2))
    (by
      filter_upwards [hU] with v hv
      exact ((S.deriv v.1 (ball_subset_closedBall hv.1) v.2 (Ioo_subset_Icc_self hv.2)).hasDerivAt
        (Icc_mem_nhds hv.2.1 hv.2.2)).hasFDerivAt)
    (S.continuousOn_Y.continuousAt hU')
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp
      (S.contDiff.continuous.continuousAt.comp (hα.continuousAt hU')))
  fun_prop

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

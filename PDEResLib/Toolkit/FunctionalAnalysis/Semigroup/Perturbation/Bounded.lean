import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Resolvent
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Semilinear

/-!
# Bounded perturbations

If `A` generates a `C₀`-semigroup `T` with `‖T t‖ ≤ M e^{ωt}` and `B` is bounded, then `A + B`
(with domain `D(A)`) generates a `C₀`-semigroup `S` with `‖S t‖ ≤ M e^{(ω + M‖B‖)t}`, and `S`
solves the variation-of-constants equation

  `S t x = T t x + ∫₀ᵗ T (t − s) B S s x ds`.

## Main definitions and statements

* `C0Semigroup.addBounded A B`: the partial linear map `A + B` on `D(A)`;
* `C0Semigroup.exists_perturbation`: the perturbation theorem;
* `C0Semigroup.IsMildSolution.norm_le`: the Grönwall bound for
  `u(t) = T t x + ∫₀ᵗ T (t − s) F(u(s)) ds` when `‖F y‖ ≤ L ‖y‖`;
* `C0Semigroup.exists_forall_isMildSolution`: this equation has a global solution for `F = B`.

## Proof

The variation-of-constants equation says that `t ↦ S t x` is a mild solution of `u' = A u + B u`.
It has a maximal solution (`exists_maximal`), which is global by the Grönwall bound
`M e^{(ω + M‖B‖)t}`. Uniqueness gives linearity and, with the concatenation of solutions, the
semigroup law. Finally
`h⁻¹ (S h x − x) − h⁻¹ (T h x − x) = h⁻¹ ∫₀ʰ T (h − s) B S s x ds → B x`, so `S` and `T` have the
same generator domain and `A_S = A_T + B`.
-/

open Filter Topology Set MeasureTheory
open scoped NNReal

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- `A + B` with domain `D(A)`, for a partial linear map `A` and a bounded operator `B`. -/
def addBounded (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) : X →ₗ.[𝕜] X where
  domain := A.domain
  toFun := A.toFun + (B : X →ₗ[𝕜] X).comp A.domain.subtype

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `(addBounded A B).domain` equals `A.domain`. -/
@[simp] theorem addBounded_domain (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) :
    (addBounded A B).domain = A.domain := rfl

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `addBounded A B x` equals `A x + B x`. -/
theorem addBounded_apply (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) (x : (addBounded A B).domain) :
    addBounded A B x = A x + B x := rfl

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Adding and subtracting a bounded operator: `(A + B) − B = A`. -/
theorem addBounded_neg_cancel (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) :
    addBounded (addBounded A B) (-B) = A :=
  LinearPMap.ext rfl fun y _ hy ↦ show A ⟨y, hy⟩ + B y + (-B) y = A ⟨y, hy⟩ by simp

/-! ### Solutions of the variation-of-constants equation -/

variable (T : C0Semigroup 𝕜 X)

omit [IsScalarTower ℝ 𝕜 X] in
/-- **Grönwall bound** for mild solutions: if `‖T t‖ ≤ M e^{ωt}` and `‖F y‖ ≤ L ‖y‖`, a solution of
`u(t) = T t x + ∫₀ᵗ T (t − s) F(u(s)) ds` satisfies `‖u(t)‖ ≤ M e^{(ω + ML)t} ‖x‖`. -/
theorem IsMildSolution.norm_le {F : X → X} {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L * ‖y‖)
    {M ω : ℝ} (hT : T.IsBound M ω) {x : X} {τ : ℝ} {u : ℝ → X} (hu : T.IsMildSolution F x τ u)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : ‖u t‖ ≤ M * Real.exp ((ω + M * L) * t) * ‖x‖ := by
  have hcancel (s : ℝ) : Real.exp (ω * s) * Real.exp (-(ω * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hφ : ContinuousOn (fun s ↦ Real.exp (-(ω * s)) * ‖u s‖) (Icc 0 τ) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(ω * s))).continuousOn.mul hu.1.norm
  have key := Duhamel.TimeDependent.le_mul_exp_of_le_add_const_mul_integral (a := M * ‖x‖)
    (mul_nonneg hT.nonneg hL) hφ (fun s hs ↦ ?_) ht
  · calc ‖u t‖ = Real.exp (ω * t) * (Real.exp (-(ω * t)) * ‖u t‖) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ Real.exp (ω * t) * (M * ‖x‖ * Real.exp (M * L * t)) := by gcongr
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  · have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
      (f := fun r ↦ T (s - r) (F (u r)))
      (g := fun r ↦ Real.exp (ω * s) * (M * L) * (Real.exp (-(ω * r)) * ‖u r‖))
      (ae_of_all _ fun r hr ↦ ?_)
      (((hφ.mono (Icc_subset_Icc_right hs.2)).const_mul _).intervalIntegrable_of_Icc hs.1)
    · rw [intervalIntegral.integral_const_mul] at hi
      rw [← mul_le_mul_iff_right₀ (Real.exp_pos (ω * s)), ← mul_assoc, hcancel, one_mul, hu.2 s hs]
      exact (norm_add_le _ _).trans ((add_le_add (hT.norm_apply_le hs.1 x) hi).trans_eq (by ring))
    · refine ((T _).le_of_opNorm_le_of_le (hT _ (sub_nonneg.2 hr.2)) (hF _)).trans_eq ?_
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]
      ring

/-- Averages over shrinking intervals: if `ψ` is continuous on `ℝ × ℝ`, then
`h⁻¹ ∫₀ʰ ψ(h, s) ds → ψ(0, 0)` as `h → 0`. -/
theorem tendsto_inv_smul_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : ℝ → ℝ → E} (hψ : Continuous fun p : ℝ × ℝ ↦ ψ p.1 p.2) :
    Tendsto (fun h ↦ h⁻¹ • ∫ s in (0 : ℝ)..h, ψ h s) (𝓝[≠] 0) (𝓝 (ψ 0 0)) := by
  have hc : Continuous fun h : ℝ ↦ ∫ σ in (0 : ℝ)..1, ψ h (h * σ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  refine ((hc.tendsto' 0 (ψ 0 0) (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp [intervalIntegral.integral_comp_mul_left _ hh]

variable [CompleteSpace X] (B : X →L[𝕜] X)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A bounded operator is Lipschitz on every ball. -/
private theorem lipschitzOnWith_clm (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L B (Metric.closedBall 0 R) :=
  ⟨_, B.lipschitzWith.lipschitzOnWith⟩

/-- For a bounded operator `B` the equation `u(t) = T t x + ∫₀ᵗ T (t − s) B u(s) ds` has a
solution on `[0, ∞)`. -/
theorem exists_forall_isMildSolution (x : X) : ∃ u : ℝ → X, ∀ τ, T.IsMildSolution B x τ u := by
  obtain ⟨Tmax, u, -, hu, hblow⟩ := T.exists_maximal (lipschitzOnWith_clm B) x
  have htop : Tmax = ⊤ := by
    by_contra htop
    obtain ⟨M, ω, hM, hω, hT⟩ := T.exists_isBound
    obtain ⟨t, ht, htT, hlt⟩ := hblow (lt_top_iff_ne_top.2 htop)
      (M * Real.exp ((ω + M * ‖B‖) * Tmax.toReal) * ‖x‖)
    refine hlt.not_ge (((hu t ht htT).norm_le T (norm_nonneg B) B.le_opNorm hT
      ⟨ht, le_rfl⟩).trans ?_)
    have := ((ENNReal.ofReal_lt_iff_lt_toReal ht htop).1 htT).le
    gcongr
  exact ⟨u, fun τ ↦ (hu (max τ 0) (le_max_right _ _) (htop ▸ ENNReal.ofReal_lt_top)).mono T
    (le_max_left _ _)⟩

omit [IsScalarTower ℝ 𝕜 X] in
/-- The integrand of the variation-of-constants equation is integrable. -/
private theorem intervalIntegrable_mild {x : X} {τ : ℝ} {u : ℝ → X}
    (hu : T.IsMildSolution B x τ u) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    IntervalIntegrable (fun r ↦ T (t - r) (B (u r))) volume 0 t :=
  (T.continuousOn_sub_apply (B.continuous.comp_continuousOn
    (hu.1.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1

/-- There is a `C₀`-semigroup whose trajectories solve the variation-of-constants equation. -/
private theorem exists_semigroup_isMildSolution :
    ∃ S : C0Semigroup 𝕜 X, ∀ x τ, T.IsMildSolution B x τ (fun t ↦ S t x) := by
  choose u hu using T.exists_forall_isMildSolution B
  have huniq {x : X} {τ : ℝ} {v : ℝ → X} (hv : T.IsMildSolution B x τ v) (hτ : 0 ≤ τ) :
      v τ = u x τ := hv.eqOn T (lipschitzOnWith_clm B) (hu x τ) ⟨hτ, le_rfl⟩
  have h0 (x : X) : u x 0 = x := by simpa using (hu x 0).2 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨M, ω, -, -, hT⟩ := T.exists_isBound
  have hS (t : ℝ) : ∃ S : X →L[𝕜] X, 0 ≤ t → ∀ x, S x = u x t := by
    by_cases ht : 0 ≤ t
    · refine ⟨LinearMap.mkContinuous
        { toFun := fun x ↦ u x t, map_add' := fun x y ↦ ?_, map_smul' := fun c x ↦ ?_ } _
        fun x ↦ (hu x t).norm_le T (norm_nonneg B) B.le_opNorm hT ⟨ht, le_rfl⟩, fun _ _ ↦ rfl⟩
      · refine (huniq (v := u x + u y) ⟨(hu x t).1.add (hu y t).1, fun s hs ↦ ?_⟩ ht).symm
        simp only [Pi.add_apply, _root_.map_add, (hu x t).2 s hs, (hu y t).2 s hs]
        rw [intervalIntegral.integral_add (T.intervalIntegrable_mild B (hu x t) hs)
          (T.intervalIntegrable_mild B (hu y t) hs)]
        abel
      · refine (huniq (v := c • u x) ⟨(hu x t).1.const_smul c, fun s hs ↦ ?_⟩ ht).symm
        simp [Pi.smul_apply, _root_.map_smul, (hu x t).2 s hs, smul_add]
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose S hS using hS
  refine ⟨⟨S, ?_, fun s t hs ht ↦ ?_, fun x ↦ ?_⟩, fun x τ ↦
    (hu x τ).congr T fun t ht ↦ hS t ht.1 x⟩
  · ext x
    simp [hS 0 le_rfl, h0]
  · ext x
    change S (s + t) x = S s (S t x)
    rw [hS _ (add_nonneg hs ht), hS s hs, hS t ht, add_comm s t]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [add_zero, h0]
    have h := huniq ((hu x t).concat T B.continuous ht hs (hu (u x t) s)) (add_nonneg ht hs)
    simpa [hs'.not_ge] using h.symm
  · refine ContinuousOn.congr (f := u x) (fun t ht ↦ ?_) fun t ht ↦ hS t ht x
    exact ((hu x (t + 1)).1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)

omit [IsScalarTower ℝ 𝕜 X] in
/-- If the trajectories of `S` solve the variation-of-constants equation, then the generator of `S`
takes `x` to `y` if and only if the generator of `T` takes `x` to `y - B x`. -/
private theorem hasGenAt_iff_of_isMildSolution {S : C0Semigroup 𝕜 X}
    (hS : ∀ x τ, T.IsMildSolution B x τ (fun t ↦ S t x)) (x y : X) :
    S.HasGenAt x y ↔ T.HasGenAt x (y - B x) := by
  have hD : Tendsto (fun h ↦ h⁻¹ • ∫ σ in (0 : ℝ)..h, T (h - σ) (B (S σ x))) (𝓝[>] 0)
      (𝓝 (B x)) := by
    have hψ : Continuous fun p : ℝ × ℝ ↦ T (max (p.1 - p.2) 0) (B (S (max p.2 0) x)) :=
      T.continuous_uncurry_max.comp (f := fun p : ℝ × ℝ ↦ (p.1 - p.2, B (S (max p.2 0) x)))
        ((continuous_fst.sub continuous_snd).prodMk (B.continuous.comp
          (S.continuous_uncurry_max.comp (continuous_snd.prodMk continuous_const))))
    have h := (tendsto_inv_smul_intervalIntegral (ψ := fun h σ ↦
      T (max (h - σ) 0) (B (S (max σ 0) x))) hψ).mono_left (nhdsGT_le_nhdsNE 0)
    simp only [sub_self, max_self, map_zero_apply] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine congrArg _ (intervalIntegral.integral_congr fun σ hσ ↦ ?_)
    rw [uIcc_of_le (le_of_lt hh)] at hσ
    simp only [max_eq_left hσ.1, max_eq_left (sub_nonneg.2 hσ.2)]
  have hquot : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (S h x - x) = h⁻¹ • (T h x - x) +
      h⁻¹ • ∫ σ in (0 : ℝ)..h, T (h - σ) (B (S σ x)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [← smul_add, sub_add_eq_add_sub, ← (hS x h).2 h ⟨le_of_lt hh, le_rfl⟩]
  refine ⟨fun hy ↦ (hy.sub hD).congr' ?_, fun hy ↦ ?_⟩
  · filter_upwards [hquot] with h hh
    rw [hh, add_sub_cancel_right]
  · have := Tendsto.add hy hD
    rw [sub_add_cancel] at this
    exact this.congr' (hquot.mono fun h hh ↦ hh.symm)

/-- **Bounded perturbation theorem.** -/
theorem exists_perturbation (T : C0Semigroup 𝕜 X) {M ω : ℝ} (hT : T.IsBound M ω)
    (B : X →L[𝕜] X) :
    ∃ S : C0Semigroup 𝕜 X, S.generator = addBounded T.generator B ∧
      S.IsBound M (ω + M * ‖B‖) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, S t x = T t x + ∫ s in (0 : ℝ)..t, T (t - s) (B (S s x)) := by
  obtain ⟨S, hS⟩ := T.exists_semigroup_isMildSolution B
  have hgen := T.hasGenAt_iff_of_isMildSolution B hS
  refine ⟨S, LinearPMap.ext (Submodule.ext fun x ↦ ?_) fun x hx hx' ↦ ?_, fun t ht ↦ ?_,
    fun t ht x ↦ (hS x t).2 t ⟨ht, le_rfl⟩⟩
  · exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, (hgen x y).1 hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨y + B x, (hgen x _).2 (by rwa [add_sub_cancel_right])⟩⟩
  · exact sub_eq_iff_eq_add.1 (T.generator_eq_of_hasGenAt hx'
      ((hgen x _).1 (S.hasGenAt_generator ⟨x, hx⟩))).symm
  · exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hT.nonneg (Real.exp_pos _).le)
      fun x ↦ (hS x t).norm_le T (norm_nonneg B) B.le_opNorm hT ⟨ht, le_rfl⟩

end C0Semigroup

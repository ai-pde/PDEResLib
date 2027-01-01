import PDEResLib.Toolkit.ODE.Existence.LipschitzGlobalExistence

/-!
# The continuation criterion for ordinary differential equations

Companion to `pde_latex/PDE/Methods/ODEMethods/`.  Let `F : ℝ → E → E` be a (possibly
time-dependent) vector field on a complete normed space, continuous in time and Lipschitz in the
state variable on every closed ball, uniformly on compact time intervals
(`ODEContinuation.IsLocallyLipschitzField F t₀`; every `C¹` autonomous field on a
finite-dimensional space qualifies, `ODEContinuation.isLocallyLipschitzField_of_contDiff`).

* `ODEContinuation.exists_uniform_step` — **(i) local existence with a uniform time step**: on
  a closed ball `closedBall 0 R` and a compact time interval `[t₀, T]` there is a step `h > 0`
  such that from every initial point of the ball and every initial time `s` the equation
  `x' = F t x` has a solution on `[s, s + h]` (Picard–Lindelöf on the ball of radius `1`
  around the initial point).
* `ODEContinuation.eqOn_Icc_of_mem_closedBall` — uniqueness for solutions staying in a ball.
* `ODEContinuation.exists_extension_of_mem_closedBall` — **(ii) the continuation criterion**:
  a solution on `[t₀, T)` whose trajectory stays in a closed ball (equivalently, in a compact
  set: `exists_extension_of_mem_compact`) extends to a solution on `[t₀, T + δ]`, `δ > 0`.
* `ODEContinuation.exists_forall_hasDerivWithinAt_Icc_of_bound`,
  `ODEContinuation.exists_forall_hasDerivWithinAt_Ici_of_bound` — **(iii) global existence
  under an a priori bound**: if every solution on every compact interval `[t₀, T'] ⊆ [t₀, T]`
  with the given initial value is bounded by a constant `R(T)`, then there is a solution on the
  whole half-line `[t₀, ∞)`.  Uniform-bound version:
  `exists_forall_hasDerivWithinAt_Ici_of_forall_norm_le`.
* `ODEContinuation.exists_forall_hasDerivAt_of_linear_growth` — **global solutions on `ℝ`**
  for fields of linear growth (forward solution glued with the time-reversed backward one).
* **(iv) corollaries**: fields of linear growth `‖F t x‖ ≤ a + b ‖x‖` on compact time intervals
  (`exists_forall_hasDerivWithinAt_Ici_of_linear_growth`, via Mathlib's `gronwallBound`),
  autonomous fields (`exists_forall_hasDerivWithinAt_Ici_of_bound_autonomous`,
  `exists_forall_hasDerivWithinAt_Ici_of_linear_growth_autonomous`), and globally Lipschitz
  fields (`exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith`).
-/

open Set Filter Topology Metric
open scoped NNReal

namespace ODEContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity hypotheses on a time-dependent field `F t x` for times `t ≥ t₀`: continuity in
`t` for each fixed `x`, and Lipschitz continuity in `x` on every closed ball, uniformly on every
compact time interval `[t₀, T]`. -/
structure IsLocallyLipschitzField (F : ℝ → E → E) (t₀ : ℝ) : Prop where
  /-- The field is continuous in time for each fixed state. -/
  continuousOn : ∀ x : E, ContinuousOn (fun t ↦ F t x) (Ici t₀)
  /-- The field is Lipschitz in the state on bounded sets, uniformly on compact time intervals. -/
  lipschitz : ∀ R T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith K (F t) (closedBall 0 R)

omit [NormedSpace ℝ E] in
/-- An autonomous field which is Lipschitz on every closed ball. -/
theorem isLocallyLipschitzField_of_lipschitzOnBalls {F : E → E}
    (hF : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 R)) (t₀ : ℝ) :
    IsLocallyLipschitzField (fun _ ↦ F) t₀ where
  continuousOn _ := continuousOn_const
  lipschitz R _ := by
    obtain ⟨K, hK⟩ := hF R
    exact ⟨K, fun _ _ ↦ hK⟩

/-- A `C¹` autonomous field on a proper (e.g. finite-dimensional) space. -/
theorem isLocallyLipschitzField_of_contDiff [ProperSpace E] {F : E → E} (hF : ContDiff ℝ 1 F)
    (t₀ : ℝ) : IsLocallyLipschitzField (fun _ ↦ F) t₀ :=
  isLocallyLipschitzField_of_lipschitzOnBalls
    (fun R ↦ hF.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
      (isCompact_closedBall 0 R)) t₀

omit [NormedSpace ℝ E] in
/-- A globally Lipschitz autonomous field. -/
theorem isLocallyLipschitzField_of_lipschitzWith {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (t₀ : ℝ) : IsLocallyLipschitzField (fun _ ↦ F) t₀ :=
  isLocallyLipschitzField_of_lipschitzOnBalls (fun _ ↦ ⟨K, hF.lipschitzOnWith⟩) t₀

/-! ### Neighbourhood lemmas -/

/-- A derivative within `[a, b)` at `t ∈ [a, b)` is a derivative within `[t, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Ico {x : ℝ → E} {x' : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt x x' (Ico a b) t) : HasDerivWithinAt x x' (Ici t) t := by
  refine h.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, ht.2, ?_⟩)
  rintro s ⟨hs1, hs2⟩
  exact ⟨ht.1.trans hs2, hs1⟩

/-! ### Uniqueness for solutions staying in a ball -/

/-- **Uniqueness.**  Two solutions of `x' = F t x` on `[a, b]` (continuous on `[a, b]`,
right-differentiable on `[a, b)`) which stay in the ball `closedBall 0 R` and agree at `a`
agree on `[a, b]`. -/
theorem eqOn_Icc_of_mem_closedBall {F : ℝ → E → E} {t₀ : ℝ} (hF : IsLocallyLipschitzField F t₀)
    {x y : ℝ → E} {a b R : ℝ} (ha : t₀ ≤ a)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (hxR : ∀ t ∈ Ico a b, x t ∈ closedBall 0 R)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (F t (y t)) (Ici t) t)
    (hyR : ∀ t ∈ Ico a b, y t ∈ closedBall 0 R) (hxy : x a = y a) : EqOn x y (Icc a b) := by
  obtain ⟨K, hK⟩ := hF.lipschitz R b
  exact ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ ↦ closedBall 0 R)
    (fun t ht ↦ hK t ⟨ha.trans ht.1, ht.2.le⟩) hx hx' hxR hy hy' hyR hxy

/-! ### (i) Local existence with a uniform time step -/

section Existence

variable [CompleteSpace E] {F : ℝ → E → E} {t₀ : ℝ}

/-- **Uniform local step.**  Given a radius `R` and a time horizon `T`, there is a step
`h ∈ (0, 1]` such that for every initial point `x₀ ∈ closedBall 0 R` and every initial time
`s ∈ [t₀, T]` with `s + h ≤ T`, the equation `x' = F t x` has a solution on `[s, s + h]` with
`x s = x₀`, staying in `closedBall 0 (R + 1)`. -/
theorem exists_uniform_step (hF : IsLocallyLipschitzField F t₀) (R T : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ x₀ ∈ closedBall (0 : E) R, ∀ s ∈ Icc t₀ T, s + h ≤ T →
      ∃ α : ℝ → E, α s = x₀ ∧
        (∀ t ∈ Icc s (s + h), HasDerivWithinAt α (F t (α t)) (Icc s (s + h)) t) ∧
        ∀ t, α t ∈ closedBall (0 : E) (R + 1) := by
  obtain ⟨K, hK⟩ := hF.lipschitz (R + 1) T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hF.continuousOn 0).mono (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀))
  set L : ℝ≥0 := ⟨max C 0 + K * max (R + 1) 0, by positivity⟩ with hL
  have hLbound : ∀ t ∈ Icc t₀ T, ∀ x ∈ closedBall (0 : E) (R + 1), ‖F t x‖ ≤ L := by
    intro t ht x hx
    have hR : 0 ≤ R + 1 := le_trans dist_nonneg (mem_closedBall.1 hx)
    have h0 : (0 : E) ∈ closedBall (0 : E) (R + 1) := mem_closedBall_self hR
    have h1 : dist (F t x) (F t 0) ≤ K * dist x 0 := (hK t ht).dist_le_mul x hx 0 h0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 : ‖F t x‖ ≤ ‖F t x - F t 0‖ + ‖F t 0‖ := norm_le_norm_sub_add _ _
    have h3 : (K : ℝ) * ‖x‖ ≤ K * max (R + 1) 0 :=
      mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _))
        K.coe_nonneg
    have h4 : ‖F t 0‖ ≤ max C 0 := (hC t ht).trans (le_max_left _ _)
    change ‖F t x‖ ≤ max C 0 + K * max (R + 1) 0
    linarith
  set h : ℝ := 1 / ((L : ℝ) + 1) with hh
  have hpos : 0 < h := by positivity
  have hle1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith [L.coe_nonneg]
  refine ⟨h, hpos, hle1, fun x₀ hx₀ s hs hsT ↦ ?_⟩
  have hsub : closedBall x₀ 1 ⊆ closedBall (0 : E) (R + 1) := by
    apply closedBall_subset_closedBall'
    have := mem_closedBall.1 hx₀
    linarith
  have hIcc : Icc s (s + h) ⊆ Icc t₀ T := Icc_subset_Icc hs.1 hsT
  have hm : (L : ℝ) * max (s + h - s) (s - s) ≤ ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by
    rw [add_sub_cancel_left, sub_self, max_eq_left hpos.le, NNReal.coe_one, NNReal.coe_zero,
      sub_zero, hh, mul_one_div, div_le_one (by positivity)]
    linarith
  have hPL : IsPicardLindelof F (tmin := s) (tmax := s + h) ⟨s, ⟨le_rfl, by linarith⟩⟩ x₀ 1 0 L K :=
    { lipschitzOnWith := fun t ht ↦ (hK t (hIcc ht)).mono hsub
      continuousOn := fun x _ ↦ (hF.continuousOn x).mono (hIcc.trans Icc_subset_Ici_self)
      norm_le := fun t ht x hx ↦ hLbound t (hIcc ht) x (hsub hx)
      mul_max_le := hm }
  obtain ⟨α, hα0, hα, hαball⟩ :=
    hPL.exists_forall_hasDerivWithinAt_Icc_mem_closedBall (mem_closedBall_self le_rfl)
  exact ⟨α, hα0, hα, fun t ↦ hsub (by simpa using hαball t)⟩

/-! ### (ii) The continuation criterion -/

/-- **Continuation criterion.**  A solution of `x' = F t x` on `[t₀, T)` whose trajectory stays
in the closed ball `closedBall 0 R` extends to a solution on `[t₀, T + δ]` for some `δ > 0`
(depending only on `R` and `T`, not on the solution). -/
theorem exists_extension_of_mem_closedBall (hF : IsLocallyLipschitzField F t₀) (R : ℝ) {T : ℝ}
    (hT : t₀ < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → E,
      (∀ t ∈ Ico t₀ T, HasDerivWithinAt x (F t (x t)) (Ico t₀ T) t) →
      (∀ t ∈ Ico t₀ T, x t ∈ closedBall (0 : E) R) →
      ∃ y : ℝ → E, EqOn y x (Ico t₀ T) ∧
        ∀ t ∈ Icc t₀ (T + δ), HasDerivWithinAt y (F t (y t)) (Icc t₀ (T + δ)) t := by
  obtain ⟨h, hpos, hle1, hstep⟩ := exists_uniform_step hF R (T + 1)
  refine ⟨h / 2, by positivity, fun x hx hxR ↦ ?_⟩
  set t₁ : ℝ := max t₀ (T - h / 2) with ht₁
  have ht₁0 : t₀ ≤ t₁ := le_max_left _ _
  have ht₁T : t₁ < T := max_lt hT (by linarith)
  have ht₁T' : T - h / 2 ≤ t₁ := le_max_right _ _
  have ht₁mem : t₁ ∈ Ico t₀ T := ⟨ht₁0, ht₁T⟩
  obtain ⟨β, hβ0, hβ, hβball⟩ := hstep (x t₁) (hxR t₁ ht₁mem) t₁ ⟨ht₁0, by linarith⟩
    (by linarith)
  -- uniqueness: `x = β` on `[t₁, T)`
  have huniq : ∀ s ∈ Ico t₁ T, x s = β s := by
    intro s hs
    have hsub1 : Icc t₁ s ⊆ Ico t₀ T := fun r hr ↦ ⟨ht₁0.trans hr.1, hr.2.trans_lt hs.2⟩
    have hsub2 : Icc t₁ s ⊆ Icc t₁ (t₁ + h) := Icc_subset_Icc le_rfl (by linarith [hs.2])
    refine eqOn_Icc_of_mem_closedBall hF (R := R + 1) (a := t₁) (b := s) ht₁0
      (fun r hr ↦ ((hx r (hsub1 hr)).continuousWithinAt).mono hsub1)
      (fun r hr ↦ hasDerivWithinAt_Ici_of_Ico (hsub1 (Ico_subset_Icc_self hr))
        (hx r (hsub1 (Ico_subset_Icc_self hr))))
      (fun r hr ↦ closedBall_subset_closedBall (by linarith)
        (hxR r (hsub1 (Ico_subset_Icc_self hr))))
      (fun r hr ↦ ((hβ r (hsub2 hr)).continuousWithinAt).mono hsub2)
      (fun r hr ↦ ODE.hasDerivWithinAt_Ici_of_Icc hr.1 (by linarith [hr.2, hs.2])
        (hβ r (hsub2 (Ico_subset_Icc_self hr))))
      (fun r _ ↦ hβball r) hβ0.symm ⟨hs.1, le_rfl⟩
  -- glue `x` on `[t₀, t₁]` with `β` on `[t₁, t₁ + h]`
  have hxα : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (F t (x t)) (Icc t₀ t₁) t := fun t ht ↦
    (hx t ⟨ht.1, ht.2.trans_lt ht₁T⟩).mono (fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht₁T⟩)
  obtain ⟨γ, hγx, hγβ, hγ⟩ := ODE.glue_Icc ht₁0 (by linarith) hxα hβ hβ0.symm
  have hTδ : T + h / 2 ≤ t₁ + h := by linarith
  refine ⟨γ, fun s hs ↦ ?_, fun t ht ↦ (hγ t (Icc_subset_Icc_right hTδ ht)).mono
    (Icc_subset_Icc_right hTδ)⟩
  by_cases hst : s ≤ t₁
  · exact hγx ⟨hs.1, hst⟩
  · rw [not_le] at hst
    rw [hγβ ⟨hst.le, by linarith [hs.2]⟩, huniq s ⟨hst.le, hs.2⟩]

/-- The continuation criterion for a solution staying in a bounded set `K`. -/
theorem exists_extension_of_mem_compact (hF : IsLocallyLipschitzField F t₀) {K : Set E}
    (hK : Bornology.IsBounded K) {T : ℝ} (hT : t₀ < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → E,
      (∀ t ∈ Ico t₀ T, HasDerivWithinAt x (F t (x t)) (Ico t₀ T) t) →
      (∀ t ∈ Ico t₀ T, x t ∈ K) →
      ∃ y : ℝ → E, EqOn y x (Ico t₀ T) ∧
        ∀ t ∈ Icc t₀ (T + δ), HasDerivWithinAt y (F t (y t)) (Icc t₀ (T + δ)) t := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).1 hK
  obtain ⟨δ, hδ, hext⟩ := exists_extension_of_mem_closedBall hF R hT
  exact ⟨δ, hδ, fun x hx hxK ↦ hext x hx (fun t ht ↦ hR (hxK t ht))⟩

/-! ### (iii) Global existence under an a priori bound -/

/-- **Existence on `[t₀, T]` under an a priori bound.**  If every solution on every interval
`[t₀, T'] ⊆ [t₀, T]` with initial value `x₀` is bounded in norm by `R`, then there is a
solution on `[t₀, T]` with initial value `x₀`. -/
theorem exists_forall_hasDerivWithinAt_Icc_of_bound (hF : IsLocallyLipschitzField F t₀) (x₀ : E)
    {T : ℝ} (hT : t₀ ≤ T) {R : ℝ}
    (hbound : ∀ T' ∈ Icc t₀ T, ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T', HasDerivWithinAt x (F t (x t)) (Icc t₀ T') t) →
      ∀ t ∈ Icc t₀ T', ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t := by
  set R' : ℝ := max R ‖x₀‖ with hR'
  obtain ⟨h, hpos, hle1, hstep⟩ := exists_uniform_step hF R' (T + 2)
  -- solutions on `[t₀, t₀ + (n + 1) h]` as long as `t₀ + n h ≤ T`
  have key : ∀ n : ℕ, t₀ + n * h ≤ T → ∃ x : ℝ → E, x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + (n + 1) * h),
        HasDerivWithinAt x (F t (x t)) (Icc t₀ (t₀ + (n + 1) * h)) t := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨α, hα0, hα, -⟩ := hstep x₀ (mem_closedBall_zero_iff.2 (le_max_right _ _)) t₀
        ⟨le_rfl, by linarith⟩ (by linarith)
      refine ⟨α, hα0, ?_⟩
      have : t₀ + ((0 : ℕ) + 1 : ℝ) * h = t₀ + h := by push_cast; ring
      rw [this]
      exact hα
    | succ n ih =>
      intro hn
      have hn' : t₀ + n * h ≤ T := by push_cast at hn; nlinarith
      obtain ⟨x, hx0, hx⟩ := ih hn'
      set b : ℝ := t₀ + (n + 1) * h with hb
      have hbT : b ≤ T := by rw [hb]; push_cast at hn; linarith
      have hbmem : b ∈ Icc t₀ T := ⟨by rw [hb]; nlinarith, hbT⟩
      have hxb : ‖x b‖ ≤ R := hbound b hbmem x hx0 hx b ⟨hbmem.1, le_rfl⟩
      obtain ⟨β, hβ0, hβ, -⟩ := hstep (x b)
        (mem_closedBall_zero_iff.2 (hxb.trans (le_max_left _ _))) b ⟨hbmem.1, by linarith⟩
        (by linarith)
      obtain ⟨γ, hγx, -, hγ⟩ := ODE.glue_Icc hbmem.1 (by linarith) hx hβ hβ0.symm
      refine ⟨γ, ?_, ?_⟩
      · rw [hγx ⟨le_rfl, hbmem.1⟩, hx0]
      · have : t₀ + ((n + 1 : ℕ) + 1 : ℝ) * h = b + h := by rw [hb]; push_cast; ring
        rw [this]
        exact hγ
  set n : ℕ := ⌊(T - t₀) / h⌋₊ with hn
  have h1 : (n : ℝ) ≤ (T - t₀) / h := Nat.floor_le (by
    apply div_nonneg <;> linarith)
  have h2 : (T - t₀) / h < n + 1 := Nat.lt_floor_add_one _
  have h1' : t₀ + n * h ≤ T := by
    have := (le_div_iff₀ hpos).1 h1
    linarith
  have h2' : T ≤ t₀ + (n + 1) * h := by
    have := (div_lt_iff₀ hpos).1 h2
    linarith
  obtain ⟨x, hx0, hx⟩ := key n h1'
  exact ⟨x, hx0, fun t ht ↦ (hx t (Icc_subset_Icc_right h2' ht)).mono (Icc_subset_Icc_right h2')⟩

/-- **Global existence under an a priori bound.**  Suppose that for every horizon `T ≥ t₀`
there is a constant `R` bounding every solution with initial value `x₀` on every interval
`[t₀, T'] ⊆ [t₀, T]`.  Then `x' = F t x`, `x t₀ = x₀` has a solution on all of `[t₀, ∞)`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_bound (hF : IsLocallyLipschitzField F t₀) (x₀ : E)
    (hbound : ∀ T, t₀ ≤ T → ∃ R : ℝ, ∀ T' ∈ Icc t₀ T, ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T', HasDerivWithinAt x (F t (x t)) (Icc t₀ T') t) →
      ∀ t ∈ Icc t₀ T', ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t := by
  have key : ∀ T, t₀ ≤ T → ∃ x : ℝ → E, x t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t := by
    intro T hT
    obtain ⟨R, hR⟩ := hbound T hT
    exact exists_forall_hasDerivWithinAt_Icc_of_bound hF x₀ hT hR
  choose! x hx0 hx using key
  -- compatibility by uniqueness
  have hcompat : ∀ T₁ T₂, t₀ ≤ T₁ → T₁ ≤ T₂ → EqOn (x T₁) (x T₂) (Icc t₀ T₁) := by
    intro T₁ T₂ hT₁ h12
    have hT₂ : t₀ ≤ T₂ := hT₁.trans h12
    obtain ⟨R, hR⟩ := hbound T₂ hT₂
    have hb1 := hR T₁ ⟨hT₁, h12⟩ (x T₁) (hx0 T₁ hT₁) (hx T₁ hT₁)
    have hb2 := hR T₂ ⟨hT₂, le_rfl⟩ (x T₂) (hx0 T₂ hT₂) (hx T₂ hT₂)
    have hsub : Icc t₀ T₁ ⊆ Icc t₀ T₂ := Icc_subset_Icc_right h12
    refine eqOn_Icc_of_mem_closedBall hF (R := R) (a := t₀) (b := T₁) le_rfl
      (fun t ht ↦ (hx T₁ hT₁ t ht).continuousWithinAt)
      (fun t ht ↦ ODE.hasDerivWithinAt_Ici_of_Icc ht.1 ht.2 (hx T₁ hT₁ t (Ico_subset_Icc_self ht)))
      (fun t ht ↦ mem_closedBall_zero_iff.2 (hb1 t (Ico_subset_Icc_self ht)))
      (fun t ht ↦ ((hx T₂ hT₂ t (hsub ht)).continuousWithinAt).mono hsub)
      (fun t ht ↦ ODE.hasDerivWithinAt_Ici_of_Icc ht.1 (ht.2.trans_le h12)
        (hx T₂ hT₂ t (hsub (Ico_subset_Icc_self ht))))
      (fun t ht ↦ mem_closedBall_zero_iff.2 (hb2 t (hsub (Ico_subset_Icc_self ht))))
      ((hx0 T₁ hT₁).trans (hx0 T₂ hT₂).symm)
  refine ⟨fun t ↦ x (t + 1) t, hx0 (t₀ + 1) (by linarith), fun t ht ↦ ?_⟩
  have ht' : t₀ ≤ t := ht
  have h1 : HasDerivWithinAt (x (t + 2)) (F t (x (t + 2) t)) (Ici t₀) t :=
    (hx (t + 2) (by linarith) t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin
      (ODE.Icc_mem_nhdsWithin_Ici_left_of_lt (by linarith))
  have hev : (fun s ↦ x (s + 1) s) =ᶠ[𝓝[Ici t₀] t] x (t + 2) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
      self_mem_nhdsWithin] with s hs1 hs2
    have hs2' : t₀ ≤ s := hs2
    exact hcompat (s + 1) (t + 2) (by linarith) (by linarith [mem_Iio.1 hs1]) ⟨hs2', by linarith⟩
  have hteq : x (t + 1) t = x (t + 2) t :=
    hcompat (t + 1) (t + 2) (by linarith) (by linarith) ⟨ht', by linarith⟩
  change HasDerivWithinAt (fun s ↦ x (s + 1) s) (F t (x (t + 1) t)) (Ici t₀) t
  rw [hteq]
  exact h1.congr_of_eventuallyEq hev hteq

/-- **Global existence under a uniform a priori bound.**  If every solution with initial value
`x₀` on every compact interval `[t₀, T]` satisfies `‖x t‖ ≤ R` (e.g. by an energy or Lyapunov
estimate), then there is a solution on `[t₀, ∞)`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_forall_norm_le (hF : IsLocallyLipschitzField F t₀)
    (x₀ : E) {R : ℝ}
    (hbound : ∀ T, t₀ ≤ T → ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t) →
      ∀ t ∈ Icc t₀ T, ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t :=
  exists_forall_hasDerivWithinAt_Ici_of_bound hF x₀
    (fun _ _ ↦ ⟨R, fun T' hT' x hx0 hx ↦ hbound T' hT'.1 x hx0 hx⟩)

/-! ### (iv) Corollaries: linear growth, autonomous fields -/

/-- **Global existence for fields of linear growth.**  If on every compact time interval
`‖F t x‖ ≤ a + b ‖x‖` (constants depending on the interval), then every initial value problem
has a solution on `[t₀, ∞)` (Grönwall bound `gronwallBound`). -/
theorem exists_forall_hasDerivWithinAt_Ici_of_linear_growth (hF : IsLocallyLipschitzField F t₀)
    (hgrowth : ∀ T, t₀ ≤ T → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t ∈ Icc t₀ T, ∀ x : E, ‖F t x‖ ≤ a + b * ‖x‖) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t := by
  refine exists_forall_hasDerivWithinAt_Ici_of_bound hF x₀ fun T hT ↦ ?_
  obtain ⟨a, b, ha, hb, hab⟩ := hgrowth T hT
  refine ⟨gronwallBound ‖x₀‖ b a (T - t₀), fun T' hT' x hx0 hx t ht ↦ ?_⟩
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (f' := fun t ↦ F t (x t))
    (δ := ‖x₀‖) (K := b) (ε := a) (a := t₀) (b := T')
    (fun s hs ↦ (hx s hs).continuousWithinAt)
    (fun s hs ↦ ODE.hasDerivWithinAt_Ici_of_Icc hs.1 hs.2 (hx s (Ico_subset_Icc_self hs)))
    (by rw [hx0])
    (fun s hs ↦ by
      have := hab s ⟨hs.1, hs.2.le.trans hT'.2⟩ (x s)
      linarith) t ht
  exact hg.trans (gronwallBound_mono (norm_nonneg _) ha hb (by linarith [ht.2, hT'.2]))

/-- **Global existence for an autonomous field under an a priori bound** (uniform version):
`F : E → E` Lipschitz on balls, and every solution of `x' = F x`, `x t₀ = x₀` on every compact
interval `[t₀, T]` bounded in norm by `R`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_bound_autonomous {F : E → E}
    (hF : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 R)) (t₀ : ℝ) (x₀ : E) {R : ℝ}
    (hbound : ∀ T, t₀ ≤ T → ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F (x t)) (Icc t₀ T) t) →
      ∀ t ∈ Icc t₀ T, ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F (x t)) (Ici t₀) t :=
  exists_forall_hasDerivWithinAt_Ici_of_forall_norm_le
    (isLocallyLipschitzField_of_lipschitzOnBalls hF t₀) x₀ hbound

/-- **Global existence for a `C¹` autonomous field under an a priori bound** on a proper
(e.g. finite-dimensional) space. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_contDiff_of_bound [ProperSpace E] {F : E → E}
    (hF : ContDiff ℝ 1 F) (t₀ : ℝ) (x₀ : E) {R : ℝ}
    (hbound : ∀ T, t₀ ≤ T → ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F (x t)) (Icc t₀ T) t) →
      ∀ t ∈ Icc t₀ T, ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F (x t)) (Ici t₀) t :=
  exists_forall_hasDerivWithinAt_Ici_of_forall_norm_le
    (isLocallyLipschitzField_of_contDiff hF t₀) x₀ hbound

/-- **Global existence for an autonomous field of linear growth** `‖F x‖ ≤ a + b ‖x‖`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_linear_growth_autonomous {F : E → E}
    (hF : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 R)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hgrowth : ∀ x : E, ‖F x‖ ≤ a + b * ‖x‖) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F (x t)) (Ici t₀) t :=
  exists_forall_hasDerivWithinAt_Ici_of_linear_growth
    (isLocallyLipschitzField_of_lipschitzOnBalls hF t₀)
    (fun _ _ ↦ ⟨a, b, ha, hb, fun _ _ x ↦ hgrowth x⟩) x₀

/-- **Global existence for a globally Lipschitz autonomous field** (linear growth with
`a = ‖F 0‖`, `b = K`). -/
theorem exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (F (x t)) (Ici t₀) t := by
  refine exists_forall_hasDerivWithinAt_Ici_of_linear_growth_autonomous
    (fun _ ↦ ⟨K, hF.lipschitzOnWith⟩) (norm_nonneg (F 0)) K.coe_nonneg (fun x ↦ ?_) t₀ x₀
  have h1 : ‖F x - F 0‖ ≤ K * ‖x‖ := by
    have := hF.dist_le_mul x 0
    rwa [dist_eq_norm, dist_zero_right] at this
  have h2 : ‖F x‖ ≤ ‖F x - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
  linarith

end Existence

/-! ### Two-sided global existence (time reversal) -/

section TwoSided

variable [CompleteSpace E] {F : ℝ → E → E}

/-- **Global existence on all of `ℝ`** for a field of linear growth on compact time intervals
(continuous in `t`, Lipschitz in `x` on balls uniformly on compact time intervals).  The
backward solution is obtained from the time-reversed field `(t, x) ↦ -F (-t) x`, and the two
half-solutions are glued at `t₀`; the result is a genuine (two-sided) solution at every time. -/
theorem exists_forall_hasDerivAt_of_linear_growth
    (hcont : ∀ x : E, Continuous (fun t ↦ F t x))
    (hlip : ∀ R T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzOnWith K (F t) (closedBall 0 R))
    (hgrowth : ∀ T : ℝ, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t ∈ Icc (-T) T, ∀ x : E, ‖F t x‖ ≤ a + b * ‖x‖) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (F t (x t)) t := by
  have hI {s T t : ℝ} (ht : t ∈ Icc s T) : t ∈ Icc (-max |s| |T|) (max |s| |T|) :=
    abs_le.1 (abs_le_max_abs_abs ht.1 ht.2)
  have hI' {s T t : ℝ} (ht : t ∈ Icc s T) : -t ∈ Icc (-max |s| |T|) (max |s| |T|) :=
    abs_le.1 ((abs_neg t).trans_le (abs_le_max_abs_abs ht.1 ht.2))
  obtain ⟨β, rfl, hβ⟩ := exists_forall_hasDerivWithinAt_Ici_of_linear_growth (F := F) (t₀ := t₀)
    ⟨fun x ↦ (hcont x).continuousOn, fun R T ↦ (hlip R _).imp fun K hK t ht ↦ hK t (hI ht)⟩
    (fun T _ ↦ by
      obtain ⟨a, b, ha, hb, h⟩ := hgrowth (max |t₀| |T|)
      exact ⟨a, b, ha, hb, fun t ht ↦ h t (hI ht)⟩) x₀
  obtain ⟨γ, hγ, hγ'⟩ := exists_forall_hasDerivWithinAt_Ici_of_linear_growth
    (F := fun t x ↦ -F (-t) x) (t₀ := -t₀)
    ⟨fun x ↦ ((hcont x).comp continuous_neg).neg.continuousOn, fun R T ↦
      (hlip R _).imp fun K hK t ht ↦ (hK _ (hI' ht)).neg⟩
    (fun T _ ↦ by
      obtain ⟨a, b, ha, hb, h⟩ := hgrowth (max |-t₀| |T|)
      exact ⟨a, b, ha, hb, fun t ht x ↦ (norm_neg _).trans_le (h _ (hI' ht) x)⟩) (β t₀)
  exact ODE.exists_forall_hasDerivAt_of_Ici hβ hγ' hγ

end TwoSided

/-! ### Solutions on `[t₀, ∞)` are genuine solutions at interior times -/

/-- A solution on `[t₀, ∞)` (derivative within `Ici t₀`) has a two-sided derivative at every
`t > t₀`. -/
theorem hasDerivAt_of_Ici {F : ℝ → E → E} {x : ℝ → E} {t₀ t : ℝ}
    (hx : ∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t) (ht : t₀ < t) :
    HasDerivAt x (F t (x t)) t :=
  (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)

end ODEContinuation

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Existence and uniqueness for ODEs: solutions in a ball, gluing, global existence

Companion to the Picard–Lindelöf theory of Mathlib (`IsPicardLindelof`,
`exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, `ODE_solution_unique`), packaged in the forms the
ODE training problems need.

* `IsPicardLindelof.exists_forall_hasDerivWithinAt_Icc_mem_closedBall` — the Picard–Lindelöf
  (contraction-mapping) solution, *together with* the information that it stays in the closed
  ball `closedBall x₀ a` on which the hypotheses were verified.
* `ODE.glue_Icc` — two solutions of `x' = F t x` on adjacent intervals
  `[a, b]`, `[b, c]` that match at `b` glue to a solution on `[a, c]`.
* `ODE.exists_forall_hasDerivWithinAt_Icc_of_step` — a solution on `[t₀, T]` from continuation by
  a uniform time step; `ODE.exists_forall_hasDerivWithinAt_Ici_of_eqOn` — compatible solutions on
  the intervals `[t₀, T]` define a solution on `[t₀, ∞)`.
* `ODE.exists_forall_hasDerivWithinAt_Icc_of_lipschitzWith`,
  `ODE.exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith` — **global existence** for the
  autonomous equation `x' = f x` with a *globally* Lipschitz field: a local step of a uniform
  length `1 / (2K + 2)` (independent of the initial point) glued finitely many times.
* `ODE.eqOn_Icc_of_lipschitzWith`, `ODE.eqOn_Ici_of_lipschitzWith` — uniqueness for globally
  Lipschitz fields (Grönwall, `ODE_solution_unique`).
* `ODE.eqOn_Icc_of_continuousOn_hasDerivAt_Ioo` — uniqueness on `[a, b]` for solutions that are
  merely continuous on `[a, b]` and differentiable on the open interval `(a, b)`, for a field
  Lipschitz on bounded sets (a limiting argument `ε → a⁺` in Grönwall's inequality).
* `ODE.contDiffOn_one_Ici_of_hasDerivWithinAt` — a solution of `x' = f x` on `[a, ∞)` with `f`
  continuous is `C¹` there.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace IsPicardLindelof

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}

/-- **Picard–Lindelöf with the ball information.**  Under the Picard–Lindelöf hypotheses on the
closed ball `closedBall x₀ a` there is a solution `α` on `[tmin, tmax]` with `α t₀ = x`
(`‖x - x₀‖ ≤ r`) which stays in `closedBall x₀ a` for all `t ∈ [tmin, tmax]`. -/
theorem exists_forall_hasDerivWithinAt_Icc_mem_closedBall
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀], fun t ht ↦ ?_,
    fun t ↦ α.compProj_mem_closedBall hf.mul_max_le⟩
  apply hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

end IsPicardLindelof

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Neighbourhood lemmas for one-sided intervals -/

/-- For `t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[t, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici t] t := by
  refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
  rintro s ⟨hs1, hs2⟩
  exact ⟨hat.trans hs2, hs1.le⟩

/-- For `a ≤ t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[a, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_left_of_lt {a b t : ℝ} (htb : t < b) :
    Icc a b ∈ 𝓝[Ici a] t := by
  refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
  rintro s ⟨hs1, hs2⟩
  exact ⟨hs2, hs1.le⟩

/-- A derivative within `[a, b]` at `t < b` is a derivative within `[t, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {α : ℝ → E} {α' : E} {a b t : ℝ} (hat : a ≤ t) (htb : t < b)
    (h : HasDerivWithinAt α α' (Icc a b) t) : HasDerivWithinAt α α' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hat htb)

/-! ### Gluing solutions -/

/-- **Gluing on closed sets.** If `α` solves `x' = F t x` on a closed set `s ⊆ (-∞, b]`, `β` solves
it on a closed set `t ⊆ [b, ∞)` and `α b = β b`, then `γ = α` on `s`, `γ = β` on `t` solves it on
`s ∪ t`. -/
theorem exists_glue {F : ℝ → E → E} {α β : ℝ → E} {s t : Set ℝ} {b : ℝ} (hs : ∀ x ∈ s, x ≤ b)
    (ht : ∀ x ∈ t, b ≤ x) (hs' : IsClosed s) (ht' : IsClosed t)
    (hα : ∀ x ∈ s, HasDerivWithinAt α (F x (α x)) s x)
    (hβ : ∀ x ∈ t, HasDerivWithinAt β (F x (β x)) t x) (hαβ : α b = β b) :
    ∃ γ : ℝ → E, EqOn γ α s ∧ EqOn γ β t ∧
      ∀ x ∈ s ∪ t, HasDerivWithinAt γ (F x (γ x)) (s ∪ t) x := by
  classical
  let γ (x : ℝ) : E := if x ≤ b then α x else β x
  have hγα : EqOn γ α s := fun x hx ↦ ite_eq_left (hs x hx)
  have hγβ : EqOn γ β t := fun x hx ↦ by
    rcases (ht x hx).eq_or_lt with rfl | h
    exacts [(ite_eq_left le_rfl).trans hαβ, ite_eq_right h.not_ge]
  refine ⟨γ, hγα, hγβ, fun x _ ↦ .union ?_ ?_⟩
  · by_cases h : x ∈ s
    · exact hγα h ▸ (hα x h).congr hγα (hγα h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs'.closure_eq])
  · by_cases h : x ∈ t
    · exact hγβ h ▸ (hβ x h).congr hγβ (hγβ h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [ht'.closure_eq])

/-- **Gluing.**  If `α` solves `x' = F t x` on `[a, b]` and `β` solves it on `[b, c]` with
`α b = β b`, then `γ = α` on `[a, b]`, `γ = β` on `[b, c]` solves it on `[a, c]`. -/
theorem glue_Icc {F : ℝ → E → E} {α β : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (F t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc b c, HasDerivWithinAt β (F t (β t)) (Icc b c) t) (hαβ : α b = β b) :
    ∃ γ : ℝ → E, EqOn γ α (Icc a b) ∧ EqOn γ β (Icc b c) ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt γ (F t (γ t)) (Icc a c) t := by
  simpa only [Icc_union_Icc_eq_Icc hab hbc] using
    exists_glue (s := Icc a b) (t := Icc b c) (fun _ h ↦ h.2) (fun _ h ↦ h.1) isClosed_Icc
      isClosed_Icc hα hβ hαβ

/-- **Gluing by time reversal.** If `β` solves `x' = F t x` on `[t₀, ∞)` and `γ` solves the
time-reversed equation `y' = -F (-t) y` on `[-t₀, ∞)` with `γ (-t₀) = β t₀`, then `β` and
`t ↦ γ (-t)` together solve `x' = F t x` on all of `ℝ`. -/
theorem exists_forall_hasDerivAt_of_Ici {F : ℝ → E → E} {β γ : ℝ → E} {t₀ : ℝ}
    (hβ : ∀ t ∈ Ici t₀, HasDerivWithinAt β (F t (β t)) (Ici t₀) t)
    (hγ : ∀ t ∈ Ici (-t₀), HasDerivWithinAt γ (-F (-t) (γ t)) (Ici (-t₀)) t)
    (h : γ (-t₀) = β t₀) : ∃ α : ℝ → E, α t₀ = β t₀ ∧ ∀ t, HasDerivAt α (F t (α t)) t := by
  obtain ⟨α, -, hα, hd⟩ := exists_glue (F := F) (α := fun t ↦ γ (-t)) (s := Iic t₀) (t := Ici t₀)
    (fun _ h ↦ h) (fun _ h ↦ h) isClosed_Iic isClosed_Ici (fun t ht ↦ by
      simpa [Function.comp_def] using
        (hγ (-t) (neg_le_neg (mem_Iic.1 ht))).scomp t (hasDerivAt_neg t).hasDerivWithinAt
        fun s hs ↦ neg_le_neg (mem_Iic.1 hs)) hβ h
  exact ⟨α, hα self_mem_Ici, fun t ↦ by simpa [Iic_union_Ici] using hd t⟩

/-! ### From local steps to compact intervals and to the half-line -/

/-- **Existence on `[t₀, T]` by uniform steps.** If every solution of `x' = F t x`, `x t₀ = x₀` on
an interval `[t₀, s]` with `s ≤ T` can be continued by a solution on `[s, s + h]`, with the same
step `h > 0`, then there is a solution on `[t₀, T]`. -/
theorem exists_forall_hasDerivWithinAt_Icc_of_step {F : ℝ → E → E} {x₀ : E} {t₀ T h : ℝ}
    (hT : t₀ ≤ T) (hh : 0 < h)
    (hstep : ∀ s ∈ Icc t₀ T, ∀ x : ℝ → E, x t₀ = x₀ →
      (∀ t ∈ Icc t₀ s, HasDerivWithinAt x (F t (x t)) (Icc t₀ s) t) →
      ∃ β : ℝ → E, β s = x s ∧
        ∀ t ∈ Icc s (s + h), HasDerivWithinAt β (F t (β t)) (Icc s (s + h)) t) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt x (F t (x t)) (Icc t₀ T) t := by
  have key (n : ℕ) : ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (min T (t₀ + n * h)),
      HasDerivWithinAt x (F t (x t)) (Icc t₀ (min T (t₀ + n * h))) t := by
    induction n with
    | zero =>
      exact ⟨fun _ ↦ x₀, rfl, fun t _ ↦ HasFDerivWithinAt.of_subsingleton (by simp [hT])⟩
    | succ n ih =>
      obtain ⟨x, hx0, hx⟩ := ih
      have hs : t₀ ≤ min T (t₀ + n * h) := le_min hT (le_add_of_nonneg_right (by positivity))
      obtain ⟨β, hβ0, hβ⟩ := hstep _ ⟨hs, min_le_left _ _⟩ x hx0 hx
      obtain ⟨γ, hγx, -, hγ⟩ := glue_Icc hs (by linarith) hx hβ hβ0.symm
      have hle : min T (t₀ + (n + 1 : ℕ) * h) ≤ min T (t₀ + n * h) + h := by
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by push_cast; linarith)
      exact ⟨γ, (hγx ⟨le_rfl, hs⟩).trans hx0, fun t ht ↦
        (hγ t (Icc_subset_Icc_right hle ht)).mono (Icc_subset_Icc_right hle)⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((T - t₀) / h)
  rw [div_le_iff₀ hh] at hn
  simpa only [min_eq_left (show T ≤ t₀ + n * h by linarith)] using key n

/-- **Gluing compatible solutions.** Solutions of `x' = F t x`, `x t₀ = x₀` on the intervals
`[t₀, T]`, each of which extends the previous ones, define a solution on `[t₀, ∞)`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_eqOn {F : ℝ → E → E} {x : ℝ → ℝ → E} {x₀ : E}
    {t₀ : ℝ} (hx0 : ∀ T, t₀ ≤ T → x T t₀ = x₀)
    (hx : ∀ T, t₀ ≤ T → ∀ t ∈ Icc t₀ T, HasDerivWithinAt (x T) (F t (x T t)) (Icc t₀ T) t)
    (hcompat : ∀ T₁ T₂, t₀ ≤ T₁ → T₁ ≤ T₂ → EqOn (x T₁) (x T₂) (Icc t₀ T₁)) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt α (F t (α t)) (Ici t₀) t := by
  refine ⟨fun t ↦ x t t, hx0 t₀ le_rfl, fun t (ht : t₀ ≤ t) ↦ ?_⟩
  have heq : ∀ s ∈ Ici t₀, s ≤ t + 1 → x s s = x (t + 1) s := fun s hs h ↦
    hcompat s (t + 1) hs h ⟨hs, le_rfl⟩
  have h1 := (hx (t + 1) (by linarith) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_left_of_lt (lt_add_one t))
  dsimp only
  rw [heq t ht (by linarith)]
  refine h1.congr_of_eventuallyEq ?_ (heq t ht (by linarith))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)), self_mem_nhdsWithin]
    with s hs1 hs2 using heq s hs2 hs1

/-! ### Global existence for globally Lipschitz autonomous fields -/

section Lipschitz

variable [CompleteSpace E] {f : E → E} {K : ℝ≥0}

/-- **Uniform local step.**  For a globally `K`-Lipschitz field, from any initial point and any
initial time there is a solution of `x' = f x` on a time interval of the fixed length
`1 / (2K + 2)` (Picard–Lindelöf on the ball of radius `‖f x₀‖ + 1`). -/
theorem exists_step_of_lipschitzWith (hf : LipschitzWith K f) (x₀ : E) (t₀ : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + 1 / (2 * K + 2)),
      HasDerivWithinAt α (f (α t)) (Icc t₀ (t₀ + 1 / (2 * K + 2))) t := by
  have hpos : (0 : ℝ) < 2 * K + 2 := by positivity
  have hPL : IsPicardLindelof (fun _ : ℝ ↦ f) (tmin := t₀) (tmax := t₀ + 1 / (2 * K + 2))
      ⟨t₀, le_rfl, by linarith [one_div_pos.2 hpos]⟩ x₀ (‖f x₀‖₊ + 1) 0
      (‖f x₀‖₊ + K * (‖f x₀‖₊ + 1)) K := by
    refine .of_time_independent (fun x hx ↦ ?_) hf.lipschitzOnWith ?_
    · refine (norm_le_norm_add_norm_sub' _ (f x₀)).trans ?_
      push_cast
      gcongr
      exact (hf.norm_sub_le x x₀).trans (by gcongr; simpa [dist_eq_norm] using hx)
    · push_cast
      rw [add_sub_cancel_left, sub_self, max_eq_left (by positivity), mul_one_div,
        div_le_iff₀ hpos]
      nlinarith [norm_nonneg (f x₀), K.coe_nonneg, mul_nonneg K.coe_nonneg (norm_nonneg (f x₀))]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Solutions on `[t₀, t₀ + (n + 1) h]`, `h = 1 / (2K + 2)`, by gluing `n + 1` uniform steps. -/
theorem exists_forall_hasDerivWithinAt_Icc_succ_of_lipschitzWith (hf : LipschitzWith K f)
    (x₀ : E) (t₀ : ℝ) (n : ℕ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + ((n : ℝ) + 1) * (1 / (2 * K + 2))),
      HasDerivWithinAt α (f (α t)) (Icc t₀ (t₀ + ((n : ℝ) + 1) * (1 / (2 * K + 2)))) t :=
  exists_forall_hasDerivWithinAt_Icc_of_step (le_add_of_nonneg_right (by positivity))
    (by positivity) fun s _ x _ _ ↦ exists_step_of_lipschitzWith hf (x s) s

/-- **Global existence on compact intervals.**  For a globally Lipschitz field `f` and any
`x₀`, `t₀`, `T`, the equation `x' = f x`, `x t₀ = x₀` has a solution on `[t₀, T]`. -/
theorem exists_forall_hasDerivWithinAt_Icc_of_lipschitzWith (hf : LipschitzWith K f) (x₀ : E)
    (t₀ T : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt α (f (α t)) (Icc t₀ T) t := by
  rcases le_or_gt t₀ T with hT | hT
  · exact exists_forall_hasDerivWithinAt_Icc_of_step hT (by positivity)
      fun s _ x _ _ ↦ exists_step_of_lipschitzWith hf (x s) s
  · exact ⟨fun _ ↦ x₀, rfl, by simp [Icc_eq_empty_of_lt hT]⟩

end Lipschitz

/-! ### Uniqueness -/

/-- **Uniqueness on `[a, b]` for a globally Lipschitz autonomous field.** -/
theorem eqOn_Icc_of_lipschitzWith {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) {α β : ℝ → E}
    {a b : ℝ} (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f (β t)) (Icc a b) t) (h0 : α a = β a) :
    EqOn α β (Icc a b) :=
  ODE_solution_unique (v := fun _ ↦ f) (fun _ ↦ hf)
    (fun t ht ↦ (hα t ht).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht.1 ht.2 (hα t (Ico_subset_Icc_self ht)))
    (fun t ht ↦ (hβ t ht).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht.1 ht.2 (hβ t (Ico_subset_Icc_self ht))) h0

/-- **Uniqueness on `[a, ∞)` for a globally Lipschitz autonomous field.** -/
theorem eqOn_Ici_of_lipschitzWith {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) {α β : ℝ → E}
    {a : ℝ} (hα : ∀ t ∈ Ici a, HasDerivWithinAt α (f (α t)) (Ici a) t)
    (hβ : ∀ t ∈ Ici a, HasDerivWithinAt β (f (β t)) (Ici a) t) (h0 : α a = β a) :
    EqOn α β (Ici a) := fun t ht ↦
  eqOn_Icc_of_lipschitzWith hf (b := t)
    (fun s hs ↦ (hα s hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hβ s hs.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

/-- **Global existence on `[t₀, ∞)`.**  For a globally Lipschitz field `f`, the equation
`x' = f x`, `x t₀ = x₀` has a solution on the whole half-line `[t₀, ∞)` (the solutions on the
compact intervals `[t₀, T]` are compatible by uniqueness and patch together). -/
theorem exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith [CompleteSpace E] {f : E → E}
    {K : ℝ≥0} (hf : LipschitzWith K f) (x₀ : E) (t₀ : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt α (f (α t)) (Ici t₀) t := by
  choose α hα0 hα using fun T ↦ exists_forall_hasDerivWithinAt_Icc_of_lipschitzWith hf x₀ t₀ T
  exact exists_forall_hasDerivWithinAt_Ici_of_eqOn (fun T _ ↦ hα0 T) (fun T _ ↦ hα T)
    fun T₁ T₂ _ h ↦ eqOn_Icc_of_lipschitzWith hf (hα T₁)
      (fun t ht ↦ (hα T₂ t (Icc_subset_Icc_right h ht)).mono (Icc_subset_Icc_right h))
      ((hα0 T₁).trans (hα0 T₂).symm)

/-- **Uniqueness for solutions continuous up to the initial time.**  Let `v` be Lipschitz in `x`
on bounded sets, uniformly for `t ∈ (a, b)`.  Two functions continuous on `[a, b]`, solving
`x' = v t x` on the open interval `(a, b)` (no differentiability at the endpoints is required)
and agreeing at `a`, agree on `[a, b]`. -/
theorem eqOn_Icc_of_continuousOn_hasDerivAt_Ioo {v : ℝ → E → E} {a b : ℝ}
    (hv : ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (closedBall (0 : E) R))
    {α β : ℝ → E} (hαc : ContinuousOn α (Icc a b))
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (v t (α t)) t)
    (hβc : ContinuousOn β (Icc a b)) (hβ : ∀ t ∈ Ioo a b, HasDerivAt β (v t (β t)) t)
    (h0 : α a = β a) : EqOn α β (Icc a b) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hat | hat
  · rw [← hat]; exact h0
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hαc
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hβc
  obtain ⟨K, hK⟩ := hv (max C₁ C₂)
  -- Grönwall on `[ε, t]` for `ε ∈ (a, t)`, then `ε → a⁺`
  have hc : ContinuousOn (fun ε ↦ dist (α ε) (β ε) * Real.exp (K * (t - ε))) (Icc a b) :=
    (continuous_dist.comp_continuousOn (hαc.prodMk hβc)).mul (by fun_prop)
  have hlim := ((hc a ⟨le_rfl, hat.le.trans ht.2⟩).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) : Ioo a t ⊆ _)).tendsto
  rw [h0, dist_self, zero_mul] at hlim
  have := left_nhdsWithin_Ioo_neBot hat
  refine dist_le_zero.1 (ge_of_tendsto hlim ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hsub : Icc ε t ⊆ Icc a b := Icc_subset_Icc hε.1.le ht.2
  have hsub' : ∀ s ∈ Ico ε t, s ∈ Ioo a b := fun s hs ↦ ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩
  exact dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ closedBall (0 : E) (max C₁ C₂))
    (fun s hs ↦ hK s (hsub' s hs)) (hαc.mono hsub)
    (fun s hs ↦ (hα s (hsub' s hs)).hasDerivWithinAt)
    (fun s hs ↦ mem_closedBall_zero_iff.2 ((hC₁ s (Ioo_subset_Icc_self (hsub' s hs))).trans
      (le_max_left _ _)))
    (hβc.mono hsub) (fun s hs ↦ (hβ s (hsub' s hs)).hasDerivWithinAt)
    (fun s hs ↦ mem_closedBall_zero_iff.2 ((hC₂ s (Ioo_subset_Icc_self (hsub' s hs))).trans
      (le_max_right _ _))) le_rfl t ⟨hε.2.le, le_rfl⟩

/-! ### Regularity -/

/-- A solution of `x' = f x` on `[a, ∞)` with `f` continuous is `C¹` on `[a, ∞)`. -/
theorem contDiffOn_one_Ici_of_hasDerivWithinAt {f : E → E} (hf : Continuous f) {α : ℝ → E}
    {a : ℝ} (hα : ∀ t ∈ Ici a, HasDerivWithinAt α (f (α t)) (Ici a) t) :
    ContDiffOn ℝ 1 α (Ici a) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)]
  refine ⟨fun t ht ↦ (hα t ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn α (Ici a) := fun t ht ↦ (hα t ht).continuousWithinAt
  refine (hf.comp_continuousOn hcont).congr fun t ht ↦ ?_
  exact (hα t ht).derivWithin (uniqueDiffOn_Ici a t ht)

end ODE

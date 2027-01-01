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

/-! ### Global existence for globally Lipschitz autonomous fields -/

section Lipschitz

variable [CompleteSpace E] {f : E → E} {K : ℝ≥0}

/-- **Uniform local step.**  For a globally `K`-Lipschitz field, from any initial point and any
initial time there is a solution of `x' = f x` on a time interval of the fixed length
`1 / (2K + 2)` (Picard–Lindelöf on the ball of radius `‖f x₀‖ + 1`). -/
theorem exists_step_of_lipschitzWith (hf : LipschitzWith K f) (x₀ : E) (t₀ : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + 1 / (2 * K + 2)),
      HasDerivWithinAt α (f (α t)) (Icc t₀ (t₀ + 1 / (2 * K + 2))) t := by
  set h : ℝ := 1 / (2 * K + 2) with hh
  have hpos : 0 < h := by positivity
  set a : ℝ≥0 := ⟨‖f x₀‖ + 1, by positivity⟩ with ha
  set L : ℝ≥0 := ⟨‖f x₀‖ + K * (‖f x₀‖ + 1), by positivity⟩ with hL
  have hb : ∀ x ∈ closedBall x₀ a, ‖f x‖ ≤ L := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 : ‖f x - f x₀‖ ≤ K * ‖x - x₀‖ := by
      have := hf.dist_le_mul x x₀
      rwa [dist_eq_norm, dist_eq_norm] at this
    have h2 : ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := norm_le_norm_sub_add _ _
    have h3 : (K : ℝ) * ‖x - x₀‖ ≤ K * (‖f x₀‖ + 1) :=
      mul_le_mul_of_nonneg_left hx K.coe_nonneg
    change ‖f x‖ ≤ ‖f x₀‖ + K * (‖f x₀‖ + 1)
    linarith
  have hm : (L : ℝ) * max (t₀ + h - t₀) (t₀ - t₀) ≤ (a : ℝ) - ((0 : ℝ≥0) : ℝ) := by
    have hL' : (L : ℝ) = ‖f x₀‖ + K * (‖f x₀‖ + 1) := rfl
    have ha' : (a : ℝ) = ‖f x₀‖ + 1 := rfl
    rw [hL', ha', add_sub_cancel_left, sub_self, NNReal.coe_zero, sub_zero, max_eq_left hpos.le,
      hh, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (f x₀), K.coe_nonneg]
  have hPL : IsPicardLindelof (fun _ : ℝ ↦ f) (tmin := t₀) (tmax := t₀ + h)
      ⟨t₀, ⟨le_rfl, by linarith⟩⟩ x₀ a 0 L K :=
    IsPicardLindelof.of_time_independent hb hf.lipschitzOnWith hm
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-- Solutions on `[t₀, t₀ + (n + 1) h]`, `h = 1 / (2K + 2)`, by gluing `n + 1` uniform steps. -/
theorem exists_forall_hasDerivWithinAt_Icc_succ_of_lipschitzWith (hf : LipschitzWith K f)
    (x₀ : E) (t₀ : ℝ) (n : ℕ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + ((n : ℝ) + 1) * (1 / (2 * K + 2))),
      HasDerivWithinAt α (f (α t)) (Icc t₀ (t₀ + ((n : ℝ) + 1) * (1 / (2 * K + 2)))) t := by
  set h : ℝ := 1 / (2 * K + 2) with hh
  have hpos : 0 < h := by positivity
  induction n with
  | zero =>
    obtain ⟨α, hα0, hα⟩ := exists_step_of_lipschitzWith hf x₀ t₀
    have h0 : t₀ + (((0 : ℕ) : ℝ) + 1) * h = t₀ + h := by push_cast; ring
    refine ⟨α, hα0, ?_⟩
    rw [h0]
    exact hα
  | succ n ih =>
    obtain ⟨α, hα0, hα⟩ := ih
    set b : ℝ := t₀ + ((n : ℝ) + 1) * h with hb
    obtain ⟨β, hβ0, hβ⟩ := exists_step_of_lipschitzWith hf (α b) b
    have hab : t₀ ≤ b := by rw [hb]; nlinarith
    have hbc : b ≤ b + h := by linarith
    obtain ⟨γ, hγα, -, hγ⟩ := glue_Icc (F := fun _ ↦ f) hab hbc hα hβ hβ0.symm
    have hc : t₀ + (((n + 1 : ℕ) : ℝ) + 1) * h = b + h := by rw [hb]; push_cast; ring
    refine ⟨γ, ?_, ?_⟩
    · rw [hγα ⟨le_rfl, hab⟩, hα0]
    · rw [hc]; exact hγ

/-- **Global existence on compact intervals.**  For a globally Lipschitz field `f` and any
`x₀`, `t₀`, `T`, the equation `x' = f x`, `x t₀ = x₀` has a solution on `[t₀, T]`. -/
theorem exists_forall_hasDerivWithinAt_Icc_of_lipschitzWith (hf : LipschitzWith K f) (x₀ : E)
    (t₀ T : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt α (f (α t)) (Icc t₀ T) t := by
  set h : ℝ := 1 / (2 * K + 2) with hh
  have hpos : 0 < h := by positivity
  set n : ℕ := ⌈(T - t₀) / h⌉₊ with hn
  have hT : T ≤ t₀ + ((n : ℝ) + 1) * h := by
    have h1 : (T - t₀) / h ≤ n := Nat.le_ceil _
    have h2 : T - t₀ ≤ n * h := by rwa [div_le_iff₀ hpos] at h1
    nlinarith
  obtain ⟨α, hα0, hα⟩ := exists_forall_hasDerivWithinAt_Icc_succ_of_lipschitzWith hf x₀ t₀ n
  exact ⟨α, hα0, fun t ht ↦ (hα t (Icc_subset_Icc_right hT ht)).mono (Icc_subset_Icc_right hT)⟩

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
  have hcompat : ∀ T₁ T₂, T₁ ≤ T₂ → EqOn (α T₁) (α T₂) (Icc t₀ T₁) := fun T₁ T₂ h ↦
    eqOn_Icc_of_lipschitzWith hf (hα T₁)
      (fun t ht ↦ (hα T₂ t (Icc_subset_Icc_right h ht)).mono (Icc_subset_Icc_right h))
      ((hα0 T₁).trans (hα0 T₂).symm)
  refine ⟨fun t ↦ α (t + 1) t, hα0 (t₀ + 1), fun t ht ↦ ?_⟩
  have ht' : t₀ ≤ t := ht
  have h1 : HasDerivWithinAt (α (t + 2)) (f (α (t + 2) t)) (Ici t₀) t :=
    (hα (t + 2) t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_left_of_lt (by linarith))
  have hev : (fun s ↦ α (s + 1) s) =ᶠ[𝓝[Ici t₀] t] α (t + 2) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
      self_mem_nhdsWithin] with s hs1 hs2
    exact hcompat (s + 1) (t + 2) (by linarith [mem_Iio.1 hs1]) ⟨hs2, by linarith⟩
  have hteq : α (t + 1) t = α (t + 2) t := hcompat (t + 1) (t + 2) (by linarith) ⟨ht', by linarith⟩
  change HasDerivWithinAt (fun s ↦ α (s + 1) s) (f (α (t + 1) t)) (Ici t₀) t
  rw [hteq]
  exact h1.congr_of_eventuallyEq hev hteq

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
  have hab : a < b := lt_of_lt_of_le hat ht.2
  -- Grönwall on `[ε, t]` for every `ε ∈ (a, t)`
  have key : ∀ ε ∈ Ioo a t,
      dist (α t) (β t) ≤ dist (α ε) (β ε) * Real.exp (K * (b - a)) := by
    intro ε hε
    have hsub : Icc ε t ⊆ Icc a b := Icc_subset_Icc hε.1.le ht.2
    have hsub' : Ico ε t ⊆ Ioo a b := fun s hs ↦ ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩
    have h1 := dist_le_of_trajectories_ODE_of_mem (v := v) (s := fun _ ↦ closedBall (0 : E)
        (max C₁ C₂)) (K := K) (a := ε) (b := t) (f := α) (g := β)
      (fun s hs ↦ hK s (hsub' hs)) (hαc.mono hsub)
      (fun s hs ↦ (hα s (hsub' hs)).hasDerivWithinAt)
      (fun s hs ↦ mem_closedBall_zero_iff.2 ((hC₁ s (hsub (Ico_subset_Icc_self hs))).trans
        (le_max_left _ _)))
      (hβc.mono hsub) (fun s hs ↦ (hβ s (hsub' hs)).hasDerivWithinAt)
      (fun s hs ↦ mem_closedBall_zero_iff.2 ((hC₂ s (hsub (Ico_subset_Icc_self hs))).trans
        (le_max_right _ _)))
      le_rfl t ⟨hε.2.le, le_rfl⟩
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
    have := hε.1
    have := ht.2
    nlinarith [K.coe_nonneg]
  -- let `ε → a⁺`
  have hlim : Tendsto (fun ε ↦ dist (α ε) (β ε) * Real.exp (K * (b - a))) (𝓝[>] a)
      (𝓝 (dist (α a) (β a) * Real.exp (K * (b - a)))) := by
    have hα' : Tendsto α (𝓝[>] a) (𝓝 (α a)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hat]
      exact ((hαc.continuousWithinAt ⟨le_rfl, hab.le⟩).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).tendsto
    have hβ' : Tendsto β (𝓝[>] a) (𝓝 (β a)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hat]
      exact ((hβc.continuousWithinAt ⟨le_rfl, hab.le⟩).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).tendsto
    exact (hα'.dist hβ').mul_const _
  rw [h0, dist_self, zero_mul] at hlim
  have hle : dist (α t) (β t) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hat] with ε hε using key ε hε
  exact dist_le_zero.1 hle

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

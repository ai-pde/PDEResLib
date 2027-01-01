import PDEResLib.Toolkit.ODE.Existence.LipschitzGlobalExistence

/-!
# Global existence and uniqueness for `x' = f x` via the Bielecki weighted norm

The classical "weighted norm" (Bielecki) proof that the integral equation

  `x(t) = x₀ + ∫₀ᵗ f (x s) ds`

of an autonomous ODE with a **globally** `K`-Lipschitz field `f : E → E` has exactly one
continuous solution on *any* compact interval `[0, T]` — in one step, with no smallness
condition on `T`:

* on `C([0,T], E)` the weighted norm `‖v‖_κ = sup_t e^{-κt} ‖v t‖` (`κ > K`) is equivalent to
  the sup norm, and the Picard map `Φ v (t) = x₀ + ∫₀ᵗ f (v s) ds` is a `K/κ`-contraction for
  it;
* the Banach fixed-point theorem gives a unique fixed point, which solves the ODE by the
  fundamental theorem of calculus, and every solution is a fixed point by the same theorem.

Formally we conjugate by the weight: `w ↦ (t ↦ e^{-κt} • v t)` is a bijection of `C([0,T], E)`
carrying the weighted norm to the sup norm, and the conjugated Picard map is

  `Ψ w (t) = e^{-κt} • (x₀ + ∫₀ᵗ f (e^{κs} • w s) ds)`      (`Bielecki.picardMap`),

a `K/κ`-contraction of `C([0,T], E)` for the sup norm (`Bielecki.contractingWith_picardMap`).
The curve `α s = e^{κs} • w s` of the fixed point `w` (`Bielecki.unweight`) solves the ODE.

Main results:

* `ODE.Bielecki.exists_unique_solution_Icc` — for a globally Lipschitz `f`, `T ≥ 0` and
  `x₀ ∈ E`: a solution `α` of `x' = f x` on `[0, T]` with `α 0 = x₀`, and every function
  continuous on `[0, T]` solving the equation on `(0, T)` (right derivatives suffice) with the
  same initial value coincides with `α` on `[0, T]`.
* `ODE.exists_forall_hasDerivWithinAt_Ici_of_forall_Icc` — solutions on every `[a, T]` that are
  unique on `[a, T]` are compatible and glue to a solution on `[a, ∞)`.
* `ODE.eqOn_Ici_of_forall_Icc` — uniqueness on `[a, ∞)` from uniqueness on every `[a, T]`.
* `ODE.Bielecki.exists_unique_solution_Ici` — the half-line statement: exactly one solution of
  `x' = f x`, `x 0 = x₀` on `[0, ∞)` in the class of functions continuous on `[0, ∞)` and
  differentiable on `(0, ∞)`.
* `ODE.hasDerivAt_deriv_of_contDiffOn_Ici` — a `C¹([a, ∞))` function is differentiable at every
  `t > a` with derivative `deriv v t` (bridge from the `C¹` solution class to `HasDerivAt`).
-/

open Set MeasureTheory intervalIntegral Metric Filter Topology Function
open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Small bridges -/

/-- A derivative within `[a, b]` at `t ∈ [a, b)` is a right derivative at `t`. -/
theorem hasDerivWithinAt_Ioi_of_Icc {α : ℝ → E} {α' : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt α α' (Icc a b) t) : HasDerivWithinAt α α' (Ioi t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)

/-- A `C¹` function on `[a, ∞)` is differentiable at every `t > a`, with derivative `deriv v t`
(so `deriv v t` is the genuine derivative, not a junk value). -/
theorem hasDerivAt_deriv_of_contDiffOn_Ici {v : ℝ → E} {a t : ℝ} (hv : ContDiffOn ℝ 1 v (Ici a))
    (ht : a < t) : HasDerivAt v (deriv v t) t :=
  (((hv.differentiableOn one_ne_zero) t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt

namespace Bielecki

variable {T : ℝ} (hT : 0 ≤ T) (κ : ℝ)

/-- The curve `s ↦ e^{κ s} • w s` on `ℝ` attached to `w ∈ C([0,T], E)` (extended to `ℝ` by
projection onto `[0, T]`): removing the weight `e^{-κ s}`. -/
noncomputable def unweight (w : C(Icc 0 T, E)) : ℝ → E :=
  fun s ↦ Real.exp (κ * s) • IccExtend hT w s

/-- The function with the exponential weight removed is continuous. -/
theorem continuous_unweight (w : C(Icc 0 T, E)) : Continuous (unweight hT κ w) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul w.continuous.Icc_extend'

/-- On `[0, T]`, removing the weight multiplies by `exp (κ s)`. -/
theorem unweight_of_mem (w : C(Icc 0 T, E)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    unweight hT κ w s = Real.exp (κ * s) • w ⟨s, hs⟩ := by
  simp only [unweight, IccExtend_of_mem hT w hs]

/-- `‖e^{κ s} w₁ s − e^{κ s} w₂ s‖ ≤ e^{κ s} ‖w₁ − w₂‖_∞` for `s ∈ [0, T]`. -/
theorem norm_unweight_sub_le (w₁ w₂ : C(Icc 0 T, E)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖unweight hT κ w₁ s - unweight hT κ w₂ s‖ ≤ Real.exp (κ * s) * ‖w₁ - w₂‖ := by
  rw [unweight_of_mem hT κ w₁ hs, unweight_of_mem hT κ w₂ hs, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := (w₁ - w₂).norm_coe_le_norm ⟨s, hs⟩
  simpa using this

variable [CompleteSpace E] {f : E → E}

/-- The weighted Picard map `Ψ w (t) = e^{-κ t} • (x₀ + ∫₀ᵗ f (e^{κ s} • w s) ds)` on
`C([0,T], E)`: the Picard map `Φ v (t) = x₀ + ∫₀ᵗ f (v s) ds` conjugated by the weight
`v ↦ e^{-κ ·} • v`. -/
noncomputable def picardMap (hf : Continuous f) (x₀ : E) (w : C(Icc 0 T, E)) : C(Icc 0 T, E) :=
  ⟨fun t ↦ Real.exp (-(κ * t)) • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f (unweight hT κ w s)), by
    have hc : Continuous fun τ : ℝ ↦
        Real.exp (-(κ * τ)) • (x₀ + ∫ s in (0 : ℝ)..τ, f (unweight hT κ w s)) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
        (continuous_const.add ?_)
      refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
      exact ((hf.comp (continuous_unweight hT κ w)).integral_hasStrictDerivAt 0
        τ).hasDerivAt.continuousAt
    exact hc.comp continuous_subtypeVal⟩

/-- Formula for the weighted Picard map. -/
theorem picardMap_apply (hf : Continuous f) (x₀ : E) (w : C(Icc 0 T, E)) (t : Icc 0 T) :
    picardMap hT κ hf x₀ w t =
      Real.exp (-(κ * t)) • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f (unweight hT κ w s)) := rfl

/-- `∫₀ᵗ e^{κ s} ds = (e^{κ t} − 1) / κ` for `κ ≠ 0`. -/
theorem integral_exp_mul_left {κ t : ℝ} (hκ : κ ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (κ * s) = (Real.exp (κ * t) - 1) / κ := by
  rw [integral_comp_mul_left (fun x ↦ Real.exp x) hκ, integral_exp, mul_zero, Real.exp_zero,
    smul_eq_mul, div_eq_inv_mul]

/-- **Contraction estimate.**  For a `K`-Lipschitz field and `κ > 0`,
`‖Ψ w₁ t − Ψ w₂ t‖ ≤ (K / κ) ‖w₁ − w₂‖_∞` for every `t ∈ [0, T]`
(the source's `e^{-κ t} ∫₀ᵗ e^{κ s} ds ≤ 1/κ`). -/
theorem norm_picardMap_sub_apply_le {K : ℝ≥0} (hf : LipschitzWith K f) (hκ : 0 < κ) (x₀ : E)
    (w₁ w₂ : C(Icc 0 T, E)) (t : Icc 0 T) :
    ‖picardMap hT κ hf.continuous x₀ w₁ t - picardMap hT κ hf.continuous x₀ w₂ t‖ ≤
      (K / κ) * ‖w₁ - w₂‖ := by
  rcases t with ⟨t, ht⟩
  have hi (w : C(Icc 0 T, E)) : IntervalIntegrable (fun s ↦ f (unweight hT κ w s)) volume 0 t :=
    (hf.continuous.comp (continuous_unweight hT κ w)).intervalIntegrable 0 t
  simp only [picardMap_apply]
  rw [← smul_sub, add_sub_add_left_eq_sub, ← integral_sub (hi w₁) (hi w₂), norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint : ‖∫ s in (0 : ℝ)..t, f (unweight hT κ w₁ s) - f (unweight hT κ w₂ s)‖ ≤
      ∫ s in (0 : ℝ)..t, K * ‖w₁ - w₂‖ * Real.exp (κ * s) :=
    norm_integral_le_of_norm_le ht.1 (.of_forall fun s hs ↦ by
      refine (hf.norm_sub_le _ _).trans ?_
      rw [mul_assoc, mul_comm ‖w₁ - w₂‖]
      gcongr
      exact norm_unweight_sub_le hT κ w₁ w₂ ⟨hs.1.le, hs.2.trans ht.2⟩)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_left hκ.ne'] at hint
  calc _ ≤ Real.exp (-(κ * t)) * (K * ‖w₁ - w₂‖ * ((Real.exp (κ * t) - 1) / κ)) := by gcongr
    _ = K / κ * ‖w₁ - w₂‖ * (1 - Real.exp (-(κ * t))) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ K / κ * ‖w₁ - w₂‖ := mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (Real.exp_pos _).le)

/-- **The weighted Picard map is a contraction** with constant `K / κ < 1` as soon as `κ > K`. -/
theorem contractingWith_picardMap {K : ℝ≥0} (hf : LipschitzWith K f) (hκ : (K : ℝ) < κ)
    (x₀ : E) :
    ContractingWith ⟨K / κ, div_nonneg K.coe_nonneg (lt_of_le_of_lt K.coe_nonneg hκ).le⟩
      (picardMap hT κ hf.continuous x₀) := by
  have hκ0 : 0 < κ := lt_of_le_of_lt K.coe_nonneg hκ
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  · change (K : ℝ) / κ < 1
    rwa [div_lt_one hκ0]
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖_‖ ≤ (K / κ) * ‖w₁ - w₂‖
    rw [ContinuousMap.norm_le _ (mul_nonneg (div_nonneg K.coe_nonneg hκ0.le) (norm_nonneg _))]
    intro t
    rw [sub_apply]
    exact norm_picardMap_sub_apply_le hT κ hf hκ0 x₀ w₁ w₂ t

/-- A fixed point of the weighted Picard map is a weighted solution of the integral equation. -/
private theorem isFixedPt_picardMap_iff (hf : Continuous f) (x₀ : E) (w : C(Icc 0 T, E)) :
    IsFixedPt (picardMap hT κ hf x₀) w ↔
      ∀ t ∈ Icc 0 T, unweight hT κ w t = x₀ + ∫ s in (0 : ℝ)..t, f (unweight hT κ w s) := by
  rw [IsFixedPt, ContinuousMap.ext_iff, Subtype.forall]
  refine forall₂_congr fun t ht ↦ ?_
  rw [picardMap_apply, Real.exp_neg, inv_smul_eq_iff₀ (Real.exp_ne_zero _),
    unweight_of_mem hT κ w ht, eq_comm]

/-- **Existence and uniqueness on `[0, T]` by the Bielecki weighted norm.**  For a globally
`K`-Lipschitz field `f`, `T ≥ 0` and `x₀ ∈ E`, the problem `x' = f x`, `x 0 = x₀` has a
solution `α` on `[0, T]`, and every function continuous on `[0, T]`, with right derivative
`f (β t)` at every `t ∈ (0, T)` and `β 0 = x₀`, coincides with `α` on `[0, T]`
(both `α` and `β` are fixed points of the Picard map on `C([0,T], E)`). -/
theorem exists_unique_solution_Icc {K : ℝ≥0} (hf : LipschitzWith K f) (x₀ : E) (hT : 0 ≤ T) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt α (f (α t)) (Icc 0 T) t) ∧
      ∀ β : ℝ → E, ContinuousOn β (Icc 0 T) →
        (∀ t ∈ Ioo 0 T, HasDerivWithinAt β (f (β t)) (Ioi t) t) → β 0 = x₀ →
        EqOn β α (Icc 0 T) := by
  set κ : ℝ := (K : ℝ) + 1
  have : Nonempty C(Icc 0 T, E) := ⟨ContinuousMap.const _ 0⟩
  have hΨ := contractingWith_picardMap hT κ hf (lt_add_one _) x₀
  set w := ContractingWith.fixedPoint _ hΨ
  have hw := (isFixedPt_picardMap_iff hT κ hf.continuous x₀ w).1 hΨ.fixedPoint_isFixedPt
  have hcont : Continuous fun s ↦ f (unweight hT κ w s) :=
    hf.continuous.comp (continuous_unweight hT κ w)
  refine ⟨unweight hT κ w, by rw [hw 0 (left_mem_Icc.2 hT), integral_same, add_zero],
    fun t ht ↦ ((hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
      x₀).hasDerivWithinAt.congr hw (hw t ht), fun β hβc hβd hβ0 t ht ↦ ?_⟩
  -- the weighted version of any solution is a fixed point of the Picard map, so it is `w`
  let v : C(Icc 0 T, E) := ⟨fun t ↦ Real.exp (-(κ * t)) • β t,
    (by fun_prop : Continuous fun t : Icc 0 T ↦ Real.exp (-(κ * t))).smul
      (hβc.comp_continuous continuous_subtypeVal fun t ↦ t.property)⟩
  have hv : EqOn (unweight hT κ v) β (Icc 0 T) := fun s hs ↦ by
    rw [unweight_of_mem hT κ v hs]
    simp [v, smul_smul, ← Real.exp_add]
  rw [← hv ht, hΨ.fixedPoint_unique ((isFixedPt_picardMap_iff hT κ hf.continuous x₀ v).2
    fun r hr ↦ ?_)]
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  have hc := hβc.mono hsub
  rw [hv hr, integral_congr (g := fun s ↦ f (β s)) fun s hs ↦ by
    rw [uIcc_of_le hr.1] at hs
    simp only [hv (hsub hs)], integral_eq_sub_of_hasDeriv_right_of_le hr.1 hc
      (fun s hs ↦ hβd s ⟨hs.1, hs.2.trans_le hr.2⟩)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hr.1]
        exact hf.continuous.comp_continuousOn hc)), hβ0, add_sub_cancel]

end Bielecki

/-! ### From compact intervals to the half-line -/

/-- **Gluing compact-interval solutions.**  If for every `T ≥ a` the problem `x' = f x`,
`x a = x₀` has a solution on `[a, T]` which is unique among functions continuous on `[a, T]` and
solving the equation on `(a, T)`, then the solutions on the intervals `[a, T]` are compatible
and define a solution on the whole half-line `[a, ∞)`. -/
theorem exists_forall_hasDerivWithinAt_Ici_of_forall_Icc {f : E → E} {a : ℝ} {x₀ : E}
    (h : ∀ T, a ≤ T → ∃ α : ℝ → E, α a = x₀ ∧
      (∀ t ∈ Icc a T, HasDerivWithinAt α (f (α t)) (Icc a T) t) ∧
      ∀ β : ℝ → E, ContinuousOn β (Icc a T) →
        (∀ t ∈ Ioo a T, HasDerivWithinAt β (f (β t)) (Ioi t) t) → β a = x₀ →
        EqOn β α (Icc a T)) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Ici a, HasDerivWithinAt α (f (α t)) (Ici a) t := by
  choose! α hα0 hα huniq using h
  refine exists_forall_hasDerivWithinAt_Ici_of_eqOn hα0 hα fun T₁ T₂ h1 h12 ↦ ?_
  have h2 := h1.trans h12
  have hsub : Icc a T₁ ⊆ Icc a T₂ := Icc_subset_Icc_right h12
  exact (huniq T₁ h1 (α T₂)
    (fun t ht ↦ (hα T₂ h2 t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht ↦ hasDerivWithinAt_Ioi_of_Icc ⟨ht.1.le, ht.2.trans_le h12⟩
      (hα T₂ h2 t (hsub (Ioo_subset_Icc_self ht)))) (hα0 T₂ h2)).symm

/-- **Uniqueness on the half-line from uniqueness on compact intervals.**  If on every `[a, T]`
all solutions (continuous on `[a, T]`, right derivative `f (β t)` on `(a, T)`, `β a = x₀`)
coincide, then two such solutions on `[a, ∞)` coincide on `[a, ∞)`. -/
theorem eqOn_Ici_of_forall_Icc {f : E → E} {a : ℝ} {x₀ : E}
    (h : ∀ T, a ≤ T → ∃ α : ℝ → E, ∀ β : ℝ → E, ContinuousOn β (Icc a T) →
      (∀ t ∈ Ioo a T, HasDerivWithinAt β (f (β t)) (Ioi t) t) → β a = x₀ → EqOn β α (Icc a T))
    {u v : ℝ → E} (huc : ContinuousOn u (Ici a))
    (hu : ∀ t ∈ Ioi a, HasDerivWithinAt u (f (u t)) (Ioi t) t) (hu0 : u a = x₀)
    (hvc : ContinuousOn v (Ici a))
    (hv : ∀ t ∈ Ioi a, HasDerivWithinAt v (f (v t)) (Ioi t) t) (hv0 : v a = x₀) :
    EqOn u v (Ici a) := by
  intro t ht
  obtain ⟨α, hα⟩ := h t ht
  have h1 := hα u (huc.mono Icc_subset_Ici_self) (fun s hs ↦ hu s hs.1) hu0 ⟨ht, le_rfl⟩
  have h2 := hα v (hvc.mono Icc_subset_Ici_self) (fun s hs ↦ hv s hs.1) hv0 ⟨ht, le_rfl⟩
  rw [h1, h2]

/-- A solution of `x' = f x` on `[a, ∞)` (derivative within `[a, ∞)`) has right derivative
`f (α t)` at every `t > a`. -/
theorem hasDerivWithinAt_Ioi_of_Ici {f : E → E} {α : ℝ → E} {a : ℝ}
    (hα : ∀ t ∈ Ici a, HasDerivWithinAt α (f (α t)) (Ici a) t) {t : ℝ} (ht : a < t) :
    HasDerivWithinAt α (f (α t)) (Ioi t) t :=
  (hα t ht.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht))

namespace Bielecki

variable [CompleteSpace E] {f : E → E}

/-- **Exactly one solution on `[0, ∞)`** for a globally Lipschitz field, by the Bielecki
weighted-norm contraction on every `[0, T]` and gluing: there is a solution `α` of `x' = f x`,
`α 0 = x₀` on `[0, ∞)`, and every function continuous on `[0, ∞)` with right derivative
`f (β t)` at every `t > 0` and `β 0 = x₀` coincides with `α` on `[0, ∞)`. -/
theorem exists_unique_solution_Ici {K : ℝ≥0} (hf : LipschitzWith K f) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt α (f (α t)) (Ici 0) t) ∧
      ∀ β : ℝ → E, ContinuousOn β (Ici 0) →
        (∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt β (f (β t)) (Ioi t) t) → β 0 = x₀ →
        EqOn β α (Ici 0) := by
  obtain ⟨α, hα0, hα⟩ := exists_forall_hasDerivWithinAt_Ici_of_forall_Icc
    (fun T hT ↦ exists_unique_solution_Icc hf x₀ hT)
  refine ⟨α, hα0, hα, fun β hβc hβd hβ0 ↦ ?_⟩
  refine eqOn_Ici_of_forall_Icc (fun T hT ↦ ?_) hβc hβd hβ0
    (fun t ht ↦ (hα t ht).continuousWithinAt) (fun t ht ↦ hasDerivWithinAt_Ioi_of_Ici hα ht) hα0
  obtain ⟨α', -, -, huniq⟩ := exists_unique_solution_Icc hf x₀ hT
  exact ⟨α', huniq⟩

end Bielecki

end ODE

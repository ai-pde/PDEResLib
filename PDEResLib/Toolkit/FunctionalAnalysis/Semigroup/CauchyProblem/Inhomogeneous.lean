import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generator

/-!
# The inhomogeneous Cauchy problem `u' = A u + f`, `u(0) = x`

The **mild solution** is `u(t) = T t x + ∫₀ᵗ T (t − s) f(s) ds`.

## Main statements

* `C0Semigroup.continuousOn_mild`: the mild solution is continuous when `f` is;
* `C0Semigroup.mild_classical`: for `x ∈ D(A)` and `f` of class `C¹`, the mild solution is a
  classical solution: `u(t) ∈ D(A)` and `u' = A u + f` on `[0, ∞)`;
* `C0Semigroup.eq_mild_of_classical`: every classical solution on `[0, τ]` equals the mild
  solution (uniqueness).

* `hasDerivAt_intervalIntegral_of_hasDerivAt`: the derivative of `r ↦ ∫₀^{b(r)} φ(r, σ) dσ`.

In the proofs the semigroup is extended by the identity to negative times, which makes
`(t, s) ↦ T (t − s) f(s)` jointly continuous. With `v(t) = ∫₀ᵗ T σ f(t − σ) dσ`, both `v(t + h)` and
`T h v(t) = ∫ₕ^{t+h} T σ f(t + h − σ) dσ` are differentiated at `h = 0` with the Leibniz rule, which
gives `v'(t)` and `A v(t) = v'(t) − f(t)`.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

variable (T : C0Semigroup 𝕜 X)

/-- The mild solution `t ↦ T t x + ∫₀ᵗ T (t − s) f(s) ds`. -/
def mild (x : X) (f : ℝ → X) (t : ℝ) : X :=
  T t x + ∫ s in (0 : ℝ)..t, T (t - s) (f s)

variable [CompleteSpace X]

/-! ### Auxiliary lemmas -/

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- **Leibniz rule**: if `φ` and its derivative `φ'` in the first variable are continuous on
`ℝ × ℝ` and `b` is differentiable at `t`, then `r ↦ ∫₀^{b(r)} φ(r, σ) dσ` has the derivative
`∫₀^{b(t)} φ'(t, σ) dσ + b'(t) φ(t, b(t))` at `t`. -/
theorem hasDerivAt_intervalIntegral_of_hasDerivAt {φ φ' : ℝ → ℝ → X}
    (hφ : Continuous fun p : ℝ × ℝ ↦ φ p.1 p.2) (hφ' : Continuous fun p : ℝ × ℝ ↦ φ' p.1 p.2)
    (hd : ∀ r σ, HasDerivAt (fun r ↦ φ r σ) (φ' r σ) r) {b : ℝ → ℝ} {b' t : ℝ}
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun r ↦ ∫ σ in (0 : ℝ)..b r, φ r σ)
      ((∫ σ in (0 : ℝ)..b t, φ' t σ) + b' • φ t (b t)) t := by
  have hS := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := X)).continuous
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, b t))
    (f := fun r a ↦ ∫ σ in (0 : ℝ)..a, φ r σ)
    (f₁ := fun r a ↦ .toSpanSingleton ℝ (∫ σ in (0 : ℝ)..a, φ' r σ))
    (f₂ := fun r a ↦ .toSpanSingleton ℝ (φ r a))
    (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_) ?_ (hS.comp hφ).continuousAt
  · have hp : HasDerivAt (fun r ↦ (r, b r)) (1, b') t := (hasDerivAt_id t).prodMk hb
    refine (h.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv ?_
    simp [Function.HasUncurry.uncurry]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall p.1 1).prod
      (isCompact_uIcc (a := (0 : ℝ)) (b := p.2))).exists_bound_of_continuousOn hφ'.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds p.1 one_pos)
      (.of_forall fun r ↦ (hφ.comp (.prodMk_right r)).aestronglyMeasurable)
      ((hφ.comp (.prodMk_right p.1)).intervalIntegrable _ _)
      (hφ'.comp (.prodMk_right p.1)).aestronglyMeasurable
      (ae_of_all _ fun σ hσ r hr ↦ hC (r, σ) ⟨hr, uIoc_subset_uIcc hσ⟩)
      intervalIntegrable_const (ae_of_all _ fun σ _ r _ ↦ hd r σ)).2.hasFDerivAt
  · have hc := hφ.comp (.prodMk_right p.1)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasFDerivAt
  · exact (hS.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) σ ↦ φ' q.1 σ)
      (hφ'.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd)).continuousAt

omit [IsScalarTower ℝ 𝕜 X] in
/-- **Continuity of the forcing term** `t ↦ ∫₀ᵗ T (t − s) f(s) ds` on `[0, τ]`. -/
private theorem inh_continuousOn_forcing {τ : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Icc 0 τ)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, T (t - s) (f s)) (Icc 0 τ) := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · simp [Icc_eq_empty hτ.not_ge]
  have hF : Continuous (IccExtend hτ ((Icc 0 τ).domRestrict f)) := hf.domRestrict.Icc_extend'
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0)
    (f := fun t s ↦ T (max (t - s) 0) (IccExtend hτ ((Icc 0 τ).domRestrict f) s))
    (T.continuous_uncurry_max.comp ((continuous_fst.sub continuous_snd).prodMk
      (hF.comp continuous_snd))) continuous_id).continuousOn.congr fun t ht ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [max_eq_left (sub_nonneg.2 hs.2), IccExtend_of_mem hτ _ ⟨hs.1, hs.2.trans ht.2⟩,
    domRestrict_apply]

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `∫₀ᵗ T (t − s) f(s) ds = ∫₀ᵗ T σ f(t − σ) dσ`. -/
private theorem inh_forcing_flip (t : ℝ) (f : ℝ → X) :
    ∫ s in (0 : ℝ)..t, T (t - s) (f s) = ∫ σ in (0 : ℝ)..t, T σ (f (t - σ)) := by
  have h := intervalIntegral.integral_comp_sub_left (fun σ ↦ T σ (f (t - σ))) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  exact h

/-- Derivative of `r ↦ T (t − r) (u r)` at an interior point. -/
private theorem inh_hasDerivAt_comp {t s : ℝ} (hs : s < t) {u : ℝ → X} {u' : X}
    (hu : HasDerivAt u u' s) (hus : u s ∈ T.generator.domain) :
    HasDerivAt (fun r ↦ T (t - r) (u r))
      (T (t - s) u' - T (t - s) (T.generator ⟨u s, hus⟩)) s := by
  have hT' : HasDerivAt (fun r ↦ T (t - r) (u s)) ((-1 : ℝ) • T (t - s)
      (T.generator ⟨u s, hus⟩)) s :=
    HasDerivAt.scomp s (T.hasDerivAt_apply ⟨u s, hus⟩ (sub_pos.2 hs))
      ((hasDerivAt_id s).const_sub t)
  rw [hasDerivAt_iff_tendsto_slope] at hu hT' ⊢
  have hc : ContinuousWithinAt (fun p : ℝ × X ↦ T p.1 p.2) (Ici 0 ×ˢ univ) (t - s, u') :=
    T.continuousOn_uncurry _ ⟨(sub_pos.2 hs).le, mem_univ _⟩
  have hpair : Tendsto (fun r ↦ (t - r, slope u s r)) (𝓝[≠] s) (𝓝[Ici 0 ×ˢ univ] (t - s, u')) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((continuous_const.sub continuous_id).tendsto s).mono_left
        nhdsWithin_le_nhds).prodMk_nhds hu
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with r hr
      exact ⟨show (0 : ℝ) ≤ t - r from sub_nonneg.2 (le_of_lt hr), mem_univ _⟩
  have h1 := hc.tendsto.comp hpair
  have h2 := h1.add hT'
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  refine h2.congr fun r ↦ ?_
  simp only [Function.comp, slope_def_module]
  rw [ContinuousLinearMap.map_smul_of_tower, ← smul_add, map_sub]
  simp

/-! ### Main statements -/

/-- If `f` is continuous on `Icc 0 τ`, then `T.mild x f` is continuous on `Icc 0 τ`. -/
theorem continuousOn_mild {f : ℝ → X} {τ : ℝ} (hf : ContinuousOn f (Icc 0 τ)) (x : X) :
    ContinuousOn (T.mild x f) (Icc 0 τ) :=
  have _ := ‹IsScalarTower ℝ 𝕜 X›
  ((T.continuousOn_apply x).mono (Icc_subset_Ici_self : Icc 0 τ ⊆ Ici (0 : ℝ))).add
    (T.inh_continuousOn_forcing hf)

/-- **Classical regularity.** For `x ∈ D(A)` and `f ∈ C¹`, the mild solution takes values in
`D(A)` and satisfies `u' = A u + f` on `[0, ∞)`. -/
theorem mild_classical (x : T.generator.domain) {f : ℝ → X} (hf : ContDiff ℝ 1 f) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ h : T.mild x f t ∈ T.generator.domain,
      HasDerivWithinAt (T.mild x f) (T.generator ⟨_, h⟩ + f t) (Ici 0) t := by
  set v : ℝ → X := fun t ↦ ∫ s in (0 : ℝ)..t, T (t - s) (f s)
  set g : X := T t (f 0) + ∫ s in (0 : ℝ)..t, T (max s 0) (deriv f (t - s))
  -- the integrand of `v (t + h)`, with `T` extended by the identity to negative times
  let φ : ℝ → ℝ → X := fun h σ ↦ T (max σ 0) (f (t + h - σ))
  have hφc : ∀ k : ℝ → X, Continuous k → Continuous fun p : ℝ × ℝ ↦
      T (max p.2 0) (k (t + p.1 - p.2)) := fun k hk ↦
    T.continuous_uncurry_max.comp (f := fun p : ℝ × ℝ ↦ (p.2, k (t + p.1 - p.2))) (by fun_prop)
  have hfc : Continuous f := hf.continuous
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfd : ∀ y, HasDerivAt f (deriv f y) y := fun y ↦
    (hf.differentiable one_ne_zero y).hasDerivAt
  have hφd : ∀ h σ, HasDerivAt (fun h ↦ φ h σ) (T (max σ 0) (deriv f (t + h - σ))) h :=
    fun h σ ↦ ((T (max σ 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt h
      (((hfd (t + h - σ)).comp_sub_const (t + h) σ).comp_const_add t h)
  have hD := fun {b : ℝ → ℝ} {b' : ℝ} ↦
    hasDerivAt_intervalIntegral_of_hasDerivAt (b := b) (b' := b') (t := 0) (hφc f hfc)
      (hφc _ hf'c) hφd
  have hk₁ : HasDerivAt (fun h ↦ ∫ σ in (0 : ℝ)..t + h, φ h σ) g 0 := by
    refine (hD ((hasDerivAt_id 0).const_add t)).congr_deriv ?_
    simp [g, φ, max_eq_left ht, add_comm]
  have hk₂ : HasDerivAt (fun h ↦ ∫ σ in (0 : ℝ)..h, φ h σ) (f t) 0 :=
    (hD (hasDerivAt_id 0)).congr_deriv (by simp [φ])
  have hvφ : ∀ h, 0 ≤ t + h → v (t + h) = ∫ σ in (0 : ℝ)..t + h, φ h σ := fun h hh ↦ by
    refine (T.inh_forcing_flip (t + h) f).trans (intervalIntegral.integral_congr fun σ hσ ↦ ?_)
    rw [uIcc_of_le hh] at hσ
    simp only [φ, max_eq_left hσ.1]
  have h0 : v t = ∫ σ in (0 : ℝ)..t, φ 0 σ := by simpa using hvφ 0 (by simpa using ht)
  -- `v t ∈ D(A)` with `A v t = g − f t`, by `T h v(t) = ∫ₕ^{t+h} T σ f(t + h − σ) dσ`
  have hG : T.HasGenAt (v t) (g - f t) := by
    have hi : ∀ h a b, IntervalIntegrable (φ h) volume a b := fun h a b ↦
      ((hφc f hfc).comp (.prodMk_right h)).intervalIntegrable a b
    refine (hk₁.sub hk₂).tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 ≤ h := le_of_lt hh
    have hT : T h (v t) = ∫ σ in h..t + h, φ h σ := by
      rw [h0, ← (T h).intervalIntegral_comp_comm (hi 0 0 t)]
      have h1 := intervalIntegral.integral_comp_add_right (φ h) h (a := 0) (b := t)
      rw [zero_add] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le ht] at hσ
      simp only [φ]
      rw [max_eq_left (add_nonneg hσ.1 hh), max_eq_left hσ.1, add_comm σ h,
        T.map_add_apply hh hσ.1, show t + h - (h + σ) = t + 0 - σ by ring]
    rw [hT, h0, ← intervalIntegral.integral_interval_sub_left (hi h 0 (t + h)) (hi h 0 h)]
    simp
  have hvD : HasDerivWithinAt v g (Ici 0) t := by
    have h := HasDerivAt.comp_sub_const t t ((sub_self t).symm ▸ hk₁)
    refine h.hasDerivWithinAt.congr (fun τ hτ ↦ ?_) ?_
    · simpa using hvφ (τ - t) (by simpa using hτ)
    · simpa using h0
  have h1 : T t x ∈ T.generator.domain := T.apply_mem_domain x.property ht
  have h2 : v t ∈ T.generator.domain := T.mem_domain_of_hasGenAt hG
  refine ⟨T.generator.domain.add_mem h1 h2, ?_⟩
  have hAu : T.generator ⟨T.mild x f t, T.generator.domain.add_mem h1 h2⟩ =
      T t (T.generator x) + (g - f t) := by
    rw [← T.generator_apply_apply x ht, ← T.generator_eq_of_hasGenAt h2 hG, ← LinearPMap.map_add]
    rfl
  rw [hAu]
  exact ((T.hasDerivWithinAt_apply x ht).add hvD).congr_deriv (by abel)

/-- **Uniqueness.** A classical solution of `u' = A u + f` on `[0, τ]` is the mild solution. -/
theorem eq_mild_of_classical {u f : ℝ → X} {τ : ℝ} (hf : ContinuousOn f (Icc 0 τ))
    (hD : ∀ t ∈ Icc 0 τ, u t ∈ T.generator.domain)
    (hder : ∀ t (ht : t ∈ Icc 0 τ),
      HasDerivWithinAt u (T.generator ⟨u t, hD t ht⟩ + f t) (Icc 0 τ) t) :
    ∀ t ∈ Icc 0 τ, u t = T.mild (u 0) f t := by
  intro t ht
  have hu : ContinuousOn u (Icc 0 τ) := fun s hs ↦ (hder s hs).continuousWithinAt
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht.2
  have hg : ContinuousOn (fun s ↦ T (t - s) (u s)) (Icc 0 t) :=
    T.continuousOn_sub_apply (hu.mono hsub)
  have hint : IntervalIntegrable (fun s ↦ T (t - s) (f s)) volume 0 t :=
    (T.continuousOn_sub_apply (hf.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun s ↦ T (t - s) (u s)) (T (t - s) (f s)) (Ioi s) s := by
    intro s hs
    have hsτ : s ∈ Icc 0 τ := hsub (Ioo_subset_Icc_self hs)
    have hus : HasDerivAt u (T.generator ⟨u s, hD s hsτ⟩ + f s) s :=
      (hder s hsτ).hasDerivAt (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
    have h := T.inh_hasDerivAt_comp hs.2 hus (hD s hsτ)
    rw [_root_.map_add, add_sub_cancel_left] at h
    exact h.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hg hderiv hint
  simp only [sub_self, sub_zero, T.map_zero_apply] at hftc
  rw [mild, hftc]
  abel

end C0Semigroup

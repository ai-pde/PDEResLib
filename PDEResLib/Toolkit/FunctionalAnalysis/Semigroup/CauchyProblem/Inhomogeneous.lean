import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generator
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent

/-!
# The inhomogeneous Cauchy problem `u' = A u + f`, `u(0) = x`

The **mild solution** is `u(t) = T t x + ∫₀ᵗ T (t − s) f(s) ds`.

## Main statements

* `C0Semigroup.continuousOn_mild`: the mild solution is continuous when `f` is;
* `C0Semigroup.mild_classical`: for `x ∈ D(A)` and `f` of class `C¹`, the mild solution is a
  classical solution: `u(t) ∈ D(A)` and `u' = A u + f` on `[0, ∞)`;
* `C0Semigroup.eq_mild_of_classical`: every classical solution on `[0, τ]` equals the mild
  solution (uniqueness).

The continuity of the forcing term `t ↦ ∫₀ᵗ T (t − s) f(s) ds` is reduced to pde_ai's
`Duhamel.TimeDependent.continuousOn_duhamelForcing` for the rescaled, clamped family
`s ↦ K⁻¹ T (clamp s)`.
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

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- A bound for `‖T s‖` on `[0, τ]`. -/
private theorem inh_exists_bound (τ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc (0 : ℝ) τ, ‖T s‖ ≤ K := by
  obtain ⟨M, ω, hM, hω, hT⟩ := T.exists_isBound
  refine ⟨M * Real.exp (ω * τ), mul_pos (by linarith) (Real.exp_pos _), fun s hs ↦ ?_⟩
  refine (hT s hs.1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hω)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Continuity of `r ↦ T (a r) (f r)` when `a ≥ 0`. -/
private theorem inh_continuousOn_apply {a : ℝ → ℝ} {f : ℝ → X} {s : Set ℝ}
    (ha : ContinuousOn a s) (hf : ContinuousOn f s) (has : ∀ r ∈ s, 0 ≤ a r) :
    ContinuousOn (fun r ↦ T (a r) (f r)) s :=
  T.continuousOn_uncurry.comp (ha.prodMk hf) fun r hr ↦ ⟨has r hr, mem_univ _⟩

/-- The clamped, rescaled real family `s ↦ K⁻¹ T (clamp_{[0,τ]} s)`. -/
private def inhClamp (τ K s : ℝ) : X →L[ℝ] X :=
  (K⁻¹ : ℝ) • (T (max 0 (min s τ))).restrictScalars ℝ

/-- `fun p : ℝ × X ↦ T.inhClamp τ K p.1 p.2` is continuous. -/
private theorem inhClamp_continuous (τ K : ℝ) :
    Continuous fun p : ℝ × X ↦ T.inhClamp τ K p.1 p.2 := by
  have h : Continuous fun p : ℝ × X ↦ T (max 0 (min p.1 τ)) p.2 :=
    T.continuousOn_uncurry.comp_continuous
      (((continuous_const.max (continuous_fst.min continuous_const))).prodMk continuous_snd)
      fun p ↦ ⟨by simp, mem_univ _⟩
  exact h.const_smul (K⁻¹ : ℝ)

omit [CompleteSpace X] in
/-- Assume `0 < K`, `∀ s ∈ Icc (0 : ℝ) τ, ‖T s‖ ≤ K`, and `0 ≤ τ`. Then the norm of `T.inhClamp τ
K s` is bounded above by `1`. -/
private theorem inhClamp_norm_le {τ K : ℝ} (hK : 0 < K) (hT : ∀ s ∈ Icc (0 : ℝ) τ, ‖T s‖ ≤ K)
    (hτ : 0 ≤ τ) (s : ℝ) : ‖T.inhClamp τ K s‖ ≤ 1 := by
  rw [inhClamp, norm_smul, ContinuousLinearMap.norm_restrictScalars, Real.norm_eq_abs,
    abs_inv, abs_of_pos hK, inv_mul_le_iff₀ hK, mul_one]
  exact hT _ ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩

omit [CompleteSpace X] in
/-- If `0 ≤ s` and `s ≤ τ`, then `T.inhClamp τ K s y` equals `(K⁻¹ : ℝ) • T s y`. -/
private theorem inhClamp_apply {τ K s : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ) (y : X) :
    T.inhClamp τ K s y = (K⁻¹ : ℝ) • T s y := by
  simp [inhClamp, min_eq_left hsτ, max_eq_right hs0]

/-- **Continuity of the forcing term** `t ↦ ∫₀ᵗ T (t − s) f(s) ds` on `[0, τ]`. -/
private theorem inh_continuousOn_forcing {τ : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Icc 0 τ)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, T (t - s) (f s)) (Icc 0 τ) := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hτ)
  obtain ⟨K, hK, hTK⟩ := T.inh_exists_bound τ
  have hfi : IntegrableOn f (Icc 0 τ) := hf.integrableOn_compact isCompact_Icc
  have h := Duhamel.TimeDependent.continuousOn_duhamelForcing (T.inhClamp τ K)
    (T.inhClamp_continuous τ K) (T.inhClamp_norm_le hK hTK hτ) hfi
  refine (h.const_smul K).congr fun t ht ↦ ?_
  have heq : (∫ s in (0 : ℝ)..t, T.inhClamp τ K (t - s) (f s)) =
      (K⁻¹ : ℝ) • ∫ s in (0 : ℝ)..t, T (t - s) (f s) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact T.inhClamp_apply (sub_nonneg.2 hs.2) (by linarith [hs.1, ht.2]) _
  rw [Pi.smul_apply, heq, smul_smul, mul_inv_cancel₀ hK.ne', one_smul]

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `∫₀ᵗ T (t − s) f(s) ds = ∫₀ᵗ T σ f(t − σ) dσ`. -/
private theorem inh_forcing_flip (t : ℝ) (f : ℝ → X) :
    ∫ s in (0 : ℝ)..t, T (t - s) (f s) = ∫ σ in (0 : ℝ)..t, T σ (f (t - σ)) := by
  have h := intervalIntegral.integral_comp_sub_left (fun σ ↦ T σ (f (t - σ))) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  exact h

omit [IsScalarTower ℝ 𝕜 X] in
/-- The semigroup shift of the forcing term. -/
private theorem inh_forcing_add {f : ℝ → X} (hf : Continuous f) {t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 ≤ h) :
    ∫ s in (0 : ℝ)..t + h, T (t + h - s) (f s) =
      T h (∫ s in (0 : ℝ)..t, T (t - s) (f s)) + ∫ s in t..t + h, T (t + h - s) (f s) := by
  have hi1 : IntervalIntegrable (fun s ↦ T (t + h - s) (f s)) volume 0 t :=
    (T.inh_continuousOn_apply (continuousOn_const.sub continuousOn_id) hf.continuousOn
      fun r hr ↦ show (0 : ℝ) ≤ t + h - r by linarith [hr.2]).intervalIntegrable_of_Icc ht
  have hi2 : IntervalIntegrable (fun s ↦ T (t + h - s) (f s)) volume t (t + h) :=
    (T.inh_continuousOn_apply (continuousOn_const.sub continuousOn_id) hf.continuousOn
      fun r hr ↦ show (0 : ℝ) ≤ t + h - r by linarith [hr.2]).intervalIntegrable_of_Icc
      (by linarith)
  have hi3 : IntervalIntegrable (fun s ↦ T (t - s) (f s)) volume 0 t :=
    (T.inh_continuousOn_apply (continuousOn_const.sub continuousOn_id) hf.continuousOn
      fun r hr ↦ show (0 : ℝ) ≤ t - r by linarith [hr.2]).intervalIntegrable_of_Icc ht
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ←
    ContinuousLinearMap.intervalIntegral_comp_comm (T h) hi3]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [show t + h - s = h + (t - s) by ring, T.map_add_apply hh (sub_nonneg.2 hs.2)]

/-- Averages over `[t, t + h]` converge as `h ↓ 0` under a uniform closeness condition. -/
private theorem inh_tendsto_avg {φ : ℝ → ℝ → X} {L : X} {t : ℝ}
    (hφ : ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ s ∈ Icc t (t + h), ‖φ h s - L‖ ≤ ε)
    (hint : ∀ h, 0 < h → IntervalIntegrable (φ h) volume t (t + h)) :
    Tendsto (fun h ↦ h⁻¹ • ∫ s in t..t + h, φ h s) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hφ (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun h hh hhd ↦ ?_⟩
  have h0 : (0 : ℝ) < h := hh
  have hδ' : h < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos h0] at hhd
  have hconst : ∫ _ in t..t + h, L = h • L := by
    rw [intervalIntegral.integral_const]; congr 1; ring
  have heq : h⁻¹ • (∫ s in t..t + h, φ h s) - L = h⁻¹ • ∫ s in t..t + h, (φ h s - L) := by
    rw [intervalIntegral.integral_sub (hint h h0) intervalIntegrable_const, hconst, smul_sub,
      smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  have hmem : ∀ s ∈ uIoc t (t + h), s ∈ Icc t (t + h) := fun s hs ↦ by
    rw [uIoc_of_le (by linarith)] at hs; exact ⟨hs.1.le, hs.2⟩
  have hb : ‖∫ s in t..t + h, (φ h s - L)‖ ≤ ε / 2 * |t + h - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ H h h0 hδ' s (hmem s hs)
  rw [show t + h - t = h by ring, abs_of_pos h0] at hb
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h0]
  calc h⁻¹ * ‖∫ s in t..t + h, (φ h s - L)‖ ≤ h⁻¹ * (ε / 2 * h) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- Uniform closeness from joint continuity: `‖T a (f r) − T a₀ (f r₀)‖ ≤ ε` when
`(a, r)` is close to `(a₀, r₀)` and `a ≥ 0`. -/
private theorem inh_close {f : ℝ → X} (hf : Continuous f) {a₀ r₀ : ℝ} (ha₀ : 0 ≤ a₀) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a r, 0 ≤ a → |a - a₀| < δ → |r - r₀| < δ →
      ‖T a (f r) - T a₀ (f r₀)‖ ≤ ε := by
  have hc : ContinuousWithinAt (fun p : ℝ × ℝ ↦ T p.1 (f p.2)) (Ici 0 ×ˢ univ) (a₀, r₀) :=
    (T.continuousOn_uncurry.comp (continuousOn_fst.prodMk (hf.comp continuous_snd).continuousOn)
      fun p (hp : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ↦ ⟨hp.1, mem_univ _⟩) _ ⟨ha₀, mem_univ _⟩
  obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  refine ⟨δ, hδ, fun a r ha h1 h2 ↦ ?_⟩
  have := H (x := (a, r)) ⟨ha, mem_univ _⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
  rw [dist_eq_norm] at this
  exact this.le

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
  congr 1
  abel

/-! ### Main statements -/

/-- If `f` is continuous on `Icc 0 τ`, then `T.mild x f` is continuous on `Icc 0 τ`. -/
theorem continuousOn_mild {f : ℝ → X} {τ : ℝ} (hf : ContinuousOn f (Icc 0 τ)) (x : X) :
    ContinuousOn (T.mild x f) (Icc 0 τ) :=
  ((T.continuousOn_apply x).mono (Icc_subset_Ici_self : Icc 0 τ ⊆ Ici (0 : ℝ))).add
    (T.inh_continuousOn_forcing hf)

/-- **Classical regularity.** For `x ∈ D(A)` and `f ∈ C¹`, the mild solution takes values in
`D(A)` and satisfies `u' = A u + f` on `[0, ∞)`. -/
theorem mild_classical (x : T.generator.domain) {f : ℝ → X} (hf : ContDiff ℝ 1 f) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ h : T.mild x f t ∈ T.generator.domain,
      HasDerivWithinAt (T.mild x f) (T.generator ⟨_, h⟩ + f t) (Ici 0) t := by
  have hfc : Continuous f := hf.continuous
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfd : ∀ y, HasDerivAt f (deriv f y) y := fun y ↦
    (hf.differentiable one_ne_zero y).hasDerivAt
  set v : ℝ → X := fun t ↦ ∫ s in (0 : ℝ)..t, T (t - s) (f s) with hv
  set g : ℝ → X := fun t ↦ T t (f 0) + ∫ s in (0 : ℝ)..t, T (t - s) (deriv f s) with hg
  -- the family `T`, extended by `T 0` to negative times
  set S : ℝ → X →L[𝕜] X := fun σ ↦ T (max σ 0) with hS
  have hS0 : ∀ σ, 0 ≤ σ → S σ = T σ := fun σ hσ ↦ by simp only [hS, max_eq_left hσ]
  have hSc : ∀ k : ℝ → X, Continuous k → Continuous fun p : ℝ × ℝ ↦ S p.2 (k (p.1 - p.2)) :=
    fun k hk ↦ T.continuousOn_uncurry.comp_continuous
      ((continuous_snd.max continuous_const).prodMk (hk.comp (continuous_fst.sub continuous_snd)))
      fun p ↦ ⟨mem_Ici.2 (le_max_right _ _), mem_univ _⟩
  have hflip : ∀ (k : ℝ → X) (τ : ℝ), 0 ≤ τ →
      ∫ s in (0 : ℝ)..τ, T (τ - s) (k s) = ∫ σ in (0 : ℝ)..τ, S σ (k (τ - σ)) := by
    intro k τ hτ
    rw [T.inh_forcing_flip]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hτ] at hσ
    simp only [hS0 σ hσ.1]
  -- differentiation in the upper limit and in the parameter
  have hD : HasDerivAt (fun r ↦ ∫ σ in (0 : ℝ)..r, S σ (f (r - σ))) (g t) t := by
    have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, t))
      (f := fun r a ↦ ∫ σ in (0 : ℝ)..a, S σ (f (r - σ)))
      (f₁ := fun r a ↦ .toSpanSingleton ℝ (∫ σ in (0 : ℝ)..a, S σ (deriv f (r - σ))))
      (f₂ := fun r a ↦ .toSpanSingleton ℝ (S a (f (r - a))))
      (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun p ↦ ?_) ?_ ?_
    · refine (h.hasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, r)) t
        ((hasDerivAt_id t).prodMk (hasDerivAt_id t))).congr_deriv ?_
      simp [hg, hflip _ t ht, hS0 t ht, Function.HasUncurry.uncurry, add_comm]
    · obtain ⟨C, hC⟩ := ((isCompact_closedBall p.1 1).prod
        (isCompact_uIcc (a := (0 : ℝ)) (b := p.2))).exists_bound_of_continuousOn
          (hSc _ hf'c).continuousOn
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds p.1 one_pos)
        (Eventually.of_forall fun r ↦ ((hSc _ hfc).comp (.prodMk_right r)).aestronglyMeasurable)
        (((hSc _ hfc).comp (.prodMk_right p.1)).intervalIntegrable _ _)
        ((hSc _ hf'c).comp (.prodMk_right p.1)).aestronglyMeasurable
        (ae_of_all _ fun σ hσ r hr ↦ hC (r, σ) ⟨hr, uIoc_subset_uIcc hσ⟩)
        intervalIntegrable_const (ae_of_all _ fun σ _ r _ ↦ ?_)).2.hasFDerivAt
      exact ((S σ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        ((hfd (r - σ)).comp_sub_const r σ)
    · have hc := (hSc _ hfc).comp (.prodMk_right p.1)
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasFDerivAt
    · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := X)).continuous.comp
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (q : ℝ × ℝ) σ ↦ S σ (deriv f (q.1 - σ)))
          ((hSc _ hf'c).comp (continuous_fst.fst.prodMk continuous_snd))
          continuous_snd)).continuousAt
    · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := X)).continuous.comp
        (hSc _ hfc)).continuousAt
  have hvD : HasDerivWithinAt v (g t) (Ici 0) t :=
    hD.hasDerivWithinAt.congr (fun τ hτ ↦ hflip f τ hτ) (hflip f t ht)
  have hR : Tendsto (fun h ↦ h⁻¹ • (v (t + h) - v t)) (𝓝[>] 0) (𝓝 (g t)) := by
    refine hD.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [hv, hflip f (t + h) (by linarith), hflip f t ht]
  -- `v t ∈ D(A)` with `A v t = g t − f t`
  have hG : T.HasGenAt (v t) (g t - f t) := by
    have hI : Tendsto (fun h ↦ h⁻¹ • ∫ s in t..t + h, T (t + h - s) (f s)) (𝓝[>] 0)
        (𝓝 (f t)) := by
      refine inh_tendsto_avg (fun ε hε ↦ ?_) (fun h hh ↦ ?_)
      · obtain ⟨δ, hδ, H⟩ := T.inh_close hfc (a₀ := 0) (r₀ := t) le_rfl hε
        refine ⟨δ, hδ, fun h _ hhδ s hs ↦ ?_⟩
        have := H (t + h - s) s (by linarith [hs.2])
          (by rw [sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2])
          (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
        rwa [T.map_zero_apply] at this
      · exact (T.inh_continuousOn_apply (continuousOn_const.sub continuousOn_id)
          hfc.continuousOn fun r hr ↦ show (0 : ℝ) ≤ t + h - r by linarith [hr.2]
          ).intervalIntegrable_of_Icc (by linarith)
    unfold HasGenAt
    refine (hR.sub hI).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hadd : v (t + h) = T h (v t) + ∫ s in t..t + h, T (t + h - s) (f s) :=
      T.inh_forcing_add hfc ht (le_of_lt hh)
    rw [hadd, ← smul_sub]
    congr 1
    abel
  have h1 : T t x ∈ T.generator.domain := T.apply_mem_domain x.property ht
  have h2 : v t ∈ T.generator.domain := T.mem_domain_of_hasGenAt hG
  have hmem : T.mild x f t ∈ T.generator.domain := T.generator.domain.add_mem h1 h2
  refine ⟨hmem, ?_⟩
  have hAu : T.generator ⟨T.mild x f t, hmem⟩ = T t (T.generator x) + (g t - f t) := by
    have hsplit : (⟨T.mild x f t, hmem⟩ : T.generator.domain) = ⟨T t x, h1⟩ + ⟨v t, h2⟩ :=
      Subtype.ext rfl
    rw [hsplit, LinearPMap.map_add, T.generator_apply_apply x ht, T.generator_eq_of_hasGenAt h2 hG]
  rw [hAu]
  change HasDerivWithinAt (fun y ↦ T y x + v y) _ (Ici 0) t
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
    T.inh_continuousOn_apply (continuousOn_const.sub continuousOn_id) (hu.mono hsub)
      fun r hr ↦ show (0 : ℝ) ≤ t - r by linarith [hr.2]
  have hint : IntervalIntegrable (fun s ↦ T (t - s) (f s)) volume 0 t :=
    (T.inh_continuousOn_apply (continuousOn_const.sub continuousOn_id) (hf.mono hsub)
      fun r hr ↦ show (0 : ℝ) ≤ t - r by linarith [hr.2]).intervalIntegrable_of_Icc ht.1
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

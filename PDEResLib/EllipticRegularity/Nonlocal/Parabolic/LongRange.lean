import PDEResLib.EllipticRegularity.Nonlocal.Equation.LongRange
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.WeakSolutions

/-!
# Reductions of the parabolic nonlocal equation
 Two operations on supersolutions of `∂ₜu + L_{K(t)} u ≥ p(t)`, where the right-hand side is a
function of time.

* If `P` is a primitive of `p`, then `u − P` is a supersolution with right-hand side `0`
  (`IsParabolicNonlocalSuper.sub_primitive`).
* The restriction of `u` to a ball, extended by zero, is a supersolution in the ball of half the
  radius, and the values outside the ball give a right-hand side which depends only on time
  (`IsParabolicNonlocalSuper.indicator_ball`).

Together they reduce bounded right-hand sides and long-range effects, also those which are only
integrable in time, to nonnegative supersolutions of the equation with right-hand side `0`.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal Interval

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {I : Set ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Continuous functions of time are of parabolic energy. -/
theorem hasParabolicEnergy_time (hs : 0 < s) (I : Set ℝ) (Ω : Set E) {P : ℝ → ℝ}
    (hP : Continuous P) : HasParabolicEnergy s I Ω fun t (_ : E) ↦ P t where
  measurable := hP.measurable.comp measurable_fst
  memLp C _ hC' t _ := by
    have : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.2 hC'.measure_lt_top.ne
    exact memLp_const _
  tendsto C _ _ t _ := by
    have h1 : Tendsto (fun τ ↦ volume.real C * (P τ - P t) ^ 2) (𝓝 t)
        (𝓝 (volume.real C * (P t - P t) ^ 2)) :=
      (((hP.tendsto t).sub_const _).pow 2).const_mul _
    rw [sub_self, zero_pow two_ne_zero, mul_zero] at h1
    simpa only [setIntegral_const, smul_eq_mul] using h1.mono_left nhdsWithin_le_nhds
  energy C _ _ a b _ := by simp
  weighted a b _ := by
    have h1 : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by
      simpa only [one_mul] using (integrableWeighted_const (d := d)
        (show 0 < 2 * s by positivity) 1).integrable
    exact Integrable.mul_prod (f := P) (hP.continuousOn.integrableOn_compact isCompact_Icc) h1

/-- Subtraction of a continuous function of time. -/
theorem HasParabolicEnergy.sub_time (hs : 0 < s) (h : HasParabolicEnergy s I Ω u) {P : ℝ → ℝ}
    (hP : Continuous P) : HasParabolicEnergy s I Ω fun t x ↦ u t x - P t := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using h.add (hasParabolicEnergy_time hs I Ω hP.neg)

/-- `u(t) φ` is integrable for test functions `φ`, at every time. -/
theorem HasParabolicEnergy.integrable_mul (h : HasParabolicEnergy s I Ω u) {φ : E → ℝ}
    (hφ : IsNonlocalTest s Ω φ) {t : ℝ} (ht : t ∈ I) : Integrable fun x ↦ u t x * φ x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun x hx ↦
    subset_tsupport φ (right_ne_zero_of_mul hx)).1 ?_
  exact (h.memLp _ hφ.subset hφ.compact t ht).integrable_mul (hφ.memLp.restrict _)

/-- Restriction to a set which contains `Ω`, with extension by zero. -/
theorem HasParabolicEnergy.indicator (h : HasParabolicEnergy s I Ω u) {D : Set E}
    (hD : MeasurableSet D) (hΩ : Ω ⊆ D) :
    HasParabolicEnergy s I Ω fun t ↦ D.indicator (u t) where
  measurable := by
    have e : Function.uncurry (fun t ↦ D.indicator (u t)) =
        (Prod.snd ⁻¹' D).indicator (Function.uncurry u) := by
      funext p
      by_cases hp : p.2 ∈ D
      · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' D from hp), Function.uncurry,
          indicator_of_mem hp, Function.uncurry]
      · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' D from hp), Function.uncurry,
          indicator_of_notMem hp]
    rw [e]
    exact h.measurable.indicator (measurable_snd hD)
  memLp C hC hC' t ht := (h.memLp C hC hC' t ht).ae_eq
    ((ae_restrict_mem hC'.measurableSet).mono fun x hx ↦
      (indicator_of_mem (hΩ (hC hx)) _).symm)
  tendsto C hC hC' t ht := by
    refine (h.tendsto C hC hC' t ht).congr fun τ ↦ ?_
    refine setIntegral_congr_fun hC'.measurableSet fun x hx ↦ ?_
    simp only [indicator_of_mem (hΩ (hC hx))]
  energy C hC hC' a b hab := by
    refine (h.energy C hC hC' a b hab).congr ?_
    rw [Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod
      (hC'.measurableSet.prod hC'.measurableSet))] with p hp
    simp only [indicator_of_mem (hΩ (hC hp.2.1)), indicator_of_mem (hΩ (hC hp.2.2))]
  weighted a b hab := by
    refine ((h.weighted a b hab).indicator (measurable_snd hD)).congr (.of_forall fun p ↦ ?_)
    dsimp only
    by_cases hp : p.2 ∈ D
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' D from hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' D from hp), indicator_of_notMem hp, zero_mul]

/-- Functions of parabolic energy are integrable against `(1 + |y|)^{−d−2s}` at almost every
time. -/
theorem HasParabolicEnergy.ae_integrableWeighted (h : HasParabolicEnergy s I Ω u) {a b : ℝ}
    (hab : Icc a b ⊆ I) : ∀ᵐ t ∂volume.restrict (Icc a b), IntegrableWeighted (2 * s) (u t) :=
  (h.weighted a b hab).prod_right_ae

/-- **The far mass is integrable in time**. -/
theorem HasParabolicEnergy.integrableOn_farMass (hs : 0 < s) (h : HasParabolicEnergy s I Ω u)
    {a b : ℝ} (hab : Icc a b ⊆ I) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t ↦ farMass s x₀ r (u t)) (Icc a b) := by
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs (isCompact_singleton (x := x₀)) hr
  have hm : Measurable fun p : ℝ × E ↦ max (u p.1 p.2) 0 * ‖p.2 - x₀‖ ^ (-((d : ℝ) + 2 * s)) :=
    (h.measurable.max measurable_const).mul (by fun_prop)
  have h1 : Integrable (fun p : ℝ × E ↦ max (u p.1 p.2) 0 * ‖p.2 - x₀‖ ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict (Icc a b)).prod (volume.restrict (ball x₀ r)ᶜ)) := by
    refine Integrable.mono' (((h.weighted a b hab).abs.const_mul M).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)) hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_ball.compl)] with p hp
    have hy' : r ≤ ‖x₀ - p.2‖ := by
      have := hp.2
      simpa [dist_eq_norm, norm_sub_rev] using this
    have h2 := hM x₀ rfl p.2 hy'
    rw [norm_sub_rev] at h2
    rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)))]
    calc max (u p.1 p.2) 0 * ‖p.2 - x₀‖ ^ (-((d : ℝ) + 2 * s))
        ≤ |u p.1 p.2| * (M * (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s))) := by
          gcongr
          exact max_le (le_abs_self _) (abs_nonneg _)
      _ = _ := by ring
  exact h1.integral_prod_left

/-- **Bounded right-hand sides**: a supersolution for `f ≥ −N` is a supersolution for `−N`. -/
theorem IsParabolicNonlocalSuper.of_neg_le (h : IsParabolicNonlocalSuper s I Ω K f u) {N : ℝ}
    (hN : 0 ≤ N) (hf : ∀ t ∈ I, ∀ᵐ x : E, x ∈ Ω → -N ≤ f t x) :
    IsParabolicNonlocalSuper s I Ω K (fun _ _ ↦ -N) u := by
  refine ⟨h.1, fun a b hab hI φ hφ hφ0 ↦ le_trans ?_ (h.2 a b hab hI φ hφ hφ0)⟩
  have hφi := hφ.integrable
  have hJ : 0 ≤ ∫ x, φ x := integral_nonneg hφ0
  have h1 : ∀ t ∈ I, ∫ x, -N * φ x ≤ ∫ x, f t x * φ x := fun t ht ↦ by
    by_cases hi : Integrable fun x ↦ f t x * φ x
    · refine integral_mono_ae (hφi.const_mul _) hi ?_
      filter_upwards [hf t ht] with x hx
      by_cases hxΩ : x ∈ Ω
      · exact mul_le_mul_of_nonneg_right (hx hxΩ) (hφ0 x)
      · simp only [image_eq_zero_of_notMem_tsupport fun hx' ↦ hxΩ (hφ.subset hx'), mul_zero,
          le_refl]
    · rw [integral_undef hi, integral_const_mul]
      nlinarith
  by_cases hi : IntervalIntegrable (fun t ↦ ∫ x, f t x * φ x) volume a b
  · exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hi fun t ht ↦ h1 t (hI ht)
  · rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_const, integral_const_mul,
      smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (mul_nonneg hN hJ)]

/-- A subsolution for `f ≤ N` is a subsolution for `N`. -/
theorem IsParabolicNonlocalSub.of_le (h : IsParabolicNonlocalSub s I Ω K f u) {N : ℝ}
    (hN : 0 ≤ N) (hf : ∀ t ∈ I, ∀ᵐ x : E, x ∈ Ω → f t x ≤ N) :
    IsParabolicNonlocalSub s I Ω K (fun _ _ ↦ N) u := by
  have h1 := (h.neg.of_neg_le hN fun t ht ↦ (hf t ht).mono fun x hx hxΩ ↦
    neg_le_neg (hx hxΩ)).neg
  simpa only [neg_neg] using h1

/-- **Subtraction of a primitive**: if `u` is a supersolution for `p(t)` and `P' = p`, then `u − P`
is a supersolution for `0`. -/
theorem IsParabolicNonlocalSuper.sub_primitive (hs : 0 < s) {p P : ℝ → ℝ}
    (h : IsParabolicNonlocalSuper s I Ω K (fun t _ ↦ p t) u) (hP : Continuous P)
    (hpP : ∀ a b, a ≤ b → Icc a b ⊆ I → ∫ t in a..b, p t = P b - P a) :
    IsParabolicNonlocalSuper s I Ω K 0 fun t x ↦ u t x - P t := by
  refine ⟨h.1.sub_time hs hP, fun a b hab hI φ hφ hφ0 ↦ ?_⟩
  have h1 := h.2 a b hab hI φ hφ hφ0
  have h2 : ∀ t ∈ I, ∫ x, (u t x - P t) * φ x = (∫ x, u t x * φ x) - P t * ∫ x, φ x := by
    intro t ht
    have hi := h.1.integrable_mul hφ ht
    simp only [sub_mul]
    rw [integral_sub hi (hφ.integrable.const_mul _), integral_const_mul]
  have h3 : ∀ t, nonlocalForm (K t) (fun x ↦ u t x - P t) φ = nonlocalForm (K t) (u t) φ := fun t ↦
    by
    simpa only [sub_eq_add_neg] using nonlocalForm_add_const_left (K t) (u t) φ (-P t)
  simp only [integral_const_mul, intervalIntegral.integral_mul_const, hpP a b hab hI] at h1
  rw [h2 b (hI (right_mem_Icc.2 hab)), h2 a (hI (left_mem_Icc.2 hab))]
  simp only [h3, Pi.zero_apply, zero_mul, integral_zero, intervalIntegral.integral_zero]
  linarith

/-- **Restriction to a ball**: if `u` is a supersolution for `p₀(t)` in a domain which contains
`B_r(x₀)`, then the restriction of `u` to `B_r(x₀)`, extended by zero, is a supersolution in
`B_{r/2}(x₀)` for every `p(t)` which is at most `p₀(t)` plus the gain from the values of `u(t)`
outside `B_r(x₀)`. -/
theorem IsParabolicNonlocalSuper.indicator_ball (hs : 0 < s)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) {p₀ p : ℝ → ℝ} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hΩ : ball x₀ r ⊆ Ω) (h : IsParabolicNonlocalSuper s I Ω K (fun t _ ↦ p₀ t) u)
    (hp₀ : ∀ a b, Icc a b ⊆ I → IntegrableOn p₀ (Icc a b))
    (hp : ∀ a b, Icc a b ⊆ I → IntegrableOn p (Icc a b))
    (hle : ∀ᵐ t ∂volume.restrict I, p t ≤ p₀ t + farGain s lam Lam x₀ r (u t)) :
    IsParabolicNonlocalSuper s I (ball x₀ (r / 2)) K (fun t _ ↦ p t)
      fun t ↦ (ball x₀ r).indicator (u t) := by
  have hsub : ball x₀ (r / 2) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hu' := h.1.mono Subset.rfl (hsub.trans hΩ)
  have hw := hu'.indicator measurableSet_ball hsub
  refine ⟨hw, fun a b hab hI φ hφ hφ0 ↦ ?_⟩
  have h1 := h.2 a b hab hI φ (hφ.mono (hsub.trans hΩ)) hφ0
  have h2 : ∀ t, ∫ x, (ball x₀ r).indicator (u t) x * φ x = ∫ x, u t x * φ x := fun t ↦ by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ ball x₀ r
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hsub (hφ.subset hx')), mul_zero, mul_zero]
  have hi1 := hu'.integrableOn_nonlocalForm hs hK isOpen_ball hφ hI
  have hi2 := hw.integrableOn_nonlocalForm hs hK isOpen_ball hφ hI
  simp only [h2, integral_const_mul] at h1 ⊢
  have h3 : ∫ t in a..b, (nonlocalForm (K t) (u t) φ + (p t - p₀ t) * ∫ x, φ x) ≤
      ∫ t in a..b, nonlocalForm (K t) ((ball x₀ r).indicator (u t)) φ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_mono_ae (hi1.add (((hp a b hI).sub (hp₀ a b hI)).mul_const _)) hi2 ?_
    filter_upwards [h.1.ae_hasLocalEnergy ((closedBall_subset_ball (by linarith)).trans hΩ)
      (isCompact_closedBall x₀ (r / 2)) hI, ae_restrict_of_ae hK.kernel,
      ae_restrict_of_ae_restrict_of_subset hI hle] with t t1 t2 t3
    refine le_trans ?_ (nonlocalForm_add_farGain_le hs hr t2 (t1.mono
      ball_subset_interior_closedBall)
      hφ hφ0)
    have := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 t3)
      (integral_nonneg hφ0 : 0 ≤ ∫ x, φ x)
    linarith
  have e1 : IntervalIntegrable (fun t ↦ nonlocalForm (K t) (u t) φ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hi1
  have e2 : IntervalIntegrable p volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hp a b hI)
  have e3 : IntervalIntegrable p₀ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hp₀ a b hI)
  rw [intervalIntegral.integral_add e1 ((e2.sub e3).mul_const _),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub e2 e3] at h3
  rw [intervalIntegral.integral_mul_const] at h1 ⊢
  linarith

end EllipticRegularity

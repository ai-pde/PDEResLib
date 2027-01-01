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
  weighted a b _ := Integrable.mul_prod (f := P)
    (hP.continuousOn.integrableOn_compact isCompact_Icc) (integrable_weight hs)

/-- If a nonnegative weight `k` is bounded by `M w`, then `a₊ k ≤ M |a w|`. -/
theorem norm_posPart_mul_le {a k w M : ℝ} (hk : 0 ≤ k) (hw : 0 ≤ w) (h : k ≤ M * w) :
    ‖max a 0 * k‖ ≤ M * |a * w| := by
  rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_nonneg hw, mul_left_comm]
  exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _)) h hk (abs_nonneg _)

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
  measurable := h.measurable.indicator (measurable_snd hD)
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
  weighted a b hab := ((h.weighted a b hab).indicator (measurable_snd hD)).congr
    (.of_forall fun _ ↦ indicator_mul_left _ _ _)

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
    have h2 := hM x₀ rfl p.2 (by simpa [dist_eq_norm, norm_sub_rev] using hp.2)
    rw [norm_sub_rev] at h2
    exact norm_posPart_mul_le (by positivity) (by positivity) h2
  exact h1.integral_prod_left

/-- The far mass is interval integrable in time. -/
theorem HasParabolicEnergy.intervalIntegrable_farMass (hs : 0 < s) (h : HasParabolicEnergy s I Ω u)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun t ↦ farMass s x₀ r (u t)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (h.integrableOn_farMass hs hI x₀ hr)

/-- A primitive of the extension by zero of a function on `[a, c]`. -/
theorem intervalIntegral_indicator_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ) :
    ∫ t in a..b, (Icc a c).indicator f t = ∫ t in a..b, f t :=
  intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact indicator_of_mem (Icc_subset_Icc_right hbc ht) f

/-- If `w` is a supersolution for `0`, then `−w` is a subsolution for `0`. -/
theorem IsParabolicNonlocalSuper.neg_of_zero (h : IsParabolicNonlocalSuper s I Ω K 0 u) :
    IsParabolicNonlocalSub s I Ω K 0 fun t x ↦ -u t x := by
  have e : (fun (t : ℝ) (x : E) ↦ -(0 : ℝ → E → ℝ) t x) = 0 := by
    funext t x
    simp
  exact e ▸ h.neg

/-- The integral of `g ≤ f` with `∫ g ≤ 0` is at most `∫ f`, also if `f` is not integrable. -/
private theorem integral_le_integral_of_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hg : Integrable g μ) (hg0 : ∫ x, g x ∂μ ≤ 0) (hgf : ∀ᵐ x ∂μ, g x ≤ f x) :
    ∫ x, g x ∂μ ≤ ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono_ae hg hf hgf
  · rwa [integral_undef hf]

/-- **Bounded right-hand sides**: a supersolution for `f ≥ −N` is a supersolution for `−N`. -/
theorem IsParabolicNonlocalSuper.of_neg_le (h : IsParabolicNonlocalSuper s I Ω K f u) {N : ℝ}
    (hN : 0 ≤ N) (hf : ∀ t ∈ I, ∀ᵐ x : E, x ∈ Ω → -N ≤ f t x) :
    IsParabolicNonlocalSuper s I Ω K (fun _ _ ↦ -N) u := by
  refine ⟨h.1, fun a b hab hI φ hφ hφ0 ↦ le_trans ?_ (h.2 a b hab hI φ hφ hφ0)⟩
  have hJ : ∫ x, -N * φ x ≤ 0 := integral_nonpos fun x ↦
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hN) (hφ0 x)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine integral_le_integral_of_nonpos (integrable_const _) (integral_nonpos fun _ ↦ hJ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine integral_le_integral_of_nonpos (hφ.integrable.const_mul _) hJ ?_
  filter_upwards [hf t (hI (Ioc_subset_Icc_self ht))] with x hx
  by_cases hxΩ : x ∈ Ω
  · exact mul_le_mul_of_nonneg_right (hx hxΩ) (hφ0 x)
  · simp only [image_eq_zero_of_notMem_tsupport fun hx' ↦ hxΩ (hφ.subset hx'), mul_zero, le_refl]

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
  have h3 (t : ℝ) : nonlocalForm (K t) (fun x ↦ u t x - P t) φ = nonlocalForm (K t) (u t) φ := by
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
    simp only [← indicator_mul_left, integral_indicator measurableSet_ball]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hsub (hφ.subset hx')), mul_zero]
  simp only [h2, integral_const_mul, intervalIntegral.integral_mul_const] at h1 ⊢
  have hii {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b)) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hg
  have e1 := hii (hu'.integrableOn_nonlocalForm hs hK isOpen_ball hφ hI)
  have e2 := hii (hp a b hI)
  have e3 := hii (hp₀ a b hI)
  have h3 : ∫ t in a..b, (nonlocalForm (K t) (u t) φ + (p t - p₀ t) * ∫ x, φ x) ≤
      ∫ t in a..b, nonlocalForm (K t) ((ball x₀ r).indicator (u t)) φ := by
    refine intervalIntegral.integral_mono_ae_restrict hab (e1.add ((e2.sub e3).mul_const _))
      (hii (hw.integrableOn_nonlocalForm hs hK isOpen_ball hφ hI)) ?_
    filter_upwards [h.1.ae_hasLocalEnergy ((closedBall_subset_ball (by linarith)).trans hΩ)
      (isCompact_closedBall x₀ (r / 2)) hI, ae_restrict_of_ae hK.kernel,
      ae_restrict_of_ae_restrict_of_subset hI hle] with t t1 t2 t3
    refine le_trans ?_ (nonlocalForm_add_farGain_le hs hr t2 (t1.mono
      ball_subset_interior_closedBall) hφ hφ0)
    linarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 t3)
      (integral_nonneg hφ0 : 0 ≤ ∫ x, φ x)]
  rw [intervalIntegral.integral_add e1 ((e2.sub e3).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub e2 e3] at h3
  linarith

end EllipticRegularity

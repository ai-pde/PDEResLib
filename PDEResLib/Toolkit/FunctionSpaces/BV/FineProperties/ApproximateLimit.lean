import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Approximate limits and approximate jump points

A function `u : E → G` has the **blow-up profile** `w` at `x` if `⨍_{B_r(x)} |u(y) - w(y - x)| dy →
0` as `r → 0`. For a constant profile `a` this means that `a` is the **approximate limit** of `u` at
`x`; for the profile equal to `a` on the half-space `⟪z, ν⟫ > 0` and to `b` on its complement, `a ≠
b`, it means that `x` is an **approximate jump point** with one-sided limits `a`, `b` and normal `ν`
(Ambrosio–Fusco–Pallara, Definitions 3.63 and 3.67).

## Main definitions

* `PDEResLib.HasProfile μ u x w`: `u` has the blow-up profile `w` at `x`.
* `PDEResLib.HasApproxLimit μ u x a`, `PDEResLib.HasApproxJump μ u x a b ν`.
* `PDEResLib.approxDiscontinuitySet μ u`, `PDEResLib.jumpSet μ u`: the points without approximate
  limit and the approximate jump points.
* `PDEResLib.preciseRep μ u`: the precise representative, equal to the approximate limit where it
  exists and to `0` elsewhere.

## Main results

* `PDEResLib.HasProfile.eq_of_eqOn_cone`: two profiles which are constant on an open cone agree on
  it. Hence `PDEResLib.HasApproxLimit.unique`, `PDEResLib.HasApproxJump.not_hasApproxLimit`,
  and `PDEResLib.HasApproxJump.unique` (uniqueness of `(a, b, ν)` up to the change to `(b, a, -ν)`).
* `PDEResLib.hasProfile_iff_dyadic`: it suffices to consider the radii `2⁻ᵏ`.
* `PDEResLib.ae_hasApproxLimit`: a locally integrable function has the approximate limit `u x` at
  a.e. `x`.
* `PDEResLib.preciseRep_ae_eq`: the precise representative is a representative.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {G : Type*} [NormedAddCommGroup G]
  {μ : Measure E} {u v : E → G} {x : E} {w w' : E → G} {a b c d : G} {ν n : E}

/-- `u` has the **blow-up profile** `w` at `x`: `⨍_{B_r(x)} |u(y) - w(y - x)| dy → 0`. -/
def HasProfile (μ : Measure E) (u : E → G) (x : E) (w : E → G) : Prop :=
  Tendsto (fun r ↦ ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- `a` is the **approximate limit** of `u` at `x`: `⨍_{B_r(x)} |u(y) - a| dy → 0`. -/
def HasApproxLimit (μ : Measure E) (u : E → G) (x : E) (a : G) : Prop :=
  HasProfile μ u x fun _ ↦ a

/-- The function equal to `a` on the half-space `⟪z, ν⟫ > 0` and to `b` on its complement. -/
def stepProfile (ν : E) (a b : G) (z : E) : G := if 0 < ⟪z, ν⟫ then a else b

/-- `x` is an **approximate jump point** of `u` with one-sided limits `a ≠ b` in the directions `ν`
and `-ν`, `|ν| = 1`. -/
def HasApproxJump (μ : Measure E) (u : E → G) (x : E) (a b : G) (ν : E) : Prop :=
  ‖ν‖ = 1 ∧ a ≠ b ∧ HasProfile μ u x (stepProfile ν a b)

/-- The **approximate discontinuity set**: the points where `u` has no approximate limit. -/
def approxDiscontinuitySet (μ : Measure E) (u : E → G) : Set E :=
  {x | ¬ ∃ a, HasApproxLimit μ u x a}

/-- The **jump set**: the approximate jump points of `u`. -/
def jumpSet (μ : Measure E) (u : E → G) : Set E := {x | ∃ a b ν, HasApproxJump μ u x a b ν}

open Classical in
/-- The **precise representative**: the approximate limit where it exists, `0` elsewhere. -/
def preciseRep (μ : Measure E) (u : E → G) (x : E) : G :=
  if h : ∃ a, HasApproxLimit μ u x a then h.choose else 0

/-! ### Elementary properties -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The profile only depends on the class of `u`. -/
theorem HasProfile.congr_ae (h : HasProfile μ u x w) (e : u =ᵐ[μ] v) : HasProfile μ v x w := by
  refine h.congr fun r ↦ ?_
  exact laverage_congr (ae_restrict_of_ae (e.mono fun y hy ↦ by simp only [hy]))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The profile at `x` only depends on `u` near `x`. -/
theorem HasProfile.congr_of_eventuallyEq (h : HasProfile μ u x w) (e : u =ᶠ[𝓝 x] v)
    [OpensMeasurableSpace E] : HasProfile μ v x w := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 e
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine setLAverage_congr_fun measurableSet_closedBall fun y hy ↦ ?_
  rw [h1 y (closedBall_subset_ball hr.2 hy)]

variable [μ.IsAddHaarMeasure]

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Continuous functions have approximate limits. -/
theorem _root_.ContinuousAt.hasApproxLimit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : ContinuousAt u x) :
    HasApproxLimit μ u x (u x) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h1 : Tendsto (fun y ↦ ‖u y - u x‖ₑ) (𝓝 x) (𝓝 0) := by
    have := (continuous_eNorm.tendsto _).comp (h.sub (continuousAt_const (y := u x)))
    rw [Pi.sub_apply, sub_self, eNorm_zero] at this
    exact this
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (ENNReal.tendsto_nhds_zero.1 h1 ε hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  calc ⨍⁻ y in closedBall x r, ‖u y - u x‖ₑ ∂μ ≤ ⨍⁻ _ in closedBall x r, ε ∂μ := by
        rw [setLAverage_eq, setLAverage_eq]
        gcongr 1
        exact setLIntegral_mono measurable_const fun y hy ↦ h2 y (closedBall_subset_ball hr.2 hy)
    _ = ε := setLAverage_const (measure_closedBall_pos μ x hr.1).ne' measure_closedBall_lt_top.ne ε

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Profiles can be added. -/
theorem HasProfile.add (hu : AEStronglyMeasurable u μ) (hw : StronglyMeasurable w)
    (h : HasProfile μ u x w) (h' : HasProfile μ v x w') :
    HasProfile μ (u + v) x (w + w') := by
  have h0 := Tendsto.add h h'
  rw [add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun r ↦ ?_
  simp only [setLAverage_eq]
  rw [← ENNReal.add_div, ← lintegral_add_left']
  · gcongr 1
    refine lintegral_mono fun y ↦ ?_
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact eNorm_add_le _ _
  · exact (hu.restrict.sub (hw.comp_measurable
      (measurable_id.sub_const x)).aestronglyMeasurable).eNorm

omit [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Profiles are preserved by Lipschitz maps. -/
theorem HasProfile.comp_lipschitzWith {G' : Type*} [NormedAddCommGroup G'] {f : G → G'} {K : ℝ≥0}
    (hf : LipschitzWith K f) (h : HasProfile μ u x w) :
    HasProfile μ (fun y ↦ f (u y)) x fun z ↦ f (w z) := by
  have h0 : Tendsto (fun r ↦ (K : ℝ≥0∞) * ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (.inr (ENNReal.coe_ne_top (r := K)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun r ↦ ?_
  dsimp only
  rw [setLAverage_eq, setLAverage_eq, ← mul_div_assoc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  gcongr 1
  refine lintegral_mono fun y ↦ ?_
  rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
  exact hf _ _

/-! ### Uniqueness -/

/-- The proportion of the unit ball centred at `x` which lies in the translated cone `x + C`. -/
def coneFraction (μ : Measure E) (x : E) (C : Set E) : ℝ≥0∞ :=
  μ (closedBall x 1 ∩ {y | y - x ∈ C}) / μ (closedBall x 1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The part of a ball centred at `x` in the cone `x + C` is a fixed proportion of the ball. -/
theorem measure_closedBall_inter_cone [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : ∀ t : ℝ, 0 < t → ∀ z ∈ C, t • z ∈ C)
    {r : ℝ} (hr : 0 < r) :
    μ (closedBall x r ∩ {y | y - x ∈ C}) / μ (closedBall x r) = coneFraction μ x C := by
  have himg (D : Set E) (hD : ∀ t : ℝ, 0 < t → ∀ z ∈ D, t • z ∈ D) :
      closedBall x r ∩ {y | y - x ∈ D} =
        AffineMap.homothety x r '' (closedBall x 1 ∩ {y | y - x ∈ D}) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x + r⁻¹ • (y - x), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
        exact mem_closedBall_iff_norm.1 h1
      · rw [mem_ofPred_eq, add_sub_cancel_left]
        exact hD _ (inv_pos.2 hr) _ h2
      · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
          mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (mem_closedBall_iff_norm.1 h1)
      · rw [mem_ofPred_eq, add_sub_cancel_right]
        exact hD _ hr _ h2
  have h1 := himg univ fun _ _ _ _ ↦ mem_univ _
  simp only [mem_univ, ofPred_true, inter_univ] at h1
  have hr0 : ENNReal.ofReal |r ^ finrank ℝ E| ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [coneFraction, himg C hC, h1, Measure.addHaar_image_homothety, Measure.addHaar_image_homothety,
    ENNReal.mul_div_mul_left _ _ hr0 ENNReal.ofReal_ne_top]

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A nonempty open cone fills a positive proportion of the balls centred at its vertex. -/
theorem coneFraction_ne_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hCo : IsOpen C) (hCn : C.Nonempty)
    (hC : ∀ t : ℝ, 0 < t → ∀ z ∈ C, t • z ∈ C) : coneFraction μ x C ≠ 0 := by
  have hDo : IsOpen {y | y - x ∈ C} := hCo.preimage (continuous_id.sub continuous_const)
  refine (ENNReal.div_pos ?_ measure_closedBall_lt_top.ne).ne'
  obtain ⟨z, hz⟩ := hCn
  have h1 : (ball x 1 ∩ {y | y - x ∈ C}).Nonempty := by
    refine ⟨x + (2 * (‖z‖ + 1))⁻¹ • z, ?_, ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_nonneg z]
    · change x + _ - x ∈ C
      rw [add_sub_cancel_left]
      exact hC _ (by positivity) z hz
  exact (((isOpen_ball.inter hDo).measure_pos μ h1).trans_le
    (measure_mono (inter_subset_inter_left _ ball_subset_closedBall))).ne'

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `w = a` and `w' = c` on an open cone `C`, then `|a - c|` times the proportion of `C` in the
balls is at most the sum of the mean oscillations of `u` around `w` and `w'`. -/
theorem eNorm_sub_mul_coneFraction_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hu : AEStronglyMeasurable u μ) (hw : StronglyMeasurable w)
    {C : Set E} (hCo : IsOpen C) (hC : ∀ t : ℝ, 0 < t → ∀ z ∈ C, t • z ∈ C)
    (ha : ∀ z ∈ C, w z = a) (hc : ∀ z ∈ C, w' z = c) {r : ℝ} (hr : 0 < r) :
    ‖a - c‖ₑ * coneFraction μ x C ≤ ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ +
      ⨍⁻ y in closedBall x r, ‖u y - w' (y - x)‖ₑ ∂μ := by
  set D : Set E := {y | y - x ∈ C}
  have hDo : IsOpen D := hCo.preimage (continuous_id.sub continuous_const)
  rw [setLAverage_eq, setLAverage_eq, ← ENNReal.add_div, ← lintegral_add_left',
    ← measure_closedBall_inter_cone hC hr, ← mul_div_assoc]
  · gcongr 1
    rw [← setLIntegral_const, inter_comm, ← Measure.restrict_restrict hDo.measurableSet]
    refine (setLIntegral_mono_ae' hDo.measurableSet (.of_forall fun y hy ↦ ?_)).trans
      (setLIntegral_le_lintegral _ _)
    rw [ha _ hy, hc _ hy, ← eNorm_neg (u y - a), neg_sub]
    calc ‖a - c‖ₑ = ‖(a - u y) + (u y - c)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := eNorm_add_le _ _
  · exact (hu.restrict.sub (hw.comp_measurable
      (measurable_id.sub_const x)).aestronglyMeasurable).eNorm

/-- **Uniqueness of profiles on cones**: if `w` and `w'` are profiles of `u` at `x` which are equal
to constants `a`, `c` on a nonempty open cone, then `a = c`. -/
theorem HasProfile.eq_of_eqOn_cone (hu : AEStronglyMeasurable u μ) (hw : StronglyMeasurable w)
    (h : HasProfile μ u x w) (h' : HasProfile μ u x w') {C : Set E} (hCo : IsOpen C)
    (hCn : C.Nonempty) (hC : ∀ t : ℝ, 0 < t → ∀ z ∈ C, t • z ∈ C) (ha : ∀ z ∈ C, w z = a)
    (hc : ∀ z ∈ C, w' z = c) : a = c := by
  have h0 := Tendsto.add h h'
  rw [add_zero] at h0
  have h1 : ‖a - c‖ₑ * coneFraction μ x C ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact eNorm_sub_mul_coneFraction_le hu hw hCo hC ha hc hr
  have h2 := (mul_eq_zero.1 (le_antisymm h1 zero_le)).resolve_right
    (coneFraction_ne_zero hCo hCn hC)
  exact sub_eq_zero.1 (eNorm_eq_zero.1 h2)

/-- **Approximate limits are unique.** -/
theorem HasApproxLimit.unique (hu : AEStronglyMeasurable u μ) (h : HasApproxLimit μ u x a)
    (h' : HasApproxLimit μ u x b) : a = b :=
  HasProfile.eq_of_eqOn_cone hu stronglyMeasurable_const h h' isOpen_univ univ_nonempty
    (fun _ _ _ _ ↦ mem_univ _) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

omit [FiniteDimensional ℝ E] in
/-- Step functions are measurable. -/
theorem stronglyMeasurable_stepProfile (ν : E) (a b : G) :
    StronglyMeasurable (stepProfile ν a b) := by
  have h : IsOpen {z : E | 0 < ⟪z, ν⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  exact StronglyMeasurable.ite h.measurableSet stronglyMeasurable_const stronglyMeasurable_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The open wedge `⟪z, ν⟫ > 0`, `⟪z, n⟫ > 0` is a nonempty open cone if `|ν| = |n| = 1` and
`n ≠ -ν`. -/
private theorem wedge (hν : ‖ν‖ = 1) (hn : ‖n‖ = 1) (h : n ≠ -ν) :
    IsOpen {z : E | 0 < ⟪z, ν⟫ ∧ 0 < ⟪z, n⟫} ∧ {z : E | 0 < ⟪z, ν⟫ ∧ 0 < ⟪z, n⟫}.Nonempty ∧
      ∀ t : ℝ, 0 < t → ∀ z ∈ {z : E | 0 < ⟪z, ν⟫ ∧ 0 < ⟪z, n⟫},
        t • z ∈ {z : E | 0 < ⟪z, ν⟫ ∧ 0 < ⟪z, n⟫} := by
  refine ⟨?_, ⟨ν + n, ?_⟩, ?_⟩
  · have o (m : E) : IsOpen {z : E | 0 < ⟪z, m⟫} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    exact (o ν).inter (o n)
  · have h1 : -1 < ⟪ν, n⟫ := by
      refine lt_of_le_of_ne ?_ fun h' ↦ h ?_
      · have := (abs_le.1 (abs_real_inner_le_norm ν n)).1
        rwa [hν, hn, one_mul] at this
      · refine ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) ?_ hn).1 ?_).symm
        · rw [norm_neg, hν]
        · rw [inner_neg_left, ← h', neg_neg]
    refine ⟨?_, ?_⟩
    · rw [inner_add_left, real_inner_self_eq_norm_sq, hν, real_inner_comm]
      linarith
    · rw [inner_add_left, real_inner_self_eq_norm_sq, hn]
      linarith
  · rintro t ht z ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> rw [real_inner_smul_left] <;> positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- A unit vector is not its own opposite. -/
theorem ne_neg_self_of_norm_eq_one [NormedSpace ℝ E] (hν : ‖ν‖ = 1) : ν ≠ -ν := fun h ↦ by
  have h1 : (2 : ℝ) • ν = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel ν
  have h2 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
  simp [h2] at hν

/-- At an approximate jump point there is no approximate limit. -/
theorem HasApproxJump.not_hasApproxLimit (hu : AEStronglyMeasurable u μ)
    (h : HasApproxJump μ u x a b ν) : ¬ HasApproxLimit μ u x c := fun h' ↦ by
  obtain ⟨hν, hab, hp⟩ := h
  have hν' : ‖-ν‖ = 1 := by rw [norm_neg, hν]
  have hne := ne_neg_self_of_norm_eq_one hν
  obtain ⟨o1, o2, o3⟩ := wedge hν hν hne
  obtain ⟨p1, p2, p3⟩ := wedge hν' hν' (by rwa [neg_neg, ne_comm])
  refine hab ((HasProfile.eq_of_eqOn_cone hu (stronglyMeasurable_stepProfile ν a b) hp h' o1 o2 o3
    (fun z hz ↦ ?_) fun _ _ ↦ rfl).trans (HasProfile.eq_of_eqOn_cone hu
      (stronglyMeasurable_stepProfile ν a b) hp h' p1 p2 p3 (fun z hz ↦ ?_) fun _ _ ↦ rfl).symm)
  · exact ite_eq_left hz.1
  · refine ite_eq_right (not_lt.2 ?_)
    have := hz.1
    rw [inner_neg_right] at this
    linarith

/-- The jump set is contained in the approximate discontinuity set. -/
theorem jumpSet_subset (hu : AEStronglyMeasurable u μ) :
    jumpSet μ u ⊆ approxDiscontinuitySet μ u := by
  rintro x ⟨a, b, ν, h⟩ ⟨c, hc⟩
  exact h.not_hasApproxLimit hu hc

/-- **Uniqueness of the jump**: `(a, b, ν)` is unique up to the change to `(b, a, -ν)`. -/
theorem HasApproxJump.unique (hu : AEStronglyMeasurable u μ) (h : HasApproxJump μ u x a b ν)
    (h' : HasApproxJump μ u x c d n) : (c = a ∧ d = b ∧ n = ν) ∨ (c = b ∧ d = a ∧ n = -ν) := by
  obtain ⟨hν, hab, hp⟩ := h
  obtain ⟨hn, hcd, hq⟩ := h'
  have hν' : ‖-ν‖ = 1 := by rw [norm_neg, hν]
  have hn' : ‖-n‖ = 1 := by rw [norm_neg, hn]
  have pos {m : E} {p q : G} {z : E} (hz : 0 < ⟪z, m⟫) : stepProfile m p q z = p := ite_eq_left hz
  have neg {m : E} {p q : G} {z : E} (hz : 0 < ⟪z, -m⟫) : stepProfile m p q z = q := by
    refine ite_eq_right (not_lt.2 ?_)
    rw [inner_neg_right] at hz
    linarith
  -- equality of the values on the four wedges
  have key {m m' : E} (hm : ‖m‖ = 1) (hm' : ‖m'‖ = 1) (hne : m' ≠ -m) {p q : G}
      (h1 : ∀ z, 0 < ⟪z, m⟫ → stepProfile ν a b z = p)
      (h2 : ∀ z, 0 < ⟪z, m'⟫ → stepProfile n c d z = q) : p = q := by
    obtain ⟨o1, o2, o3⟩ := wedge hm hm' hne
    exact HasProfile.eq_of_eqOn_cone hu (stronglyMeasurable_stepProfile ν a b) hp hq o1 o2 o3
      (fun z hz ↦ h1 z hz.1) fun z hz ↦ h2 z hz.2
  by_cases h1 : n = -ν
  · have hne : n ≠ ν := fun h0 ↦ ne_neg_self_of_norm_eq_one hν (h0.symm.trans h1)
    exact .inr ⟨(key hν' hn (by rwa [neg_neg]) (fun _ ↦ neg) fun _ ↦ pos).symm,
      (key hν hn' (by rwa [ne_eq, neg_inj]) (fun _ ↦ pos) fun _ ↦ neg).symm, h1⟩
  · have e1 : a = c := key hν hn h1 (fun _ ↦ pos) fun _ ↦ pos
    have e2 : b = d := key hν' hn' (by rwa [neg_neg, ne_eq, neg_eq_iff_eq_neg]) (fun _ ↦ neg)
      fun _ ↦ neg
    by_cases h2 : n = ν
    · exact .inl ⟨e1.symm, e2.symm, h2⟩
    · exact absurd (e1.trans (key hν' hn (by rwa [neg_neg]) (fun _ ↦ neg) fun _ ↦ pos).symm) hab

/-! ### Lebesgue points -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Lebesgue's theorem**: a locally integrable function has the approximate limit `u x` at almost
every `x`. -/
theorem ae_hasApproxLimit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hu : LocallyIntegrable u μ) : ∀ᵐ x ∂μ, HasApproxLimit μ u x (u x) := by
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_lintegral_eNorm_sub_div hu]
    with x hx
  have h := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 1) (x := x)
    (l := 𝓝[>] (0 : ℝ)) (fun _ ↦ x) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_closedBall_self (by simpa using le_of_lt hr))
  refine (hx.comp h).congr fun r ↦ ?_
  rw [setLAverage_eq]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The approximate discontinuity set of a locally integrable function is a null set. -/
theorem measure_approxDiscontinuitySet [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hu : LocallyIntegrable u μ) :
    μ (approxDiscontinuitySet μ u) = 0 :=
  measure_mono_null (show _ ⊆ {x | ¬ HasApproxLimit μ u x (u x)} from fun _ hx h ↦ hx ⟨_, h⟩)
    (ae_iff.1 (ae_hasApproxLimit hu))

/-- The precise representative is the approximate limit where it exists. -/
theorem HasApproxLimit.preciseRep_eq (hu : AEStronglyMeasurable u μ) (h : HasApproxLimit μ u x a) :
    preciseRep μ u x = a := by
  have h' : ∃ a, HasApproxLimit μ u x a := ⟨a, h⟩
  rw [preciseRep, dite_eq_left h']
  exact h'.choose_spec.unique hu h

/-- **The precise representative** is a representative of `u`. -/
theorem preciseRep_ae_eq (hu : LocallyIntegrable u μ) : preciseRep μ u =ᵐ[μ] u :=
  (ae_hasApproxLimit hu).mono fun _ hx ↦ hx.preciseRep_eq hu.aestronglyMeasurable

omit [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
open Classical in
/-- The precise representative only depends on the class of `u`. -/
theorem preciseRep_congr_ae (e : u =ᵐ[μ] v) : preciseRep μ u = preciseRep μ v := by
  ext x
  have h : HasApproxLimit μ u x = HasApproxLimit μ v x := funext fun a ↦
    propext ⟨fun h ↦ h.congr_ae e, fun h ↦ h.congr_ae e.symm⟩
  have key (P Q : G → Prop) (hPQ : P = Q) : (if h : ∃ a, P a then h.choose else 0) =
      if h : ∃ a, Q a then h.choose else 0 := by subst hPQ; rfl
  exact key _ _ h

/-! ### Dyadic radii -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- It suffices to consider the radii `2⁻ᵏ`. -/
theorem hasProfile_iff_dyadic [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasProfile μ u x w ↔ Tendsto (fun k : ℕ ↦
    ⨍⁻ y in closedBall x ((1 / 2 : ℝ) ^ k), ‖u y - w (y - x)‖ₑ ∂μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩
  refine ⟨fun h ↦ h.comp h0, fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  set N : ℝ≥0∞ := ENNReal.ofReal |(2 : ℝ) ^ finrank ℝ E|
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h (ε / N)
    (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 2) ^ k₀ by positivity)] with r hr
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hr.1
    (hr.2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  have hk : k₀ ≤ k := by
    by_contra hcon
    have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      (show k + 1 ≤ k₀ by omega)
    linarith [hr.2]
  refine le_trans ?_ ((mul_le_mul_right (hk₀ k hk) N).trans ENNReal.mul_div_le)
  -- compare the balls of radius `r` and `2⁻ᵏ < 2 r`
  have hV : μ (closedBall x ((1 / 2 : ℝ) ^ k)) ≤ N * μ (closedBall x r) := by
    refine (measure_mono (closedBall_subset_closedBall (x := x)
      (show (1 / 2 : ℝ) ^ k ≤ 2 * r by rw [pow_succ] at hk1; linarith))).trans_eq ?_
    rw [Measure.addHaar_closedBall_mul_of_pos μ x two_pos r,
      show N = ENNReal.ofReal (2 ^ finrank ℝ E) from
        congrArg ENNReal.ofReal (abs_of_pos (by positivity)),
      Measure.addHaar_closedBall_center μ x]
  rw [setLAverage_eq, setLAverage_eq, ← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  have hV0 : μ (closedBall x ((1 / 2 : ℝ) ^ k)) ≠ 0 :=
    (measure_closedBall_pos μ x (by positivity)).ne'
  have hVt : μ (closedBall x ((1 / 2 : ℝ) ^ k)) ≠ ∞ := measure_closedBall_lt_top.ne
  set I := ∫⁻ y in closedBall x ((1 / 2 : ℝ) ^ k), ‖u y - w (y - x)‖ₑ ∂μ
  calc ∫⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ ≤ I :=
        lintegral_mono_set (closedBall_subset_closedBall hk2)
    _ = I / μ (closedBall x ((1 / 2 : ℝ) ^ k)) * μ (closedBall x ((1 / 2 : ℝ) ^ k)) :=
        (ENNReal.div_mul_cancel hV0 hVt).symm
    _ ≤ I / μ (closedBall x ((1 / 2 : ℝ) ^ k)) * (N * μ (closedBall x r)) := by gcongr
    _ = N * I / μ (closedBall x ((1 / 2 : ℝ) ^ k)) * μ (closedBall x r) := by
        simp only [div_eq_mul_inv]
        ring

end PDEResLib

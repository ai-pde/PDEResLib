import Mathlib.MeasureTheory.Integral.Indicator
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.ApproximateLimit

/-!
# Measurability of the approximate discontinuity set and of the jump set

The approximate discontinuity set and the jump set of a measurable function with values in a
separable Banach space are Borel sets (Ambrosio–Fusco–Pallara, Propositions 3.64 and 3.69).

## Main definitions

* `PDEResLib.meanOsc μ u x w`: the upper limit of `⨍_{B_r(x)} |u(y) - w(y - x)| dy` along the dyadic
  radii.

## Main results

* `PDEResLib.hasProfile_iff_meanOsc`: `u` has the profile `w` at `x` iff `meanOsc μ u x w = 0`.
* `PDEResLib.exists_hasApproxLimit_iff`, `PDEResLib.exists_stepProfile_iff`: existence of an
  approximate limit, or of a step profile, in terms of a countable dense set of parameters.
* `PDEResLib.measurableSet_approxDiscontinuitySet`, `PDEResLib.measurableSet_jumpSet`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {G : Type*} [NormedAddCommGroup G]
  {μ : Measure E} {u v : E → G} {x : E} {w w' : E → G} {a b c d : G} {ν n : E}

/-- The upper limit of the mean oscillations `⨍_{B_r(x)} |u(y) - w(y - x)| dy` along `r = 2⁻ᵏ`. -/
def meanOsc (μ : Measure E) (u : E → G) (x : E) (w : E → G) : ℝ≥0∞ :=
  limsup (fun k : ℕ ↦ ⨍⁻ y in closedBall x ((1 / 2 : ℝ) ^ k), ‖u y - w (y - x)‖ₑ ∂μ) atTop

variable [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `u` has the profile `w` at `x` iff the upper limit of the mean oscillations is `0`. -/
theorem hasProfile_iff_meanOsc [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasProfile μ u x w ↔ meanOsc μ u x w = 0 := by
  rw [hasProfile_iff_dyadic]
  refine ⟨fun h ↦ h.limsup_eq, fun h ↦ ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le zero_le h.le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Comparison of the mean oscillations around two profiles. -/
theorem meanOsc_le_add (hw : StronglyMeasurable w) (hw' : StronglyMeasurable w') {S : ℝ≥0∞}
    (hS : ∀ r : ℝ, 0 < r → ⨍⁻ y in closedBall x r, ‖w (y - x) - w' (y - x)‖ₑ ∂μ ≤ S) :
    meanOsc μ u x w' ≤ meanOsc μ u x w + S := by
  have h : (fun k : ℕ ↦ ⨍⁻ y in closedBall x ((1 / 2 : ℝ) ^ k), ‖u y - w' (y - x)‖ₑ ∂μ) ≤
      (fun k : ℕ ↦ ⨍⁻ y in closedBall x ((1 / 2 : ℝ) ^ k), ‖u y - w (y - x)‖ₑ ∂μ) +
        fun _ ↦ S := fun k ↦ by
    refine le_trans ?_ (add_le_add le_rfl (hS ((1 / 2 : ℝ) ^ k) (by positivity)))
    dsimp only
    rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div, ← lintegral_add_right']
    · gcongr 1
      refine lintegral_mono fun y ↦ ?_
      calc ‖u y - w' (y - x)‖ₑ = ‖(u y - w (y - x)) + (w (y - x) - w' (y - x))‖ₑ := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := eNorm_add_le _ _
    · exact ((hw.comp_measurable (measurable_id.sub_const x)).sub
        (hw'.comp_measurable (measurable_id.sub_const x))).eNorm.aemeasurable
  refine (limsup_le_limsup (.of_forall h)).trans ((ENNReal.limsup_add_le _ _).trans ?_)
  rw [limsup_const]
  rfl

/-- The distance of the values of two profiles on an open cone is controlled by the mean
oscillations. -/
theorem eNorm_sub_mul_coneFraction_le_meanOsc (hu : AEStronglyMeasurable u μ)
    (hw : StronglyMeasurable w) {C : Set E} (hCo : IsOpen C)
    (hC : ∀ t : ℝ, 0 < t → ∀ z ∈ C, t • z ∈ C) (ha : ∀ z ∈ C, w z = a) (hc : ∀ z ∈ C, w' z = c) :
    ‖a - c‖ₑ * coneFraction μ x C ≤ meanOsc μ u x w + meanOsc μ u x w' := by
  refine le_trans ?_ (ENNReal.limsup_add_le _ _)
  refine (limsup_const (f := (atTop : Filter ℕ)) _).symm.trans_le
    (limsup_le_limsup (.of_forall fun k ↦ ?_))
  exact eNorm_sub_mul_coneFraction_le hu hw hCo hC ha hc (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The mean oscillation around a profile is a measurable function of the point. -/
theorem measurable_meanOsc [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hu : AEStronglyMeasurable u μ) (hw : StronglyMeasurable w) :
    Measurable fun x ↦ meanOsc μ u x w := by
  have h (r : ℝ) : Measurable fun x ↦ ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ := by
    have h1 (x : E) : ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ =
        (∫⁻ y, {p : E × E | dist p.2 p.1 ≤ r}.indicator
          (fun p ↦ ‖hu.mk u p.2 - w (p.2 - p.1)‖ₑ) (x, y) ∂μ) / μ (closedBall 0 r) := by
      rw [setLAverage_eq, Measure.addHaar_closedBall_center μ x,
        ← lintegral_indicator measurableSet_closedBall]
      congr 1
      refine lintegral_congr_ae (hu.ae_eq_mk.mono fun y hy ↦ ?_)
      dsimp only
      by_cases hy' : y ∈ closedBall x r
      · rw [indicator_of_mem hy', indicator_of_mem
          (show (x, y) ∈ {p : E × E | dist p.2 p.1 ≤ r} from hy'), hy]
      · rw [indicator_of_notMem hy', indicator_of_notMem
          (show (x, y) ∉ {p : E × E | dist p.2 p.1 ≤ r} from hy')]
    simp only [h1]
    refine Measurable.div_const (Measurable.lintegral_prod_right' ?_) _
    refine Measurable.indicator ?_ (measurableSet_le (measurable_snd.dist measurable_fst)
      measurable_const)
    exact ((hu.stronglyMeasurable_mk.comp_measurable measurable_snd).sub
      (hw.comp_measurable (measurable_snd.sub measurable_fst))).eNorm
  exact Measurable.limsup fun k ↦ h _

/-! ### The approximate discontinuity set -/

/-- `1 / (k + 1) → 0`. -/
private theorem tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ (k + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  exact h.congr fun k ↦ by push_cast; rfl

/-- A criterion for Cauchy sequences. -/
private theorem cauchySeq_of_mul_edist_le {q : ℕ → G} {κ : ℝ≥0∞} (hκ : κ ≠ 0) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ k m, edist (q k) (q m) * κ ≤ δ k + δ m) :
    CauchySeq q := by
  refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
  have hpos : 0 < ε * κ / 2 := ENNReal.half_pos (mul_ne_zero hε.ne' hκ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually_lt_const hpos)
  refine ⟨N, fun k hk m hm ↦ ?_⟩
  by_contra hcon
  have h1 := (mul_le_mul_left (not_lt.1 hcon) κ).trans (h k m)
  have h2 := ENNReal.add_lt_add (hN k hk) (hN m hm)
  rw [ENNReal.add_halves] at h2
  exact (h1.trans_lt h2).false

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Averages of constants. -/
private theorem setLAverage_const_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ _ in closedBall x r, C ∂μ ≤ C :=
  (setLAverage_const (measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne C).le

/-- `u` has an approximate limit at `x` iff the mean oscillations around the elements of a dense set
are arbitrarily small. -/
theorem exists_hasApproxLimit_iff [CompleteSpace G] (hu : AEStronglyMeasurable u μ) {D : Set G}
    (hD : Dense D) : (∃ a, HasApproxLimit μ u x a) ↔
      ∀ k : ℕ, ∃ q ∈ D, meanOsc μ u x (fun _ ↦ q) < (k + 1 : ℝ≥0∞)⁻¹ := by
  constructor
  · rintro ⟨a, ha⟩ k
    have hk : (0 : ℝ≥0∞) < (k + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    obtain ⟨q, hq, hqD⟩ := EMetric.dense_iff.1 hD a _ hk
    refine ⟨q, hqD, ?_⟩
    have h := meanOsc_le_add (μ := μ) (u := u) (x := x) (w := fun _ ↦ a) (w' := fun _ ↦ q)
      stronglyMeasurable_const stronglyMeasurable_const (S := ‖a - q‖ₑ)
      fun r hr ↦ setLAverage_const_le _ hr
    rw [hasProfile_iff_meanOsc.1 ha, zero_add, ← eDist_eq_eNorm_sub, edist_comm] at h
    exact h.trans_lt hq
  · intro h
    choose q hqD hq using h
    have htop : coneFraction μ x (univ : Set E) = 1 := by
      simp only [coneFraction, mem_univ, ofPred_true, inter_univ]
      exact ENNReal.div_self (measure_closedBall_pos μ x one_pos).ne' measure_closedBall_lt_top.ne
    have hdist (k m : ℕ) : edist (q k) (q m) ≤ (k + 1 : ℝ≥0∞)⁻¹ + (m + 1 : ℝ≥0∞)⁻¹ := by
      have h1 := eNorm_sub_mul_coneFraction_le_meanOsc (μ := μ) (x := x) hu
        (w := fun _ ↦ q k) (w' := fun _ ↦ q m) stronglyMeasurable_const isOpen_univ
        (fun _ _ _ _ ↦ mem_univ _) (a := q k) (c := q m) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
      rw [htop, mul_one, ← eDist_eq_eNorm_sub] at h1
      exact h1.trans (add_le_add (hq k).le (hq m).le)
    have h0 := tendsto_inv_nat_add_one
    have hc : CauchySeq q := cauchySeq_of_mul_edist_le (κ := 1) one_ne_zero h0
      fun k m ↦ (mul_one _).trans_le (hdist k m)
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨a, hasProfile_iff_meanOsc.2 (le_antisymm ?_ zero_le)⟩
    have h2 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ≥0∞)⁻¹ + ‖q k - a‖ₑ) atTop (𝓝 0) := by
      have h3 := (continuous_eNorm.tendsto _).comp (ha.sub_const a)
      rw [sub_self, eNorm_zero] at h3
      simpa using h0.add h3
    refine ge_of_tendsto' h2 fun k ↦ ?_
    refine (meanOsc_le_add (w := fun _ ↦ q k) stronglyMeasurable_const stronglyMeasurable_const
      fun r hr ↦ setLAverage_const_le _ hr).trans ?_
    gcongr
    exact (hq k).le

/-- **The approximate discontinuity set is a Borel set.** -/
theorem measurableSet_approxDiscontinuitySet [CompleteSpace G] [SecondCountableTopology G]
    (hu : AEStronglyMeasurable u μ) : MeasurableSet (approxDiscontinuitySet μ u) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense G
  have h : (approxDiscontinuitySet μ u)ᶜ =
      ⋂ k : ℕ, ⋃ q ∈ D, {x | meanOsc μ u x (fun _ ↦ q) < (k + 1 : ℝ≥0∞)⁻¹} := by
    ext x
    simp only [approxDiscontinuitySet, mem_compl_iff, mem_ofPred_eq, not_not, mem_iInter,
      mem_iUnion, exists_prop]
    exact exists_hasApproxLimit_iff hu hD
  refine (MeasurableSet.compl_iff).1 ?_
  rw [h]
  exact .iInter fun k ↦ .biUnion hDc fun q _ ↦
    measurableSet_lt (measurable_meanOsc hu stronglyMeasurable_const) measurable_const

/-! ### The jump set -/

/-- The set where the half-spaces of normals `ν` and `n` differ. -/
private def wedgeDiff (ν n : E) : Set E := {z | ¬ (0 < ⟪z, ν⟫ ↔ 0 < ⟪z, n⟫)}

omit [FiniteDimensional ℝ E] in
/-- The set where two half-spaces differ is measurable. -/
private theorem measurableSet_wedgeDiff (ν n : E) : MeasurableSet (wedgeDiff ν n) := by
  have o (m : E) : MeasurableSet {z : E | 0 < ⟪z, m⟫} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have h : wedgeDiff ν n = ({z : E | 0 < ⟪z, ν⟫} \ {z | 0 < ⟪z, n⟫}) ∪
      ({z : E | 0 < ⟪z, n⟫} \ {z | 0 < ⟪z, ν⟫}) := by
    ext z
    simp only [wedgeDiff, mem_ofPred_eq, mem_union, Set.mem_sdiff]
    tauto
  rw [h]
  exact ((o ν).diff (o n)).union ((o n).diff (o ν))

/-- The proportion of the balls on which two half-spaces differ tends to `0` if the normals
converge. -/
private theorem tendsto_coneFraction_wedgeDiff (hν : ν ≠ 0) {m : ℕ → E}
    (hm : Tendsto m atTop (𝓝 ν)) :
    Tendsto (fun k ↦ coneFraction μ x (wedgeDiff ν (m k))) atTop (𝓝 0) := by
  have hnull : μ {y | ⟪y - x, ν⟫ = 0} = 0 := by
    have h1 : {y | ⟪y - x, ν⟫ = 0} = (fun y ↦ y - x) ⁻¹' (LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) :
        Set E) := by
      ext y
      simp [real_inner_comm]
    rw [h1]
    simp only [sub_eq_add_neg]
    rw [measure_preimage_add_right]
    refine Measure.addHaar_submodule μ _ fun htop ↦ hν ?_
    have h2 : ν ∈ LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
    simpa using h2
  have h := tendsto_measure_of_ae_tendsto_indicator (μ := μ) (atTop : Filter ℕ)
    (A := (∅ : Set E)) (As := fun k ↦ closedBall x 1 ∩ {y | y - x ∈ wedgeDiff ν (m k)})
    (B := closedBall x 1) MeasurableSet.empty
    (fun k ↦ measurableSet_closedBall.inter
      ((measurableSet_wedgeDiff ν (m k)).preimage (measurable_id.sub_const x)))
    measurableSet_closedBall measure_closedBall_lt_top.ne (.of_forall fun k ↦ inter_subset_left) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
      have hy0 : ⟪y - x, ν⟫ ≠ 0 := hy
      have hc : Tendsto (fun k ↦ ⟪y - x, m k⟫) atTop (𝓝 ⟪y - x, ν⟫) :=
        ((continuous_const.inner continuous_id).tendsto ν).comp hm
      have hev : ∀ᶠ k in atTop, (0 < ⟪y - x, ν⟫ ↔ 0 < ⟪y - x, m k⟫) := by
        rcases lt_or_gt_of_ne hy0 with h0 | h0
        · filter_upwards [hc.eventually_lt_const h0] with k hk
          exact ⟨fun h ↦ absurd h h0.not_gt, fun h ↦ absurd h hk.not_gt⟩
        · filter_upwards [hc.eventually_const_lt h0] with k hk
          exact ⟨fun _ ↦ hk, fun _ ↦ h0⟩
      filter_upwards [hev] with k hk
      simp only [mem_empty_iff_false, iff_false]
      exact fun h ↦ h.2 hk)
  rw [measure_empty] at h
  simpa [coneFraction] using ENNReal.Tendsto.div_const h
    (.inr (measure_closedBall_pos μ x one_pos).ne')

/-- Comparison of step profiles with different normals. -/
private theorem setLAverage_stepProfile_sub_le (a b : G) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in closedBall x r, ‖stepProfile n a b (y - x) - stepProfile ν a b (y - x)‖ₑ ∂μ ≤
      ‖a - b‖ₑ * coneFraction μ x (wedgeDiff ν n) := by
  have hC : ∀ t : ℝ, 0 < t → ∀ z ∈ wedgeDiff ν n, t • z ∈ wedgeDiff ν n := fun t ht z hz ↦ by
    have h (m : E) : 0 < ⟪t • z, m⟫ ↔ 0 < ⟪z, m⟫ := by
      rw [real_inner_smul_left, mul_pos_iff_of_pos_left ht]
    simpa only [wedgeDiff, mem_ofPred_eq, h] using hz
  have hm : MeasurableSet {y | y - x ∈ wedgeDiff ν n} :=
    (measurableSet_wedgeDiff ν n).preimage (measurable_id.sub_const x)
  rw [← measure_closedBall_inter_cone hC hr, setLAverage_eq, ← mul_div_assoc]
  gcongr 1
  rw [← setLIntegral_const, inter_comm, ← Measure.restrict_restrict hm, ← lintegral_indicator hm]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y - x ∈ wedgeDiff ν n
  · rw [indicator_of_mem (show y ∈ {y | y - x ∈ wedgeDiff ν n} from hy)]
    unfold stepProfile
    split_ifs
    · simp
    · exact le_rfl
    · rw [← eNorm_neg, neg_sub]
    · simp
  · have hy' : (0 < ⟪y - x, ν⟫ ↔ 0 < ⟪y - x, n⟫) := not_not.1 hy
    have he : stepProfile n a b (y - x) = stepProfile ν a b (y - x) := by
      simp only [stepProfile, hy']
    rw [he, sub_self, eNorm_zero]
    exact zero_le

omit [BorelSpace E] in
/-- Comparison of step profiles with the same normal. -/
private theorem setLAverage_stepProfile_sub_le' (a b c d : G) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in closedBall x r, ‖stepProfile n a b (y - x) - stepProfile n c d (y - x)‖ₑ ∂μ ≤
      ‖a - c‖ₑ + ‖b - d‖ₑ := by
  refine le_trans ?_ (setLAverage_const_le (μ := μ) (x := x) (‖a - c‖ₑ + ‖b - d‖ₑ) hr)
  rw [setLAverage_eq, setLAverage_eq]
  gcongr 1
  refine lintegral_mono fun y ↦ ?_
  unfold stepProfile
  split_ifs
  · exact le_self_add
  · exact le_add_self

/-- `u` has a step profile at `x` (possibly with equal values) iff the mean oscillations around the
step profiles with parameters in dense sets are arbitrarily small. -/
theorem exists_stepProfile_iff [CompleteSpace G] (hu : AEStronglyMeasurable u μ) {D : Set G}
    (hD : Dense D) {A : Set (sphere (0 : E) 1)} (hA : Dense A) :
    (∃ (a b : G) (ν : E), ‖ν‖ = 1 ∧ HasProfile μ u x (stepProfile ν a b)) ↔
      ∀ k : ℕ, ∃ p ∈ D, ∃ q ∈ D, ∃ m ∈ A,
        meanOsc μ u x (stepProfile (m : E) p q) < (k + 1 : ℝ≥0∞)⁻¹ := by
  constructor
  · rintro ⟨a, b, ν, hν, h⟩ k
    have hk : (0 : ℝ≥0∞) < (k + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    set ε := (k + 1 : ℝ≥0∞)⁻¹
    have hε3 : 0 < ε / 3 := ENNReal.div_pos hk.ne' ENNReal.ofNat_ne_top
    obtain ⟨p, hp, hpD⟩ := EMetric.dense_iff.1 hD a _ hε3
    obtain ⟨q, hq, hqD⟩ := EMetric.dense_iff.1 hD b _ hε3
    have hν0 : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
    obtain ⟨m, hmA, hm⟩ := mem_closure_iff_seq_limit.1
      (hA (⟨ν, by simpa using hν⟩ : sphere (0 : E) 1))
    have hm' : Tendsto (fun j ↦ (m j : E)) atTop (𝓝 ν) :=
      (continuous_subtypeVal.tendsto _).comp hm
    have ht := ENNReal.Tendsto.const_mul (a := ‖a - b‖ₑ)
      (tendsto_coneFraction_wedgeDiff (μ := μ) (x := x) hν0 hm') (.inr eNorm_ne_top)
    rw [mul_zero] at ht
    obtain ⟨j, hj⟩ := (ht.eventually_lt_const hε3).exists
    refine ⟨p, hpD, q, hqD, m j, hmA j, ?_⟩
    have h1 := meanOsc_le_add (μ := μ) (u := u) (x := x) (stronglyMeasurable_stepProfile ν a b)
      (stronglyMeasurable_stepProfile (m j : E) a b)
      (S := ‖a - b‖ₑ * coneFraction μ x (wedgeDiff ν (m j))) fun r hr ↦ by
        refine le_trans (le_of_eq ?_) (setLAverage_stepProfile_sub_le a b hr)
        simp only [← eDist_eq_eNorm_sub, edist_comm]
    have h2 := meanOsc_le_add (μ := μ) (u := u) (x := x)
      (stronglyMeasurable_stepProfile (m j : E) a b) (stronglyMeasurable_stepProfile (m j : E) p q)
      (S := ‖a - p‖ₑ + ‖b - q‖ₑ) fun r hr ↦ setLAverage_stepProfile_sub_le' a b p q hr
    rw [hasProfile_iff_meanOsc.1 h, zero_add] at h1
    rw [mem_eball, edist_comm, eDist_eq_eNorm_sub] at hp hq
    refine h2.trans_lt (lt_of_lt_of_eq (ENNReal.add_lt_add (h1.trans_lt hj)
      (ENNReal.add_lt_add hp hq)) ?_)
    rw [← add_assoc, ENNReal.add_thirds]
  · intro h
    choose p hpD q hqD m hmA hm using h
    -- a convergent subsequence of the normals
    obtain ⟨ν, -, φ, hφ, hν⟩ := (isCompact_univ (X := sphere (0 : E) 1)).tendsto_subseq
      fun k ↦ mem_univ (m k)
    have hν1 : ‖(ν : E)‖ = 1 := by simp
    have hν0 : (ν : E) ≠ 0 := fun h0 ↦ by simp [h0] at hν1
    have hν' : Tendsto (fun k ↦ (m (φ k) : E)) atTop (𝓝 ν) :=
      (continuous_subtypeVal.tendsto _).comp hν
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hν' (1 / 2) (by norm_num))
    let ψ : ℕ → ℕ := fun k ↦ φ (k + N)
    have hψ : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
    have hδ : Tendsto (fun k ↦ ((ψ k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_nat_add_one.comp hψ
    -- a cone contained in all half-spaces
    let C : E → Set E := fun e ↦ {z | ‖z‖ / 2 < ⟪z, e⟫}
    have hCo (e : E) : IsOpen (C e) :=
      isOpen_lt (continuous_norm.div_const 2) (continuous_id.inner continuous_const)
    have hCc (e : E) (t : ℝ) (ht : 0 < t) (z : E) (hz : z ∈ C e) : t • z ∈ C e := by
      have hz' : ‖z‖ / 2 < ⟪z, e⟫ := hz
      change ‖t • z‖ / 2 < ⟪t • z, e⟫
      rw [norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_left, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hz' ht
    have hCn {e : E} (he : ‖e‖ = 1) : (C e).Nonempty := ⟨e, by
      change ‖e‖ / 2 < ⟪e, e⟫
      rw [real_inner_self_eq_norm_sq, he]
      norm_num⟩
    have hdiff (k : ℕ) (z : E) : |⟪z, (m (ψ k) : E)⟫ - ⟪z, (ν : E)⟫| ≤ ‖z‖ / 2 := by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := (hN (k + N) (Nat.le_add_left N k)).le
      rw [dist_eq_norm] at this
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    have hC1 (k : ℕ) (z : E) (hz : z ∈ C ν) :
        stepProfile (m (ψ k) : E) (p (ψ k)) (q (ψ k)) z = p (ψ k) := by
      have hz' : ‖z‖ / 2 < ⟪z, (ν : E)⟫ := hz
      exact ite_eq_left (by linarith [(abs_le.1 (hdiff k z)).1])
    have hC2 (k : ℕ) (z : E) (hz : z ∈ C (-ν)) :
        stepProfile (m (ψ k) : E) (p (ψ k)) (q (ψ k)) z = q (ψ k) := by
      have hz' : ‖z‖ / 2 < ⟪z, -(ν : E)⟫ := hz
      rw [inner_neg_right] at hz'
      exact ite_eq_right (not_lt.2 (by linarith [(abs_le.1 (hdiff k z)).2]))
    have hν1' : ‖-(ν : E)‖ = 1 := by rw [norm_neg, hν1]
    have hp : CauchySeq fun k ↦ p (ψ k) := cauchySeq_of_mul_edist_le
      (coneFraction_ne_zero (μ := μ) (x := x) (hCo ν) (hCn hν1) (hCc ν)) hδ fun j k ↦ by
        rw [eDist_eq_eNorm_sub]
        exact (eNorm_sub_mul_coneFraction_le_meanOsc hu (stronglyMeasurable_stepProfile _ _ _)
          (hCo ν) (hCc ν) (hC1 j) (hC1 k)).trans (add_le_add (hm _).le (hm _).le)
    have hq : CauchySeq fun k ↦ q (ψ k) := cauchySeq_of_mul_edist_le
      (coneFraction_ne_zero (μ := μ) (x := x) (hCo (-ν)) (hCn hν1') (hCc (-ν))) hδ fun j k ↦ by
        rw [eDist_eq_eNorm_sub]
        exact (eNorm_sub_mul_coneFraction_le_meanOsc hu (stronglyMeasurable_stepProfile _ _ _)
          (hCo (-ν)) (hCc (-ν)) (hC2 j) (hC2 k)).trans (add_le_add (hm _).le (hm _).le)
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hp
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hq
    refine ⟨a, b, ν, hν1, hasProfile_iff_meanOsc.2 (le_antisymm ?_ zero_le)⟩
    have hnorm {s : ℕ → G} {t : G} (hs : Tendsto s atTop (𝓝 t)) :
        Tendsto (fun k ↦ ‖s k - t‖ₑ) atTop (𝓝 0) := by
      have h3 := (continuous_eNorm.tendsto _).comp (hs.sub_const t)
      rw [sub_self, eNorm_zero] at h3
      exact h3
    have hw := ENNReal.Tendsto.const_mul (a := ‖a - b‖ₑ)
      (tendsto_coneFraction_wedgeDiff (μ := μ) (x := x) hν0
        (hν'.comp (tendsto_add_atTop_nat N))) (.inr eNorm_ne_top)
    have hlim := (hδ.add ((hnorm ha).add (hnorm hb))).add hw
    simp only [mul_zero, add_zero] at hlim
    refine ge_of_tendsto' hlim fun k ↦ ?_
    refine (meanOsc_le_add (stronglyMeasurable_stepProfile (m (ψ k) : E) a b)
      (stronglyMeasurable_stepProfile (ν : E) a b)
      fun r hr ↦ setLAverage_stepProfile_sub_le a b hr).trans (add_le_add ?_ le_rfl)
    refine (meanOsc_le_add (stronglyMeasurable_stepProfile (m (ψ k) : E) (p (ψ k)) (q (ψ k)))
      (stronglyMeasurable_stepProfile (m (ψ k) : E) a b)
      fun r hr ↦ setLAverage_stepProfile_sub_le' _ _ a b hr).trans (add_le_add (hm _).le le_rfl)

/-- **The jump set is a Borel set.** -/
theorem measurableSet_jumpSet [CompleteSpace G] [SecondCountableTopology G]
    (hu : AEStronglyMeasurable u μ) : MeasurableSet (jumpSet μ u) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense G
  obtain ⟨A, hAc, hA⟩ := exists_countable_dense (sphere (0 : E) 1)
  have h : jumpSet μ u = approxDiscontinuitySet μ u ∩ ⋂ k : ℕ, ⋃ p ∈ D, ⋃ q ∈ D, ⋃ m ∈ A,
      {x | meanOsc μ u x (stepProfile (m : E) p q) < (k + 1 : ℝ≥0∞)⁻¹} := by
    ext x
    have h1 := exists_stepProfile_iff (x := x) hu hD hA
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, ← h1]
    constructor
    · intro hx
      obtain ⟨a, b, ν, hν, hab, hp⟩ := id hx
      exact ⟨jumpSet_subset hu hx, a, b, ν, hν, hp⟩
    · rintro ⟨hx, a, b, ν, hν, hp⟩
      refine ⟨a, b, ν, hν, fun hab ↦ hx ⟨a, ?_⟩, hp⟩
      have he : stepProfile ν a b = fun _ ↦ a := funext fun z ↦ by simp [stepProfile, ← hab]
      rwa [he] at hp
  rw [h]
  exact (measurableSet_approxDiscontinuitySet hu).inter (.iInter fun k ↦ .biUnion hDc fun p _ ↦
    .biUnion hDc fun q _ ↦ .biUnion hAc fun m _ ↦
      measurableSet_lt (measurable_meanOsc hu (stronglyMeasurable_stepProfile _ _ _))
        measurable_const)

end PDEResLib

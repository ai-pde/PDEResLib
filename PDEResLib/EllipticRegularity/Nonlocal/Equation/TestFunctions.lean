import PDEResLib.EllipticRegularity.Nonlocal.Equation.WeakSolutions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.SmoothMultiplier

/-!
# Test functions built from local energy functions

Functions of local energy (`HasLocalEnergy`) are stable under truncation, and their products with
Lipschitz cutoffs are test functions for nonlocal equations.

## Main results

* `isNonlocalTest_of_tsupport`: a function with compact support in `Ω` whose energy is finite on
  compact subsets of `Ω` has finite energy on `ℝᵈ × ℝᵈ`.
* `HasLocalEnergy.max_sub`: the truncations `(u − k)₊` are of local energy.
* `HasLocalEnergy.isNonlocalTest_mul`: `η u` is a test function for `η` Lipschitz with compact
  support in `Ω`.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u φ η : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Finite energy from integrability of `|g(x) − g(y)|² |x − y|^{−d−2s}`. -/
theorem fracDiffENorm_lt_top_of_integrable {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    (h : Integrable (fun z : E × E ↦ (g z.1 - g z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume)) : fracDiffENorm volume univ 2 s g < ⊤ := by
  have hm : AEStronglyMeasurable (fracDiffQuot 2 s g)
      ((volume.restrict univ).prod (volume.restrict univ)) := hg.restrict.fracDiffQuot 2 s
  refine ((memLp_two_iff_integrable_sq hm).2 ?_).eLpNorm_lt_top
  simp only [fracDiffQuot_two_sq, Measure.restrict_univ]
  exact h

/-- **Extension by zero**: a function with compact support in `Ω` which is square integrable and
of finite energy on compact subsets of `Ω` has finite energy on the whole space. -/
theorem isNonlocalTest_of_tsupport (hs : 0 < s) (hΩ : IsOpen Ω)
    (hφm : AEStronglyMeasurable φ volume) (hcomp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (h2 : ∀ C ⊆ Ω, IsCompact C → MemLp φ 2 (volume.restrict C))
    (hen : ∀ C ⊆ Ω, IsCompact C → fracDiffENorm volume C 2 s φ < ⊤) : IsNonlocalTest s Ω φ := by
  have hL2 : MemLp φ 2 volume := by
    have h := h2 _ hsub hcomp
    rw [← memLp_indicator_iff_restrict hcomp.measurableSet.nullMeasurableSet] at h
    rwa [indicator_eq_self.2 (subset_tsupport φ)] at h
  refine ⟨hL2, fracDiffENorm_lt_top_of_integrable hφm ?_, hcomp, hsub⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hcomp.exists_cthickening_subset_open hΩ hsub
  have hC' : IsCompact (cthickening δ (tsupport φ)) := hcomp.cthickening
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs hcomp hδ
  have hfar : ∀ x ∈ tsupport φ, ∀ y ∉ cthickening δ (tsupport φ), δ ≤ ‖x - y‖ :=
    fun x hx y hy ↦ by
      by_contra h
      exact hy (mem_cthickening_of_dist_le y x δ _ hx (by rw [dist_comm, dist_eq_norm]; linarith))
  have hw : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
    simpa only [one_mul] using (integrableWeighted_const (d := d)
      (show 0 < 2 * s by positivity) 1).integrable
  have hF := (hL2.integrable_sq.mul_prod hw).const_mul M
  have hG : Integrable ((cthickening δ (tsupport φ) ×ˢ cthickening δ (tsupport φ)).indicator
      fun z : E × E ↦ (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff (hC'.measurableSet.prod hC'.measurableSet), IntegrableOn,
      ← Measure.prod_restrict]
    exact integrable_sq_sub_of_fracDiffENorm_lt_top (hen _ hδΩ hC')
  refine Integrable.mono' (hG.add (hF.add hF.swap)) ?_ (.of_forall fun z ↦ ?_)
  · have : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by fun_prop
    exact ((hφm.comp_fst.sub hφm.comp_snd).pow 2).mul this.aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  have hz0 {x : E} (hx : x ∉ tsupport φ) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have n1 : 0 ≤ M * (φ z.1 ^ 2 * (1 + ‖z.2‖) ^ (-((d : ℝ) + 2 * s))) := by positivity
  have n2 : 0 ≤ M * (φ z.2 ^ 2 * (1 + ‖z.1‖) ^ (-((d : ℝ) + 2 * s))) := by positivity
  by_cases hz : z.1 ∈ cthickening δ (tsupport φ) ∧ z.2 ∈ cthickening δ (tsupport φ)
  · rw [indicator_of_mem (mk_mem_prod hz.1 hz.2)]
    linarith
  rw [indicator_of_notMem (mt mem_prod.1 hz)]
  by_cases hz1 : z.1 ∈ tsupport φ
  · have hz2 : z.2 ∉ cthickening δ (tsupport φ) :=
      fun h ↦ hz ⟨self_subset_cthickening _ hz1, h⟩
    rw [hz0 fun h ↦ hz2 (self_subset_cthickening _ h)] at n2 ⊢
    have := mul_le_mul_of_nonneg_left (hM _ hz1 _ (hfar _ hz1 _ hz2)) (sq_nonneg (φ z.1))
    simp only [sub_zero]
    linarith
  by_cases hz2 : z.2 ∈ tsupport φ
  · have hz1' : z.1 ∉ cthickening δ (tsupport φ) :=
      fun h ↦ hz ⟨h, self_subset_cthickening _ hz2⟩
    have := mul_le_mul_of_nonneg_left (hM _ hz2 _ (hfar _ hz2 _ hz1')) (sq_nonneg (φ z.2))
    rw [hz0 hz1] at n1 ⊢
    rw [norm_sub_rev]
    simp only [zero_sub, neg_sq]
    linarith
  · simp [hz0 hz1, hz0 hz2]

/-- **Truncations** of local energy functions are of local energy. -/
theorem HasLocalEnergy.max_sub (hs : 0 < s) (hu : HasLocalEnergy s Ω u) (k : ℝ) :
    HasLocalEnergy s Ω fun x ↦ max (u x - k) 0 := by
  have hum := hu.weighted.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x ↦ max (u x - k) 0) volume :=
    (hum.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have hk : IntegrableWeighted (2 * s) fun x : E ↦ u x + -k :=
    hu.weighted.add (integrableWeighted_const (by positivity) (-k))
  refine ⟨hk.mono hm fun x ↦ ?_, fun C hC hC' ↦ ?_, fun C hC hC' ↦ ?_⟩
  · rw [← sub_eq_add_neg, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · have : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC'.measure_lt_top⟩
    refine ((hu.memLp C hC hC').sub (memLp_const k)).mono hm.restrict (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · refine (fracDiffENorm_le_mul_of_norm_sub_le (g := u) (C := 1)
      (hm.restrict.fracDiffQuot 2 s) fun x y ↦ ?_).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (hu.energy C hC hC'))
    rw [NNReal.coe_one, one_mul]
    simpa using abs_max_sub_max_le_abs (u x - k) (u y - k) 0

/-- **Cutoffs of local energy functions are test functions**. -/
theorem HasLocalEnergy.isNonlocalTest_mul (hs : 0 < s) (hs1 : s < 1) (hΩ : IsOpen Ω)
    (hu : HasLocalEnergy s Ω u) {L : ℝ≥0} (hη : LipschitzWith L η) (hcomp : HasCompactSupport η)
    (hsub : tsupport η ⊆ Ω) : IsNonlocalTest s Ω fun x ↦ η x * u x := by
  obtain ⟨B, hB⟩ := hη.continuous.bounded_above_of_compact_support hcomp
  have hum := hu.weighted.aestronglyMeasurable
  refine isNonlocalTest_of_tsupport hs hΩ (hη.continuous.aestronglyMeasurable.mul hum)
    hcomp.mul_right ((tsupport_mul_subset_left).trans hsub) (fun C hC hC' ↦ ?_) fun C hC hC' ↦ ?_
  · refine (hu.memLp C hC hC').of_le_mul (c := B)
      (hη.continuous.aestronglyMeasurable.mul hum).restrict (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  · exact fracDiffENorm_bilin_lt_top_of_lipschitzOnWith (ContinuousLinearMap.mul ℝ ℝ)
      one_le_two ENNReal.ofNat_ne_top hs hs1 hC'.measurableSet.nullMeasurableSet (M := B.toNNReal)
      hη.lipschitzOnWith (fun x _ ↦ (hB x).trans (Real.le_coe_toNNReal B)) hum.restrict
      (hu.energy C hC hC') (hu.memLp C hC hC').eLpNorm_lt_top

end EllipticRegularity

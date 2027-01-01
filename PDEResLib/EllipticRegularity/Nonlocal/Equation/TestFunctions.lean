import PDEResLib.EllipticRegularity.Nonlocal.Equation.WeakSolutions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.SmoothMultiplier

/-!
# Test functions built from local energy functions

Functions of local energy (`HasLocalEnergy`) are stable under compositions with Lipschitz
functions, in particular under truncation, and their products with Lipschitz cutoffs are test
functions for nonlocal equations.

## Main results

* `isNonlocalTest_of_tsupport`: a function with compact support in `Ω` whose energy is finite on
  compact subsets of `Ω` has finite energy on `ℝᵈ × ℝᵈ`.
* `HasLocalEnergy.lipschitz_comp`: compositions with functions of Lipschitz constant one are of
  local energy.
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

/-- Finite energy on a set from integrability of `|g(x) − g(y)|² |x − y|^{−d−2s}`. -/
theorem fracDiffENorm_lt_top_of_integrableOn {S : Set E} {g : E → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict S))
    (h : Integrable (fun z : E × E ↦ (g z.1 - g z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict S).prod (volume.restrict S))) : fracDiffENorm volume S 2 s g < ⊤ := by
  refine ((memLp_two_iff_integrable_sq (hg.fracDiffQuot 2 s)).2 ?_).eLpNorm_lt_top
  simpa only [fracDiffQuot_two_sq] using h

/-- Finite energy from integrability of `|g(x) − g(y)|² |x − y|^{−d−2s}`. -/
theorem fracDiffENorm_lt_top_of_integrable {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    (h : Integrable (fun z : E × E ↦ (g z.1 - g z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume)) : fracDiffENorm volume univ 2 s g < ⊤ :=
  fracDiffENorm_lt_top_of_integrableOn hg.restrict (by simpa only [Measure.restrict_univ] using h)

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
  obtain ⟨C', hC', hCC', hC'Ω⟩ := exists_compact_between hcomp hΩ hsub
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight_of_subset_interior (d := d) hs hcomp hCC'
  have hF := (hL2.integrable_sq.mul_prod (integrable_weight (d := d) hs)).const_mul M
  refine ((integrable_indicator_sq_sub hC' (hen _ hC'Ω hC')).add (hF.add hF.swap)).mono' ?_
    (.of_forall fun z ↦ ?_)
  · have : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by fun_prop
    exact ((hφm.comp_fst.sub hφm.comp_snd).pow 2).mul this.aestronglyMeasurable
  have far (x y : E) (hy : y ∉ C') : (φ x - φ y) ^ 2 * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤
      M * (φ x ^ 2 * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (interior_subset (hCC' h)), sub_zero]
    by_cases hx : x ∈ tsupport φ
    · exact (mul_le_mul_of_nonneg_left (hM _ hx _ hy) (sq_nonneg _)).trans_eq (by ring)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have n (x y : E) : 0 ≤ M * (φ x ^ 2 * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by positivity
  have n1 : 0 ≤ (C' ×ˢ C').indicator (fun z : E × E ↦
      (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) z :=
    indicator_nonneg (fun _ _ ↦ by positivity) z
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases hz2 : z.2 ∈ C'
  · by_cases hz1 : z.1 ∈ C'
    · rw [indicator_of_mem (mk_mem_prod hz1 hz2)]
      linarith [n z.1 z.2, n z.2 z.1]
    · have := far z.2 z.1 hz1
      rw [norm_sub_rev, ← neg_sub (φ z.1), neg_sq] at this
      linarith [n z.1 z.2]
  · linarith [far z.1 z.2 hz2, n z.2 z.1]

/-- Compositions `F ∘ u` with functions `F` of Lipschitz constant one are of local energy. -/
theorem HasLocalEnergy.lipschitz_comp (hs : 0 < s) (hu : HasLocalEnergy s Ω u) {F : ℝ → ℝ}
    (hF : LipschitzWith 1 F) : HasLocalEnergy s Ω fun x ↦ F (u x) := by
  have hm : AEStronglyMeasurable (fun x ↦ F (u x)) volume :=
    hF.continuous.comp_aestronglyMeasurable hu.weighted.aestronglyMeasurable
  have hle (x : E) : |F (u x)| ≤ |(|u x| + |F 0|)| := by
    have h := hF.norm_sub_le (u x) 0
    rw [NNReal.coe_one, one_mul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    linarith [abs_sub_abs_le_abs_sub (F (u x)) (F 0), le_abs_self (|u x| + |F 0|)]
  refine ⟨(hu.weighted.abs.add (integrableWeighted_const (by positivity) _)).mono hm hle,
    fun C hC hC' ↦ ?_, fun C hC hC' ↦ (fracDiffENorm_le_mul_of_norm_sub_le
      (hm.restrict.fracDiffQuot 2 s) fun x y ↦ hF.norm_sub_le (u x) (u y)).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (hu.energy C hC hC'))⟩
  have : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.2 hC'.measure_lt_top.ne
  exact ((hu.memLp C hC hC').norm.add (memLp_const |F 0|)).mono hm.restrict (.of_forall hle)

/-- **Truncations** of local energy functions are of local energy. -/
theorem HasLocalEnergy.max_sub (hs : 0 < s) (hu : HasLocalEnergy s Ω u) (k : ℝ) :
    HasLocalEnergy s Ω fun x ↦ max (u x - k) 0 :=
  hu.lipschitz_comp hs ((IsometryEquiv.subRight k).isometry.lipschitzWith.max_const 0)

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

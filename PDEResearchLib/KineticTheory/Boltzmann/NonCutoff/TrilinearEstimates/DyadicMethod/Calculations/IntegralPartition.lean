import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Littlewood–Paley cutoffs under an integral

Products of finitely many inhomogeneous cutoffs are uniformly bounded and
eventually equal to one at each point. Thus rectangular block partial sums
can be used under an integrable density on a product space.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace Besov.Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure X} (χ : Besov.Cutoff V)

omit [MeasurableSpace V] [BorelSpace V] in
/-- There is a uniform bound on the rescaled low cutoffs. -/
theorem exists_norm_low_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ n v, ‖χ.low n v‖ ≤ C := by
  let φ := χ.lowSchwartz 0
  refine ⟨SchwartzMap.seminorm ℝ 0 0 φ, by positivity, fun n v => ?_⟩
  simpa [φ, low, Complex.norm_real] using
    SchwartzMap.norm_le_seminorm ℝ φ (((2 : ℝ) ^ n)⁻¹ • v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The low cutoff at a fixed point is eventually one. -/
theorem eventually_low_eq_one (v : V) : ∀ᶠ n in atTop, χ.low n v = 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖v‖ (one_lt_two (α := ℝ))
  exact eventually_atTop.2 ⟨n, fun j h => χ.low_eq_one
    (hn.le.trans (pow_le_pow_right₀ one_le_two h))⟩

/-- A fixed block evaluated along a measurable slot is a bounded integrable
multiplier on any Bochner integrable function. -/
theorem integrable_block_smul {z : X → V} (hz : Measurable z) {F : X → E}
    (hF : Integrable F μ) (n : ℕ) :
    Integrable (fun x => χ.block n (z x) • F x) μ := by
  refine hF.bdd_smul (SchwartzMap.seminorm ℝ 0 0 (χ.blockSchwartz n))
    (((χ.contDiff_block n).continuous.measurable.comp hz).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simpa [Complex.norm_real] using SchwartzMap.norm_le_seminorm ℝ (χ.blockSchwartz n) (z x)

/-- Finite products of rescaled low cutoffs can be removed in an integral by
dominated convergence. The same index on all factors gives rectangular truncations. -/
theorem tendsto_integral_prod_low_smul {ι : Type*} [Fintype ι] {z : ι → X → V}
    (hz : ∀ i, Measurable (z i)) {F : X → E} (hF : Integrable F μ) :
    Tendsto (fun n => ∫ x, (∏ i, χ.low n (z i x)) • F x ∂μ) atTop
      (𝓝 (∫ x, F x ∂μ)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := χ.exists_norm_low_le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C ^ Fintype.card ι * ‖F x‖) ?_ ?_ (hF.norm.const_mul _) ?_
  · refine Eventually.of_forall (fun n => ?_)
    exact (Finset.measurable_prod _ fun i _ =>
      (χ.contDiff_low n).continuous.measurable.comp (hz i)).aestronglyMeasurable.smul
        hF.aestronglyMeasurable
  · refine Eventually.of_forall (fun n => ae_of_all _ fun x => ?_)
    rw [norm_smul, norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ∏ _ : ι, C := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => hbound n (z i x))
      _ = _ := Finset.prod_const C
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_all.2
      (fun i : ι => χ.eventually_low_eq_one (z i x))] with n hn
    simp [hn]

end Besov.Cutoff

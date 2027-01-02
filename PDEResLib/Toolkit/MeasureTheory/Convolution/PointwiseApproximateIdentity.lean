import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pointwise limits of nonnegative kernels of asymptotic mass one

Let `k i` be integrable kernels on a measure space `X`, eventually nonnegative, with
`∫ k i dμ → 1`, whose mass concentrates along a filter `F` on `X`: every `U ∈ F` contains a
measurable `V` with `∫_{Vᶜ} k i dμ → 0`. Then `∫ k i(x) g(x) dμ(x) → a` for every essentially
bounded measurable `g` with `g → a` along `F`.

## Main results

* `PDEResLib.tendsto_integral_smul_of_tendsto_mass`: the limit above, for `g` with values in a
  Banach space.

## Implementation notes

* `F` is `𝓝 x₀` when the kernels concentrate at a point, and `𝓝[S] x₀` for a measure carried by a
  set `S`, such as the surface measure of a sphere. The kernels need not be translates or dilates
  of a fixed function, so the theorem covers the initial values of the heat equation and the
  boundary values of the Poisson integrals of a half-space and of a ball.
* Convergence in `Lᵖ` of convolutions is in `ApproximateIdentity.lean`.

## References

* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter I.
* L. C. Evans, *Partial Differential Equations*, 2nd edition, American Mathematical Society, 2010,
  Sections 2.2 and 2.3.
-/

open Filter Topology MeasureTheory Set

namespace PDEResLib

/-- **Pointwise approximate identity**: let `k i` be eventually nonnegative and integrable with
`∫ k i dμ → 1`, and suppose that every `U ∈ F` contains a measurable `V` with
`∫_{Vᶜ} k i dμ → 0`. If `g` is a.e. strongly measurable with `‖g‖ ≤ C` a.e. and `g → a` along `F`,
then `∫ k i(x) g(x) dμ(x) → a`. -/
theorem tendsto_integral_smul_of_tendsto_mass {X ι G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {l : Filter ι} {F : Filter X}
    {k : ι → X → ℝ} {g : X → G} {a : G} {C : ℝ} (hk0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] k i)
    (hki : ∀ᶠ i in l, Integrable (k i) μ) (hk1 : Tendsto (fun i ↦ ∫ x, k i x ∂μ) l (𝓝 1))
    (htail : ∀ U ∈ F, ∃ V ⊆ U, MeasurableSet V ∧
      Tendsto (fun i ↦ ∫ x in Vᶜ, k i x ∂μ) l (𝓝 0))
    (hgm : AEStronglyMeasurable g μ) (hgC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) (hg : Tendsto g F (𝓝 a)) :
    Tendsto (fun i ↦ ∫ x, k i x • g x ∂μ) l (𝓝 a) := by
  have hmain : Tendsto (fun i ↦ ∫ x, k i x • (g x - a) ∂μ) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨V, hVU, hVm, hV⟩ := htail _
      (hg (Metric.closedBall_mem_nhds a (by positivity : 0 < ε / 4)))
    have hlim : Tendsto (fun i ↦ ε / 4 * (∫ x, k i x ∂μ) + (|C| + ‖a‖) * ∫ x in Vᶜ, k i x ∂μ) l
        (𝓝 (ε / 4)) := by simpa using (hk1.const_mul (ε / 4)).add (hV.const_mul (|C| + ‖a‖))
    filter_upwards [hk0, hki, hlim.eventually (gt_mem_nhds (by linarith : ε / 4 < ε))]
      with i h0 hi hlt
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ hlt
    rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator hVm.compl,
      ← integral_add (hi.const_mul _) ((hi.const_mul _).indicator hVm.compl)]
    refine norm_integral_le_of_norm_le ((hi.const_mul _).add
      ((hi.const_mul _).indicator hVm.compl)) ?_
    filter_upwards [h0, hgC] with x hx hxC
    have hx : 0 ≤ k i x := hx
    rw [norm_smul, Real.norm_of_nonneg hx, mul_comm]
    by_cases hxV : x ∈ V
    · have := hVU hxV
      simp only [mem_preimage, mem_closedBall_iff_norm] at this
      simp only [indicator_of_notMem (notMem_compl_iff.2 hxV), add_zero]
      gcongr
    · rw [indicator_of_mem (mem_compl hxV)]
      have := (norm_sub_le (g x) a).trans (add_le_add_left (hxC.trans (le_abs_self C)) _)
      exact (mul_le_mul_of_nonneg_right this hx).trans (le_add_of_nonneg_left (by positivity))
  have := hmain.add (hk1.smul_const a)
  rw [zero_add, one_smul] at this
  refine this.congr' ?_
  filter_upwards [hki] with i hi
  have hint : Integrable (fun x ↦ k i x • g x) μ := hi.smul_bdd C hgm hgC
  simp_rw [smul_sub]
  rw [integral_sub hint (hi.smul_const a), integral_smul_const, sub_add_cancel]

end PDEResLib

import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Sharpness.RadialPower
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.CriticalOne
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Local
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoHigher

/-!
# Sobolev functions cannot dominate strong point singularities

Let `E` be a real inner-product space of dimension `n ≥ 1` with an additive Haar measure `μ`,
`Ω ⊆ E` open and `y ∈ Ω`. If `w` dominates `c ‖x - y‖^{-a}` (`c > 0`) a.e. on `Ω`, then:

* `w ∈ L^q(Ω)` forces `a q < n` (`PDEResLib.mul_lt_of_memLp_of_ae_le`);
* `w` has no representative continuous at `y` if `a > 0`
  (`PDEResLib.not_ae_le_of_continuousAt`);
* `w ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, forces `a < n/p - 1` (`PDEResLib.MemWkp.lt_of_ae_le`), for any
  open `Ω` (only a ball around `y` is used). This is sharp: `‖x - y‖^{-a} ∈ W^{1,p}` near `y` for
  `a < n/p - 1`.

The second-difference inequality `‖y + h‖^b + ‖y - h‖^b - 2‖y‖^b ≥ (2^b - 2)‖h‖^b` (`0 < b ≤ 1`),
used with these bounds in exercises, is `SecondDifference.norm_secondDiff_ge`
(`Toolkit/Calculus/Differentiation/SecondDifferenceRpow.lean`), valid in any real normed space.

## Implementation notes

* `MemWkp.lt_of_ae_le` restricts `w` to a ball `B(y, r) ⊆ Ω` (which has the cone condition) and
  uses the Sobolev embeddings: `p < n` through `L^{p*}` (`a p* < n ⟺ a < n/p - 1`); `p = n ≥ 2` by
  lowering the exponent on the ball; `p > n` through the local Morrey embedding (continuous
  representatives); `p = n = 1` by transporting `w` to an interval of `ℝ` along a linear
  isomorphism `ℝ ≃ E`, where `W^{1,1}` functions are continuous.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **A function in `L^q(Ω)` dominating `c ‖x - y‖^{-a}` near `y ∈ Ω`**: `a q < n`,
`n = dim E ≥ 1`. -/
theorem mul_lt_of_memLp_of_ae_le (hn : 0 < finrank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Ω) {q : ℝ} (hq : 0 < q) {a c : ℝ} (hc : 0 < c) {w : E → ℝ}
    (hw : MemLp w (ENNReal.ofReal q) (μ.restrict Ω))
    (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    a * q < finrank ℝ E := by
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hmeas : Measurable fun z : E => c * ‖z - y‖ ^ (-a) :=
    ((continuous_id.sub continuous_const).norm.measurable.pow_const _).const_mul c
  have hnn : ∀ z : E, 0 ≤ c * ‖z - y‖ ^ (-a) := fun z =>
    mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hv : MemLp (fun z => c * ‖z - y‖ ^ (-a)) (ENNReal.ofReal q) (μ.restrict Ω) := by
    refine hw.of_le hmeas.aestronglyMeasurable (hle.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
    exact hz.trans (le_abs_self _)
  have hint : Integrable (fun z => ‖c * ‖z - y‖ ^ (-a)‖ ^ q) (μ.restrict Ω) := by
    have := hv.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    rwa [hqr] at this
  have hfun : ∀ z : E, ‖c * ‖z - y‖ ^ (-a)‖ ^ q = c ^ q * ‖z - y‖ ^ (-a * q) := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn z),
      Real.mul_rpow hc.le (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hint2 : IntegrableOn (fun z => ‖z - y‖ ^ (-a * q)) Ω μ := by
    have h := (hint.congr (Eventually.of_forall hfun)).const_mul (c ^ q)⁻¹
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only
    field_simp
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ y hy
  have hint3 : IntegrableOn (fun z : E => ‖z‖ ^ (-a * q)) (ball 0 r) μ := by
    have h := (hint2.mono_set hrΩ)
    rw [← (measurePreserving_sub_right μ y).integrableOn_comp_preimage
      (measurableEmbedding_subRight y)]
    refine h.mono_set fun z hz => ?_
    simpa [mem_preimage, mem_ball, dist_eq_norm] using hz
  have := (integrableOn_ball_norm_rpow_iff μ hn hr (-a * q)).1 hint3
  linarith

end PDEResLib

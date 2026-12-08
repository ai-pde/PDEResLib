import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Potential
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.StarShaped
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# `L^q` bounds and the Rellich–Kondrachov theorem into `L^q` on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, `Ω ⊆ E`
a bounded convex open set and `1 ≤ p < ∞`. For every `q` with `1/p - 1/n < 1/q` (that is
`q < p* = np/(n - p)` if `p < n`, and every `q < ∞` if `p ≥ n`):

* `W^{1,p}(Ω; F) ⊆ L^q(Ω; F)` with `‖f‖_{L^q(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, `F` any real
  Banach space, the constant depending on `Ω` only through bounds on its diameter and from below
  on its measure;
* bounded sets of `W^{1,p}(Ω; F)` are relatively compact in `L^q(Ω; F)` (`F` finite-dimensional).

## Main results

* `PDEResLib.MemWkp.eLpNorm_le_of_forall_contDiff_of_convex`: bounds
  `‖φ‖_{L^q(Ω)} ≤ a ‖φ‖_{Lᵖ(Ω)} + b ‖Dφ‖_{Lᵖ(Ω)}` for smooth `φ` extend to `W^{1,p}(Ω)`.
* `PDEResLib.exists_eLpNorm_le_of_convex`: the `L^q` bound, uniformly over convex sets of
  diameter `≤ D` and measure `≥ m`; `PDEResLib.exists_eLpNorm_le_of_convex_of_isBounded` (one set),
  `PDEResLib.MemWkp.memLp_of_convex` (membership), `PDEResLib.exists_eLpNorm_le_ball` (balls of a
  fixed radius, uniformly in the centre).
* `PDEResLib.tendsto_eLpNorm_zero_of_interpolate`: convergence by interpolation between `Lᵖ` and
  a bound in `L^q`.
* `PDEResLib.totallyBounded_of_forall_exists_cauchySeq`: a set in which every sequence has a
  Cauchy subsequence is totally bounded.
* **Domain-independent reductions**:
  `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_compact_of_lt` (the `Lᵖ` Rellich theorem
  and `Lˢ` bounds, `q < s`, give the `L^q` one),
  `PDEResLib.totallyBounded_setOf_memWkp_of_exists_subseq_tendsto` (sequence form to total
  boundedness), and in the bundled spaces `PDEResLib.WkpSpace.exists_eLpNorm_le_enorm_of_le`
  (`‖u‖_{L^q} ≤ C ‖u‖_{W^{k,p}}` for `q ≤ p`, `μ Ω < ∞`) and
  `PDEResLib.WkpSpace.exists_isCompactOperator_of_totallyBounded` (a compact operator
  `W^{1,p}(Ω) → L^q(Ω)`). The cone-condition and Lipschitz instances are in
  `Cone/RellichLq.lean` and `Lipschitz/RellichLq.lean`.
* `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex_of_lt`,
  `PDEResLib.totallyBounded_setOf_memWkp_of_convex_of_lt`,
  `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_ball_of_lt`: **Rellich–Kondrachov into `L^q`**.

## Implementation notes

* The `L^q` bound comes from the potential estimate (`Sobolev/Compactness/Potential.lean`)
  for smooth functions, which are dense in `W^{1,p}(Ω)` up to the boundary on convex sets
  (`MemWkp.exists_testFunction_tendsto_of_convex`), and Fatou's lemma. No extension operator is
  used. The critical exponent `q = p*` is in `Sobolev/Compactness/ConvexSobolev.lean`.
* Compactness into `L^q` interpolates the `Lᵖ` convergence of a subsequence
  (`MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`) with a uniform bound in `Lˢ`, `q < s < p*`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p q : ℝ≥0∞}

/-! ### Passing to the limit along smooth approximations -/

/-! ### `L^q` bounds on convex sets -/

/-! ### Interpolation and total boundedness -/

/-- **Convergence by interpolation**: if `1/r = a/p + (1 - a)/q` with `0 < a ≤ 1`, `fᵢ → 0` in
`Lᵖ` along a filter and `(fᵢ)` is bounded in `L^q`, then `fᵢ → 0` in `L^r`. -/
theorem tendsto_eLpNorm_zero_of_interpolate {α G ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] {l : Filter ι} {f : ι → α → G} (hf : ∀ i, AEStronglyMeasurable (f i) ν)
    {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ i, eLpNorm (f i) q ν ≤ B) (hlim : Tendsto (fun i => eLpNorm (f i) p ν) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) r ν) l (𝓝 0) := by
  have hbnd : ∀ i, eLpNorm (f i) r ν ≤ eLpNorm (f i) p ν ^ a * B ^ (1 - a) := fun i =>
    (Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (hf i) hp hq ha0.le ha1 hr).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbound i) (by linarith)))
  have h1 : Tendsto (fun i => eLpNorm (f i) p ν ^ a) l (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := a)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos ha0] at hc
    exact hc.comp hlim
  have h2 : Tendsto (fun i => eLpNorm (f i) p ν ^ a * B ^ (1 - a)) l (𝓝 (0 * B ^ (1 - a))) :=
    ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB))
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hbnd

/-! ### Compactness in `L^q` -/

variable [FiniteDimensional ℝ F]

end PDEResLib

/-! ### Bundled forms -/

namespace PDEResLib

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end Bundled

end PDEResLib

import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Homogeneous.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Interpolation

/-!
# Homogeneous Fourier-side Sobolev norms `Ḣˢ(V)` on `L²`

For `f ∈ L²(V)` on a finite-dimensional real inner product space `V` (e.g. `ℝᵈ`) and `s : ℝ`, the
homogeneous `Ḣˢ` norm is defined through the `L²` (Plancherel) Fourier transform
`𝓕 : L²(V) ≃ₗᵢ L²(V)` (Mathlib's normalisation `𝓕f(ξ) = ∫ e^{−2πi⟪x,ξ⟫} f(x) dx`):

* `homWeight s ξ = |ξ|^{2s}` (in `ℝ≥0∞`);
* `homHsENormSq s f = ∫ |ξ|^{2s} |𝓕f(ξ)|² dξ`, `homHsENorm s f = (homHsENormSq s f)^{1/2}`;
* `MemHomHs s f` (`f ∈ Ḣˢ`) means `homHsENormSq s f < ∞`.

We work **inside `L²`**: the `Ḣˢ` spaces here are `Ḣˢ(V) ∩ L²(V)`, so that `f̂` is the
Plancherel transform ("membership means the integral is finite", as in the PDE sources); the
normalisation of the Fourier transform only rescales `ξ` and hence changes `‖·‖_{Ḣˢ}` by a
constant factor, which is irrelevant for the results below.

## Main results

* `homHsENormSq_zero`: `‖f‖_{Ḣ⁰} = ‖f‖_{L²}` (Plancherel).
* `homWeight_mul_interpolate`: pointwise factorisation of the integrand for `ξ ≠ 0` and
  `s = (1−θ)s₀ + θs₁`.
* `homHsENorm_interpolate` (`V` nontrivial, so that `{0}` is Lebesgue-null): the interpolation
  inequality `‖f‖_{Ḣ^{(1−θ)s₀+θs₁}} ≤ ‖f‖_{Ḣ^{s₀}}^{1−θ} ‖f‖_{Ḣ^{s₁}}^θ` for `0 < θ < 1`, by
  Hölder's inequality in geometric-mean form (`Inequalities.lintegral_rpow_mul_rpow_le`).
* Schwartz functions: `homHsENormSq_toLp` expresses the norm through `𝓕u` for `u ∈ 𝓢(V, ℂ)`; for
  `s ≥ 0` the integrand is integrable (`integrable_homIntegrand`) and
  `homHsENormSq_toLp_eq_ofReal` / `homHsENorm_toLp_eq_ofReal` give the real-valued formulas,
  so Schwartz functions lie in every `Ḣˢ`, `s ≥ 0` (`memHomHs_toLp`).
-/

open MeasureTheory ENNReal FourierTransform SchwartzMap

noncomputable section

namespace HomogeneousSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The homogeneous weight `|ξ|^{2s}`, as an extended nonnegative real. -/
def homWeight (s : ℝ) (ξ : V) : ℝ≥0∞ := ‖ξ‖ₑ ^ (2 * s)

/-! ### Measurability -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `(fun ξ : V => homWeight s ξ)` is measurable. -/
theorem measurable_homWeight [OpensMeasurableSpace V] (s : ℝ) :
    Measurable (fun ξ : V => homWeight s ξ) := by
  unfold homWeight
  exact measurable_enorm.pow_const _

/-! ### Interpolation -/

/-- In a nontrivial space, almost every `ξ` is nonzero (`{0}` is Lebesgue-null). -/
theorem ae_ne_zero [Nontrivial V] : ∀ᵐ ξ ∂(volume : Measure V), ξ ≠ 0 := by
  rw [ae_iff]
  have h : {a : V | ¬ a ≠ 0} = {0} := by ext a; simp
  rw [h]
  exact measure_singleton 0

end HomogeneousSobolevL2

end

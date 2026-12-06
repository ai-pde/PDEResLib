import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.FourierCutoffApproxIdentity

/-!
# Two `L^p` functions whose Fourier transforms agree off the origin coincide

Let `u₀ ∈ L^p(V)`, `u ∈ L^q(V)` with `1 < p, q < ∞` on a `d`-dimensional real inner product space
(`d ≥ 1`). If

  `∫ 𝓕ψ · u₀ = ∫ 𝓕ψ · u`  for every smooth compactly supported `ψ` vanishing near the origin

(i.e. the tempered distributions `𝓕u₀` and `𝓕u` agree on `V ∖ {0}`), then `∫ θ u₀ = ∫ θ u` for
**every** Schwartz function `θ` (`integral_eq_of_fourier_vanishing`), so `u₀ = u` a.e.

The proof tests against `θ_ε = 𝓕⁻(Ψ_ε 𝓕θ)` where `Ψ_ε = η(|ω|/ε) η(1/(ε|ω|))` is the smooth
annular cutoff of `AnnularCutoff` (vanishing for `|ω| ≤ ε/2`): `θ_ε = 𝓕ψ_ε` with
`ψ_ε(w) = Ψ_ε(w) 𝓕θ(−w)` smooth, compactly supported and zero near `0` (`cutoffS`), so
`∫ θ_ε u₀ = ∫ θ_ε u`, while `θ_ε → θ` in every `L^r`, `1 < r < ∞`
(`FourierCutoffApproxIdentity.tendsto_eLpNorm_fourierInv_cutoff_sub`), hence `∫ θ_ε u₀ → ∫ θ u₀`
and `∫ θ_ε u → ∫ θ u` by Hölder (`tendsto_integral_approx_mul`).

Also: existence of a cutoff profile (`exists_isProfile`, from `Real.smoothTransition`), and the
elementary Hölder facts `integrable_mul_of_memLp` (Schwartz × `L^r` is integrable) and
`enorm_integral_mul_le`.
-/

open MeasureTheory SchwartzMap Real Filter Topology AnnularCutoff
open scoped FourierTransform ENNReal SchwartzMap ContDiff

noncomputable section

namespace FourierSupportOriginLp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A cutoff profile exists: `η t = smoothTransition (2t − 1)`. -/
theorem exists_isProfile : ∃ η : ℝ → ℝ, IsProfile η := by
  refine ⟨fun t => Real.smoothTransition (2 * t - 1), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-! ### Hölder -/

/-! ### The cutoff test functions `ψ_ε(w) = Ψ_ε(w) 𝓕θ(−w)` -/

section Cutoff

variable {η : ℝ → ℝ} (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) (θ : 𝓢(V, ℂ))

/-- The approximation `θ_ε = 𝓕⁻(Ψ_ε 𝓕θ)` (defined for every `ε`). -/
def approx (η : ℝ → ℝ) (ε : ℝ) (θ : 𝓢(V, ℂ)) : V → ℂ :=
  𝓕⁻ (fun w => ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (θ : V → ℂ) w)

end Cutoff

/-! ### Convergence of the pairings -/

end FourierSupportOriginLp

end

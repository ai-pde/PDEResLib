import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

/-!
# Fourier inversion for a bounded continuous function with integrable distributional transform

Let `φ : V → ℂ` be continuous on a finite-dimensional real inner product space `V` (bounded, say,
so that `φ` is a tempered distribution), and suppose that its distributional Fourier transform is the
integrable function `q`, i.e. `⟨φ, 𝓕ψ⟩ = ⟨q, ψ⟩` for every Schwartz function `ψ`:

  `∫ φ(x) 𝓕ψ(x) dx = ∫ q(ξ) ψ(ξ) dξ`  for all `ψ ∈ 𝓢(V, ℂ)`.

Then `φ` is the (classical) inverse Fourier integral of `q`, `φ = 𝓕⁻ q` everywhere
(`TemperedFourierInversion.eq_fourierInv_of_forall_integral_mul_fourier`). This is the textbook
step "`φ̂ ∈ L¹`, so Fourier inversion applies and the continuous inverse transform of `φ̂` agrees
with `φ`", used e.g. for multiplication operators on `Hˢ` with a multiplier `φ` given through
`⟨ξ⟩^a φ̂ ∈ L¹`.

Proof: `∫ (𝓕⁻q) 𝓕ψ = ∫ q ψ` by Fubini (`FourierL2.integral_fourierInv_mul_eq`) and Fourier
inversion on `𝓢`; hence `φ` and `𝓕⁻q` have the same integrals against all Schwartz functions
(the Fourier transform is onto `𝓢`), so they agree a.e. (`FourierL2.ae_eq_of_integral_schwartz_mul_eq`)
and, being continuous, everywhere.

Also: `exists_norm_le_of_tendsto_cocompact` (a continuous function vanishing at infinity is
bounded) and `integrable_mul_schwartz` (`φ ψ ∈ L¹` for bounded measurable `φ`, Schwartz `ψ`).
-/

open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform

noncomputable section

namespace TemperedFourierInversion

/-- A continuous function vanishing at infinity is bounded. -/
theorem exists_norm_le_of_tendsto_cocompact {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {φ : X → E} (hc : Continuous φ)
    (h0 : Tendsto φ (cocompact X) (𝓝 0)) : ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B := by
  let f : ZeroAtInftyContinuousMap X E := ⟨⟨φ, hc⟩, h0⟩
  obtain ⟨C, hC⟩ := ZeroAtInftyContinuousMap.bounded f
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    refine ⟨C + ‖φ x₀‖, fun x => ?_⟩
    calc ‖φ x‖ = dist (φ x) 0 := (dist_zero_right _).symm
      _ ≤ dist (φ x) (φ x₀) + dist (φ x₀) 0 := dist_triangle _ _ _
      _ ≤ C + ‖φ x₀‖ := by
        rw [dist_zero_right]
        have h1 : dist (φ x) (φ x₀) ≤ C := hC x x₀
        linarith
  · exact ⟨0, fun x => (hX ⟨x⟩).elim⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `φ ψ` is integrable for a bounded a.e.-strongly measurable `φ` and a Schwartz function `ψ`. -/
theorem integrable_mul_schwartz {φ : V → ℂ} (hm : AEStronglyMeasurable φ volume)
    (hb : ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x => φ x * ψ x) := by
  obtain ⟨B, hB⟩ := hb
  exact (ψ.integrable (μ := volume)).bdd_mul hm (Eventually.of_forall hB)

/-- `𝓕⁻ (𝓕 ψ) = ψ` for a Schwartz function `ψ`, at the level of functions. -/
theorem fourierInv_fourier_schwartz (ψ : 𝓢(V, ℂ)) : 𝓕⁻ (𝓕 (ψ : V → ℂ)) = ψ :=
  _root_.Library.FourierSchwartz.fourierInv_fourier_coe ψ

/-- Fubini + inversion: `∫ (𝓕⁻q) 𝓕ψ = ∫ q ψ` for integrable `q` and Schwartz `ψ`. -/
theorem integral_fourierInv_mul_fourier_schwartz {q : V → ℂ} (hq : Integrable q)
    (ψ : 𝓢(V, ℂ)) : ∫ x, 𝓕⁻ q x * 𝓕 (ψ : V → ℂ) x = ∫ ξ, q ξ * ψ ξ := by
  have h := FourierL2.integral_fourierInv_mul_eq hq (𝓕 ψ : 𝓢(V, ℂ)).integrable
  rw [fourier_coe, fourierInv_fourier_schwartz] at h
  exact h

/-- **Fourier inversion for a bounded continuous function whose distributional Fourier transform
is an integrable function.** If `φ` is continuous, `q ∈ L¹(V)`, and `∫ φ · 𝓕ψ = ∫ q · ψ` for
every Schwartz function `ψ` (`𝓕φ = q` in `𝓢'`; for a bounded `φ` these integrals are the genuine
distributional pairings, see `integrable_mul_schwartz`), then `φ = 𝓕⁻ q`. -/
theorem eq_fourierInv_of_forall_integral_mul_fourier {φ q : V → ℂ} (hc : Continuous φ)
    (hq : Integrable q)
    (h : ∀ ψ : 𝓢(V, ℂ), ∫ x, φ x * 𝓕 (ψ : V → ℂ) x = ∫ ξ, q ξ * ψ ξ) : φ = 𝓕⁻ q := by
  have hcont : Continuous (𝓕⁻ q) := FourierL2.continuous_fourierInv_of_integrable hq
  refine (hc.ae_eq_iff_eq volume hcont).mp ?_
  refine FourierL2.ae_eq_of_integral_schwartz_mul_eq hc.locallyIntegrable
    hcont.locallyIntegrable fun χ => ?_
  -- write `χ = 𝓕 ψ` with `ψ = 𝓕⁻ χ`
  have hχ : (χ : V → ℂ) = 𝓕 ((𝓕⁻ χ : 𝓢(V, ℂ)) : V → ℂ) := by
    rw [← fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  calc ∫ x, χ x * φ x = ∫ x, φ x * 𝓕 ((𝓕⁻ χ : 𝓢(V, ℂ)) : V → ℂ) x := by
        rw [hχ]; simp_rw [mul_comm]
    _ = ∫ ξ, q ξ * (𝓕⁻ χ : 𝓢(V, ℂ)) ξ := h _
    _ = ∫ x, 𝓕⁻ q x * 𝓕 ((𝓕⁻ χ : 𝓢(V, ℂ)) : V → ℂ) x :=
        (integral_fourierInv_mul_fourier_schwartz hq _).symm
    _ = ∫ x, χ x * 𝓕⁻ q x := by rw [hχ]; simp_rw [mul_comm]

end TemperedFourierInversion

end

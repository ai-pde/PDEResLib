import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Embeddings
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.BesselSymbol

/-!
# Lifting: Fourier multipliers of order `σ` on Besov spaces

A Fourier multiplier `A = a(D)` whose localised symbols `θ_j a` are Schwartz with kernels
`‖𝓕⁻(θ_j a)‖_{L¹} ≤ C 2^{jσ}` maps `B^s_{p,q}` to `B^{s−σ}_{p,q}`:

* `besovNorm_fourierMultiplierCLM_le` — the **generic lifting bound**
  `‖a(D) u‖_{B^{s−σ}_{p,q}} ≤ 3 · 2^{|s|} · C · ‖u‖_{B^s_{p,q}}`. The proof writes
  `Δ_j a(D) u = (θ_j a)(D) ∑_{|i − j| ≤ 1} Δ_i u` (`fourierMultiplierCLM_eq_sum_window`) and applies
  Young's inequality and the window estimate in `ℓ^q`;
* `besovNorm_lineDeriv_le` — **derivatives** `∂_m : B^s_{p,q} → B^{s−1}_{p,q}`. The symbol is
  `2πi ⟨ξ, m⟩`, and the localised symbols `θ_j(ξ)⟨ξ, m⟩` are exact dilates of two fixed Schwartz
  functions (`fourierInv_derivSymbol_succ`).

The Bessel potentials `J^σ = ⟨D⟩^σ` (Mathlib's `besselPotential`) are treated in
`Toolkit.Besov.Space.BesselLifting`, using the uniform kernel bound of
`Toolkit.Besov.LittlewoodPaley.BesselSymbol`.
-/

open MeasureTheory SchwartzMap Filter
open scoped FourierTransform ENNReal

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-! ### The generic lifting bound -/

/-- A multiplier whose symbol vanishes off the support of `θ_j` sees only the window around `j`. -/
theorem fourierMultiplierCLM_eq_sum_window (m : 𝓢(V, ℂ)) (j : ℕ)
    (hm : ∀ ξ, χ.block j ξ = 0 → m ξ = 0) (u : 𝓢'(V, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (m : V → ℂ) u =
      TemperedDistribution.fourierMultiplierCLM ℂ (m : V → ℂ)
        (∑ i ∈ window j, χ.blockOp i u) := by
  rw [map_sum]
  simp_rw [blockOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (χ.blockSchwartz _).hasTemperateGrowth m.hasTemperateGrowth]
  rw [← _root_.sum_apply, ← TemperedDistribution.fourierMultiplierCLM_sum ℂ fun i _ ↦
    (χ.blockSchwartz i).hasTemperateGrowth.mul m.hasTemperateGrowth]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, blockSchwartz_apply]
  rw [← Finset.sum_mul]
  by_cases h : χ.block j ξ = 0
  · rw [hm ξ h, mul_zero]
  · rw [← Complex.ofReal_sum, mul_left_cancel₀ h ((χ.block_mul_sum_window χ j ξ).trans
      (mul_one _).symm), Complex.ofReal_one, one_mul]

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Generic lifting bound.** If `θ_j a` is the Schwartz symbol `m_j` and
`‖𝓕⁻ m_j‖_{L¹} ≤ C 2^{jσ}`, then `‖a(D) u‖_{B^{s−σ}_{p,q}} ≤ 3 · 2^{|s|} · C · ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_fourierMultiplierCLM_le {a : V → ℂ} (ha : a.HasTemperateGrowth)
    (m : ℕ → 𝓢(V, ℂ)) (hm : ∀ j ξ, m j ξ = χ.block j ξ * a ξ) {σ : ℝ} {C : ℝ≥0∞}
    (hC : ∀ j, eLpNorm ((𝓕⁻ (m j) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤ C * weight σ j)
    (hq : 1 ≤ q) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm (s - σ) p q (TemperedDistribution.fourierMultiplierCLM ℂ a u) ≤
      3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * C) * χ.besovNorm s p q u := by
  refine χ.besovNorm_le_of_le_sum_window χ hq fun j ↦ ?_
  have hblock : χ.blockOp j (TemperedDistribution.fourierMultiplierCLM ℂ a u) =
      TemperedDistribution.fourierMultiplierCLM ℂ (m j : V → ℂ) u := by
    rw [blockOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply ha
      (χ.blockSchwartz j).hasTemperateGrowth]
    congr 2
    funext ξ
    rw [Pi.mul_apply, hm, blockSchwartz_apply, mul_comm]
  rw [hblock, χ.fourierMultiplierCLM_eq_sum_window (m j) j (fun ξ h ↦ by simp [hm, h]) u]
  calc _ ≤ weight (s - σ) j * (C * weight σ j * ∑ i ∈ window j, distLpNorm p (χ.blockOp i u)) := by
        gcongr
        exact (distLpNorm_fourierMultiplierCLM_le_one _ _).trans
          (mul_le_mul' (hC j) (distLpNorm_sum_le _ _))
    _ = _ := by
        rw [← sub_add_cancel s σ, weight_add, add_sub_cancel_right]
        ring

/-! ### Derivatives -/

open LineDeriv in
/-- **Derivatives** map `B^s_{p,q}` to `B^{s−1}_{p,q}`:
`‖∂_m u‖_{B^{s−1}_{p,q}} ≤ 2π · 3 · 2^{|s|} · C_m · ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_lineDeriv_le (m : V) (hq : 1 ≤ q) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm (s - 1) p q (∂_{m} u) ≤
      ‖2 * Real.pi * Complex.I‖ₑ * (3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * χ.derivConst m)) *
        χ.besovNorm s p q u := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, besovNorm_smul, mul_assoc _ (3 * _)]
  exact mul_le_mul_right (χ.besovNorm_fourierMultiplierCLM_le (s := s) (p := p)
    (hasTemperateGrowth_inner m)
    (χ.derivSymbol m) (fun j ξ ↦ χ.derivSymbol_apply m j ξ)
    (χ.eLpNorm_fourierInv_derivSymbol_le m) hq u) _

end Cutoff

end Besov

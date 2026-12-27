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
  have hsum := TemperedDistribution.fourierMultiplierCLM_sum ℂ
    (g := fun i => (χ.blockSchwartz i : V → ℂ) * (m : V → ℂ)) (s := window j)
    fun i _ => (χ.blockSchwartz i).hasTemperateGrowth.mul m.hasTemperateGrowth
  have hfun : (fun ξ => ∑ i ∈ window j, ((χ.blockSchwartz i : V → ℂ) * (m : V → ℂ)) ξ) =
      (m : V → ℂ) := by
    funext ξ
    simp only [Pi.mul_apply, blockSchwartz_apply]
    rw [← Finset.sum_mul]
    by_cases h : χ.block j ξ = 0
    · rw [hm ξ h, mul_zero]
    · have h1 := χ.block_mul_sum_window χ j ξ
      have h2 : ∑ i ∈ window j, χ.block i ξ = 1 := by
        rw [← mul_right_inj' h, h1, mul_one]
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_one, one_mul]
  rw [hfun] at hsum
  rw [map_sum]
  simp_rw [blockOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (χ.blockSchwartz _).hasTemperateGrowth m.hasTemperateGrowth]
  rw [hsum, FunLike.coe_sum, Finset.sum_apply]

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Generic lifting bound.** If `θ_j a` is the Schwartz symbol `m_j` and
`‖𝓕⁻ m_j‖_{L¹} ≤ C 2^{jσ}`, then `‖a(D) u‖_{B^{s−σ}_{p,q}} ≤ 3 · 2^{|s|} · C · ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_fourierMultiplierCLM_le {a : V → ℂ} (ha : a.HasTemperateGrowth)
    (m : ℕ → 𝓢(V, ℂ)) (hm : ∀ j ξ, m j ξ = χ.block j ξ * a ξ) {σ : ℝ} {C : ℝ≥0∞}
    (hC : ∀ j, eLpNorm ((𝓕⁻ (m j) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤ C * weight σ j)
    (hq : 1 ≤ q) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm (s - σ) p q (TemperedDistribution.fourierMultiplierCLM ℂ a u) ≤
      3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * C) * χ.besovNorm s p q u := by
  set C' := ENNReal.ofReal ((2 : ℝ) ^ |s|) * C with hC'
  have hs1 : (1 + p⁻¹ - p⁻¹)⁻¹ = (1 : ℝ≥0∞) := by
    rw [ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'), inv_one]
  have hblock : ∀ j, χ.blockOp j (TemperedDistribution.fourierMultiplierCLM ℂ a u) =
      TemperedDistribution.fourierMultiplierCLM ℂ (m j : V → ℂ) u := fun j => by
    rw [blockOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply ha
      (χ.blockSchwartz j).hasTemperateGrowth]
    congr 2
    funext ξ
    rw [Pi.mul_apply, hm, blockSchwartz_apply, mul_comm]
  have hpt : ∀ j, χ.besovSeq (s - σ) p (TemperedDistribution.fourierMultiplierCLM ℂ a u) j ≤
      C' * ∑ i ∈ window j, χ.besovSeq s p u i := by
    intro j
    have hvan : ∀ ξ, χ.block j ξ = 0 → m j ξ = 0 := fun ξ h => by simp [hm, h]
    have hY := distLpNorm_fourierMultiplierCLM_le (q := p) (m j) le_rfl
      (∑ i ∈ window j, χ.blockOp i u)
    rw [hs1, ← χ.fourierMultiplierCLM_eq_sum_window (m j) j hvan u] at hY
    calc χ.besovSeq (s - σ) p (TemperedDistribution.fourierMultiplierCLM ℂ a u) j
        = weight (s - σ) j * distLpNorm p
            (TemperedDistribution.fourierMultiplierCLM ℂ (m j : V → ℂ) u) := by
          rw [besovSeq, hblock]
      _ ≤ weight (s - σ) j * (C * weight σ j *
            ∑ i ∈ window j, distLpNorm p (χ.blockOp i u)) := by
          gcongr
          exact hY.trans (mul_le_mul' (hC j) (distLpNorm_sum_le _ _))
      _ = C * ∑ i ∈ window j, weight s j * distLpNorm p (χ.blockOp i u) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hw : weight s j = weight (s - σ) j * weight σ j := by
            rw [← weight_add, sub_add_cancel]
          rw [hw]
          ring
      _ ≤ C * ∑ i ∈ window j,
            ENNReal.ofReal ((2 : ℝ) ^ |s|) * weight s i * distLpNorm p (χ.blockOp i u) := by
          gcongr with i hi
          exact weight_le_of_mem_window hi
      _ = C' * ∑ i ∈ window j, χ.besovSeq s p u i := by
          rw [hC', Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [besovSeq]
          ring
  calc χ.besovNorm (s - σ) p q (TemperedDistribution.fourierMultiplierCLM ℂ a u)
      ≤ eLpNorm (fun j => C' * ∑ i ∈ window j, χ.besovSeq s p u i) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable
          fun j => by simpa using hpt j
    _ = C' * eLpNorm (fun j => ∑ i ∈ window j, χ.besovSeq s p u i) q Measure.count :=
        eLpNorm_count_const_mul _ _
    _ ≤ C' * (3 * χ.besovNorm s p q u) := mul_le_mul_right (eLpNorm_count_window_le _ hq) _
    _ = 3 * C' * χ.besovNorm s p q u := by ring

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
    (χ.derivSymbol m) (fun j ξ => χ.derivSymbol_apply m j ξ)
    (χ.eLpNorm_fourierInv_derivSymbol_le m) hq u) _

end Cutoff

end Besov

import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.BesselSymbol
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.TemperedReal

/-!
# Bernstein inequalities for a single Littlewood–Paley block, and real blocks

For a dyadic cutoff `χ` with blocks `Δ_j = χ.blockOp j`
(`Toolkit/FunctionSpaces/Besov/LittlewoodPaley/Blocks.lean`) and `1 ≤ p ≤ ∞`, a Fourier multiplier
`a(D)` of order `σ` acts on the block `Δ_j u` as a bounded operator of size `2^{jσ}` on `L^p`,
with **`Δ_j u` itself** on the right (not the window around it):

* `fourierMultiplierCLM_blockOp_eq_sum_window`: `a(D) Δ_j u = ∑_{|i − j| ≤ 1} (θ_i a)(D) Δ_j u`;
* `distLpNorm_fourierMultiplierCLM_blockOp_le` (**generic Bernstein bound**): if the localised
  symbols satisfy `‖𝓕⁻(θ_i a)‖_{L¹} ≤ C 2^{iσ}`, then
  `‖a(D) Δ_j u‖_{L^p} ≤ 3 · 2^{|σ|} · C · 2^{jσ} ‖Δ_j u‖_{L^p}`.

This gives the inequalities (5.1)–(5.2) of L.-B. He, *Sharp bounds for Boltzmann and Landau
collision operators* (Ann. Sci. ÉNS 2018), Lemma 5.1, for every `p` and every real order:

* `exists_distLpNorm_besselPotential_blockOp_le`, `exists_distLpNorm_blockOp_le_besselPotential`
  (He (5.1)): `‖J^σ Δ_j u‖_{L^p} ≈ 2^{jσ} ‖Δ_j u‖_{L^p}` (both directions, all `j ≥ 0`);
* `distLpNorm_lineDeriv_blockOp_le` and `distLpNorm_lineDeriv_lineDeriv_blockOp_le` (He (5.2),
  `k = 1, 2`): `‖∂_e Δ_j u‖_{L^p} ≲ 2^j ‖Δ_j u‖_{L^p}`,
  `‖∂_{e'} ∂_e Δ_j u‖_{L^p} ≲ 4^j ‖Δ_j u‖_{L^p}`.
  Combined with `distLpNorm_blockOp_le_of_le` (`L^p → L^q`) this is (5.2) for `k ≤ 2`; (5.3) is
  `Toolkit/FunctionSpaces/Besov/Space/Sobolev.lean` (`B^s_{2,2} = H^s`).

The blocks commute with Bessel potentials and derivatives (`besselPotential_blockOp`,
`lineDerivOp_blockOp`).

**Reality.** For a cutoff that is even, `χ(−ξ) = χ(ξ)` (every cutoff has an even symmetrisation,
`Cutoff.symmetrize`), the blocks `Δ_j` and low-frequency parts `S_N` map real distributions to
real distributions (`TemperedDistribution.IsReal.blockOp`, `TemperedDistribution.IsReal.lowOp`):
the Littlewood–Paley pieces of a real function are real.
-/

open MeasureTheory SchwartzMap TemperedDistribution
open scoped FourierTransform ENNReal ComplexConjugate LineDeriv

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-! ### A multiplier on a single block -/

/-- A multiplier on the block `Δ_j u` only sees the localised symbols of the window around `j`:
`a(D) Δ_j u = ∑_{i ∈ window j} (θ_i a)(D) Δ_j u`. -/
theorem fourierMultiplierCLM_blockOp_eq_sum_window {a : V → ℂ} (ha : a.HasTemperateGrowth)
    (m : ℕ → 𝓢(V, ℂ)) (hm : ∀ i ξ, m i ξ = χ.block i ξ * a ξ) (j : ℕ) (u : 𝓢'(V, ℂ)) :
    fourierMultiplierCLM ℂ a (χ.blockOp j u) =
      ∑ i ∈ window j, fourierMultiplierCLM ℂ (m i : V → ℂ) (χ.blockOp j u) := by
  have hsum := TemperedDistribution.fourierMultiplierCLM_sum ℂ (g := fun i ↦ (m i : V → ℂ))
    (s := window j) fun i _ ↦ (m i).hasTemperateGrowth
  have hfun : (χ.blockSchwartz j : V → ℂ) * (fun ξ ↦ ∑ i ∈ window j, (m i : V → ℂ) ξ) =
      (χ.blockSchwartz j : V → ℂ) * a := by
    funext ξ
    simp only [Pi.mul_apply, blockSchwartz_apply, hm]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← mul_assoc, ← Complex.ofReal_mul,
      χ.block_mul_sum_window χ j ξ]
  have hS : (fun ξ ↦ ∑ i ∈ window j, (m i : V → ℂ) ξ).HasTemperateGrowth := by
    have : (fun ξ ↦ ∑ i ∈ window j, (m i : V → ℂ) ξ) =
        ((∑ i ∈ window j, m i : 𝓢(V, ℂ)) : V → ℂ) := by
      funext ξ
      simp
    rw [this]
    exact (∑ i ∈ window j, m i).hasTemperateGrowth
  rw [← _root_.sum_apply, ← hsum]
  simp only [blockOp]
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (χ.blockSchwartz j).hasTemperateGrowth hS,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (χ.blockSchwartz j).hasTemperateGrowth ha, hfun]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Bernstein bound for a single block.** If `θ_i a` is the Schwartz symbol `m_i` with
`‖𝓕⁻ m_i‖_{L¹} ≤ C 2^{iσ}`, then `‖a(D) Δ_j u‖_{L^p} ≤ 3 · 2^{|σ|} · C · 2^{jσ} ‖Δ_j u‖_{L^p}`. -/
theorem distLpNorm_fourierMultiplierCLM_blockOp_le {a : V → ℂ} (ha : a.HasTemperateGrowth)
    (m : ℕ → 𝓢(V, ℂ)) (hm : ∀ i ξ, m i ξ = χ.block i ξ * a ξ) {σ : ℝ} {C : ℝ≥0∞}
    (hC : ∀ i, eLpNorm ((𝓕⁻ (m i) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤ C * weight σ i) (j : ℕ)
    (u : 𝓢'(V, ℂ)) :
    distLpNorm p (fourierMultiplierCLM ℂ a (χ.blockOp j u)) ≤
      3 * (ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C) * weight σ j * distLpNorm p (χ.blockOp j u) := by
  have hs1 : (1 + p⁻¹ - p⁻¹)⁻¹ = (1 : ℝ≥0∞) := by
    rw [ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'), inv_one]
  rw [χ.fourierMultiplierCLM_blockOp_eq_sum_window ha m hm j u]
  refine (distLpNorm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ window j, distLpNorm p (fourierMultiplierCLM ℂ (m i : V → ℂ) (χ.blockOp j u))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C * weight σ j * distLpNorm p (χ.blockOp j u) :=
    fun i hi ↦ by
      have hY := distLpNorm_fourierMultiplierCLM_le (q := p) (m i) le_rfl (χ.blockOp j u)
      rw [hs1] at hY
      refine hY.trans (mul_le_mul_left ((hC i).trans ?_) _)
      have hji : j ∈ window i := by
        rw [mem_window_iff] at hi ⊢
        omega
      calc C * weight σ i ≤ C * (ENNReal.ofReal ((2 : ℝ) ^ |σ|) * weight σ j) :=
            mul_le_mul_right (weight_le_of_mem_window hji) _
        _ = _ := by ring
  calc ∑ i ∈ window j, distLpNorm p (fourierMultiplierCLM ℂ (m i : V → ℂ) (χ.blockOp j u))
      ≤ ∑ _i ∈ window j,
          ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C * weight σ j * distLpNorm p (χ.blockOp j u) :=
        Finset.sum_le_sum hterm
    _ = (window j).card *
          (ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C * weight σ j * distLpNorm p (χ.blockOp j u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C * weight σ j * distLpNorm p (χ.blockOp j u)) := by
        gcongr
        exact_mod_cast card_window_le j
    _ = _ := by ring

/-! ### Bessel potentials on a block (He (5.1)) -/

/-- Blocks commute with Bessel potentials: `J^σ Δ_j u = Δ_j J^σ u`. -/
theorem besselPotential_blockOp (σ : ℝ) (j : ℕ) (u : 𝓢'(V, ℂ)) :
    besselPotential V ℂ σ (χ.blockOp j u) = χ.blockOp j (besselPotential V ℂ σ u) := by
  simp only [besselPotential, blockOp]
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (χ.blockSchwartz j).hasTemperateGrowth (by fun_prop),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
      (χ.blockSchwartz j).hasTemperateGrowth, mul_comm]

/-- **He (5.1), upper bound**, every `p` and real `σ`:
`‖J^σ Δ_j u‖_{L^p} ≤ C 2^{jσ} ‖Δ_j u‖_{L^p}`. -/
theorem exists_distLpNorm_besselPotential_blockOp_le (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (u : 𝓢'(V, ℂ)),
      distLpNorm p (besselPotential V ℂ σ (χ.blockOp j u)) ≤
        C * weight σ j * distLpNorm p (χ.blockOp j u) := by
  obtain ⟨C, hC, hCb⟩ := χ.exists_eLpNorm_fourierInv_besselBlock_le σ
  refine ⟨3 * (ENNReal.ofReal ((2 : ℝ) ^ |σ|) * C), by finiteness, fun j u ↦ ?_⟩
  exact χ.distLpNorm_fourierMultiplierCLM_blockOp_le (by fun_prop) (χ.besselBlockSchwartz σ)
    (fun i ξ ↦ by simp) (fun i ↦ by simpa [weight] using hCb i) j u

/-- **He (5.1), lower bound**, every `p` and real `σ`:
`‖Δ_j u‖_{L^p} ≤ C 2^{−jσ} ‖J^σ Δ_j u‖_{L^p}`. -/
theorem exists_distLpNorm_blockOp_le_besselPotential (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (u : 𝓢'(V, ℂ)),
      distLpNorm p (χ.blockOp j u) ≤
        C * weight (-σ) j * distLpNorm p (besselPotential V ℂ σ (χ.blockOp j u)) := by
  obtain ⟨C, hC, hCb⟩ := χ.exists_distLpNorm_besselPotential_blockOp_le (p := p) (-σ)
  refine ⟨C, hC, fun j u ↦ ?_⟩
  have e : χ.blockOp j u =
      besselPotential V ℂ (-σ) (χ.blockOp j (besselPotential V ℂ σ u)) := by
    rw [← besselPotential_blockOp, besselPotential_besselPotential_apply, add_neg_cancel,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  calc distLpNorm p (χ.blockOp j u)
      = distLpNorm p (besselPotential V ℂ (-σ) (χ.blockOp j (besselPotential V ℂ σ u))) := by
        rw [← e]
    _ ≤ C * weight (-σ) j * distLpNorm p (χ.blockOp j (besselPotential V ℂ σ u)) := hCb j _
    _ = _ := by rw [besselPotential_blockOp]

/-! ### Derivatives of a block (He (5.2)) -/

/-- Blocks commute with derivatives: `∂_e Δ_j u = Δ_j ∂_e u`. -/
theorem lineDerivOp_blockOp (e : V) (j : ℕ) (u : 𝓢'(V, ℂ)) :
    ∂_{e} (χ.blockOp j u) = χ.blockOp j (∂_{e} u) := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, map_smul]
  congr 1
  simp only [blockOp]
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (χ.blockSchwartz j).hasTemperateGrowth (hasTemperateGrowth_inner e),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_inner e) (χ.blockSchwartz j).hasTemperateGrowth, mul_comm]

/-- **He (5.2), first order**: `‖∂_e Δ_j u‖_{L^p} ≤ 2π · 3 · 2 · C_e · 2^j ‖Δ_j u‖_{L^p}`. -/
theorem distLpNorm_lineDeriv_blockOp_le (e : V) (j : ℕ) (u : 𝓢'(V, ℂ)) :
    distLpNorm p (∂_{e} (χ.blockOp j u)) ≤
      ‖2 * Real.pi * Complex.I‖ₑ * (3 * (ENNReal.ofReal ((2 : ℝ) ^ |(1 : ℝ)|) * χ.derivConst e)) *
        weight 1 j * distLpNorm p (χ.blockOp j u) := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, distLpNorm_smul]
  simp only [mul_assoc]
  refine mul_le_mul_right ?_ _
  have h := χ.distLpNorm_fourierMultiplierCLM_blockOp_le (p := p) (hasTemperateGrowth_inner e)
    (χ.derivSymbol e) (fun i ξ ↦ χ.derivSymbol_apply e i ξ)
    (χ.eLpNorm_fourierInv_derivSymbol_le e) j u
  simpa only [mul_assoc] using h

/-- **He (5.2), second order**:
`‖∂_{e'} ∂_e Δ_j u‖_{L^p} ≤ (K_{e'} 2^j) (K_e 2^j) ‖Δ_j u‖_{L^p}` with
`K_e = 2π · 3 · 2 · C_e` the constant of `distLpNorm_lineDeriv_blockOp_le`. -/
theorem distLpNorm_lineDeriv_lineDeriv_blockOp_le (e e' : V) (j : ℕ) (u : 𝓢'(V, ℂ)) :
    distLpNorm p (∂_{e'} (∂_{e} (χ.blockOp j u))) ≤
      ‖2 * Real.pi * Complex.I‖ₑ * (3 * (ENNReal.ofReal ((2 : ℝ) ^ |(1 : ℝ)|) * χ.derivConst e')) *
        weight 1 j * (‖2 * Real.pi * Complex.I‖ₑ *
          (3 * (ENNReal.ofReal ((2 : ℝ) ^ |(1 : ℝ)|) * χ.derivConst e)) * weight 1 j *
            distLpNorm p (χ.blockOp j u)) := by
  rw [χ.lineDerivOp_blockOp e]
  refine (χ.distLpNorm_lineDeriv_blockOp_le (p := p) e' j _).trans ?_
  rw [← χ.lineDerivOp_blockOp e]
  exact mul_le_mul_right (χ.distLpNorm_lineDeriv_blockOp_le (p := p) e j u) _

/-! ### Real blocks -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The even symmetrisation `(χ(ξ) + χ(−ξ))/2` of a cutoff, again a cutoff. -/
def symmetrize : Cutoff V where
  toFun ξ := (χ ξ + χ (-ξ)) / 2
  contDiff := (χ.contDiff.add (χ.contDiff.comp contDiff_neg)).div_const _
  eq_one ξ h := by
    rw [χ.eq_one ξ h, χ.eq_one (-ξ) (by rwa [norm_neg])]
    norm_num
  eq_zero ξ h := by
    rw [χ.eq_zero ξ h, χ.eq_zero (-ξ) (by rwa [norm_neg])]
    norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The symmetrized cutoff is the average of `χ ξ` and `χ (-ξ)`. -/
theorem symmetrize_apply (ξ : V) : χ.symmetrize ξ = (χ ξ + χ (-ξ)) / 2 := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The symmetrized cutoff is even. -/
theorem symmetrize_neg (ξ : V) : χ.symmetrize (-ξ) = χ.symmetrize ξ := by
  rw [symmetrize_apply, symmetrize_apply, neg_neg, add_comm]

variable {χ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The low-frequency cutoffs of an even cutoff are even. -/
theorem low_neg (hχ : ∀ ξ, χ (-ξ) = χ ξ) (N : ℕ) (ξ : V) : χ.low N (-ξ) = χ.low N ξ := by
  simp only [low, smul_neg, hχ]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The dyadic blocks of an even cutoff are even. -/
theorem block_neg (hχ : ∀ ξ, χ (-ξ) = χ ξ) (j : ℕ) (ξ : V) : χ.block j (-ξ) = χ.block j ξ := by
  rcases j with _ | j
  · exact low_neg hχ 0 ξ
  · rw [block_succ, block_succ, low_neg hχ, low_neg hχ]

end Cutoff

end Besov

namespace TemperedDistribution

open Besov Besov.Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {χ : Cutoff V} {u : 𝓢'(V, ℂ)}

/-- For an even cutoff, the blocks of a real distribution are real. -/
theorem IsReal.blockOp (hχ : ∀ ξ, χ (-ξ) = χ ξ) (hu : u.IsReal) (j : ℕ) :
    (χ.blockOp j u).IsReal :=
  hu.fourierMultiplierCLM fun ξ ↦ by
    rw [blockSchwartz_apply, blockSchwartz_apply, block_neg hχ, Complex.conj_ofReal]

/-- For an even cutoff, the low-frequency parts of a real distribution are real. -/
theorem IsReal.lowOp (hχ : ∀ ξ, χ (-ξ) = χ ξ) (hu : u.IsReal) (N : ℕ) :
    (χ.lowOp N u).IsReal :=
  hu.fourierMultiplierCLM fun ξ ↦ by
    rw [lowSchwartz_apply, lowSchwartz_apply, low_neg hχ, Complex.conj_ofReal]

end TemperedDistribution

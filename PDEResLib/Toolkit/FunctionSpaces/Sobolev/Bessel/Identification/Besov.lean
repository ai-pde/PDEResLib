import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Basic
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.L2

/-!
# `H^s = B^s_{2,2}` with explicit constants

For a dyadic cutoff `χ` (`Besov.Cutoff`, blocks `θ_j = χ.block j`, Littlewood–Paley pieces
`Δ_j = χ.blockOp j`) and every `s ∈ ℝ`, the Besov norm
`‖u‖_{B^s_{2,2}} = (∑_j 2^{2js} ‖Δ_j u‖²_{L²})^{1/2}` (`Besov.Cutoff.besovNorm s 2 2`) of an element
`u` of the Bessel potential space `H^s = H^{s,2}(E; ℂ)` (`PDEResLib.BesselPotentialSpace`, built on
Mathlib's `MemSobolev`) is equivalent to its `H^s` norm, with explicit constants:

  `(3 max(5ˢ, 4^{−s}))^{−1/2} ‖u‖_{H^s} ≤ ‖u‖_{B^s_{2,2}} ≤
    (3 max(4ˢ, 5^{−s}) (2 M_χ)²)^{1/2} ‖u‖_{H^s}`,

`M_χ = χ.supNorm = sup |χ|` (`BesselPotentialSpace.ofReal_mul_norm_le_besovNorm`,
`BesselPotentialSpace.besovNorm_le_ofReal_mul_norm`, `BesselPotentialSpace.exists_besovNorm_equiv`).

Proof: `Δ_j u` is the Fourier multiplier with the compactly supported symbol `θ_j`, so it lies in
`H⁰ = L²` with `‖Δ_j u‖²_{L²} = ∫ |θ_j(ξ)|² ‖𝓕u(ξ)‖² dξ`
(`BesselPotentialSpace.distLpNorm_blockOp_sq`); by Tonelli
`‖u‖²_{B^s_{2,2}} = ∫ (∑_j 2^{2js} |θ_j(ξ)|²) ‖𝓕u(ξ)‖² dξ`; on `supp θ_j` the weights
`(1 + ‖ξ‖²)^s` and `4^{js}` are comparable, and `1/3 ≤ ∑_j θ_j² ≤ 3 (2 M_χ)²`
(`Toolkit/FunctionSpaces/Besov/Space/L2.lean`). The membership statement
`u ∈ H^s ↔ ‖u‖_{B^s_{2,2}} < ∞` for tempered distributions is `Besov.Cutoff.memSobolev_two_iff`
(`Toolkit/FunctionSpaces/Besov/Space/Sobolev.lean`, constants not explicit).
-/

open MeasureTheory TemperedDistribution SchwartzMap
open scoped ENNReal FourierTransform

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The `B^s_{2,2}` norm and the dyadic weights -/

section Weights

/-- `‖u‖²_{B^s_{2,2}} = ∑_j 2^{2js} ‖Δ_j u‖²_{L²}`. -/
theorem _root_.Besov.Cutoff.besovNorm_sq_eq_tsum (χ : Besov.Cutoff E) (s : ℝ) (u : 𝓢'(E, ℂ)) :
    χ.besovNorm s 2 2 u ^ 2 =
      ∑' j, Besov.Cutoff.weight s j ^ 2 * Besov.distLpNorm 2 (χ.blockOp j u) ^ 2 := by
  rw [Besov.Cutoff.besovNorm, Besov.eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Besov.Cutoff.besovSeq]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  simp_rw [mul_pow]

/-- `(2^{js})² = 2^{2js}`, in `ℝ≥0∞`. -/
theorem _root_.Besov.Cutoff.weight_sq (s : ℝ) (j : ℕ) :
    Besov.Cutoff.weight s j ^ 2 = ENNReal.ofReal (((2 : ℝ) ^ (s * j)) ^ 2) := by
  rw [Besov.Cutoff.weight, ENNReal.ofReal_pow (by positivity)]

/-- `xˢ ≤ max(cˢ, d^{−s}) aˢ` for `0 < x ≤ c a`, `0 < a ≤ d x`. -/
private theorem rpow_le_max_mul {x a c d s : ℝ} (hx : 0 < x) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < d) (h₁ : x ≤ c * a) (h₂ : a ≤ d * x) : x ^ s ≤ max (c ^ s) (d ^ (-s)) * a ^ s := by
  rcases le_total 0 s with hs | hs
  · calc x ^ s ≤ (c * a) ^ s := Real.rpow_le_rpow hx.le h₁ hs
      _ = c ^ s * a ^ s := Real.mul_rpow hc.le ha.le
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h : d ^ s * x ^ s ≤ a ^ s := by
      rw [← Real.mul_rpow hd.le hx.le]
      exact Real.rpow_le_rpow_of_nonpos ha h₂ hs
    calc x ^ s = d ^ (-s) * (d ^ s * x ^ s) := by
          rw [← mul_assoc, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ d ^ (-s) * a ^ s := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `supp θ_j`, `(1 + ‖ξ‖²)^s` and `2^{2js}` are comparable, for every `s ∈ ℝ`. -/
theorem _root_.Besov.Cutoff.rpow_bounds_of_block_ne_zero (χ : Besov.Cutoff E) (s : ℝ) {j : ℕ}
    {ξ : E} (h : χ.block j ξ ≠ 0) :
    ((2 : ℝ) ^ (s * j)) ^ 2 ≤ max (4 ^ s) (5 ^ (-s)) * (1 + ‖ξ‖ ^ 2) ^ s ∧
      (1 + ‖ξ‖ ^ 2) ^ s ≤ max (5 ^ s) (4 ^ (-s)) * ((2 : ℝ) ^ (s * j)) ^ 2 := by
  set x : ℝ := ((2 : ℝ) ^ j) ^ 2 with hx
  have hxe : ((2 : ℝ) ^ (s * j)) ^ 2 = x ^ s := by
    rw [hx, sq, sq, Real.mul_rpow (by positivity) (by positivity), mul_comm s,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hx1 : 1 ≤ x := one_le_pow₀ (one_le_pow₀ one_le_two)
  have hn := norm_nonneg ξ
  have h4 : 0 ≤ (2 : ℝ) ^ j := by positivity
  have hxa : x ≤ 4 * (1 + ‖ξ‖ ^ 2) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [hx, pow_zero, one_pow]; nlinarith
    · have h1 := χ.lt_norm_of_block_ne_zero hj h
      have h2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (2 : ℝ) ^ j ≤ 2 * ‖ξ‖ := by rw [h2]; linarith
      rw [hx]; nlinarith
  have hax : 1 + ‖ξ‖ ^ 2 ≤ 5 * x := by
    have h1 := χ.norm_lt_of_block_ne_zero h
    rw [pow_succ] at h1
    have h5 : ‖ξ‖ ^ 2 ≤ ((2 : ℝ) ^ j * 2) ^ 2 := pow_le_pow_left₀ hn h1.le 2
    rw [hx]; nlinarith
  rw [hxe]
  exact ⟨rpow_le_max_mul (by positivity) (by positivity) (by norm_num) (by norm_num) hxa hax,
    rpow_le_max_mul (by positivity) (by positivity) (by norm_num) (by norm_num) hax hxa⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Upper bound for the Besov symbol:
`∑_j 2^{2js} |θ_j(ξ)|² ≤ 3 max(4ˢ, 5^{−s}) (2 M_χ)² (1 + ‖ξ‖²)^s`. -/
theorem _root_.Besov.Cutoff.tsum_weight_sq_mul_enorm_block_sq_le (χ : Besov.Cutoff E) (s : ℝ)
    (ξ : E) :
    ∑' j, Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (max (4 ^ s) (5 ^ (-s)) * (3 * (2 * χ.supNorm) ^ 2)) *
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
  set K := ENNReal.ofReal (max (4 ^ s) (5 ^ (-s)))
  calc ∑' j, Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2
      ≤ ∑' j, K * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hb : χ.block j ξ = 0
        · simp [hb]
        gcongr
        rw [Besov.Cutoff.weight_sq, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (χ.rpow_bounds_of_block_ne_zero s hb).1
    _ = K * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 :=
        ENNReal.tsum_mul_left
    _ ≤ K * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * (3 * ENNReal.ofReal ((2 * χ.supNorm) ^ 2)) := by
        gcongr; exact χ.tsum_enorm_block_sq_le ξ
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lower bound for the Besov symbol:
`(1 + ‖ξ‖²)^s ≤ 3 max(5ˢ, 4^{−s}) ∑_j 2^{2js} |θ_j(ξ)|²`. -/
theorem _root_.Besov.Cutoff.ofReal_le_tsum_weight_sq_mul_enorm_block_sq (χ : Besov.Cutoff E)
    (s : ℝ) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) ≤ ENNReal.ofReal (3 * max (5 ^ s) (4 ^ (-s))) *
      ∑' j, Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 := by
  set w := ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)
  set K := ENNReal.ofReal (max (5 ^ s) (4 ^ (-s)))
  calc w ≤ 3 * (∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) * w :=
        le_mul_of_one_le_left bot_le (χ.one_le_three_mul_tsum_enorm_block_sq ξ)
    _ = 3 * ∑' j, w * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 := by
        rw [mul_assoc, ← ENNReal.tsum_mul_right]
        simp_rw [mul_comm (‖(_ : ℂ)‖ₑ ^ 2)]
    _ ≤ 3 * ∑' j, K * (Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) := by
        gcongr 3 * ?_
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hb : χ.block j ξ = 0
        · simp [hb]
        rw [← mul_assoc]
        gcongr ?_ * _
        rw [Besov.Cutoff.weight_sq, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (χ.rpow_bounds_of_block_ne_zero s hb).2
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

end Weights

namespace BesselPotentialSpace

variable (χ : Besov.Cutoff E) {s t : ℝ}

/-! ### Littlewood–Paley blocks of elements of `H^t` -/

/-- The block symbol `θ_j` is a Fourier multiplier `H^t → H⁰` (it is bounded with compact
support). -/
theorem exists_isMultiplier_block (j : ℕ) (t : ℝ) :
    ∃ C, IsMultiplier (fun ξ : E => (χ.block j ξ : ℂ)) t 0 C := by
  obtain ⟨c, hc, hcR⟩ := exists_le_bracket_rpow (E := E) t (2 ^ (j + 1))
  have hM := χ.supNorm_nonneg
  refine ⟨2 * χ.supNorm / c, ((Complex.continuous_ofReal.comp
    (χ.contDiff_block j).continuous).aestronglyMeasurable), by positivity, fun ξ => ?_⟩
  rw [Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  by_cases hb : χ.block j ξ = 0
  · rw [hb, abs_zero]
    exact mul_nonneg (by positivity) (bracket_rpow_nonneg ξ t)
  · have h1 : c ≤ bracket ξ ^ t := hcR ξ (χ.norm_lt_of_block_ne_zero hb).le
    calc |χ.block j ξ| ≤ 2 * χ.supNorm := χ.abs_block_le j ξ
      _ = 2 * χ.supNorm / c * c := by field_simp
      _ ≤ 2 * χ.supNorm / c * bracket ξ ^ t := by gcongr

/-- **Plancherel for a block**: for `u ∈ H^t` (any `t ∈ ℝ`), `Δ_j u ∈ L²` with
`‖Δ_j u‖²_{L²} = ∫ |θ_j(ξ)|² ‖𝓕u(ξ)‖² dξ`. -/
theorem distLpNorm_blockOp_sq (u : BesselPotentialSpace E ℂ t 2) (j : ℕ) :
    Besov.distLpNorm 2 (χ.blockOp j u.toDistribution) ^ 2 =
      ∫⁻ ξ, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 * ‖fourierRep u ξ‖ₑ ^ 2 := by
  obtain ⟨C, hm⟩ := exists_isMultiplier_block χ j t
  have hsym : (fun ξ : E => (χ.block j ξ : ℂ)) = (χ.blockSchwartz j : E → ℂ) :=
    funext fun ξ => (χ.blockSchwartz_apply j ξ).symm
  have h1 : χ.blockOp j u.toDistribution = (mult ℂ _ hm u).toDistribution := by
    rw [toDistribution_mult _ hm (hsym ▸ (χ.blockSchwartz j).hasTemperateGrowth), hsym]
    rfl
  rw [h1, toDistribution_eq_besselLp_of_zero, Besov.distLpNorm_coe, ← enorm_def,
    enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_mult _ hm u)]
  refine lintegral_congr fun ξ => ?_
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul, enorm_smul, mul_pow]

/-- **Tonelli**: for `u ∈ H^t` (any `t ∈ ℝ`) and every `s`,
`‖u‖²_{B^s_{2,2}} = ∫ (∑_j 2^{2js} |θ_j(ξ)|²) ‖𝓕u(ξ)‖² dξ`. -/
theorem besovNorm_sq_eq_lintegral (s : ℝ) (u : BesselPotentialSpace E ℂ t 2) :
    χ.besovNorm s 2 2 u.toDistribution ^ 2 =
      ∫⁻ ξ, (∑' j, Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) *
        ‖fourierRep u ξ‖ₑ ^ 2 := by
  rw [χ.besovNorm_sq_eq_tsum]
  simp_rw [distLpNorm_blockOp_sq χ u, ← ENNReal.tsum_mul_right]
  have hc : ∀ j, Continuous fun ξ => (χ.block j ξ : ℂ) := fun j =>
    Complex.continuous_ofReal.comp (χ.contDiff_block j).continuous
  rw [lintegral_tsum fun j => ?_]
  · refine tsum_congr fun j => ?_
    rw [← lintegral_const_mul' _ _ (by simp [Besov.Cutoff.weight])]
    simp_rw [mul_assoc]
  · exact (((hc j).measurable.enorm.pow_const 2).const_mul _).aemeasurable.mul
      ((aestronglyMeasurable_fourierRep u).enorm.pow_const 2)

/-- **Tonelli** for an `L²` function `h`, every `s`:
`‖h‖²_{B^s_{2,2}} = ∫ (∑_j 2^{2js} |θ_j(ξ)|²) |𝓕h(ξ)|² dξ` with the `L²` Fourier transform. -/
theorem _root_.Besov.Cutoff.besovNorm_sq_eq_lintegral_fourier (s : ℝ)
    (h : Lp ℂ 2 (volume : Measure E)) :
    χ.besovNorm s 2 2 (h : 𝓢'(E, ℂ)) ^ 2 =
      ∫⁻ ξ, (∑' j, Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) *
        ‖(𝓕 h : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set u : BesselPotentialSpace E ℂ 0 2 := ofLp h
  have hu : u.toDistribution = (h : 𝓢'(E, ℂ)) := toDistribution_ofLp_zero h
  rw [← hu, besovNorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [fourierRep_ae_eq_fourier_lp u hu] with ξ hξ
  rw [hξ]

/-! ### The norm equivalence -/

/-- `‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕(u)(ξ)‖² dξ` with the `L²` Fourier transform of the `L²`
function `u`, `s ≥ 0` (any complex Hilbert space `F` of values). -/
theorem enorm_sq_eq_lintegral_fourier_toL2 {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2) :
    ‖u‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖(𝓕 (toL2 F hs u) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  enorm_sq_eq_lintegral_of_ae_eq u (coeFn_fourier_toL2 hs u).symm

/-- **`H^s ⊂ B^s_{2,2}`**, every `s ∈ ℝ`:
`‖u‖_{B^s_{2,2}} ≤ (3 max(4ˢ, 5^{−s}) (2 M_χ)²)^{1/2} ‖u‖_{H^s}`. -/
theorem besovNorm_le_ofReal_mul_norm (u : BesselPotentialSpace E ℂ s 2) :
    χ.besovNorm s 2 2 u.toDistribution ≤
      ENNReal.ofReal (√(max (4 ^ s) (5 ^ (-s)) * (3 * (2 * χ.supNorm) ^ 2)) * ‖u‖) := by
  set a : ℝ := max (4 ^ s) (5 ^ (-s)) * (3 * (2 * χ.supNorm) ^ 2)
  have ha : 0 ≤ a := by positivity
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity), mul_pow,
    Real.sq_sqrt ha, ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    besovNorm_sq_eq_lintegral, enorm_sq_eq_lintegral, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc]
  gcongr ?_ * _
  exact χ.tsum_weight_sq_mul_enorm_block_sq_le s ξ

/-- **`B^s_{2,2} ⊂ H^s`** on `H^s`, every `s ∈ ℝ`:
`(3 max(5ˢ, 4^{−s}))^{−1/2} ‖u‖_{H^s} ≤ ‖u‖_{B^s_{2,2}}`. -/
theorem ofReal_mul_norm_le_besovNorm (u : BesselPotentialSpace E ℂ s 2) :
    ENNReal.ofReal ((√(3 * max (5 ^ s) (4 ^ (-s))))⁻¹ * ‖u‖) ≤
      χ.besovNorm s 2 2 u.toDistribution := by
  set b : ℝ := 3 * max (5 ^ s) (4 ^ (-s))
  have hb : 0 < b := by positivity
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity), mul_pow,
    inv_pow, Real.sq_sqrt hb.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_eq_lintegral,
    besovNorm_sq_eq_lintegral]
  calc ENNReal.ofReal b⁻¹ *
        ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖fourierRep u ξ‖ₑ ^ 2
      ≤ ENNReal.ofReal b⁻¹ * ∫⁻ ξ, ENNReal.ofReal b *
          ((∑' j, Besov.Cutoff.weight s j ^ 2 * ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) *
            ‖fourierRep u ξ‖ₑ ^ 2) := by
        gcongr ENNReal.ofReal b⁻¹ * ?_
        refine lintegral_mono fun ξ => ?_
        rw [← mul_assoc]
        gcongr ?_ * _
        exact χ.ofReal_le_tsum_weight_sq_mul_enorm_block_sq s ξ
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one,
          one_mul]

/-- **`H^s = B^s_{2,2}`** with equivalent norms, every `s ∈ ℝ`. -/
theorem exists_besovNorm_equiv (s : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : BesselPotentialSpace E ℂ s 2,
      ENNReal.ofReal (c * ‖u‖) ≤ χ.besovNorm s 2 2 u.toDistribution ∧
        χ.besovNorm s 2 2 u.toDistribution ≤ ENNReal.ofReal (C * ‖u‖) := by
  have hM := χ.one_le_supNorm
  exact ⟨_, _, by positivity, Real.sqrt_pos.2 (by positivity), fun u =>
    ⟨ofReal_mul_norm_le_besovNorm χ u, besovNorm_le_ofReal_mul_norm χ u⟩⟩

/-- **`H^s = B^s_{2,2}`** for `s ≥ 0`, with the Besov norm of the `L²` function `u`
(`toL2 ℂ hs u`, `coe_toL2`). -/
theorem exists_besovNorm_toL2_equiv (hs : 0 ≤ s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : BesselPotentialSpace E ℂ s 2,
      ENNReal.ofReal (c * ‖u‖) ≤
          χ.besovNorm s 2 2 ((toL2 ℂ hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) ∧
        χ.besovNorm s 2 2 ((toL2 ℂ hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) ≤
          ENNReal.ofReal (C * ‖u‖) := by
  simpa only [coe_toL2] using exists_besovNorm_equiv χ s

end BesselPotentialSpace

end PDEResLib

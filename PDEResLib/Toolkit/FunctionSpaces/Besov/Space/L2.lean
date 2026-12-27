import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.LpSpace
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Embeddings
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability

/-!
# `B^0_{2,2} = L²`

For a dyadic cutoff `χ` with blocks `θ_j = χ.block j` we prove that the Besov space `B^0_{2,2}` is
`L²` with equivalent norms:

* `abs_block_le` — the blocks are bounded uniformly: `|θ_j| ≤ 2 M_χ` with
  `M_χ = supNorm χ = sup |χ|`;
* `exists_window` — **bounded overlap**: for every `ξ` there is a window `{k − 1, k, k + 1}` that
  contains every `j` with `θ_j(ξ) ≠ 0` and on which `∑_j θ_j(ξ) = 1`; hence
  `∑_j |θ_j(ξ)|² ≤ 3 (2 M_χ)²` (`tsum_enorm_block_sq_le`) and `1 ≤ 3 ∑_j |θ_j(ξ)|²`
  (`one_le_three_mul_tsum_enorm_block_sq`);
* `distLpNorm_blockOp_sq` — **Plancherel for a block**: for `h ∈ L²`,
  `‖Δ_j h‖₂² = ∫ |θ_j(ξ)|² |ĥ(ξ)|² dξ`, since `Δ_j h = 𝓕⁻(θ_j · 𝓕 h)` with the `L²` Fourier
  transform;
* `besovNorm_sq_eq_lintegral` — Tonelli: `‖h‖²_{B^0_{2,2}} = ∫ (∑_j |θ_j(ξ)|²) |ĥ(ξ)|² dξ`;
* `besovNorm_le_distLpNorm` — `‖u‖_{B^0_{2,2}} ≤ 4 M_χ ‖u‖_{L²}` for every `u ∈ 𝓢'`;
* `enorm_le_two_mul_besovNorm` — `‖h‖_{L²} ≤ 2 ‖h‖_{B^0_{2,2}}` for `h ∈ L²`;
* `distLpNorm_two_le_besovNorm` — **membership**: `‖u‖_{L²} ≤ 2 ‖u‖_{B^0_{2,2}}` for every
  `u ∈ 𝓢'`; in particular `u ∈ L²` as soon as `‖u‖_{B^0_{2,2}} < ∞`. The partial sums
  `S_N u = ∑_{j ≤ N} Δ_j u` are `L²` functions; the bound for `L²` functions applied to
  `S_N u − S_M u`, whose blocks vanish for `j + 1 ≤ M` and are `≤ 2 C ‖Δ_j u‖₂` otherwise, shows
  that they form a Cauchy sequence in `L²`. Its `L²` limit is `u` by reconstruction in `𝓢'`.
-/

open MeasureTheory Filter Topology SchwartzMap
open scoped ENNReal FourierTransform

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-! ### Uniform bound and bounded overlap of the blocks -/

/-- `M_χ = sup |χ|`. -/
def supNorm : ℝ := SchwartzMap.seminorm ℝ 0 0 (χ.lowSchwartz 0)

omit [MeasurableSpace V] [BorelSpace V] in
/-- `χ.supNorm` is nonnegative. -/
theorem supNorm_nonneg : 0 ≤ χ.supNorm := apply_nonneg _ _

omit [MeasurableSpace V] [BorelSpace V] in
/-- The absolute value of `χ.low N ξ` is bounded above by `χ.supNorm`. -/
theorem abs_low_le (N : ℕ) (ξ : V) : |χ.low N ξ| ≤ χ.supNorm := by
  have h := norm_le_seminorm ℝ (χ.lowSchwartz 0) (((2 : ℝ) ^ N)⁻¹ • ξ)
  simpa [low, supNorm, Complex.norm_real] using h

omit [MeasurableSpace V] [BorelSpace V] in
/-- The absolute value of `χ.block j ξ` is bounded above by `2 * χ.supNorm`. -/
theorem abs_block_le (j : ℕ) (ξ : V) : |χ.block j ξ| ≤ 2 * χ.supNorm := by
  rcases j with _ | j
  · rw [block_zero]
    linarith [χ.abs_low_le 0 ξ, χ.supNorm_nonneg]
  · rw [block_succ]
    calc |χ.low (j + 1) ξ - χ.low j ξ| ≤ |χ.low (j + 1) ξ| + |χ.low j ξ| := abs_sub _ _
      _ ≤ 2 * χ.supNorm := by linarith [χ.abs_low_le (j + 1) ξ, χ.abs_low_le j ξ]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Bounded overlap**: every `ξ` has a window containing the support indices of its blocks, on
which the blocks sum to `1`. -/
theorem exists_window (ξ : V) : ∃ k, (∀ j, χ.block j ξ ≠ 0 → j ∈ window k) ∧
    ∑ j ∈ window k, χ.block j ξ = 1 := by
  classical
  have hex : ∃ k : ℕ, ‖ξ‖ < 2 ^ (k + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ n))⟩
  set k := Nat.find hex with hk
  have hlt : ‖ξ‖ < 2 ^ (k + 1) := Nat.find_spec hex
  have hge : 1 ≤ k → (2 : ℝ) ^ k ≤ ‖ξ‖ := fun hk1 => by
    have := Nat.find_min hex (show k - 1 < k by omega)
    rw [not_lt, show k - 1 + 1 = k by omega] at this
    exact this
  refine ⟨k, fun j hj => ?_, χ.sum_window_eq_one hlt fun hk1 => ?_⟩
  · rw [mem_window_iff]
    have h1 : k ≤ j := Nat.find_min' hex (χ.norm_lt_of_block_ne_zero hj)
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · omega
    have h2 := (χ.lt_norm_of_block_ne_zero hjpos hj).trans hlt
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
    omega
  · calc (2 : ℝ) ^ (k - 1) < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ ‖ξ‖ := hge hk1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖(χ.block j ξ : ℂ)‖ₑ ^ 2` equals the nonnegative extended-real value of `χ.block j ξ ^ 2`. -/
theorem enorm_block_sq (j : ℕ) (ξ : V) :
    ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (χ.block j ξ ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

omit [MeasurableSpace V] [BorelSpace V] in
/-- `∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2` is bounded above by `3 * ENNReal.ofReal ((2 * χ.supNorm) ^
2)`. -/
theorem tsum_enorm_block_sq_le (ξ : V) :
    ∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 ≤ 3 * ENNReal.ofReal ((2 * χ.supNorm) ^ 2) := by
  obtain ⟨k, hk, -⟩ := χ.exists_window ξ
  rw [tsum_eq_sum (s := window k) fun j hj => by
    have : χ.block j ξ = 0 := by by_contra h; exact hj (hk j h)
    simp [this]]
  calc ∑ j ∈ window k, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2
      ≤ ∑ j ∈ window k, ENNReal.ofReal ((2 * χ.supNorm) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [enorm_block_sq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (χ.abs_block_le j ξ) 2
    _ = (window k).card * ENNReal.ofReal ((2 * χ.supNorm) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ENNReal.ofReal ((2 * χ.supNorm) ^ 2) := by
        gcongr
        exact_mod_cast card_window_le k

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `1` is bounded above by `3 * ∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2`. -/
theorem one_le_three_mul_tsum_enorm_block_sq (ξ : V) :
    1 ≤ 3 * ∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 := by
  obtain ⟨k, hk, hsum⟩ := χ.exists_window ξ
  rw [tsum_eq_sum (s := window k) fun j hj => by
    have : χ.block j ξ = 0 := by by_contra h; exact hj (hk j h)
    simp [this]]
  simp_rw [enorm_block_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := window k) (f := fun j => χ.block j ξ)
  rw [hsum] at hcs
  have hcard : ((window k).card : ℝ) ≤ 3 := by exact_mod_cast card_window_le k
  have hnn : 0 ≤ ∑ j ∈ window k, χ.block j ξ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The blocks form a partition of unity: `∑_j θ_j(v) = 1`. -/
theorem tsum_block_eq_one (v : V) : ∑' j, χ.block j v = 1 := by
  obtain ⟨k, hk, hsum⟩ := χ.exists_window v
  rw [tsum_eq_sum (s := window k) fun j hj => by by_contra h; exact hj (hk j h), hsum]

omit [MeasurableSpace V] [BorelSpace V] in
/-- `∑_j |θ_j(v)| ≤ 3 · 2 M_χ` (bounded overlap). -/
theorem tsum_enorm_block_le (v : V) :
    ∑' j, ‖(χ.block j v : ℂ)‖ₑ ≤ 3 * ENNReal.ofReal (2 * χ.supNorm) := by
  obtain ⟨k, hk, -⟩ := χ.exists_window v
  rw [tsum_eq_sum (s := window k) fun j hj => by
    have : χ.block j v = 0 := by by_contra h; exact hj (hk j h)
    simp [this]]
  calc ∑ j ∈ window k, ‖(χ.block j v : ℂ)‖ₑ
      ≤ ∑ j ∈ window k, ENNReal.ofReal (2 * χ.supNorm) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (χ.abs_block_le j v)
    _ = (window k).card * ENNReal.ofReal (2 * χ.supNorm) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ENNReal.ofReal (2 * χ.supNorm) := by
        gcongr
        exact_mod_cast card_window_le k

/-! ### Plancherel for a block -/

/-- The square of the extended integral seminorm at exponent two. -/
theorem eLpNorm_two_sq (f : V → ℂ) :
    PDEResLib.eLpNormWithoutMeasurability f 2 volume ^ 2 = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  rw [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The block symbol as an `L^∞` function. -/
def blockLinfty (j : ℕ) : Lp ℂ ∞ (volume : Measure V) :=
  ((χ.blockSchwartz j).memLp ∞ volume).toLp _

/-- `Δ_j h = 𝓕⁻(θ_j · 𝓕 h)` for `h ∈ L²`, with the `L²` Fourier transform. -/
theorem blockOp_coe_Lp_two (j : ℕ) (h : Lp ℂ 2 (volume : Measure V)) :
    χ.blockOp j (h : 𝓢'(V, ℂ)) =
      ((𝓕⁻ (χ.blockLinfty j • 𝓕 h : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 volume) :
        𝓢'(V, ℂ)) := by
  rw [blockOp, TemperedDistribution.fourierMultiplierCLM_apply,
    MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
    ← MeasureTheory.Lp.toTemperedDistribution_smul_eq (p := ∞) (q := 2) (r := 2)
      (χ.blockSchwartz j).hasTemperateGrowth ((χ.blockSchwartz j).memLp ∞ volume),
    MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq]
  rfl

/-- The norm of `𝓕⁻ f` equals the norm of `f`. -/
theorem norm_fourierInv_Lp_two (f : Lp ℂ 2 (volume : Measure V)) : ‖𝓕⁻ f‖ = ‖f‖ :=
  (MeasureTheory.Lp.fourierTransformₗᵢ V ℂ).symm.norm_map f

/-- **Plancherel for a block**: `‖Δ_j h‖₂² = ∫ |θ_j(ξ)|² |ĥ(ξ)|² dξ`. -/
theorem distLpNorm_blockOp_sq (j : ℕ) (h : Lp ℂ 2 (volume : Measure V)) :
    distLpNorm 2 (χ.blockOp j (h : 𝓢'(V, ℂ))) ^ 2 =
      ∫⁻ ξ, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2 * ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
  rw [χ.blockOp_coe_Lp_two j h, distLpNorm_coe, ← ofReal_norm, norm_fourierInv_Lp_two,
    ofReal_norm, Lp.enorm_def]
  have hae : (⇑(χ.blockLinfty j • 𝓕 h : Lp ℂ 2 (volume : Measure V))) =ᵐ[volume]
      fun ξ => (χ.block j ξ : ℂ) * (𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (χ.blockLinfty j) (𝓕 h : Lp ℂ 2 (volume : Measure V)),
      ((χ.blockSchwartz j).memLp ∞ volume).coeFn_toLp] with ξ h1 h2
    rw [h1]
    change (χ.blockLinfty j : V → ℂ) ξ * (𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ = _
    rw [show (χ.blockLinfty j : V → ℂ) ξ = χ.blockSchwartz j ξ from h2]
    rfl
  rw [← PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable _),
    PDEResLib.eLpNormWithoutMeasurability_congr_ae hae, eLpNorm_two_sq]
  simp_rw [enorm_mul, mul_pow]

/-! ### The `B^0_{2,2}` norm on the Fourier side -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- `1` is bounded above by `χ.supNorm`. -/
theorem one_le_supNorm : 1 ≤ χ.supNorm := by
  have h := χ.abs_low_le 0 0
  rwa [low, smul_zero, χ.eq_one 0 (by simp), abs_one] at h

/-- `‖u‖²_{B^0_{2,2}} = ∑_j ‖Δ_j u‖₂²`. -/
theorem besovNorm_sq (u : 𝓢'(V, ℂ)) :
    χ.besovNorm 0 2 2 u ^ 2 = ∑' j, distLpNorm 2 (χ.blockOp j u) ^ 2 := by
  rw [besovNorm, eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, besovSeq, weight_zero, one_mul]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖h‖ₑ ^ 2` is the integral `∫⁻ ξ, ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2`. -/
theorem enorm_sq_eq_lintegral (h : Lp ℂ 2 (volume : Measure V)) :
    ‖h‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← MeasureTheory.Lp.norm_fourier_eq h, ofReal_norm, Lp.enorm_def,
    ← PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable _), eLpNorm_two_sq]

/-- **Tonelli**: `‖h‖²_{B^0_{2,2}} = ∫ (∑_j |θ_j(ξ)|²) |ĥ(ξ)|² dξ` for `h ∈ L²`. -/
theorem besovNorm_sq_eq_lintegral (h : Lp ℂ 2 (volume : Measure V)) :
    χ.besovNorm 0 2 2 (h : 𝓢'(V, ℂ)) ^ 2 =
      ∫⁻ ξ, (∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) * ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
  rw [besovNorm_sq]
  simp_rw [distLpNorm_blockOp_sq, ← ENNReal.tsum_mul_right]
  refine (lintegral_tsum fun j => ?_).symm
  have hc : Continuous fun ξ => (χ.block j ξ : ℂ) :=
    Complex.continuous_ofReal.comp (χ.contDiff_block j).continuous
  exact (hc.measurable.enorm.pow_const 2).aemeasurable.mul
    ((Lp.aestronglyMeasurable _).enorm.pow_const 2)

/-- `‖u‖_{B^0_{2,2}} ≤ 4 M_χ ‖u‖_{L²}` for every tempered distribution `u`. -/
theorem besovNorm_le_distLpNorm (u : 𝓢'(V, ℂ)) :
    χ.besovNorm 0 2 2 u ≤ ENNReal.ofReal (4 * χ.supNorm) * distLpNorm 2 u := by
  have hM := χ.one_le_supNorm
  by_cases hu : distLpNorm 2 u = ∞
  · rw [hu, ENNReal.mul_top (by simp; linarith)]
    exact le_top
  obtain ⟨h, rfl, -⟩ := exists_eq_of_distLpNorm_ne_top hu
  rw [distLpNorm_coe]
  set c := ENNReal.ofReal ((2 * χ.supNorm) ^ 2)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  calc χ.besovNorm 0 2 2 (h : 𝓢'(V, ℂ)) ^ 2
      ≤ ∫⁻ ξ, 3 * c * ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
        rw [besovNorm_sq_eq_lintegral]
        exact lintegral_mono fun ξ => mul_le_mul_left (χ.tsum_enorm_block_sq_le ξ) _
    _ = 3 * c * ‖h‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
          enorm_sq_eq_lintegral]
    _ ≤ 4 * c * ‖h‖ₑ ^ 2 := by gcongr; norm_num
    _ = (ENNReal.ofReal (4 * χ.supNorm) * ‖h‖ₑ) ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (by linarith), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by
          norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

/-- `‖h‖_{L²} ≤ 2 ‖h‖_{B^0_{2,2}}` for `h ∈ L²`. -/
theorem enorm_le_two_mul_besovNorm (h : Lp ℂ 2 (volume : Measure V)) :
    ‖h‖ₑ ≤ 2 * χ.besovNorm 0 2 2 (h : 𝓢'(V, ℂ)) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  calc ‖h‖ₑ ^ 2 = ∫⁻ ξ, 1 * ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
        simp [enorm_sq_eq_lintegral]
    _ ≤ ∫⁻ ξ, 3 * ((∑' j, ‖(χ.block j ξ : ℂ)‖ₑ ^ 2) *
          ‖(𝓕 h : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2) := by
        refine lintegral_mono fun ξ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_left (χ.one_le_three_mul_tsum_enorm_block_sq ξ) _
    _ = 3 * χ.besovNorm 0 2 2 (h : 𝓢'(V, ℂ)) ^ 2 := by
        rw [lintegral_const_mul' _ _ (by norm_num), besovNorm_sq_eq_lintegral]
    _ ≤ 4 * χ.besovNorm 0 2 2 (h : 𝓢'(V, ℂ)) ^ 2 := by gcongr; norm_num
    _ = (2 * χ.besovNorm 0 2 2 (h : 𝓢'(V, ℂ))) ^ 2 := by rw [mul_pow]; norm_num

/-! ### Membership: finite `B^0_{2,2}` norm forces `u ∈ L²` -/

/-- The dyadic blocks commute with the low-frequency cutoffs: `Δ_j S_N u = S_N Δ_j u`. -/
theorem blockOp_lowOp (j N : ℕ) (u : 𝓢'(V, ℂ)) :
    χ.blockOp j (χ.lowOp N u) = χ.lowOp N (χ.blockOp j u) := by
  rw [blockOp, lowOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (χ.lowSchwartz N).hasTemperateGrowth (χ.blockSchwartz j).hasTemperateGrowth,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (χ.blockSchwartz j).hasTemperateGrowth (χ.lowSchwartz N).hasTemperateGrowth, mul_comm]

/-- `S_N Δ_j u = Δ_j u` for `j + 1 ≤ N`. -/
theorem lowOp_blockOp_of_le {j N : ℕ} (hjN : j + 1 ≤ N) (u : 𝓢'(V, ℂ)) :
    χ.lowOp N (χ.blockOp j u) = χ.blockOp j u := by
  rw [lowOp, blockOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (χ.blockSchwartz j).hasTemperateGrowth (χ.lowSchwartz N).hasTemperateGrowth]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, blockSchwartz_apply, lowSchwartz_apply]
  by_cases h : χ.block j ξ = 0
  · simp [h]
  · rw [χ.low_eq_one ((χ.norm_lt_of_block_ne_zero h).le.trans
      (pow_le_pow_right₀ one_le_two hjN))]
    simp

/-- **Membership**: `‖u‖_{L²} ≤ 2 ‖u‖_{B^0_{2,2}}` for every `u ∈ 𝓢'`. In particular a
tempered distribution of finite `B^0_{2,2}` norm is an `L²` function. -/
theorem distLpNorm_two_le_besovNorm (u : 𝓢'(V, ℂ)) :
    distLpNorm 2 u ≤ 2 * χ.besovNorm 0 2 2 u := by
  by_cases hB : χ.besovNorm 0 2 2 u = ∞
  · rw [hB, ENNReal.mul_top two_ne_zero]; exact le_top
  set d : ℕ → ℝ≥0∞ := fun j => distLpNorm 2 (χ.blockOp j u) with hd
  have hdB : ∀ j, d j ≤ χ.besovNorm 0 2 2 u := fun j => by
    have := χ.besovSeq_le_besovNorm (s := 0) (p := 2) (q := 2) two_ne_zero u j
    simpa [besovSeq, weight_zero] using this
  choose f hf hfn using fun j => exists_eq_of_distLpNorm_ne_top (ne_top_of_le_ne_top hB (hdB j))
  -- the partial sums `S_N u` as `L²` functions
  set F : ℕ → Lp ℂ 2 (volume : Measure V) := fun N => ∑ j ∈ Finset.range (N + 1), f j with hF
  have hFN : ∀ N, (F N : 𝓢'(V, ℂ)) = χ.lowOp N u := fun N => by
    rw [← χ.sum_blockOp N u]
    have := map_sum (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2) f
      (Finset.range (N + 1))
    simp only [hF]
    refine this.trans (Finset.sum_congr rfl fun j _ => hf j)
  -- tails of `∑ ‖Δ_j u‖²`
  have hsum : ∑' j, d j ^ 2 ≠ ∞ := by
    rw [← besovNorm_sq]; exact ENNReal.pow_ne_top hB
  set tail : ℕ → ℝ≥0∞ := fun M => ∑' k, d (k + M) ^ 2 with htail
  have htail0 : Tendsto tail atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add (fun j => d j ^ 2) hsum
  set L := χ.lowConst 1 with hL
  have hLt : L ≠ ∞ := χ.lowConst_ne_top 1
  -- the key estimate
  have hkey : ∀ M N, M ≤ N → ‖F N - F M‖ₑ ^ 2 ≤ 16 * L ^ 2 * tail M := by
    intro M N hMN
    have hcoe : ((F N - F M : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) =
        χ.lowOp N u - χ.lowOp M u := by
      have := map_sub (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2) (F N) (F M)
      exact this.trans (congrArg₂ (· - ·) (hFN N) (hFN M))
    have hblock : ∀ j, distLpNorm 2 (χ.blockOp j ((F N - F M : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) ^ 2
        ≤ (2 * L) ^ 2 * (if M ≤ j then d j ^ 2 else 0) := fun j => by
      rw [hcoe, map_sub, blockOp_lowOp, blockOp_lowOp]
      split_ifs with hj
      · rw [← mul_pow]
        refine ENNReal.pow_le_pow_left ?_
        calc distLpNorm 2 (χ.lowOp N (χ.blockOp j u) - χ.lowOp M (χ.blockOp j u))
            ≤ distLpNorm 2 (χ.lowOp N (χ.blockOp j u)) +
                distLpNorm 2 (χ.lowOp M (χ.blockOp j u)) := distLpNorm_sub_le _ _
          _ ≤ L * d j + L * d j := add_le_add (χ.distLpNorm_lowOp_le' N _)
                (χ.distLpNorm_lowOp_le' M _)
          _ = 2 * L * d j := by ring
      · push Not at hj
        rw [χ.lowOp_blockOp_of_le (by omega), χ.lowOp_blockOp_of_le (by omega), sub_self,
          distLpNorm_zero]
        simp
    have hsplit : ∑' j, (if M ≤ j then d j ^ 2 else 0) = tail M := by
      rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := M)]
      rw [Finset.sum_eq_zero fun j hj => by
        rw [if_neg (by simpa using hj)], zero_add]
      simp [htail]
    calc ‖F N - F M‖ₑ ^ 2 ≤ (2 * χ.besovNorm 0 2 2 ((F N - F M : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) ^ 2 :=
          ENNReal.pow_le_pow_left (χ.enorm_le_two_mul_besovNorm _)
      _ = 4 * ∑' j, distLpNorm 2 (χ.blockOp j ((F N - F M : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) ^ 2 := by
          rw [mul_pow, besovNorm_sq]; norm_num
      _ ≤ 4 * ∑' j, (2 * L) ^ 2 * (if M ≤ j then d j ^ 2 else 0) := by
          gcongr with j; exact hblock j
      _ = 16 * L ^ 2 * tail M := by
          rw [ENNReal.tsum_mul_left, hsplit, mul_pow, ← mul_assoc, ← mul_assoc]
          norm_num
  -- `(F N)` is Cauchy in `L²`
  have hcauchy : CauchySeq F := by
    rw [EMetric.cauchySeq_iff']
    intro ε hε
    by_cases hεt : ε = ∞
    · exact ⟨0, fun n _ => hεt ▸ edist_lt_top _ _⟩
    have hε2 : 0 < ε ^ 2 := by positivity
    have hlim : Tendsto (fun M => 16 * L ^ 2 * tail M) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htail0
        (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hLt)))
    obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε2)).exists_forall_of_atTop
    refine ⟨M, fun n hn => ?_⟩
    rw [edist_eq_enorm_sub, ← ENNReal.pow_lt_pow_left_iff two_ne_zero]
    exact (hkey M n hn).trans_lt (hM M le_rfl)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the limit is `u`
  have hGu : (G : 𝓢'(V, ℂ)) = u := by
    have h1 := ((MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2).continuous.tendsto G).comp
      hG
    have h2 : Tendsto (fun N => ((F N : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) atTop (𝓝 u) := by
      simp_rw [hFN]; exact χ.tendsto_lowOp u
    exact tendsto_nhds_unique h1 h2
  rw [← hGu, distLpNorm_coe]
  exact χ.enorm_le_two_mul_besovNorm G

/-- A tempered distribution of finite `B^0_{2,2}` norm is an `L²` function. -/
theorem exists_Lp_two_of_besovNorm_ne_top {u : 𝓢'(V, ℂ)} (hu : χ.besovNorm 0 2 2 u ≠ ∞) :
    ∃ h : Lp ℂ 2 (volume : Measure V), (h : 𝓢'(V, ℂ)) = u := by
  have := χ.distLpNorm_two_le_besovNorm u
  obtain ⟨h, hh, -⟩ := exists_eq_of_distLpNorm_ne_top
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hu) this)
  exact ⟨h, hh⟩

end Cutoff

end Besov

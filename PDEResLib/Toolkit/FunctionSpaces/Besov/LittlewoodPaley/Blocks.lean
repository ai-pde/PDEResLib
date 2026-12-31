import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Approximation
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Multiplier

/-!
# Littlewood–Paley blocks on tempered distributions

For a dyadic cutoff `χ` (`Besov.Cutoff`) and `u ∈ 𝓢'(V, ℂ)` we define the Fourier multipliers

* `χ.lowOp N u = χ(2^{-N} D) u` (the low-frequency part `S_N u`);
* `χ.blockOp j u = θ_j(D) u` (the dyadic block `Δ_j u`), with `θ_j = χ.block j`;

and prove the basic Littlewood–Paley calculus:

* `sum_blockOp` — telescoping `∑_{j ≤ N} Δ_j u = S_N u`;
* `tendsto_lowOp` — **reconstruction** `S_N u → u` in `𝓢'` (via `tendsto_smulLeft_lowSchwartz`), and
  `tendsto_sum_blockOp`: `u = ∑_j Δ_j u`;
* `eq_zero_of_blockOp_eq_zero` — `u` is determined by its blocks;
* `blockOp_sum_window` — **almost orthogonality**: `Δ'_k u = Δ'_k ∑_{|j − k| ≤ 1} Δ_j u` for two
  cutoffs `χ, χ'`, the key to independence of the Besov norm from the cutoff;
* `schwartzBlockOp`, `schwartzLowOp` — the block `Δ_j` and the low-frequency part `S_N` on
  Schwartz functions, with Fourier symbols `fourier_schwartzBlockOp_apply`,
  `fourier_schwartzLowOp_apply`;
* `lowOp_blockOp` — `S_{j+1} Δ_j u = Δ_j u` (the spectrum of `Δ_j u` lies in the ball `2^{j+1}`);
* `fourierInv_lowSchwartz`, `fourierInv_blockSchwartz_succ` — the kernels are dilates of fixed
  Schwartz kernels;
* `distLpNorm_lowOp_le` — **Bernstein**: for `p ≤ q`,
  `‖S_N T‖_{L^q} ≤ 2^{N d (1/p − 1/q)} C_{p,q} ‖T‖_{L^p}`, and `distLpNorm_blockOp_le_of_le`
  (`‖Δ_j u‖_{L^q} ≤ 2^{(j+1) d (1/p − 1/q)} C_{p,q} ‖Δ_j u‖_{L^p}`);
* `distLpNorm_blockOp_le` — `Δ_j` is bounded on `L^p` uniformly in `j`.
-/

open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal

noncomputable section

/-- On the Fourier side, a Fourier multiplier on Schwartz functions multiplies by its symbol. -/
theorem SchwartzMap.fourier_fourierMultiplierCLM_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {m : V → ℂ} (hm : m.HasTemperateGrowth) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m f : V → ℂ) ξ = m ξ * 𝓕 (f : V → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm,
    SchwartzMap.fourier_coe, smul_eq_mul]

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-- The low-frequency part `S_N u = χ(2^{-N} D) u`. -/
def lowOp (N : ℕ) : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ (χ.lowSchwartz N : V → ℂ)

/-- The dyadic block `Δ_j u = θ_j(D) u`. -/
def blockOp (j : ℕ) : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ (χ.blockSchwartz j : V → ℂ)

/-- The dyadic block `Δ_j f = θ_j(D) f` of a Schwartz function; `blockOp` extends it to
tempered distributions. -/
def schwartzBlockOp (j : ℕ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (χ.blockSchwartz j : V → ℂ)

/-- On the Fourier side, `Δ_j` multiplies by the block symbol `θ_j`. -/
theorem fourier_schwartzBlockOp_apply (j : ℕ) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (χ.schwartzBlockOp j f : V → ℂ) ξ = χ.block j ξ * 𝓕 (f : V → ℂ) ξ := by
  rw [schwartzBlockOp, SchwartzMap.fourier_fourierMultiplierCLM_apply
    (χ.blockSchwartz j).hasTemperateGrowth, blockSchwartz_apply]

/-- The low-frequency part `S_N f = χ(2^{-N} D) f` of a Schwartz function; `lowOp` extends it to
tempered distributions. -/
def schwartzLowOp (N : ℕ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (χ.lowSchwartz N : V → ℂ)

/-- On the Fourier side, `S_N` multiplies by the low symbol `χ(2^{-N} ·)`. -/
theorem fourier_schwartzLowOp_apply (N : ℕ) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (χ.schwartzLowOp N f : V → ℂ) ξ = χ.low N ξ * 𝓕 (f : V → ℂ) ξ := by
  rw [schwartzLowOp, SchwartzMap.fourier_fourierMultiplierCLM_apply
    (χ.lowSchwartz N).hasTemperateGrowth, lowSchwartz_apply]

/-! ### Telescoping and reconstruction -/

/-- `∑ j` belongs to `Finset.range (N + 1), χ.blockOp j u = χ.lowOp N u`. -/
theorem sum_blockOp (N : ℕ) (u : 𝓢'(V, ℂ)) :
    ∑ j ∈ Finset.range (N + 1), χ.blockOp j u = χ.lowOp N u := by
  have hsum := TemperedDistribution.fourierMultiplierCLM_sum ℂ (g := fun j ↦ ⇑(χ.blockSchwartz j))
    (s := Finset.range (N + 1)) fun j _ ↦ (χ.blockSchwartz j).hasTemperateGrowth
  have hfun : (fun ξ ↦ ∑ j ∈ Finset.range (N + 1), (χ.blockSchwartz j : V → ℂ) ξ) =
      (χ.lowSchwartz N : V → ℂ) := by
    funext ξ
    simp only [blockSchwartz_apply, lowSchwartz_apply]
    rw [← Complex.ofReal_sum, sum_range_block]
  rw [hfun] at hsum
  simp only [lowOp, blockOp, hsum, FunLike.coe_sum, Finset.sum_apply]

/-- **Reconstruction**: `S_N u → u` in `𝓢'` (pointwise on test functions). -/
theorem tendsto_lowOp (u : 𝓢'(V, ℂ)) : Tendsto (fun N ↦ χ.lowOp N u) atTop (𝓝 u) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro g
  simp only [lowOp, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  have hcont : Continuous fun φ : 𝓢(V, ℂ) ↦ u (𝓕 φ) :=
    u.continuous.comp (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ)).continuous
  have h := (hcont.tendsto (𝓕⁻ g)).comp (χ.tendsto_smulLeft_lowSchwartz (𝓕⁻ g))
  rwa [FourierTransform.fourier_fourierInv_eq] at h

/-- `u = ∑_j Δ_j u` in `𝓢'`. -/
theorem tendsto_sum_blockOp (u : 𝓢'(V, ℂ)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1), χ.blockOp j u) atTop (𝓝 u) := by
  simpa only [sum_blockOp] using χ.tendsto_lowOp u

/-- A tempered distribution all of whose dyadic blocks vanish is zero. -/
theorem eq_zero_of_blockOp_eq_zero {u : 𝓢'(V, ℂ)} (h : ∀ j, χ.blockOp j u = 0) : u = 0 := by
  have := χ.tendsto_sum_blockOp u
  simp only [h, Finset.sum_const_zero] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-! ### Products of symbols -/

/-- `χ'.blockOp k (χ.blockOp j u)` equals `TemperedDistribution.fourierMultiplierCLM ℂ
((χ.blockSchwartz j : V → ℂ) * (χ'.blockSchwartz k : V → ℂ)) u`. -/
theorem blockOp_blockOp (χ' : Cutoff V) (k j : ℕ) (u : 𝓢'(V, ℂ)) :
    χ'.blockOp k (χ.blockOp j u) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        ((χ.blockSchwartz j : V → ℂ) * (χ'.blockSchwartz k : V → ℂ)) u :=
  TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (χ.blockSchwartz j).hasTemperateGrowth (χ'.blockSchwartz k).hasTemperateGrowth u

/-- **Almost orthogonality**: `Δ'_k u = Δ'_k (∑_{j ∈ window k} Δ_j u)`. -/
theorem blockOp_sum_window (χ' : Cutoff V) (k : ℕ) (u : 𝓢'(V, ℂ)) :
    χ'.blockOp k u = χ'.blockOp k (∑ j ∈ window k, χ.blockOp j u) := by
  have hsum := TemperedDistribution.fourierMultiplierCLM_sum ℂ
    (g := fun j ↦ (χ.blockSchwartz j : V → ℂ) * (χ'.blockSchwartz k : V → ℂ)) (s := window k)
    fun j _ ↦ (χ.blockSchwartz j).hasTemperateGrowth.mul (χ'.blockSchwartz k).hasTemperateGrowth
  have hfun : (fun ξ ↦ ∑ j ∈ window k,
      ((χ.blockSchwartz j : V → ℂ) * (χ'.blockSchwartz k : V → ℂ)) ξ) =
        (χ'.blockSchwartz k : V → ℂ) := by
    funext ξ
    simp only [Pi.mul_apply, blockSchwartz_apply]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, mul_comm,
      block_mul_sum_window]
  rw [hfun] at hsum
  rw [map_sum]
  simp_rw [χ.blockOp_blockOp χ' k]
  change TemperedDistribution.fourierMultiplierCLM ℂ (χ'.blockSchwartz k : V → ℂ) u = _
  rw [hsum, FunLike.coe_sum, Finset.sum_apply]

/-- `S_{j+1} Δ_j u = Δ_j u`. -/
theorem lowOp_blockOp (j : ℕ) (u : 𝓢'(V, ℂ)) : χ.lowOp (j + 1) (χ.blockOp j u) = χ.blockOp j u := by
  rw [lowOp, blockOp, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (χ.blockSchwartz j).hasTemperateGrowth (χ.lowSchwartz (j + 1)).hasTemperateGrowth]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, blockSchwartz_apply, lowSchwartz_apply]
  by_cases h : χ.block j ξ = 0
  · simp [h]
  · rw [χ.low_eq_one (χ.norm_lt_of_block_ne_zero h).le]
    simp

/-! ### Kernels as dilates -/

/-- A symbol that is a dilate of a Schwartz symbol has the scaled kernel. -/
theorem fourierInv_eq_scaledKernel {m m' : 𝓢(V, ℂ)} {N : ℝ} (hN : 0 < N)
    (h : ∀ ξ, m' ξ = m (N⁻¹ • ξ)) : 𝓕⁻ m' = FourierSchwartz.scaledKernel m hN := by
  have hF : 𝓕 (FourierSchwartz.scaledKernel m hN) = m' := by
    ext ξ
    rw [SchwartzMap.fourier_coe, FourierSchwartz.fourier_scaledKernel, h]
  rw [← hF, FourierTransform.fourierInv_fourier_eq]

/-- The inverse Fourier transform of `χ.lowSchwartz N` equals `FourierSchwartz.scaledKernel
(χ.lowSchwartz 0) (pow_pos two_pos N)`. -/
theorem fourierInv_lowSchwartz (N : ℕ) :
    𝓕⁻ (χ.lowSchwartz N) = FourierSchwartz.scaledKernel (χ.lowSchwartz 0) (pow_pos two_pos N) :=
  fourierInv_eq_scaledKernel _ fun ξ ↦ by simp [low]

/-- The inverse Fourier transform of `χ.blockSchwartz (j + 1)` equals
`FourierSchwartz.scaledKernel (χ.blockSchwartz 1) (pow_pos two_pos j)`. -/
theorem fourierInv_blockSchwartz_succ (j : ℕ) :
    𝓕⁻ (χ.blockSchwartz (j + 1)) =
      FourierSchwartz.scaledKernel (χ.blockSchwartz 1) (pow_pos two_pos j) :=
  fourierInv_eq_scaledKernel _ fun ξ ↦ by simp [block_succ_eq]

/-- A three-block window that excludes the low block is the dilation of
the fixed symbol `low 3 - low 0`. The scale for the window centered at `j + 2`
is `2 ^ j`. -/
theorem fourierInv_sum_window_blockSchwartz (j : ℕ) :
    𝓕⁻ (∑ i ∈ window (j + 2), χ.blockSchwartz i) =
      FourierSchwartz.scaledKernel (χ.lowSchwartz 3 - χ.lowSchwartz 0) (pow_pos two_pos j) := by
  refine fourierInv_eq_scaledKernel _ fun ξ ↦ ?_
  have hw : window (j + 2) = {j + 1, j + 2, j + 3} := by
    ext i
    simp only [window, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hw, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [add_apply, sub_apply, blockSchwartz_apply, lowSchwartz_apply,
    show j + 2 = (j + 1) + 1 from rfl, show j + 3 = (j + 2) + 1 from rfl, block_succ]
  have hlow : χ.low (j + 3) ξ = χ.low 3 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    simp [low, pow_add, smul_smul, mul_comm]
  rw [← hlow]
  simp only [low, pow_zero, inv_one, one_smul]
  push_cast
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- A window containing the low block is the low-frequency cutoff through
its upper index. -/
theorem sum_window_blockSchwartz_eq_lowSchwartz {j : ℕ} (hj : j ≤ 1) :
    ∑ i ∈ window j, χ.blockSchwartz i = χ.lowSchwartz (j + 1) := by
  have hw : window j = Finset.range (j + 2) := by
    ext i
    simp only [window, Finset.mem_Icc, Finset.mem_range]
    omega
  ext ξ
  rw [hw]
  simp only [sum_apply, blockSchwartz_apply, lowSchwartz_apply, ← Complex.ofReal_sum]
  congr 1
  simpa using χ.sum_range_block (j + 1) ξ

/-- The exact norm scaling of a positive-index window with a power weight
on the convolution variable. See `sum_window_blockSchwartz_eq_lowSchwartz`
for the windows that contain the low block. -/
theorem eLpNorm_norm_rpow_mul_norm_fourierInv_sum_window (j : ℕ) (s : ℝ≥0∞) (a : ℝ) :
    eLpNorm (fun x ↦ ‖x‖ ^ a * ‖(𝓕⁻ (∑ i ∈ window (j + 2), χ.blockSchwartz i) :
      𝓢(V, ℂ)) x‖) s volume =
      ENNReal.ofReal (((2 : ℝ) ^ j) ^
        ((Module.finrank ℝ V : ℝ) * (1 - (1 / s).toReal) - a)) *
        eLpNorm (fun x ↦ ‖x‖ ^ a * ‖(𝓕⁻ (χ.lowSchwartz 3 - χ.lowSchwartz 0) :
          𝓢(V, ℂ)) x‖) s volume := by
  rw [fourierInv_sum_window_blockSchwartz,
    FourierSchwartz.eLpNorm_norm_rpow_mul_norm_scaledKernel]

/-! ### `L^p` bounds -/

/-- The constant of the low-frequency cutoff at scale `1`, `‖𝓕⁻ χ‖_{L^s}`. -/
def lowConst (s : ℝ≥0∞) : ℝ≥0∞ := eLpNorm ((𝓕⁻ (χ.lowSchwartz 0) : 𝓢(V, ℂ)) : V → ℂ) s volume

/-- `χ.lowConst s` is finite. -/
theorem lowConst_ne_top (s : ℝ≥0∞) : χ.lowConst s ≠ ∞ :=
  FourierSchwartz.eLpNorm_fourierInv_ne_top _ s

/-- The exponent `1 − 1/s` of Young's inequality is `1/p − 1/q`. -/
theorem one_sub_toReal_eq {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    1 - (1 / (1 + q⁻¹ - p⁻¹)⁻¹).toReal = (p⁻¹).toReal - (q⁻¹).toReal := by
  have hq : 1 ≤ q := hp.trans hpq
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hqinv : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq).ne'
  have hle : p⁻¹ ≤ 1 + q⁻¹ := hpinv.trans le_self_add
  rw [one_div, inv_inv, ENNReal.toReal_sub_of_le hle (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    hqinv⟩), ENNReal.toReal_add ENNReal.one_ne_top hqinv, ENNReal.toReal_one]
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Bernstein's inequality** for low-frequency parts: for `1 ≤ p ≤ q ≤ ∞`,
`‖S_N T‖_{L^q} ≤ 2^{N d (1/p − 1/q)} ‖𝓕⁻ χ‖_{L^s} ‖T‖_{L^p}` with `1/s = 1 + 1/q − 1/p`. -/
theorem distLpNorm_lowOp_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) (N : ℕ) (T : 𝓢'(V, ℂ)) :
    distLpNorm q (χ.lowOp N T) ≤
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ ((Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (q⁻¹).toReal)))
        * χ.lowConst (1 + q⁻¹ - p⁻¹)⁻¹ * distLpNorm p T := by
  have h := distLpNorm_fourierMultiplierCLM_le (χ.lowSchwartz N) hpq T
  rwa [fourierInv_lowSchwartz, FourierSchwartz.eLpNorm_scaledKernel,
    one_sub_toReal_eq (Fact.out : (1 : ℝ≥0∞) ≤ p) hpq] at h

/-- **Bernstein's inequality** for dyadic blocks: for `1 ≤ p ≤ q ≤ ∞`,
`‖Δ_j u‖_{L^q} ≤ 2^{(j+1) d (1/p − 1/q)} ‖𝓕⁻ χ‖_{L^s} ‖Δ_j u‖_{L^p}`. -/
theorem distLpNorm_blockOp_le_of_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) (j : ℕ)
    (u : 𝓢'(V, ℂ)) :
    distLpNorm q (χ.blockOp j u) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^
          ((Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (q⁻¹).toReal)))
        * χ.lowConst (1 + q⁻¹ - p⁻¹)⁻¹ * distLpNorm p (χ.blockOp j u) := by
  conv_lhs => rw [← χ.lowOp_blockOp j u]
  exact χ.distLpNorm_lowOp_le hpq (j + 1) _

/-- Bernstein's inequality for a dyadic block of a Schwartz function. -/
theorem eLpNorm_schwartzBlockOp_le_of_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hpq : p ≤ q) (j : ℕ) (f : 𝓢(V, ℂ)) :
    eLpNorm (χ.schwartzBlockOp j f) q volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^
          ((Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (q⁻¹).toReal)))
        * χ.lowConst (1 + q⁻¹ - p⁻¹)⁻¹ * eLpNorm (χ.schwartzBlockOp j f) p volume := by
  have hEq : χ.blockOp j (f : 𝓢'(V, ℂ)) = (χ.schwartzBlockOp j f : 𝓢'(V, ℂ)) := by
    rw [blockOp, schwartzBlockOp,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (χ.blockSchwartz j).hasTemperateGrowth f]
  set G := χ.schwartzBlockOp j f
  have hNorm (r : ℝ≥0∞) [Fact (1 ≤ r)] :
      distLpNorm r (G : 𝓢'(V, ℂ)) = eLpNorm G r volume := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := r), distLpNorm_coe]
    rw [Lp.eNorm_def,
      eLpNorm_congr_ae (G.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' volume)]
  rw [← hNorm q, ← hNorm p, ← hEq]
  exact χ.distLpNorm_blockOp_le_of_le hpq j f

/-- The (L^1) to (L^2) Bernstein bound, with the coefficient uniform
over all dyadic indices. -/
theorem exists_eLpNorm_schwartzBlockOp_two_le_one :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (f : 𝓢(V, ℂ)),
      eLpNorm (χ.schwartzBlockOp j f) 2 volume ≤
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ V : ℝ) / 2)) *
          (C * eLpNorm (χ.schwartzBlockOp j f) 1 volume) := by
  let a := (Module.finrank ℝ V : ℝ) / 2
  let q := (1 + (2 : ℝ≥0∞)⁻¹ - (1 : ℝ≥0∞)⁻¹)⁻¹
  let C := ENNReal.ofReal ((2 : ℝ) ^ a) * χ.lowConst q
  refine ⟨C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (χ.lowConst_ne_top q), fun j f ↦ ?_⟩
  have hb := χ.eLpNorm_schwartzBlockOp_le_of_le
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) j f
  have ha : (Module.finrank ℝ V : ℝ) *
      (((1 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) = a := by
    norm_num [a, ENNReal.toReal_inv]
    ring
  rw [ha, pow_succ, Real.mul_rpow (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity)] at hb
  refine hb.trans_eq ?_
  dsimp only [C, q]
  ac_rfl

/-- The uniform `L^p` constant of the dyadic blocks. -/
def blockConst : ℝ≥0∞ :=
  max (eLpNorm ((𝓕⁻ (χ.blockSchwartz 0) : 𝓢(V, ℂ)) : V → ℂ) 1 volume)
    (eLpNorm ((𝓕⁻ (χ.blockSchwartz 1) : 𝓢(V, ℂ)) : V → ℂ) 1 volume)

/-- `χ.blockConst` is finite. -/
theorem blockConst_ne_top : χ.blockConst ≠ ∞ :=
  max_ne_top (FourierSchwartz.eLpNorm_fourierInv_ne_top _ 1)
    (FourierSchwartz.eLpNorm_fourierInv_ne_top _ 1)

/-- The $L^1$ seminorm of `((𝓕⁻ (χ.blockSchwartz j) : 𝓢(V, ℂ)) : V → ℂ)` for `volume` is bounded
above by `χ.blockConst`. -/
theorem eLpNorm_fourierInv_blockSchwartz_le (j : ℕ) :
    eLpNorm ((𝓕⁻ (χ.blockSchwartz j) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤ χ.blockConst := by
  rcases j with _ | j
  · exact le_max_left _ _
  · rw [fourierInv_blockSchwartz_succ, FourierSchwartz.eLpNorm_scaledKernel]
    simp only [one_div, inv_one, ENNReal.toReal_one, sub_self, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    exact le_max_right _ _

/-- `Δ_j` is bounded on `L^p`, uniformly in `j`. -/
theorem distLpNorm_blockOp_le (j : ℕ) (T : 𝓢'(V, ℂ)) :
    distLpNorm p (χ.blockOp j T) ≤ χ.blockConst * distLpNorm p T := by
  have h := distLpNorm_fourierMultiplierCLM_le (q := p) (χ.blockSchwartz j) le_rfl T
  have hs : (1 + p⁻¹ - p⁻¹)⁻¹ = (1 : ℝ≥0∞) := by
    rw [ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'), inv_one]
  rw [hs] at h
  exact h.trans (mul_le_mul_left (χ.eLpNorm_fourierInv_blockSchwartz_le j) _)

/-- `S_N` is bounded on `L^p`, uniformly in `N`. -/
theorem distLpNorm_lowOp_le' (N : ℕ) (T : 𝓢'(V, ℂ)) :
    distLpNorm p (χ.lowOp N T) ≤ χ.lowConst 1 * distLpNorm p T := by
  have h := χ.distLpNorm_lowOp_le (q := p) le_rfl N T
  have hs : (1 + p⁻¹ - p⁻¹)⁻¹ = (1 : ℝ≥0∞) := by
    rw [ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'), inv_one]
  simpa [hs] using h

end Cutoff

end Besov

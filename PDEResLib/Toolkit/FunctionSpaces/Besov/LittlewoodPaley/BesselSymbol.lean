import Mathlib.Analysis.Complex.OperatorNorm
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzParameterDerivative
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Blocks

/-!
# The symbols `θ_j(ξ) ⟨ξ⟩^σ` of `Δ_j J^σ` and their kernels

For a dyadic cutoff `χ` and `σ ∈ ℝ`, the operator `Δ_j J^σ` (block `j` of the Bessel potential
`J^σ = (1 + ‖D‖²)^{σ/2}`, Mathlib's `TemperedDistribution.besselPotential`) is the Fourier
multiplier with the Schwartz symbol

  `θ_j(ξ) (1 + ‖ξ‖²)^{σ/2}`   (`Cutoff.besselBlockSchwartz σ j`).

The main result is the **uniform kernel bound**

  `‖𝓕⁻(θ_j ⟨ξ⟩^σ)‖_{L¹} ≤ C 2^{jσ}`   (`exists_eLpNorm_fourierInv_besselBlock_le`),

which gives the lifting property `J^σ : B^s_{p,q} → B^{s−σ}_{p,q}`.

## Proof

For `j = k + 1` and `N = 2^k`, the symbol is `N^σ m_ε(N⁻¹ ξ)` with `ε = N^{-2} ∈ (0, 1]` and
`m_ε(η) = θ_1(η) (ε + ‖η‖²)^{σ/2}` (`blockRpow`). Its kernel is therefore an `L¹`-preserving
dilate of `N^σ 𝓕⁻ m_ε` (`fourierInv_eq_scaledKernel`). So it suffices that
`‖𝓕⁻ m_ε‖_{L¹}` is bounded uniformly in `ε ∈ (0, 1]`.

The map `m ↦ 𝓕⁻ m ∈ L¹` is continuous on `𝓢`, so it is bounded by finitely many Schwartz
seminorms (`SchwartzMap.exists_finset_seminorm_bound`). The seminorms of `m_ε` are uniformly
bounded. `m_ε` vanishes near every point with `‖η‖ < 1` or `‖η‖ > 4`. On `1 ≤ ‖η‖ ≤ 4`, Leibniz'
rule and Faà di Bruno's bound apply to `t ↦ t^{σ/2}` composed with `η ↦ ε + ‖η‖²`. Since
`ε + ‖η‖² ∈ [1, 17]`, compactness bounds the derivatives independently of `ε`.
-/

open MeasureTheory SchwartzMap Filter Topology Set
open scoped FourierTransform ENNReal Nat

noncomputable section

namespace Besov

/-- A finite family of monotone bounds has a common bound. -/
theorem exists_bound_forall_le {P : ℕ → ℝ → Prop} (hmono : ∀ i C C', C ≤ C' → P i C → P i C')
    (h : ∀ i, ∃ C, P i C) (n : ℕ) : ∃ C, ∀ i ≤ n, P i C := by
  choose C hC using h
  exact ⟨(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one C, fun i hi ↦
    hmono i _ _ (Finset.le_sup' C (Finset.mem_range_succ_iff.2 hi)) (hC i)⟩

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

section Smooth

open scoped ContDiff

/-! ### The symbols -/

/-- `ξ ↦ (a + ‖ξ‖²)^{σ/2}`, complex valued. -/
def rpowSymbol (σ a : ℝ) (ξ : V) : ℂ := (((a + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `0 < a`, then `rpowSymbol (V := V) σ a` is smooth. -/
theorem contDiff_rpowSymbol (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (rpowSymbol (V := V) σ a) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ξ ↦ by positivity)

/-- `θ_j(ξ) (a + ‖ξ‖²)^{σ/2}` as a Schwartz function (`a > 0`). -/
def blockRpow (σ : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) : 𝓢(V, ℂ) :=
  (HasCompactSupport.mul_right (f' := rpowSymbol σ a) (χ.hasCompactSupport_block j)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp (χ.contDiff_block j)).mul (contDiff_rpowSymbol σ ha))

omit [MeasurableSpace V] [BorelSpace V] in
/-- If `0 < a`, then `χ.blockRpow σ ha j ξ` equals `(χ.block j ξ : ℂ) * rpowSymbol σ a ξ`. -/
theorem blockRpow_apply (σ : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) (ξ : V) :
    χ.blockRpow σ ha j ξ = (χ.block j ξ : ℂ) * rpowSymbol σ a ξ := rfl

omit [MeasurableSpace V] [BorelSpace V] in
/-- If `0 < a`, then `(χ.blockRpow σ ha j : V → ℂ)` is given pointwise by `fun ξ ↦
(χ.blockSchwartz j : V → ℂ) ξ * rpowSymbol σ a ξ`. -/
theorem coe_blockRpow (σ : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (χ.blockRpow σ ha j : V → ℂ) = fun ξ ↦ (χ.blockSchwartz j : V → ℂ) ξ * rpowSymbol σ a ξ :=
  rfl

/-- The Schwartz symbol `θ_j(ξ) (1 + ‖ξ‖²)^{σ/2}` of `Δ_j J^σ`. -/
def besselBlockSchwartz (σ : ℝ) (j : ℕ) : 𝓢(V, ℂ) := χ.blockRpow σ one_pos j

omit [MeasurableSpace V] [BorelSpace V] in
/-- `χ.besselBlockSchwartz σ j ξ` equals `(χ.block j ξ : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) :
ℂ)`. -/
@[simp] theorem besselBlockSchwartz_apply (σ : ℝ) (j : ℕ) (ξ : V) :
    χ.besselBlockSchwartz σ j ξ = (χ.block j ξ : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) :=
  rfl

/-! ### Uniform derivative bounds -/

/-- Derivatives of `t ↦ t^{σ/2}` are bounded on `[1, 17]`. -/
theorem exists_bound_iteratedFDerivWithin_rpow (σ : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ t ∈ Icc (1 : ℝ) 17,
      ‖iteratedFDerivWithin ℝ i (fun t : ℝ ↦ t ^ (σ / 2)) (Ioi 0) t‖ ≤ C := by
  have hg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ (σ / 2)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ (mem_Ioi.mp hx).ne'
  have hsub : Icc (1 : ℝ) 17 ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le one_pos ht.1
  obtain ⟨C, hC⟩ := exists_bound_forall_le
    (P := fun i C ↦ ∀ t ∈ Icc (1 : ℝ) 17,
      ‖iteratedFDerivWithin ℝ i (fun t : ℝ ↦ t ^ (σ / 2)) (Ioi 0) t‖ ≤ C)
    (fun i C C' hle hP t ht ↦ (hP t ht).trans hle)
    (fun i ↦ isCompact_Icc.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        (isOpen_Ioi.uniqueDiffOn)).mono hsub)) n
  exact ⟨max C 0, le_max_right _ _, fun i hi t ht ↦ (hC i hi t ht).trans (le_max_left _ _)⟩

omit [MeasurableSpace V] [BorelSpace V] in
/-- Derivatives of `η ↦ ‖η‖²` are bounded on the ball of radius `4`, in the form needed by
Faà di Bruno: `‖D^i‖ ≤ D^i` for `1 ≤ i ≤ n`. -/
theorem exists_bound_iteratedFDeriv_normSq (n : ℕ) :
    ∃ D, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ η : V, ‖η‖ ≤ 4 →
      ‖iteratedFDeriv ℝ i (fun η : V ↦ ‖η‖ ^ 2) η‖ ≤ D ^ i := by
  obtain ⟨M, hM⟩ := exists_bound_forall_le
    (P := fun i C ↦ ∀ η ∈ Metric.closedBall (0 : V) 4,
      ‖iteratedFDeriv ℝ i (fun η : V ↦ ‖η‖ ^ 2) η‖ ≤ C)
    (fun i C C' hle hP t ht ↦ (hP t ht).trans hle)
    (fun i ↦ (isCompact_closedBall (0 : V) 4).exists_bound_of_continuousOn
      ((contDiff_norm_sq ℝ (n := ∞)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousOn) n
  refine ⟨max M 1, le_max_right _ _, fun i hi1 hin η hη ↦ ?_⟩
  exact (hM i hin η (mem_closedBall_zero_iff.mpr hη)).trans
    ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (by omega)))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `1 ≤ i`, then `iteratedFDeriv ℝ i (fun η : V ↦ a + ‖η‖ ^ 2) η` equals `iteratedFDeriv ℝ i
(fun η : V ↦ ‖η‖ ^ 2) η`. -/
theorem iteratedFDeriv_const_add_normSq {a : ℝ} {i : ℕ} (hi : 1 ≤ i) (η : V) :
    iteratedFDeriv ℝ i (fun η : V ↦ a + ‖η‖ ^ 2) η =
      iteratedFDeriv ℝ i (fun η : V ↦ ‖η‖ ^ 2) η := by
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (x := η) (f := fun _ : V ↦ a)
    (g := fun η : V ↦ ‖η‖ ^ 2) contDiff_const.contDiffAt
    ((contDiff_norm_sq ℝ).contDiffAt)
  rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add] at h
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
/-- **Uniform bound** for the derivatives of `(ε + ‖η‖²)^{σ/2}` on `1 ≤ ‖η‖ ≤ 4`, `0 < ε ≤ 1`. -/
theorem exists_bound_iteratedFDeriv_rpowSymbol (σ : ℝ) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ i ≤ n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ η : V, 1 ≤ ‖η‖ → ‖η‖ ≤ 4 →
      ‖iteratedFDeriv ℝ i (rpowSymbol σ ε) η‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDerivWithin_rpow σ n
  obtain ⟨D, hD1, hD⟩ := exists_bound_iteratedFDeriv_normSq (V := V) n
  refine ⟨n ! * C * D ^ n, by positivity, fun i hi ε hε0 hε1 η hη1 hη4 ↦ ?_⟩
  set f : V → ℝ := fun η ↦ ε + ‖η‖ ^ 2 with hf
  have hfc : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_norm_sq ℝ)
  have hrange : range f ⊆ Ioi 0 := by
    rintro _ ⟨x, rfl⟩
    exact mem_Ioi.mpr (by simp only [hf]; positivity)
  have hfη : f η ∈ Icc (1 : ℝ) 17 := by
    simp only [hf, mem_Icc]
    constructor <;> nlinarith [norm_nonneg η]
  have hreal : ‖iteratedFDeriv ℝ i ((fun t : ℝ ↦ t ^ (σ / 2)) ∘ f) η‖ ≤ i ! * C * D ^ i :=
    norm_iteratedFDeriv_comp_le' hrange isOpen_Ioi.uniqueDiffOn
      (contDiffOn_id.rpow_const_of_ne fun x hx ↦ (mem_Ioi.mp hx).ne') hfc
      (by exact_mod_cast le_top) η (fun i' hi' ↦ hC i' (hi'.trans hi) _ hfη)
      (fun i' h1 hi' ↦ by
        rw [hf, iteratedFDeriv_const_add_normSq h1]
        exact hD i' h1 (hi'.trans hi) η hη4)
  have hcx : rpowSymbol σ ε = Complex.ofRealCLM ∘ ((fun t : ℝ ↦ t ^ (σ / 2)) ∘ f) := rfl
  rw [hcx]
  refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    ((hfc.rpow_const_of_ne fun ξ ↦ by simp only [hf]; positivity).contDiffAt)
    (by exact_mod_cast le_top)).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul]
  exact hreal.trans (by gcongr)

omit [MeasurableSpace V] [BorelSpace V] in
/-- `m_ε = θ_1 (ε + ‖·‖²)^{σ/2}` vanishes near every point outside `1 ≤ ‖η‖ ≤ 4`. -/
theorem blockRpow_one_eventuallyEq_zero (σ : ℝ) {ε : ℝ} (hε : 0 < ε) {η : V}
    (h : ‖η‖ < 1 ∨ 4 < ‖η‖) : (χ.blockRpow σ hε 1 : V → ℂ) =ᶠ[𝓝 η] fun _ ↦ 0 := by
  rcases h with h | h
  · filter_upwards [(continuous_norm.tendsto η).eventually (gt_mem_nhds h)] with ξ hξ
    rw [blockRpow_apply, show (1 : ℕ) = 0 + 1 from rfl,
      χ.block_succ_eq_zero_of_le (by simpa using hξ.le)]
    simp
  · filter_upwards [(continuous_norm.tendsto η).eventually (lt_mem_nhds h)] with ξ hξ
    rw [blockRpow_apply, χ.block_eq_zero_of_le (by norm_num; linarith)]
    simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Schwartz seminorms of `m_ε` are bounded uniformly in `ε ∈ (0, 1]`. -/
theorem exists_seminorm_blockRpow_le (σ : ℝ) (k n : ℕ) :
    ∃ B, ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 → SchwartzMap.seminorm ℝ k n (χ.blockRpow σ hε 1) ≤ B := by
  obtain ⟨R, hR0, hR⟩ := exists_bound_iteratedFDeriv_rpowSymbol (V := V) σ n
  set B := (4 : ℝ) ^ k * ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (χ.blockSchwartz 1) * R with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B, fun ε hε hε1 ↦ SchwartzMap.seminorm_le_bound ℝ k n _ hB0 fun η ↦ ?_⟩
  by_cases hη : 1 ≤ ‖η‖ ∧ ‖η‖ ≤ 4
  · have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) ((χ.blockSchwartz 1).smooth ⊤)
      (contDiff_rpowSymbol σ hε) η (n := n) (by exact_mod_cast le_top)
    rw [coe_blockRpow]
    calc ‖η‖ ^ k * ‖iteratedFDeriv ℝ n (fun ξ ↦ (χ.blockSchwartz 1 : V → ℂ) ξ *
          rpowSymbol σ ε ξ) η‖
        ≤ (4 : ℝ) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (χ.blockSchwartz 1 : V → ℂ) η‖ *
              ‖iteratedFDeriv ℝ (n - i) (rpowSymbol σ ε) η‖ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hη.2 k) hL (norm_nonneg _)
            (by positivity)
      _ ≤ B := by
          rw [hB]
          gcongr with i hi
          · exact norm_iteratedFDeriv_le_seminorm ℝ _ _ _
          · exact hR (n - i) (Nat.sub_le n i) ε hε hε1 η hη.1 hη.2
  · rw [not_and_or, not_le, not_le] at hη
    rw [((χ.blockRpow_one_eventuallyEq_zero σ hε hη).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, norm_zero, mul_zero]
    exact hB0

end Smooth

/-! ### Kernel bounds -/

/-- `‖𝓕⁻ m‖_{L¹}` is controlled by finitely many Schwartz seminorms of `m`. -/
theorem exists_eLpNorm_fourierInv_le_seminorm :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ m : 𝓢(V, ℂ),
      eLpNorm ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤
        ENNReal.ofReal (C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 m) := by
  obtain ⟨s, C, hC0, hC⟩ := SchwartzMap.exists_finset_seminorm_bound
    ((SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure V)).comp
      (FourierTransform.fourierInvCLM ℝ 𝓢(V, ℂ)))
  refine ⟨s, C, hC0, fun m ↦ ?_⟩
  have h := hC m
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    FourierTransform.fourierInvCLM_apply, SchwartzMap.toLpCLM_apply,
    SchwartzMap.norm_toLp] at h
  rw [← ENNReal.ofReal_toReal ((𝓕⁻ m : 𝓢(V, ℂ)).memLp 1 one_ne_zero volume).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal h

/-- `‖𝓕⁻ m_ε‖_{L¹}` is bounded uniformly in `ε ∈ (0, 1]`. -/
theorem exists_eLpNorm_fourierInv_blockRpow_le (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 →
      eLpNorm ((𝓕⁻ (χ.blockRpow σ hε 1) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤ C := by
  obtain ⟨s, C, hC0, hC⟩ := exists_eLpNorm_fourierInv_le_seminorm (V := V)
  choose B hB using χ.exists_seminorm_blockRpow_le σ
  refine ⟨ENNReal.ofReal (C * ∑ i ∈ s, B i.1 i.2), ENNReal.ofReal_ne_top,
    fun ε hε hε1 ↦ (hC _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB i.1 i.2 ε hε hε1) hC0

omit [MeasurableSpace V] [BorelSpace V] in
/-- The dyadic scaling of the Bessel block symbols. -/
theorem besselBlockSchwartz_succ_apply (σ : ℝ) (k : ℕ) (ξ : V) :
    χ.besselBlockSchwartz σ (k + 1) ξ =
      ((((2 : ℝ) ^ k) ^ σ : ℝ) : ℂ) *
        χ.blockRpow σ (by positivity : (0 : ℝ) < (((2 : ℝ) ^ k) ^ 2)⁻¹) 1
          (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  set N : ℝ := (2 : ℝ) ^ k with hN
  have hN0 : 0 < N := by positivity
  rw [besselBlockSchwartz_apply, blockRpow_apply, rpowSymbol, χ.block_succ_eq k ξ, ← hN]
  have hreal : (1 + ‖ξ‖ ^ 2) ^ (σ / 2) = N ^ σ * ((N ^ 2)⁻¹ + ‖N⁻¹ • ξ‖ ^ 2) ^ (σ / 2) := by
    rw [show N ^ σ = (N ^ 2) ^ (σ / 2) by rw [← Real.rpow_natCast_mul hN0.le]; congr 1; simp; ring,
      ← Real.mul_rpow (by positivity) (by positivity), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN0.le)]
    congr 1
    field_simp
  rw [hreal]
  push_cast
  ring

/-- **Uniform kernel bound**: `‖𝓕⁻(θ_j ⟨ξ⟩^σ)‖_{L¹} ≤ C 2^{jσ}`. -/
theorem exists_eLpNorm_fourierInv_besselBlock_le (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      eLpNorm ((𝓕⁻ (χ.besselBlockSchwartz σ j) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (σ * j)) := by
  obtain ⟨C₁, hC₁, hC₁b⟩ := χ.exists_eLpNorm_fourierInv_blockRpow_le σ
  set C₀ := eLpNorm ((𝓕⁻ (χ.besselBlockSchwartz σ 0) : 𝓢(V, ℂ)) : V → ℂ) 1 volume
  refine ⟨max C₀ (ENNReal.ofReal ((2 : ℝ) ^ (-σ)) * C₁),
    max_ne_top (FourierSchwartz.eLpNorm_fourierInv_ne_top _ 1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₁), fun j ↦ ?_⟩
  rcases j with _ | k
  · simp only [CharP.cast_eq_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    exact le_max_left _ _
  set N : ℝ := (2 : ℝ) ^ k with hN
  have hN0 : 0 < N := by positivity
  have hε : (0 : ℝ) < (N ^ 2)⁻¹ := by positivity
  have hε1 : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ one_le_two))
  set m : 𝓢(V, ℂ) := ((N ^ σ : ℝ) : ℂ) • χ.blockRpow σ hε 1 with hm
  have hK : 𝓕⁻ (χ.besselBlockSchwartz σ (k + 1)) = FourierSchwartz.scaledKernel m hN0 :=
    fourierInv_eq_scaledKernel hN0 fun ξ ↦ χ.besselBlockSchwartz_succ_apply σ k ξ
  have hpow : ENNReal.ofReal (N ^ σ) =
      ENNReal.ofReal ((2 : ℝ) ^ (-σ)) * ENNReal.ofReal ((2 : ℝ) ^ (σ * ((k + 1 : ℕ) : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, hN,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  calc eLpNorm ((𝓕⁻ (χ.besselBlockSchwartz σ (k + 1)) : 𝓢(V, ℂ)) : V → ℂ) 1 volume
      = eLpNorm ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) 1 volume := by
        rw [hK, FourierSchwartz.eLpNorm_scaledKernel]
        simp
    _ = ENNReal.ofReal (N ^ σ) *
          eLpNorm ((𝓕⁻ (χ.blockRpow σ hε 1) : 𝓢(V, ℂ)) : V → ℂ) 1 volume := by
        rw [hm, FourierTransform.fourierInv_smul, ← Real.norm_of_nonneg (by positivity : 0 ≤ N ^ σ),
          ← Complex.norm_real, ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ N ^ σ)]
        exact eLpNorm_const_smul _ _ 1 volume
    _ ≤ ENNReal.ofReal (N ^ σ) * C₁ := mul_le_mul_right (hC₁b _ hε hε1) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-σ)) * C₁ *
          ENNReal.ofReal ((2 : ℝ) ^ (σ * ((k + 1 : ℕ) : ℝ))) := by
        rw [hpow]; ring
    _ ≤ _ := mul_le_mul_left (le_max_right _ _) _

/-! ### Derivatives -/

/-- The localised derivative symbol `θ_j(ξ) ⟨ξ, m⟩`. -/
def derivSymbol (m : V) (j : ℕ) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ ((inner ℝ ξ m : ℝ) : ℂ)) (χ.blockSchwartz j)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The complex-valued inner product with a fixed real vector has temperate growth. -/
theorem hasTemperateGrowth_inner (m : V) :
    (fun ξ : V ↦ ((inner ℝ ξ m : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

omit [MeasurableSpace V] [BorelSpace V] in
/-- The localised derivative symbol is `χ_j(ξ) ⟨ξ, m⟩`. -/
theorem derivSymbol_apply (m : V) (j : ℕ) (ξ : V) :
    χ.derivSymbol m j ξ = χ.block j ξ * ((inner ℝ ξ m : ℝ) : ℂ) := by
  rw [derivSymbol, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_inner m),
    blockSchwartz_apply, smul_eq_mul, mul_comm]

/-- The kernels of the localised derivative symbols are rescalings of a single kernel. -/
theorem fourierInv_derivSymbol_succ (m : V) (k : ℕ) :
    𝓕⁻ (χ.derivSymbol m (k + 1)) = ((2 : ℂ) ^ k) •
      FourierSchwartz.scaledKernel (χ.derivSymbol m 1) (pow_pos two_pos k) := by
  have hdil : 𝓕⁻ (((2 : ℂ) ^ k)⁻¹ • χ.derivSymbol m (k + 1)) =
      FourierSchwartz.scaledKernel (χ.derivSymbol m 1) (pow_pos two_pos k) := by
    refine fourierInv_eq_scaledKernel _ fun ξ ↦ ?_
    rw [smul_apply, derivSymbol_apply, derivSymbol_apply, block_succ_eq,
      inner_smul_left, smul_eq_mul]
    simp only [RCLike.conj_to_real, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp
  rw [← hdil, FourierTransform.fourierInv_smul, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- The constant of the derivative kernels. -/
def derivConst (m : V) : ℝ≥0∞ :=
  max (eLpNorm ((𝓕⁻ (χ.derivSymbol m 0) : 𝓢(V, ℂ)) : V → ℂ) 1 volume)
    (eLpNorm ((𝓕⁻ (χ.derivSymbol m 1) : 𝓢(V, ℂ)) : V → ℂ) 1 volume)

/-- The constant in the kernel bound for derivatives is finite. -/
theorem derivConst_ne_top (m : V) : χ.derivConst m ≠ ∞ :=
  max_ne_top (FourierSchwartz.eLpNorm_fourierInv_ne_top _ 1)
    (FourierSchwartz.eLpNorm_fourierInv_ne_top _ 1)

/-- The `L¹` norm of the `j`-th localised derivative kernel is at most `C_m 2^j`. -/
theorem eLpNorm_fourierInv_derivSymbol_le (m : V) (j : ℕ) :
    eLpNorm ((𝓕⁻ (χ.derivSymbol m j) : 𝓢(V, ℂ)) : V → ℂ) 1 volume ≤
      χ.derivConst m * weight 1 j := by
  rcases j with _ | k
  · simp [weight, derivConst]
  · have hcoe : ((((2 : ℂ) ^ k) • FourierSchwartz.scaledKernel (χ.derivSymbol m 1)
        (pow_pos two_pos k) : 𝓢(V, ℂ)) : V → ℂ) = ((2 : ℂ) ^ k) •
          (FourierSchwartz.scaledKernel (χ.derivSymbol m 1) (pow_pos two_pos k) : V → ℂ) := rfl
    rw [fourierInv_derivSymbol_succ, hcoe, eLpNorm_const_smul,
      FourierSchwartz.eLpNorm_scaledKernel]
    simp only [one_div, inv_one, ENNReal.toReal_one, sub_self, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    have hw : ‖(2 : ℂ) ^ k‖ₑ ≤ weight 1 (k + 1) := by
      rw [← ofReal_norm, norm_pow, Complex.norm_two, weight, one_mul, Real.rpow_natCast]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ one_le_two k.le_succ)
    rw [mul_comm]
    exact mul_le_mul' (le_max_right _ _) hw

end Cutoff

end Besov

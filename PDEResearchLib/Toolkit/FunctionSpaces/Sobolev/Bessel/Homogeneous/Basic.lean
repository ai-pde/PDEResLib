import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegerOrder
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# Homogeneous Sobolev seminorms `‖u‖_{Ḣˢ}` on the Fourier side

For a finite-dimensional real inner-product space `E` with Lebesgue measure, a complex Banach
(for most results Hilbert) space `F` and `s : ℝ`, the **homogeneous Sobolev seminorm** of a
tempered distribution `u ∈ 𝓢'(E, F)` is

`‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ)^{1/2}`

when the Fourier transform `𝓕u` is a (tempered) locally integrable function, and `∞` otherwise.
Mathlib's convention `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx` is used throughout.

## Main definitions

* `PDEResLib.homogeneousSobolevENorm s u : ℝ≥0∞`: the infimum, over the locally integrable
  functions `g` with `φ • g` integrable and `𝓕u(φ) = ∫ φ(ξ) • g(ξ) dξ` for every Schwartz
  function `φ`, of `(∫ ‖ξ‖^{2s} ‖g(ξ)‖² dξ)^{1/2}`. Such a `g` is unique a.e.
  (`PDEResLib.ae_eq_of_fourier_apply_eq_integral`, in `Sobolev/Basic/Distribution/Tempered.lean`),
  so the infimum is the value at any of them (`PDEResLib.homogeneousSobolevENorm_eq`); it is `∞`
  when there is none.

## Main results

* `homogeneousSobolevENorm_eq`, `homogeneousSobolevENorm_sq_eq`,
  `homogeneousSobolevENorm_eq_eLpNorm`: the seminorm through any Fourier representative;
  `homogeneousSobolevENorm_lt_top_iff`: membership in `Ḣˢ`.
* Seminorm properties: `homogeneousSobolevENorm_zero`, `homogeneousSobolevENorm_smul`,
  `homogeneousSobolevENorm_neg`, `homogeneousSobolevENorm_add_le`, `homogeneousSobolevENorm_sub_le`
  (no hypotheses).
* `L²` functions: `homogeneousSobolevENorm_lp` (`‖u‖_{Ḣˢ}` through the Plancherel transform) and
  `homogeneousSobolevENorm_zero_lp` (`‖u‖_{Ḣ⁰} = ‖u‖_{L²}`).
* Bessel potential spaces `H^{s'}` (`BesselPotentialSpace`):
  `BesselPotentialSpace.homogeneousSobolevENorm_toDistribution` (through `fourierRep`),
  `BesselPotentialSpace.homogeneousSobolevENorm_le_enorm` (`‖u‖_{Ḣˢ} ≤ ‖u‖_{H^{s'}}` for
  `0 ≤ s ≤ s'`), `BesselPotentialSpace.enorm_le_homogeneousSobolevENorm`
  (`‖u‖_{H^{s'}} ≤ ‖u‖_{Ḣˢ}` for `s' ≤ s ≤ 0`), `BesselPotentialSpace.enorm_sq_le`
  (`‖u‖²_{H^s} ≤ 2^s (‖u‖²_{L²} + ‖u‖²_{Ḣˢ})` for `s ≥ 0`) and
  `memSobolev_two_iff_homogeneousSobolevENorm` (`H^s = L² ∩ Ḣˢ` for `s ≥ 0`).
* `homogeneousSobolevENorm_interpolate`: **interpolation**
  `‖u‖_{Ḣ^{(1-θ)s₀+θs₁}} ≤ ‖u‖_{Ḣ^{s₀}}^{1-θ} ‖u‖_{Ḣ^{s₁}}^θ` (`E` nontrivial).
* Schwartz functions: `homogeneousSobolevENorm_schwartz`, `homogeneousSobolevENorm_schwartz_lt_top`.
* On the zero space: `homogeneousSobolevENorm_eq_zero_of_subsingleton` (`‖u‖_{Ḣˢ} = 0`, `s > 0`)
  and `homogeneousSobolevENorm_lt_top_of_subsingleton` (`‖f‖_{Ḣˢ} < ∞`, `s ≥ 0`, `f ∈ L²`).
* `homogeneousSobolevENorm_le_of_tendsto`: lower semicontinuity of `‖·‖_{Ḣᵗ}` (`t ≥ 0`) along `L²`
  convergence; `memWkp_of_homogeneousSobolevENorm_lt_top`: `f ∈ L²` with `‖f‖_{Ḣˢ} < ∞` lies in
  `W^{k,2}` for `k ≤ s` (`L² ∩ Ḣˢ = Hˢ ⊆ Hᵏ`).
* **The link with the physical side** (`PDEResLib.homogeneousWkpENorm`, Frobenius norm
  pointwise): `homogeneousWkpENorm_eq_two_pi_pow_mul`: for every `f ∈ L²(E; F)` and `k : ℕ`,
  `‖D^k f‖_{L²} = (2π)^k ‖f‖_{Ḣᵏ}` in `ℝ≥0∞`, both sides being `∞` simultaneously
  (`MemWkp.homogeneousWkpENorm_eq` is the case `f ∈ W^{k,2}`,
  `two_pi_pow_mul_homogeneousSobolevENorm_le` the inequality `≥`). Consequently
  `memWkp_two_iff_homogeneousWkpENorm_lt_top` (`W^{k,2} = L² ∩ Ẇ^{k,2}`: only the top weak
  differential needs to be in `L²`) and `memWkp_two_iff_homogeneousSobolevENorm_lt_top`
  (`W^{k,2} = L² ∩ Ḣᵏ`).

## Implementation notes

* **Seminorm only.** As on the physical side (`Sobolev/Basic/Homogeneous.lean`), the homogeneous
  space is handled through its seminorm, `homogeneousSobolevENorm s u < ∞` being membership.
  There is no bundled type, no quotient by polynomials and no completeness claim: `Ḣˢ(ℝⁿ)` is
  complete only for `s < n/2` (in the realization by tempered distributions with locally
  integrable Fourier transform), and the estimates of PDE only involve the seminorm.
* **Junk-free.** The definition is an infimum over the representatives of `𝓕u`, hence `∞` when
  `𝓕u` is not a locally integrable function. Integrability of `φ • g` is part of the notion of
  representative, so no Bochner junk value enters the identity `𝓕u(φ) = ∫ φ • g`. (When `g` is
  locally integrable and `∫ ‖ξ‖^{2s} ‖g‖² < ∞`, `φ • g` is automatically integrable for Schwartz
  `φ`, so this is the usual seminorm.)
* **The weight at `ξ = 0`.** The weight is the extended real `‖ξ‖ₑ ^ (2 * s) : ℝ≥0∞`, which at
  `ξ = 0` is `∞` for `s < 0`, `1` for `s = 0` and `0` for `s > 0`: the true value of `|ξ|^{2s}`
  (with `0⁰ = 1`), not a junk value. Since `{0}` is Lebesgue-null as soon as `E ≠ 0`, the value at
  `0` is irrelevant there; it only matters for `E = 0`, and `[Nontrivial E]` is assumed exactly
  where the pointwise identities fail at `ξ = 0` (interpolation).
* The `(2π)^k` in the link theorem comes from Mathlib's normalization of the Fourier transform:
  `𝓕(∂_v f)(ξ) = 2πi⟪ξ, v⟫ 𝓕f(ξ)`.
* The link theorem needs no hypothesis besides `f ∈ L²`. For `f ∈ W^{k,2}` it is
  `MemWkp.lintegral_enorm_toFrobenius_sq`. If only the top differential `D^k f` is known to be in
  `L²` (the lower ones being merely locally integrable), the mollifications `ρ_n ⋆ f` are in
  `W^{k,2}` (their derivatives are `D^j ρ_n ⋆ f`, bounded in `L²` by a Young-type inequality),
  `D^k (ρ_n ⋆ f) = ρ_n ⋆ D^k f`, and Fatou's lemma along an a.e. convergent subsequence of the
  Plancherel transforms gives `(2π)^k ‖f‖_{Ḣᵏ} ≤ ‖D^k f‖_{L²}`; hence `f ∈ H^k = W^{k,2}`.
-/

open MeasureTheory TopologicalSpace Filter TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap Real ContDiff Convolution Topology

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The definition -/

section Definition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **homogeneous Sobolev seminorm** `‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ)^{1/2}` of a tempered
distribution `u`: the infimum, over the locally integrable functions `g` representing the Fourier
transform of `u` (`φ • g` integrable and `𝓕u(φ) = ∫ φ(ξ) • g(ξ) dξ` for every Schwartz `φ`), of
`(∫ ‖ξ‖ₑ^{2s} ‖g(ξ)‖² dξ)^{1/2}`. Representatives are unique a.e., so this is the value at any of
them (`homogeneousSobolevENorm_eq`), and it is `∞` if `𝓕u` has no such representative. -/
def homogeneousSobolevENorm (s : ℝ) (u : 𝓢'(E, F)) : ℝ≥0∞ :=
  ⨅ (g : E → F) (_ : LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ => φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ),
    (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `fun ξ : E => ‖ξ‖ₑ ^ (2 * s)` is measurable. -/
theorem measurable_enorm_rpow [MeasurableSpace E] [OpensMeasurableSpace E] (s : ℝ) :
    Measurable fun ξ : E => ‖ξ‖ₑ ^ (2 * s) :=
  measurable_enorm.pow_const _

variable [CompleteSpace F]

variable {s : ℝ} {u v : 𝓢'(E, F)} {g h : E → F}

/-- **The homogeneous seminorm through a Fourier representative**: if `g` is locally integrable,
`φ • g` is integrable and `𝓕u(φ) = ∫ φ • g` for all Schwartz `φ`, then
`‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖g(ξ)‖² dξ)^{1/2}`. -/
theorem homogeneousSobolevENorm_eq (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ => φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u = (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  refine le_antisymm (iInf₂_le g ⟨hg, fun φ => ⟨hi φ, H φ⟩⟩) (le_iInf₂ fun h hh => ?_)
  have hgh := ae_eq_of_fourier_apply_eq_integral hg hh.1 H fun φ => (hh.2 φ).2
  refine (le_of_eq ?_)
  congr 1
  exact lintegral_congr_ae (hgh.mono fun ξ hξ => by simp only [hξ])

omit [CompleteSpace F] in
/-- Without a Fourier representative, the homogeneous seminorm is `∞`. -/
theorem homogeneousSobolevENorm_of_not
    (h : ¬∃ g : E → F, LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ => φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u = ⊤ :=
  le_antisymm le_top (le_iInf₂ fun g hg => absurd ⟨g, hg⟩ h)

omit [CompleteSpace F] in
/-- A tempered distribution with finite homogeneous seminorm has a Fourier representative. -/
theorem exists_fourier_rep_of_homogeneousSobolevENorm_ne_top
    (h : homogeneousSobolevENorm s u ≠ ⊤) :
    ∃ g : E → F, LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ => φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ := by
  by_contra h'
  exact h (homogeneousSobolevENorm_of_not h')

/-- `‖u‖²_{Ḣˢ} = ∫ ‖ξ‖^{2s} ‖g(ξ)‖² dξ` for a Fourier representative `g` of `u`. -/
theorem homogeneousSobolevENorm_sq_eq (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ => φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u ^ 2 = ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2 := by
  rw [homogeneousSobolevENorm_eq hg hi H, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ### Seminorm properties -/

/-- `‖0‖_{Ḣˢ} = 0`. -/
@[simp]
theorem homogeneousSobolevENorm_zero : homogeneousSobolevENorm s (0 : 𝓢'(E, F)) = 0 := by
  rw [homogeneousSobolevENorm_eq (g := 0) (locallyIntegrable_zero) (fun φ => by simp)
    (fun φ => by simp)]
  simp

omit [CompleteSpace F] in
/-- A scalar multiple of a Fourier representative represents the scalar multiple. -/
private theorem fourier_rep_smul (c : ℂ) (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ => φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    LocallyIntegrable (c • g) volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ => φ ξ • (c • g) ξ) ∧ 𝓕 (c • u) φ = ∫ ξ, φ ξ • (c • g) ξ := by
  refine ⟨hg.smul c, fun φ => ⟨?_, ?_⟩⟩
  · exact ((hi φ).smul c).congr (Eventually.of_forall fun ξ => by
      simp only [Pi.smul_apply, smul_comm (φ ξ) c])
  · rw [FourierSMul.fourier_smul, FunLike.coe_smul, Pi.smul_apply, H,
      ← integral_smul]
    simp only [Pi.smul_apply, smul_comm (φ _) c]

/-- **Homogeneity**: `‖c u‖_{Ḣˢ} = |c| ‖u‖_{Ḣˢ}`. -/
theorem homogeneousSobolevENorm_smul (c : ℂ) (u : 𝓢'(E, F)) :
    homogeneousSobolevENorm s (c • u) = ‖c‖ₑ * homogeneousSobolevENorm s u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : ∃ g : E → F, LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ => φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ
  · obtain ⟨g, hg, H⟩ := h
    obtain ⟨hg', H'⟩ := fourier_rep_smul c hg (fun φ => (H φ).1) (fun φ => (H φ).2)
    rw [homogeneousSobolevENorm_eq hg' (fun φ => (H' φ).1) (fun φ => (H' φ).2),
      homogeneousSobolevENorm_eq hg (fun φ => (H φ).1) (fun φ => (H φ).2)]
    simp only [Pi.smul_apply, enorm_smul, mul_pow, mul_left_comm _ (‖c‖ₑ ^ 2)]
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · rw [homogeneousSobolevENorm_of_not h, ENNReal.mul_top (enorm_ne_zero.2 hc)]
    refine homogeneousSobolevENorm_of_not fun ⟨g, hg, H⟩ => h ⟨c⁻¹ • g, ?_⟩
    have := fourier_rep_smul c⁻¹ hg (fun φ => (H φ).1) (fun φ => (H φ).2)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- `‖-u‖_{Ḣˢ} = ‖u‖_{Ḣˢ}`. -/
@[simp]
theorem homogeneousSobolevENorm_neg (u : 𝓢'(E, F)) :
    homogeneousSobolevENorm s (-u) = homogeneousSobolevENorm s u := by
  rw [← neg_one_smul ℂ u, homogeneousSobolevENorm_smul]
  simp

end Definition

/-! ### `L²` functions -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

/-- The Plancherel transform of `u ∈ L²` represents the Fourier transform of `u`. -/
private theorem fourier_lp_represents (u : Lp F 2 (volume : Measure E)) :
    LocallyIntegrable ((𝓕 u : Lp F 2 (volume : Measure E)) : E → F) volume ∧
      ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ => φ ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) ∧
        𝓕 (u : 𝓢'(E, F)) φ = ∫ ξ, φ ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  refine ⟨(Lp.memLp _).locallyIntegrable one_le_two, fun φ => ⟨?_, ?_⟩⟩
  · exact memLp_one_iff_integrable.1 ((Lp.memLp _).smul (φ.memLp 2 volume))
  · rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]

/-- **The homogeneous seminorm of an `L²` function**:
`‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ)^{1/2}` with the Plancherel transform `𝓕u`. -/
theorem homogeneousSobolevENorm_lp (s : ℝ) (u : Lp F 2 (volume : Measure E)) :
    homogeneousSobolevENorm s (u : 𝓢'(E, F)) =
      (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
  homogeneousSobolevENorm_eq (fourier_lp_represents u).1
    (fun φ => ((fourier_lp_represents u).2 φ).1) fun φ => ((fourier_lp_represents u).2 φ).2

/-- `‖u‖²_{Ḣˢ} = ∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ` for `u ∈ L²`. -/
theorem homogeneousSobolevENorm_lp_sq (s : ℝ) (u : Lp F 2 (volume : Measure E)) :
    homogeneousSobolevENorm s (u : 𝓢'(E, F)) ^ 2 =
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  homogeneousSobolevENorm_sq_eq (fourier_lp_represents u).1
    (fun φ => ((fourier_lp_represents u).2 φ).1) fun φ => ((fourier_lp_represents u).2 φ).2

/-- **`Ḣ⁰ = L²`** (Plancherel): `‖u‖_{Ḣ⁰} = ‖u‖_{L²}`. -/
theorem homogeneousSobolevENorm_zero_lp (u : Lp F 2 (volume : Measure E)) :
    homogeneousSobolevENorm 0 (u : 𝓢'(E, F)) = ‖u‖ₑ := by
  rw [homogeneousSobolevENorm_lp]
  simp only [mul_zero, ENNReal.rpow_zero, one_mul]
  rw [lintegral_enorm_sq_eq_enorm_sq, show ‖(𝓕 u : Lp F 2 (volume : Measure E))‖ₑ = ‖u‖ₑ from
    (Lp.fourierTransformₗᵢ E F).enorm_map u,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end L2

/-! ### Bessel potential spaces -/

section Bessel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {s s' : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖ξ‖^{2s} ≤ (1 + ‖ξ‖²)^{s'}` for `0 ≤ s ≤ s'`. -/
theorem enorm_rpow_le_ofReal_one_add_sq_rpow (hs : 0 ≤ s) (hss' : s ≤ s') (ξ : E) :
    ‖ξ‖ₑ ^ (2 * s) ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s') := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
  calc (‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
        Real.rpow_le_rpow (by positivity) (by linarith) hs
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ s' :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hss'

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(1 + ‖ξ‖²)^s ≤ 2^s (1 + ‖ξ‖^{2s})` for `s ≥ 0`. -/
theorem ofReal_one_add_sq_rpow_le (hs : 0 ≤ s) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) ≤
      ENNReal.ofReal (2 ^ s) * (‖ξ‖ₑ ^ (2 * (0 : ℝ)) + ‖ξ‖ₑ ^ (2 * s)) := by
  rw [mul_zero, ENNReal.rpow_zero, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
  rcases le_total (‖ξ‖ ^ 2) 1 with h | h
  · calc (1 + ‖ξ‖ ^ 2) ^ s ≤ 2 ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ ≤ 2 ^ s * (1 + (‖ξ‖ ^ 2) ^ s) := by
          have := Real.rpow_nonneg (sq_nonneg ‖ξ‖) s
          exact le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + ‖ξ‖ ^ 2) ^ s ≤ (2 * ‖ξ‖ ^ 2) ^ s :=
          Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ = 2 ^ s * (‖ξ‖ ^ 2) ^ s := Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ ≤ 2 ^ s * (1 + (‖ξ‖ ^ 2) ^ s) := by gcongr; linarith

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `∫ (1 + ‖ξ‖²)^s ‖g‖² ≤ 2^s (∫ ‖g‖² + ∫ ‖ξ‖^{2s} ‖g‖²)` for `s ≥ 0`. -/
private theorem lintegral_one_add_sq_rpow_mul_le (hs : 0 ≤ s) {g : E → F}
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖g ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ s) * ((∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (0 : ℝ)) * ‖g ξ‖ₑ ^ 2) +
        ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2) := by
  rw [← lintegral_add_left' (f := fun ξ => ‖ξ‖ₑ ^ (2 * (0 : ℝ)) * ‖g ξ‖ₑ ^ 2)
      ((measurable_enorm_rpow 0).aemeasurable.mul (hg.enorm.pow_const 2)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← add_mul, ← mul_assoc]
  gcongr
  exact ofReal_one_add_sq_rpow_le hs ξ

namespace BesselPotentialSpace

/-- **The homogeneous seminorm on `H^{s'}`**: for `u ∈ H^{s'}` and any `s`,
`‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ)^{1/2}`, with `𝓕u = fourierRep u`. -/
theorem homogeneousSobolevENorm_toDistribution (s : ℝ) (u : BesselPotentialSpace E F s' 2) :
    homogeneousSobolevENorm s u.toDistribution =
      (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖fourierRep u ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
  homogeneousSobolevENorm_eq u.locallyIntegrable_fourierRep u.integrable_smul_fourierRep
    u.fourier_apply_eq_integral

/-- `homogeneousSobolevENorm s u.toDistribution ^ 2` is the integral `∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) *
‖fourierRep u ξ‖ₑ ^ 2`. -/
theorem homogeneousSobolevENorm_toDistribution_sq (s : ℝ) (u : BesselPotentialSpace E F s' 2) :
    homogeneousSobolevENorm s u.toDistribution ^ 2 =
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖fourierRep u ξ‖ₑ ^ 2 :=
  homogeneousSobolevENorm_sq_eq u.locallyIntegrable_fourierRep u.integrable_smul_fourierRep
    u.fourier_apply_eq_integral

/-- `‖u‖_{H^{s'}} = (∫ (1 + ‖ξ‖²)^{s'} ‖𝓕u(ξ)‖² dξ)^{1/2}`. -/
private theorem enorm_eq_rpow (u : BesselPotentialSpace E F s' 2) :
    ‖u‖ₑ = (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s') * ‖fourierRep u ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← enorm_sq_eq_lintegral, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **`H^{s'} ⊆ Ḣˢ` for `0 ≤ s ≤ s'`**: `‖u‖_{Ḣˢ} ≤ ‖u‖_{H^{s'}}`. -/
theorem homogeneousSobolevENorm_le_enorm (hs : 0 ≤ s) (hss' : s ≤ s')
    (u : BesselPotentialSpace E F s' 2) : homogeneousSobolevENorm s u.toDistribution ≤ ‖u‖ₑ := by
  rw [homogeneousSobolevENorm_toDistribution, enorm_eq_rpow]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ => ?_) (by norm_num)
  gcongr
  exact enorm_rpow_le_ofReal_one_add_sq_rpow hs hss' ξ

/-- **`H^s = L² ∩ Ḣˢ` for `s ≥ 0`, quantitatively**:
`‖u‖²_{H^s} ≤ 2^s (‖u‖²_{Ḣ⁰} + ‖u‖²_{Ḣˢ})`, where `‖u‖_{Ḣ⁰} = ‖u‖_{L²}`. -/
theorem enorm_sq_le (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2) :
    ‖u‖ₑ ^ 2 ≤ ENNReal.ofReal (2 ^ s) * (homogeneousSobolevENorm 0 u.toDistribution ^ 2 +
      homogeneousSobolevENorm s u.toDistribution ^ 2) := by
  rw [enorm_sq_eq_lintegral, homogeneousSobolevENorm_toDistribution_sq,
    homogeneousSobolevENorm_toDistribution_sq]
  exact lintegral_one_add_sq_rpow_mul_le hs u.locallyIntegrable_fourierRep.aestronglyMeasurable

end BesselPotentialSpace

/-- **`H^s = L² ∩ Ḣˢ` for `s ≥ 0`**: a tempered distribution is in `H^s` iff its homogeneous
seminorms of orders `0` (the `L²` norm) and `s` are finite. -/
theorem memSobolev_two_iff_homogeneousSobolevENorm (hs : 0 ≤ s) {u : 𝓢'(E, F)} :
    MemSobolev s 2 u ↔ homogeneousSobolevENorm 0 u < ⊤ ∧ homogeneousSobolevENorm s u < ⊤ := by
  refine ⟨fun h => ?_, fun ⟨h0, hs'⟩ => ?_⟩
  · set v := BesselPotentialSpace.ofMemSobolev h
    exact ⟨(v.homogeneousSobolevENorm_le_enorm le_rfl hs).trans_lt enorm_lt_top,
      (v.homogeneousSobolevENorm_le_enorm hs le_rfl).trans_lt enorm_lt_top⟩
  · obtain ⟨g, hg, H⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top h0.ne
    refine memSobolev_of_fourier_apply_eq_integral
      ((memLp_hsMeasure_iff hg.aestronglyMeasurable).2 ?_) fun φ => (H φ).2
    refine (lintegral_one_add_sq_rpow_mul_le hs hg.aestronglyMeasurable).trans_lt ?_
    rw [← homogeneousSobolevENorm_sq_eq (s := 0) hg (fun φ => (H φ).1) (fun φ => (H φ).2),
      ← homogeneousSobolevENorm_sq_eq (s := s) hg (fun φ => (H φ).1) (fun φ => (H φ).2)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.pow_lt_top h0, ENNReal.pow_lt_top hs'⟩)

/-! ### Schwartz functions -/

/-- Schwartz functions have finite homogeneous seminorms of every order `s ≥ 0`. -/
theorem homogeneousSobolevENorm_schwartz_lt_top (hs : 0 ≤ s) (φ : 𝓢(E, F)) :
    homogeneousSobolevENorm s (φ : 𝓢'(E, F)) < ⊤ :=
  (BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hs le_rfl
    (BesselPotentialSpace.ofSchwartz φ : BesselPotentialSpace E F s 2)).trans_lt enorm_lt_top

end Bessel

/-! ### Interpolation -/

section Interpolation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

end Interpolation

/-! ### The link with the physical side -/

section Link

open Set Metric Function

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {k : ℕ} {f : E → F}

end Link

/-! ### The zero space, `L²` limits and `L² ∩ Ḣˢ ⊆ Hᵏ` -/

section Limits

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f : E → F}

end Limits

end PDEResLib

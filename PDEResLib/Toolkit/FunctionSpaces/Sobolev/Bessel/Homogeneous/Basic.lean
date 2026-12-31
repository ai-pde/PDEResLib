import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegerOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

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
      Integrable (fun ξ ↦ φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ),
    (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `fun ξ : E ↦ ‖ξ‖ₑ ^ (2 * s)` is measurable. -/
theorem measurable_enorm_rpow [MeasurableSpace E] [OpensMeasurableSpace E] (s : ℝ) :
    Measurable fun ξ : E ↦ ‖ξ‖ₑ ^ (2 * s) :=
  measurable_eNorm.pow_const _

variable [CompleteSpace F]

variable {s : ℝ} {u v : 𝓢'(E, F)} {g h : E → F}

/-- **The homogeneous seminorm through a Fourier representative**: if `g` is locally integrable,
`φ • g` is integrable and `𝓕u(φ) = ∫ φ • g` for all Schwartz `φ`, then
`‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖g(ξ)‖² dξ)^{1/2}`. -/
theorem homogeneousSobolevENorm_eq (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u = (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  refine le_antisymm (iInf₂_le g ⟨hg, fun φ ↦ ⟨hi φ, H φ⟩⟩) (le_iInf₂ fun h hh ↦ ?_)
  have hgh := ae_eq_of_fourier_apply_eq_integral hg hh.1 H fun φ ↦ (hh.2 φ).2
  refine (le_of_eq ?_)
  congr 1
  exact lintegral_congr_ae (hgh.mono fun ξ hξ ↦ by simp only [hξ])

omit [CompleteSpace F] in
/-- Without a Fourier representative, the homogeneous seminorm is `∞`. -/
theorem homogeneousSobolevENorm_of_not
    (h : ¬∃ g : E → F, LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ ↦ φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u = ⊤ :=
  le_antisymm le_top (le_iInf₂ fun g hg ↦ absurd ⟨g, hg⟩ h)

omit [CompleteSpace F] in
/-- A tempered distribution with finite homogeneous seminorm has a Fourier representative. -/
theorem exists_fourier_rep_of_homogeneousSobolevENorm_ne_top
    (h : homogeneousSobolevENorm s u ≠ ⊤) :
    ∃ g : E → F, LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ ↦ φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ := by
  by_contra h'
  exact h (homogeneousSobolevENorm_of_not h')

/-- `‖u‖²_{Ḣˢ} = ∫ ‖ξ‖^{2s} ‖g(ξ)‖² dξ` for a Fourier representative `g` of `u`. -/
theorem homogeneousSobolevENorm_sq_eq (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u ^ 2 = ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2 := by
  rw [homogeneousSobolevENorm_eq hg hi H, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖u‖_{Ḣˢ}` is the `L²` norm of a Fourier representative for the measure `‖ξ‖^{2s} dξ`. -/
theorem homogeneousSobolevENorm_eq_eLpNorm (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    homogeneousSobolevENorm s u =
      eLpNorm g 2 ((volume : Measure E).withDensity fun ξ ↦ ‖ξ‖ₑ ^ (2 * s)) := by
  rw [homogeneousSobolevENorm_eq hg hi H,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hg.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_enorm_rpow s).aemeasurable
      (hg.aestronglyMeasurable.eNorm.pow_const _)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Pi.mul_apply]

/-! ### Seminorm properties -/

/-- `‖0‖_{Ḣˢ} = 0`. -/
@[simp]
theorem homogeneousSobolevENorm_zero : homogeneousSobolevENorm s (0 : 𝓢'(E, F)) = 0 := by
  rw [homogeneousSobolevENorm_eq (g := 0) (locallyIntegrable_zero) (fun φ ↦ by simp)
    (fun φ ↦ by simp)]
  simp

omit [CompleteSpace F] in
/-- A scalar multiple of a Fourier representative represents the scalar multiple. -/
private theorem fourier_rep_smul (c : ℂ) (hg : LocallyIntegrable g volume)
    (hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • g ξ))
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    LocallyIntegrable (c • g) volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ ↦ φ ξ • (c • g) ξ) ∧ 𝓕 (c • u) φ = ∫ ξ, φ ξ • (c • g) ξ := by
  refine ⟨hg.smul c, fun φ ↦ ⟨?_, ?_⟩⟩
  · exact ((hi φ).smul c).congr (Eventually.of_forall fun ξ ↦ by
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
      Integrable (fun ξ ↦ φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ
  · obtain ⟨g, hg, H⟩ := h
    obtain ⟨hg', H'⟩ := fourier_rep_smul c hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2)
    rw [homogeneousSobolevENorm_eq hg' (fun φ ↦ (H' φ).1) (fun φ ↦ (H' φ).2),
      homogeneousSobolevENorm_eq hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2)]
    simp only [Pi.smul_apply, eNorm_smul, mul_pow, mul_left_comm _ (‖c‖ₑ ^ 2)]
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · rw [homogeneousSobolevENorm_of_not h, ENNReal.mul_top (eNorm_ne_zero.2 hc)]
    refine homogeneousSobolevENorm_of_not fun ⟨g, hg, H⟩ ↦ h ⟨c⁻¹ • g, ?_⟩
    have := fourier_rep_smul c⁻¹ hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- `‖-u‖_{Ḣˢ} = ‖u‖_{Ḣˢ}`. -/
@[simp]
theorem homogeneousSobolevENorm_neg (u : 𝓢'(E, F)) :
    homogeneousSobolevENorm s (-u) = homogeneousSobolevENorm s u := by
  rw [← neg_one_smul ℂ u, homogeneousSobolevENorm_smul]
  simp

/-- **Triangle inequality**: `‖u + v‖_{Ḣˢ} ≤ ‖u‖_{Ḣˢ} + ‖v‖_{Ḣˢ}`. -/
theorem homogeneousSobolevENorm_add_le (u v : 𝓢'(E, F)) :
    homogeneousSobolevENorm s (u + v) ≤
      homogeneousSobolevENorm s u + homogeneousSobolevENorm s v := by
  by_cases hu : homogeneousSobolevENorm s u = ⊤
  · rw [hu, top_add]; exact le_top
  by_cases hv : homogeneousSobolevENorm s v = ⊤
  · rw [hv, add_top]; exact le_top
  obtain ⟨g, hg, Hg⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top hu
  obtain ⟨h, hh, Hh⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top hv
  have hi : ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • (g + h) ξ) := fun φ ↦ by
    exact ((Hg φ).1.add (Hh φ).1).congr (Eventually.of_forall fun ξ ↦ by
      simp only [Pi.add_apply, smul_add])
  have H : ∀ φ : 𝓢(E, ℂ), 𝓕 (u + v) φ = ∫ ξ, φ ξ • (g + h) ξ := fun φ ↦ by
    rw [FourierAdd.fourier_add, FunLike.coe_add, Pi.add_apply, (Hg φ).2, (Hh φ).2,
      ← integral_add (Hg φ).1 (Hh φ).1]
    simp only [Pi.add_apply, smul_add]
  rw [homogeneousSobolevENorm_eq_eLpNorm (hg.add hh) hi H,
    homogeneousSobolevENorm_eq_eLpNorm hg (fun φ ↦ (Hg φ).1) (fun φ ↦ (Hg φ).2),
    homogeneousSobolevENorm_eq_eLpNorm hh (fun φ ↦ (Hh φ).1) (fun φ ↦ (Hh φ).2)]
  exact eLpNorm_add_le one_le_two

/-- `‖u - v‖_{Ḣˢ} ≤ ‖u‖_{Ḣˢ} + ‖v‖_{Ḣˢ}`. -/
theorem homogeneousSobolevENorm_sub_le (u v : 𝓢'(E, F)) :
    homogeneousSobolevENorm s (u - v) ≤
      homogeneousSobolevENorm s u + homogeneousSobolevENorm s v := by
  rw [sub_eq_add_neg, ← homogeneousSobolevENorm_neg (s := s) v]
  exact homogeneousSobolevENorm_add_le u (-v)

/-- `‖u‖_{Ḣˢ} < ∞` iff `𝓕u` has a Fourier representative `g` with `∫ ‖ξ‖^{2s} ‖g‖² < ∞`. -/
theorem homogeneousSobolevENorm_lt_top_iff :
    homogeneousSobolevENorm s u < ⊤ ↔ ∃ g : E → F, LocallyIntegrable g volume ∧
      (∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ) ∧
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2 < ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, H, hfin⟩ ↦ ?_⟩
  · obtain ⟨g, hg, H⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top h.ne
    refine ⟨g, hg, H, ?_⟩
    rw [← homogeneousSobolevENorm_sq_eq hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2)]
    exact ENNReal.pow_lt_top h
  · rw [homogeneousSobolevENorm_eq hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2)]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

end Definition

/-! ### `L²` functions -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

/-- The Plancherel transform of `u ∈ L²` represents the Fourier transform of `u`. -/
private theorem fourier_lp_represents (u : Lp F 2 (volume : Measure E)) :
    LocallyIntegrable ((𝓕 u : Lp F 2 (volume : Measure E)) : E → F) volume ∧
      ∀ φ : 𝓢(E, ℂ), Integrable (fun ξ ↦ φ ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) ∧
        𝓕 (u : 𝓢'(E, F)) φ = ∫ ξ, φ ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  refine ⟨(Lp.memLp _).locallyIntegrable one_le_two, fun φ ↦ ⟨?_, ?_⟩⟩
  · exact memLp_one_iff_integrable.1 ((φ.memLp 2 two_ne_zero volume).smul (Lp.memLp (𝓕 u)))
  · rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]

/-- **The homogeneous seminorm of an `L²` function**:
`‖u‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ)^{1/2}` with the Plancherel transform `𝓕u`. -/
theorem homogeneousSobolevENorm_lp (s : ℝ) (u : Lp F 2 (volume : Measure E)) :
    homogeneousSobolevENorm s (u : 𝓢'(E, F)) =
      (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
  homogeneousSobolevENorm_eq (fourier_lp_represents u).1
    (fun φ ↦ ((fourier_lp_represents u).2 φ).1) fun φ ↦ ((fourier_lp_represents u).2 φ).2

/-- `‖u‖²_{Ḣˢ} = ∫ ‖ξ‖^{2s} ‖𝓕u(ξ)‖² dξ` for `u ∈ L²`. -/
theorem homogeneousSobolevENorm_lp_sq (s : ℝ) (u : Lp F 2 (volume : Measure E)) :
    homogeneousSobolevENorm s (u : 𝓢'(E, F)) ^ 2 =
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  homogeneousSobolevENorm_sq_eq (fourier_lp_represents u).1
    (fun φ ↦ ((fourier_lp_represents u).2 φ).1) fun φ ↦ ((fourier_lp_represents u).2 φ).2

/-- **`Ḣ⁰ = L²`** (Plancherel): `‖u‖_{Ḣ⁰} = ‖u‖_{L²}`. -/
theorem homogeneousSobolevENorm_zero_lp (u : Lp F 2 (volume : Measure E)) :
    homogeneousSobolevENorm 0 (u : 𝓢'(E, F)) = ‖u‖ₑ := by
  rw [homogeneousSobolevENorm_lp]
  simp only [mul_zero, ENNReal.rpow_zero, one_mul]
  rw [lintegral_enorm_sq_eq_enorm_sq, show ‖(𝓕 u : Lp F 2 (volume : Measure E))‖ₑ = ‖u‖ₑ from
    (Lp.fourierTransformₗᵢ E F).eNorm_map u,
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
/-- `(1 + ‖ξ‖²)^{s'} ≤ ‖ξ‖^{2s}` for `s' ≤ s ≤ 0`, including at `ξ = 0` (where the right side is
`∞` for `s < 0` and `1` for `s = 0`). -/
theorem ofReal_one_add_sq_rpow_le_enorm_rpow (hs : s ≤ 0) (hs' : s' ≤ s) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s') ≤ ‖ξ‖ₑ ^ (2 * s) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rcases hs.lt_or_eq with hs | rfl
    · rw [eNorm_zero, ENNReal.zero_rpow_of_neg (by linarith)]
      exact le_top
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, ENNReal.ofReal_one, mul_zero, ENNReal.rpow_zero, le_refl]
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul hpos.le, Real.rpow_two]
    calc (1 + ‖ξ‖ ^ 2) ^ s' ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hs'
      _ ≤ (‖ξ‖ ^ 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs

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
  rw [← lintegral_add_left' (f := fun ξ ↦ ‖ξ‖ₑ ^ (2 * (0 : ℝ)) * ‖g ξ‖ₑ ^ 2)
      ((measurable_enorm_rpow 0).aemeasurable.mul (hg.eNorm.pow_const 2)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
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
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ ?_) (by norm_num)
  gcongr
  exact enorm_rpow_le_ofReal_one_add_sq_rpow hs hss' ξ

/-- **`Ḣˢ ⊆ H^{s'}` for `s' ≤ s ≤ 0`**: `‖u‖_{H^{s'}} ≤ ‖u‖_{Ḣˢ}`. -/
theorem enorm_le_homogeneousSobolevENorm (hs : s ≤ 0) (hs' : s' ≤ s)
    (u : BesselPotentialSpace E F s' 2) : ‖u‖ₑ ≤ homogeneousSobolevENorm s u.toDistribution := by
  rw [homogeneousSobolevENorm_toDistribution, enorm_eq_rpow]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ ?_) (by norm_num)
  gcongr
  exact ofReal_one_add_sq_rpow_le_enorm_rpow hs hs' ξ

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
  refine ⟨fun h ↦ ?_, fun ⟨h0, hs'⟩ ↦ ?_⟩
  · set v := BesselPotentialSpace.ofMemSobolev h
    exact ⟨(v.homogeneousSobolevENorm_le_enorm le_rfl hs).trans_lt eNorm_lt_top,
      (v.homogeneousSobolevENorm_le_enorm hs le_rfl).trans_lt eNorm_lt_top⟩
  · obtain ⟨g, hg, H⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top h0.ne
    refine memSobolev_of_fourier_apply_eq_integral
      ((memLp_hsMeasure_iff hg.aestronglyMeasurable).2 ?_) fun φ ↦ (H φ).2
    refine (lintegral_one_add_sq_rpow_mul_le hs hg.aestronglyMeasurable).trans_lt ?_
    rw [← homogeneousSobolevENorm_sq_eq (s := 0) hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2),
      ← homogeneousSobolevENorm_sq_eq (s := s) hg (fun φ ↦ (H φ).1) (fun φ ↦ (H φ).2)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.pow_lt_top h0, ENNReal.pow_lt_top hs'⟩)

/-! ### Schwartz functions -/

/-- The homogeneous seminorm of a Schwartz function: `‖φ‖_{Ḣˢ} = (∫ ‖ξ‖^{2s} ‖𝓕φ(ξ)‖² dξ)^{1/2}`. -/
theorem homogeneousSobolevENorm_schwartz (s : ℝ) (φ : 𝓢(E, F)) :
    homogeneousSobolevENorm s (φ : 𝓢'(E, F)) =
      (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖(𝓕 φ : 𝓢(E, F)) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← BesselPotentialSpace.toDistribution_ofSchwartz (s := 0) (p := 2) φ,
    BesselPotentialSpace.homogeneousSobolevENorm_toDistribution]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [BesselPotentialSpace.coeFn_fourierRep_ofSchwartz (s := 0) φ] with ξ hξ
  rw [hξ]

/-- Schwartz functions have finite homogeneous seminorms of every order `s ≥ 0`. -/
theorem homogeneousSobolevENorm_schwartz_lt_top (hs : 0 ≤ s) (φ : 𝓢(E, F)) :
    homogeneousSobolevENorm s (φ : 𝓢'(E, F)) < ⊤ :=
  (BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hs le_rfl
    (BesselPotentialSpace.ofSchwartz φ : BesselPotentialSpace E F s 2)).trans_lt eNorm_lt_top

end Bessel

/-! ### Interpolation -/

section Interpolation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise factorization of the integrand for `s = (1 - θ) s₀ + θ s₁` and `ξ ≠ 0`. -/
private theorem enorm_rpow_mul_interpolate (s₀ s₁ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {ξ : E} (hξ : ξ ≠ 0) (N : ℝ≥0∞) :
    ‖ξ‖ₑ ^ (2 * ((1 - θ) * s₀ + θ * s₁)) * N ^ 2 =
      (‖ξ‖ₑ ^ (2 * s₁) * N ^ 2) ^ θ * (‖ξ‖ₑ ^ (2 * s₀) * N ^ 2) ^ (1 - θ) := by
  rw [show 2 * ((1 - θ) * s₀ + θ * s₁) = θ * (2 * s₁) + (1 - θ) * (2 * s₀) by ring]
  exact rpow_mul_sq_interpolate (by rwa [Ne, eNorm_eq_zero]) eNorm_ne_top _ _ hθ0 hθ1 N

/-- **Interpolation of homogeneous seminorms** (`E` nontrivial, so that `{0}` is null): for
`0 < θ < 1`, `‖u‖_{Ḣ^{(1-θ)s₀+θs₁}} ≤ ‖u‖_{Ḣ^{s₀}}^{1-θ} ‖u‖_{Ḣ^{s₁}}^θ`. -/
theorem homogeneousSobolevENorm_interpolate [Nontrivial E] (u : 𝓢'(E, F)) {θ : ℝ} (s₀ s₁ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    homogeneousSobolevENorm ((1 - θ) * s₀ + θ * s₁) u ≤
      homogeneousSobolevENorm s₀ u ^ (1 - θ) * homogeneousSobolevENorm s₁ u ^ θ := by
  by_cases h : ∃ g : E → F, LocallyIntegrable g volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ ↦ φ ξ • g ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • g ξ
  · obtain ⟨g, hg, H⟩ := h
    have hi := fun φ ↦ (H φ).1
    have H' := fun φ ↦ (H φ).2
    rw [homogeneousSobolevENorm_eq hg hi H', homogeneousSobolevENorm_eq hg hi H',
      homogeneousSobolevENorm_eq hg hi H']
    have hm : ∀ t : ℝ, AEMeasurable (fun ξ : E ↦ ‖ξ‖ₑ ^ (2 * t) * ‖g ξ‖ₑ ^ 2) := fun t ↦
      (measurable_enorm_rpow t).aemeasurable.mul (hg.aestronglyMeasurable.eNorm.pow_const 2)
    have hae : (fun ξ ↦ ‖ξ‖ₑ ^ (2 * ((1 - θ) * s₀ + θ * s₁)) * ‖g ξ‖ₑ ^ 2) =ᵐ[volume]
        fun ξ ↦ (‖ξ‖ₑ ^ (2 * s₁) * ‖g ξ‖ₑ ^ 2) ^ θ * (‖ξ‖ₑ ^ (2 * s₀) * ‖g ξ‖ₑ ^ 2) ^ (1 - θ) := by
      have h0 : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
        rw [ae_iff]
        simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
      filter_upwards [h0] with ξ hξ
      exact enorm_rpow_mul_interpolate s₀ s₁ hθ0.le hθ1.le hξ _
    rw [lintegral_congr_ae hae]
    calc _ ≤ ((∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s₁) * ‖g ξ‖ₑ ^ 2) ^ θ *
          (∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s₀) * ‖g ξ‖ₑ ^ 2) ^ (1 - θ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (Inequalities.lintegral_rpow_mul_rpow_le (hm s₁) (hm s₀) hθ0 hθ1)
            (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_comm θ, mul_comm (1 - θ), ENNReal.rpow_mul, ENNReal.rpow_mul,
            mul_comm]
  · rw [homogeneousSobolevENorm_of_not h, homogeneousSobolevENorm_of_not h,
      homogeneousSobolevENorm_of_not h, ENNReal.top_rpow_of_pos (by linarith),
      ENNReal.top_rpow_of_pos hθ0, ENNReal.top_mul_top]

end Interpolation

/-! ### The link with the physical side -/

section Link

open Set Metric Function

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {k : ℕ} {f : E → F}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(2π‖ξ‖)^{2k} = ((2π)^k)² ‖ξ‖^{2k}`. -/
private theorem ofReal_two_pi_mul_pow (ξ : E) :
    ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * k)) =
      ENNReal.ofReal ((2 * π) ^ k) ^ 2 * ‖ξ‖ₑ ^ (2 * (k : ℝ)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow,
    ← pow_mul, mul_comm k 2]

/-- **Link between the physical and the Fourier homogeneous seminorms** on `W^{k,2}`:
for `f ∈ W^{k,2}(E; F)`, `‖D^k f‖_{L²} = (2π)^k ‖f‖_{Ḣᵏ}` (Frobenius norm pointwise). -/
theorem MemWkp.homogeneousWkpENorm_eq (h : MemWkp volume ⊤ 2 k f) :
    homogeneousWkpENorm volume ⊤ 2 k f =
      ENNReal.ofReal ((2 * π) ^ k) * homogeneousSobolevENorm k (h.memLp_top.toLp f : 𝓢'(E, F)) := by
  rw [h.hasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_eq, homogeneousSobolevENorm_lp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        (h.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable), restrict_top_eq]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [h.lintegral_enorm_toFrobenius_sq le_rfl]
  simp_rw [ofReal_two_pi_mul_pow, mul_assoc]
  rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [InnerProductSpace ℂ F] in
/-- Mollification does not increase the homogeneous seminorm. -/
private theorem homogeneousWkpENorm_normed_convolution_le [NormedSpace ℂ F]
    (φ : ContDiffBump (0 : E))
    (hf : MemLp f 2 volume) (hk : 0 < k) {D : (j : ℕ) → E → E [×j]→L[ℝ] F}
    (hD : HasWeakFTaylorSeriesUpTo volume ⊤ k f D) :
    homogeneousWkpENorm volume ⊤ 2 k
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ≤
        homogeneousWkpENorm volume ⊤ 2 k f := by
  set T := ((FrobeniusMultilinear.continuousLinearEquiv E F k).symm :
    (E [×k]→L[ℝ] F) ≃L[ℝ] FrobeniusMultilinear E F k)
  have hT : ∀ A, T A = FrobeniusMultilinear.toFrobenius A := fun A ↦ rfl
  have hsm : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _ φ.contDiff_normed
      (hf.locallyIntegrable one_le_two)
  rw [homogeneousWkpENorm_of_contDiffOn (hsm.of_le (by exact_mod_cast le_top)).contDiffOn,
    hD.homogeneousWkpENorm_eq, restrict_top_eq]
  have heq : (fun x ↦ FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ k
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)) =
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun x ↦ FrobeniusMultilinear.toFrobenius (D k x) := by
    funext x
    rw [hD.iteratedFDeriv_normed_convolution φ le_rfl (by simp), convolution_def,
      convolution_def, ← hT, ← T.integral_comp_comm]
    congr 1
  rw [heq]
  exact eLpNorm_normed_convolution_le φ one_le_two
    (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
      (by simpa using hD.aestronglyMeasurable_top hk))


/-- **Fourier bound by the top weak derivative**: for `f ∈ L²(E; F)`,
`∫ (2π‖ξ‖)^{2k} ‖𝓕f(ξ)‖² dξ ≤ ‖D^k f‖²_{L²}`. The proof mollifies `f` (the mollifications are in
`W^{k,2}`, where the identity holds, and their `k`-th differentials are the mollifications of
`D^k f`) and passes to the limit with Fatou's lemma. -/
private theorem lintegral_fourier_le_homogeneousWkpENorm_sq (hf : MemLp f 2 volume) :
    ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * k)) *
      ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 ≤
        homogeneousWkpENorm volume ⊤ 2 k f ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, pow_zero, ENNReal.ofReal_one, one_mul, homogeneousWkpENorm_zero_order,
      restrict_top_eq]
    rw [lintegral_enorm_fourier_sq, eLpNorm_two_sq hf.aestronglyMeasurable]
    exact (lintegral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx])).le
  by_cases hD : ∃ D, HasWeakFTaylorSeriesUpTo volume ⊤ k f D
  swap
  · rw [homogeneousWkpENorm_of_not hD]
    simp
  obtain ⟨D, hD⟩ := hD
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set fn : ℕ → E → F := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hW : ∀ n, MemLp (fn n) 2 volume := fun n ↦
    (memWkp_normed_convolution (φ n) one_le_two hf k).memLp_top
  have hbound : ∀ n, ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * k)) *
      ‖(𝓕 ((hW n).toLp (fn n)) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 ≤
        homogeneousWkpENorm volume ⊤ 2 k f ^ 2 := fun n ↦ by
    have h := memWkp_normed_convolution (φ n) one_le_two hf k
    rw [← h.lintegral_enorm_toFrobenius_sq le_rfl]
    calc _ = homogeneousWkpENorm volume ⊤ 2 k (fn n) ^ 2 := by
          rw [homogeneousWkpENorm_of_exists ⟨_, h.hasWeakFTaylorSeriesUpTo⟩, restrict_top_eq,
            eLpNorm_two_sq (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
              (h.memLp_weakIteratedFDeriv_top le_rfl).aestronglyMeasurable)]
      _ ≤ _ := by
          gcongr
          exact homogeneousWkpENorm_normed_convolution_le _ hf hk hD
  have htend : Tendsto (fun n ↦ (hW n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn hW f hf).2
      (tendsto_eLpNorm_normed_convolution_sub hφ one_le_two (by norm_num) hf)
  have htendF : Tendsto (fun n ↦ (𝓕 ((hW n).toLp (fn n)) : Lp F 2 (volume : Measure E)))
      atTop (𝓝 (𝓕 (hf.toLp f))) :=
    ((Lp.fourierTransformₗᵢ E F).continuous.tendsto _).comp htend
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp htendF).exists_seq_tendsto_ae
  calc _ = ∫⁻ ξ, liminf (fun i ↦ ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * k)) *
        ‖(𝓕 ((hW (ns i)).toLp (fn (ns i))) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hns] with ξ hξ
        refine (Tendsto.liminf_eq ?_).symm
        exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow ((continuous_eNorm.tendsto _).comp hξ))
          (Or.inr ENNReal.ofReal_ne_top)
    _ ≤ liminf (fun i ↦ ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * k)) *
        ‖(𝓕 ((hW (ns i)).toLp (fn (ns i))) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) atTop :=
        lintegral_liminf_le' fun i ↦ (by fun_prop : Measurable fun ξ : E ↦
          ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * k))).aemeasurable.mul
            ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun i ↦ hbound (ns i))

/-- **`(2π)^k ‖f‖_{Ḣᵏ} ≤ ‖D^k f‖_{L²}`** for every `f ∈ L²(E; F)` (Frobenius norm pointwise). -/
theorem two_pi_pow_mul_homogeneousSobolevENorm_le (hf : MemLp f 2 volume) :
    ENNReal.ofReal ((2 * π) ^ k) * homogeneousSobolevENorm k (hf.toLp f : 𝓢'(E, F)) ≤
      homogeneousWkpENorm volume ⊤ 2 k f := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, homogeneousSobolevENorm_lp_sq,
    ← lintegral_const_mul' _ _ (by simp)]
  simp_rw [← mul_assoc, ← ofReal_two_pi_mul_pow]
  exact lintegral_fourier_le_homogeneousWkpENorm_sq hf

/-- **`W^{k,2} = L² ∩ Ḣᵏ`**: `f ∈ L²(E; F)` is in `W^{k,2}` iff `‖f‖_{Ḣᵏ} < ∞`. -/
theorem memWkp_two_iff_homogeneousSobolevENorm_lt_top (hf : MemLp f 2 volume) :
    MemWkp volume ⊤ 2 k f ↔ homogeneousSobolevENorm k (hf.toLp f : 𝓢'(E, F)) < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ memWkp_of_memSobolev hf
    ((memSobolev_two_iff_homogeneousSobolevENorm (Nat.cast_nonneg k)).2
      ⟨by rw [homogeneousSobolevENorm_zero_lp]; exact eNorm_lt_top, h⟩)⟩
  have h1 := two_pi_pow_mul_homogeneousSobolevENorm_le (k := k) hf
  have h2 : homogeneousWkpENorm volume ⊤ 2 k f < ⊤ := h.homogeneousWkpENorm_lt_top le_rfl
  have hpos : ENNReal.ofReal ((2 * π) ^ k) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  exact (ENNReal.mul_lt_top_iff.1 (h1.trans_lt h2)).elim (fun h ↦ h.2)
    fun h ↦ (h.elim (fun h ↦ absurd h hpos) fun h ↦ h ▸ ENNReal.zero_lt_top)

/-- **`W^{k,2} = L² ∩ Ẇ^{k,2}`**: `f ∈ L²(E; F)` is in `W^{k,2}` iff `‖D^k f‖_{L²} < ∞`, i.e. iff
`f` has weak differentials up to order `k` with the top one in `L²` (no assumption on the
intermediate differentials beyond local integrability). -/
theorem memWkp_two_iff_homogeneousWkpENorm_lt_top (hf : MemLp f 2 volume) :
    MemWkp volume ⊤ 2 k f ↔ homogeneousWkpENorm volume ⊤ 2 k f < ⊤ := by
  refine ⟨fun h ↦ h.homogeneousWkpENorm_lt_top le_rfl, fun h ↦ ?_⟩
  refine (memWkp_two_iff_homogeneousSobolevENorm_lt_top hf).2 ?_
  have h1 := (two_pi_pow_mul_homogeneousSobolevENorm_le (k := k) hf).trans_lt h
  have hpos : ENNReal.ofReal ((2 * π) ^ k) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  exact (ENNReal.mul_lt_top_iff.1 h1).elim (fun h ↦ h.2)
    fun h ↦ (h.elim (fun h ↦ absurd h hpos) fun h ↦ h ▸ ENNReal.zero_lt_top)

/-- **Link between the physical and the Fourier homogeneous seminorms**: for every
`f ∈ L²(E; F)` and `k : ℕ`, `‖D^k f‖_{L²} = (2π)^k ‖f‖_{Ḣᵏ}` (Frobenius norm pointwise), as
extended reals: both sides are finite iff `f ∈ W^{k,2}`. -/
theorem homogeneousWkpENorm_eq_two_pi_pow_mul (hf : MemLp f 2 volume) :
    homogeneousWkpENorm volume ⊤ 2 k f =
      ENNReal.ofReal ((2 * π) ^ k) * homogeneousSobolevENorm k (hf.toLp f : 𝓢'(E, F)) := by
  by_cases h : MemWkp volume ⊤ 2 k f
  · exact h.homogeneousWkpENorm_eq
  · have h1 : homogeneousWkpENorm volume ⊤ 2 k f = ⊤ :=
      not_lt_top_iff.1 fun h' ↦ h ((memWkp_two_iff_homogeneousWkpENorm_lt_top hf).2 h')
    have h2 : homogeneousSobolevENorm k (hf.toLp f : 𝓢'(E, F)) = ⊤ :=
      not_lt_top_iff.1 fun h' ↦ h ((memWkp_two_iff_homogeneousSobolevENorm_lt_top hf).2 h')
    rw [h1, h2, ENNReal.mul_top (by rw [ENNReal.ofReal_ne_zero_iff]; positivity)]

end Link

/-! ### The zero space, `L²` limits and `L² ∩ Ḣˢ ⊆ Hᵏ` -/

section Limits

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f : E → F}

/-- On a trivial space, `‖u‖_{Ḣˢ} = 0` for `s > 0`. -/
theorem homogeneousSobolevENorm_eq_zero_of_subsingleton [Subsingleton E] {s : ℝ} (hs : 0 < s)
    (u : Lp F 2 (volume : Measure E)) : homogeneousSobolevENorm s (u : 𝓢'(E, F)) = 0 := by
  have h : homogeneousSobolevENorm s (u : 𝓢'(E, F)) ^ 2 = 0 := by
    rw [homogeneousSobolevENorm_lp_sq]
    refine (lintegral_congr fun ξ ↦ ?_).trans lintegral_zero
    rw [Subsingleton.elim ξ 0, eNorm_zero, ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
  exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- On the zero space, `‖f‖_{Ḣˢ} < ∞` for every `f ∈ L²` and `s ≥ 0`. -/
theorem homogeneousSobolevENorm_lt_top_of_subsingleton [Subsingleton E] {s : ℝ}
    (hs : 0 ≤ s) (hf : MemLp f 2) : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) < ⊤ := by
  rw [homogeneousSobolevENorm_lp]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
    (b := ∫⁻ ξ, ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ?_
    (lintegral_mono fun ξ ↦ ?_))
  · rw [lintegral_enorm_sq_eq_enorm_sq]
    exact ENNReal.pow_ne_top eNorm_ne_top
  · rw [Subsingleton.elim ξ 0, eNorm_zero]
    refine mul_le_of_le_one_left zero_le ?_
    rcases (mul_nonneg two_pos.le hs).eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.rpow_zero]
    · rw [ENNReal.zero_rpow_of_pos h0]
      exact zero_le_one

/-- For `f ∈ L²(E; F)` with `‖f‖_{Ḣˢ} < ∞` and `k ≤ s`, `f ∈ W^{k,2}` (`L² ∩ Ḣˢ = Hˢ ⊆ Hᵏ`). -/
theorem memWkp_of_homogeneousSobolevENorm_lt_top {s : ℝ} {k : ℕ} (hks : (k : ℝ) ≤ s)
    (hf : MemLp f 2) (h : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) < ⊤) :
    MemWkp volume ⊤ 2 k f := by
  have hs : MemSobolev s 2 (hf.toLp f : 𝓢'(E, F)) :=
    (memSobolev_two_iff_homogeneousSobolevENorm ((Nat.cast_nonneg k).trans hks)).2
      ⟨by rw [homogeneousSobolevENorm_zero_lp]; exact eNorm_lt_top, h⟩
  exact memWkp_of_memSobolev hf (hs.mono hks)

/-- **Lower semicontinuity of `‖·‖_{Ḣᵗ}` on `L²`**, `t ≥ 0`: if `u n → v` in `L²(E; F)` and
`‖u n‖_{Ḣᵗ} ≤ C` for all `n`, then `‖v‖_{Ḣᵗ} ≤ C`. -/
theorem homogeneousSobolevENorm_le_of_tendsto {t : ℝ} (ht : 0 ≤ t)
    {u : ℕ → Lp F 2 (volume : Measure E)} {v : Lp F 2 (volume : Measure E)}
    (hu : Tendsto u atTop (𝓝 v)) {C : ℝ≥0∞}
    (hC : ∀ n, homogeneousSobolevENorm t (u n : 𝓢'(E, F)) ≤ C) :
    homogeneousSobolevENorm t (v : 𝓢'(E, F)) ≤ C := by
  have hF : Tendsto (fun n ↦ (𝓕 (u n) : Lp F 2 (volume : Measure E))) atTop (𝓝 (𝓕 v)) :=
    ((Lp.fourierTransformₗᵢ E F).continuous.tendsto _).comp hu
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, homogeneousSobolevENorm_lp_sq]
  calc _ = ∫⁻ ξ, liminf (fun i ↦ ‖ξ‖ₑ ^ (2 * t) *
        ‖(𝓕 (u (ns i)) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) atTop := by
        refine lintegral_congr_ae (hns.mono fun ξ hξ ↦ (Tendsto.liminf_eq ?_).symm)
        exact ENNReal.Tendsto.const_mul
          (ENNReal.Tendsto.pow ((continuous_eNorm.tendsto _).comp hξ))
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top))
    _ ≤ liminf (fun i ↦ ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * t) *
        ‖(𝓕 (u (ns i)) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) atTop :=
        lintegral_liminf_le' fun i ↦ (measurable_enorm_rpow _).aemeasurable.mul
          ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
    _ ≤ C ^ 2 := liminf_le_of_frequently_le' (Frequently.of_forall fun i ↦ by
        rw [← homogeneousSobolevENorm_lp_sq]
        exact pow_le_pow_left₀ zero_le (hC _) 2)

end Limits

end PDEResLib

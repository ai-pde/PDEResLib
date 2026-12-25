import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Fourier
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.TemperedConstantCoefficientOperator

/-!
# Elliptic regularity in the Bessel potential spaces `H^s`

Let `Q : E → ℂ` be a Fourier symbol with the high-frequency lower bound
`|Q(ξ)| ≥ c ‖ξ‖^m` for `‖ξ‖ ≥ R` (`c > 0`, `R ≥ 1`, `m ≥ 0`). If `𝓕w = Q · 𝓕u`, then

`u ∈ H^s` and `w ∈ H^s` imply `u ∈ H^{s+m}`, with
`‖u‖²_{H^{s+m}} ≤ (1 + R²)^m ‖u‖²_{H^s} + (2^m / c²) ‖w‖²_{H^s}`.

In particular a constant-coefficient elliptic operator `P(∂)` of order `m` gains `m` derivatives:
`u ∈ H^s` and `P(∂)u ∈ H^s` imply `u ∈ H^{s+m}`.

Here `H^s = H^{s,2}` is Mathlib's `TemperedDistribution.MemSobolev s 2`, bundled as
`PDEResLib.BesselPotentialSpace E F s 2`, and `𝓕u` is described by
`BesselPotentialSpace.fourierRep` (`Sobolev/Bessel/Fourier.lean`). Mathlib's Fourier
convention `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx` is used throughout, so `∂^α ↦ (2πiξ)^α`.

## Main results

The elliptic estimate:

* `PDEResLib.lintegral_rpow_add_mul_enorm_sq_le_of_multiplier`: the estimate for functions on the
  Fourier side, `h = Q g` a.e.;
* `BesselPotentialSpace.memSobolev_add_of_fourierRep_ae_eq`,
  `BesselPotentialSpace.norm_sq_le_of_fourierRep_ae_eq`: `𝓕w = Q 𝓕u` a.e. for `u, w ∈ H^s`
  implies `u ∈ H^{s+m}`, with the estimate;
* `PDEResLib.memSobolev_add_of_fourier_eq_smulLeftCLM`,
  `BesselPotentialSpace.norm_sq_le_of_fourier_eq_smulLeftCLM`: the same for the distributional
  identity `𝓕w = Q · 𝓕u`, `Q` of temperate growth.

Constant-coefficient operators `P(∂) = Σ_{|α| ≤ m} c_α ∂^α` on `𝓢'(ℝᵈ, ℂ)`
(`TemperedConstCoeff.constCoeffOp`):

* `PDEResLib.ae_eq_symbol_mul_of_constCoeffOp`,
  `BesselPotentialSpace.fourierRep_constCoeffOp_ae_eq`: `𝓕(P(∂)u) = P(2πiξ) 𝓕u` almost everywhere;
* `PDEResLib.memSobolev_add_of_constCoeffOp`: **elliptic regularity**: if `P(∂)` is elliptic of
  order `m ≥ 1`, `u ∈ H^s` and `P(∂)u ∈ H^s`, then `u ∈ H^{s+m}`;
* `PDEResLib.exists_norm_sq_le_of_constCoeffOp`: the **elliptic estimate**
  `‖u‖²_{H^{s+m}} ≤ (1 + R²)^m ‖u‖²_{H^s} + (2^m / C²) ‖P(∂)u‖²_{H^s}`.

## Implementation notes

The estimate splits the frequency integral into `‖ξ‖ < R`, where `⟨ξ⟩^{2m} ≤ (1 + R²)^m`, and
`‖ξ‖ ≥ R`, where `⟨ξ⟩^{2m} ≤ 2^m ‖ξ‖^{2m} ≤ (2^m / c²) |Q(ξ)|²`. Membership in `H^{s+m}` is then
read off on the Fourier side (`memSobolev_two_iff_lintegral`, `Sobolev/Bessel/Fourier.lean`).
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

/-! ### The pointwise and integrated elliptic estimates -/

section Estimate

/-- **Pointwise elliptic weight estimate.** If `c r^m ≤ q` whenever `r ≥ R ≥ 1`, then
`(1 + r²)^{s+m} a² ≤ (1 + R²)^m (1 + r²)^s a² + (2^m / c²) (1 + r²)^s (q a)²`. -/
theorem one_add_sq_rpow_add_mul_sq_le {s m c R r q : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hq : R ≤ r → c * r ^ m ≤ q) (a : ℝ) :
    (1 + r ^ 2) ^ (s + m) * a ^ 2 ≤
      (1 + R ^ 2) ^ m * ((1 + r ^ 2) ^ s * a ^ 2) +
        2 ^ m / c ^ 2 * ((1 + r ^ 2) ^ s * (q * a) ^ 2) := by
  set t : ℝ := 1 + r ^ 2 with ht
  have htpos : 0 < t := by positivity
  have hts : 0 ≤ t ^ s := Real.rpow_nonneg htpos.le s
  rw [Real.rpow_add htpos]
  by_cases hrR : R ≤ r
  · -- high frequencies: `t^m ≤ 2^m r^{2m} ≤ (2^m / c²) q²`
    have hr1 : 1 ≤ r := hR.trans hrR
    have hq' := hq hrR
    have h1 : t ≤ 2 * r ^ 2 := by
      have : 1 ≤ r ^ 2 := one_le_pow₀ hr1
      rw [ht]; linarith
    have h2 : t ^ m ≤ 2 ^ m * (r ^ m) ^ 2 := by
      calc t ^ m ≤ (2 * r ^ 2) ^ m := Real.rpow_le_rpow htpos.le h1 hm
        _ = 2 ^ m * (r ^ m) ^ 2 := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_pow_comm hr]
    have h3 : r ^ m ≤ q / c := by
      rw [le_div_iff₀ hc]; linarith
    have h4 : (r ^ m) ^ 2 ≤ (q / c) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hr m) h3 2
    have h5 : t ^ m ≤ 2 ^ m / c ^ 2 * q ^ 2 := by
      calc t ^ m ≤ 2 ^ m * (r ^ m) ^ 2 := h2
        _ ≤ 2 ^ m * (q / c) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num) m)
        _ = 2 ^ m / c ^ 2 * q ^ 2 := by field_simp
    have h6 : t ^ s * t ^ m * a ^ 2 ≤ 2 ^ m / c ^ 2 * (t ^ s * (q * a) ^ 2) := by
      calc t ^ s * t ^ m * a ^ 2 ≤ t ^ s * (2 ^ m / c ^ 2 * q ^ 2) * a ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hts) (by positivity)
        _ = 2 ^ m / c ^ 2 * (t ^ s * (q * a) ^ 2) := by ring
    have h7 : 0 ≤ (1 + R ^ 2) ^ m * (t ^ s * a ^ 2) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) m) (by positivity)
    linarith
  · -- low frequencies: `t^m ≤ (1 + R²)^m`
    rw [not_le] at hrR
    have h1 : t ≤ 1 + R ^ 2 := by
      have : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr hrR.le 2
      rw [ht]; linarith
    have h2 : t ^ m ≤ (1 + R ^ 2) ^ m := Real.rpow_le_rpow htpos.le h1 hm
    have h3 : t ^ s * t ^ m * a ^ 2 ≤ (1 + R ^ 2) ^ m * (t ^ s * a ^ 2) := by
      calc t ^ s * t ^ m * a ^ 2 ≤ t ^ s * (1 + R ^ 2) ^ m * a ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hts) (by positivity)
        _ = (1 + R ^ 2) ^ m * (t ^ s * a ^ 2) := by ring
    have h4 : 0 ≤ 2 ^ m / c ^ 2 * (t ^ s * (q * a) ^ 2) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) m) (by positivity)) (by positivity)
    linarith

variable {X F : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Elliptic estimate for functions on the Fourier side.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for
`‖ξ‖ ≥ R ≥ 1` and `h = Q g` almost everywhere, then
`∫ ⟨ξ⟩^{2(s+m)} ‖g‖² ≤ (1 + R²)^m ∫ ⟨ξ⟩^{2s} ‖g‖² + (2^m / c²) ∫ ⟨ξ⟩^{2s} ‖h‖²`,
where `⟨ξ⟩² = 1 + ‖ξ‖²`. -/
theorem lintegral_rpow_add_mul_enorm_sq_le_of_multiplier {μ : Measure X} {s m c R : ℝ}
    (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R) {Q : X → ℂ}
    (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖) {g h : X → F} (hg : AEStronglyMeasurable g μ)
    (hh : h =ᵐ[μ] fun ξ => Q ξ • g ξ) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s + m)) * ‖g ξ‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal ((1 + R ^ 2) ^ m) *
          ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖g ξ‖ₑ ^ 2 ∂μ +
        ENNReal.ofReal (2 ^ m / c ^ 2) *
          ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖h ξ‖ₑ ^ 2 ∂μ := by
  have hmeas : AEMeasurable (fun ξ => ENNReal.ofReal ((1 + R ^ 2) ^ m) *
      (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖g ξ‖ₑ ^ 2)) μ :=
    ((by fun_prop : Measurable fun ξ : X => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)).aemeasurable.mul
      (hg.enorm.pow_const 2)).const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hmeas]
  refine lintegral_mono_ae ?_
  filter_upwards [hh] with ξ hξ
  have hw : ∀ t : ℝ, 0 ≤ (1 + ‖ξ‖ ^ 2) ^ t := fun t => Real.rpow_nonneg (by positivity) t
  rw [hξ, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hw _),
    ← ENNReal.ofReal_mul (hw _), ← ENNReal.ofReal_mul (hw _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (hw _) (by positivity)))
      (mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
        (mul_nonneg (hw _) (by positivity))), norm_smul]
  exact ENNReal.ofReal_le_ofReal
    (one_add_sq_rpow_add_mul_sq_le hm hc hR (norm_nonneg ξ) (hQ ξ) ‖g ξ‖)

/-- **Elliptic regularity for functions on the Fourier side.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for
`‖ξ‖ ≥ R ≥ 1`, `h = Q g` almost everywhere, and `⟨ξ⟩^s g, ⟨ξ⟩^s h ∈ L²`, then
`⟨ξ⟩^{s+m} g ∈ L²`. -/
theorem lintegral_rpow_add_mul_enorm_sq_lt_top_of_multiplier {μ : Measure X} {s m c R : ℝ}
    (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R) {Q : X → ℂ}
    (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖) {g h : X → F} (hg : AEStronglyMeasurable g μ)
    (hh : h =ᵐ[μ] fun ξ => Q ξ • g ξ)
    (hgs : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖g ξ‖ₑ ^ 2 ∂μ < ⊤)
    (hhs : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖h ξ‖ₑ ^ 2 ∂μ < ⊤) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s + m)) * ‖g ξ‖ₑ ^ 2 ∂μ < ⊤ :=
  (lintegral_rpow_add_mul_enorm_sq_le_of_multiplier hm hc hR hQ hg hh).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgs,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhs⟩)

end Estimate

/-! ### Elliptic regularity for Fourier multipliers -/

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

namespace BesselPotentialSpace

variable {s m c R : ℝ} {Q : E → ℂ}

/-- **Elliptic estimate in `H^s`, Fourier-side form.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for `‖ξ‖ ≥ R ≥ 1`
and `𝓕w = Q 𝓕u` almost everywhere, `u, w ∈ H^s`, then
`∫ (1 + ‖ξ‖²)^{s+m} ‖𝓕u(ξ)‖² dξ ≤ (1 + R²)^m ‖u‖²_{H^s} + (2^m / c²) ‖w‖²_{H^s}`. -/
theorem lintegral_fourierRep_le_of_fourierRep_ae_eq (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R)
    (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖) {u w : BesselPotentialSpace E F s 2}
    (hw : (fourierRep w : E → F) =ᵐ[volume] fun ξ => Q ξ • fourierRep u ξ) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s + m)) * ‖fourierRep u ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 + R ^ 2) ^ m) * ‖u‖ₑ ^ 2 +
        ENNReal.ofReal (2 ^ m / c ^ 2) * ‖w‖ₑ ^ 2 := by
  rw [enorm_sq_eq_lintegral u, enorm_sq_eq_lintegral w]
  exact lintegral_rpow_add_mul_enorm_sq_le_of_multiplier hm hc hR hQ
    (u.locallyIntegrable_fourierRep.aestronglyMeasurable) hw

/-- **Elliptic regularity for Fourier multipliers.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for `‖ξ‖ ≥ R ≥ 1`
(`m ≥ 0`), `u, w ∈ H^s` and `𝓕w = Q 𝓕u` almost everywhere, then `u ∈ H^{s+m}`. -/
theorem memSobolev_add_of_fourierRep_ae_eq (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R)
    (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖) {u w : BesselPotentialSpace E F s 2}
    (hw : (fourierRep w : E → F) =ᵐ[volume] fun ξ => Q ξ • fourierRep u ξ) :
    MemSobolev (s + m) 2 u.toDistribution := by
  refine memSobolev_two_iff_lintegral.2 ⟨fourierRep u, u.locallyIntegrable_fourierRep,
    u.fourier_apply_eq_integral, ?_⟩
  refine (lintegral_fourierRep_le_of_fourierRep_ae_eq hm hc hR hQ hw).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top enorm_lt_top), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top enorm_lt_top)⟩

/-- `‖v‖²_{H^t} = ∫ (1 + ‖ξ‖²)^t ‖𝓕u(ξ)‖² dξ` when `v ∈ H^t` and `u ∈ H^s` are the same
distribution. -/
theorem enorm_sq_eq_lintegral_of_toDistribution_eq {t : ℝ} {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} (hv : v.toDistribution = u.toDistribution) :
    ‖v‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖fourierRep u ξ‖ₑ ^ 2 :=
  v.enorm_sq_eq_lintegral_of_ae_eq (fourierRep_ae_eq v u hv)

/-- From an estimate of extended norms to an estimate of real norms. -/
private theorem sq_le_of_enorm {a b c A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ENNReal.ofReal a ^ 2 ≤ ENNReal.ofReal A * ENNReal.ofReal b ^ 2 +
      ENNReal.ofReal B * ENNReal.ofReal c ^ 2) :
    a ^ 2 ≤ A * b ^ 2 + B * c ^ 2 := by
  rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_pow hc,
    ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-- **Elliptic estimate for Fourier multipliers.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for `‖ξ‖ ≥ R ≥ 1`
(`m ≥ 0`), `u, w ∈ H^s` and `𝓕w = Q 𝓕u` almost everywhere, then for `u` viewed in `H^{s+m}`
(as `v`, see `memSobolev_add_of_fourierRep_ae_eq`):
`‖v‖²_{H^{s+m}} ≤ (1 + R²)^m ‖u‖²_{H^s} + (2^m / c²) ‖w‖²_{H^s}`. -/
theorem norm_sq_le_of_fourierRep_ae_eq (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R)
    (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖) {u w : BesselPotentialSpace E F s 2}
    (hw : (fourierRep w : E → F) =ᵐ[volume] fun ξ => Q ξ • fourierRep u ξ)
    {v : BesselPotentialSpace E F (s + m) 2} (hv : v.toDistribution = u.toDistribution) :
    ‖v‖ ^ 2 ≤ (1 + R ^ 2) ^ m * ‖u‖ ^ 2 + 2 ^ m / c ^ 2 * ‖w‖ ^ 2 := by
  have h := lintegral_fourierRep_le_of_fourierRep_ae_eq hm hc hR hQ hw
  rw [← enorm_sq_eq_lintegral_of_toDistribution_eq hv] at h
  simp only [← ofReal_norm] at h
  exact sq_le_of_enorm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (Real.rpow_nonneg (by positivity) _)
    (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)) h

/-- **Elliptic estimate for distributional Fourier multipliers.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for
`‖ξ‖ ≥ R ≥ 1` (`m ≥ 0`), `Q` has temperate growth, `u, w ∈ H^s` and `𝓕w = Q · 𝓕u`, then for `u`
viewed in `H^{s+m}` (as `v`):
`‖v‖²_{H^{s+m}} ≤ (1 + R²)^m ‖u‖²_{H^s} + (2^m / c²) ‖w‖²_{H^s}`. -/
theorem norm_sq_le_of_fourier_eq_smulLeftCLM (hm : 0 ≤ m) (hc : 0 < c) (hR : 1 ≤ R)
    (hQt : Q.HasTemperateGrowth) (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖)
    {u w : BesselPotentialSpace E F s 2}
    (hwu : 𝓕 w.toDistribution = smulLeftCLM F Q (𝓕 u.toDistribution))
    {v : BesselPotentialSpace E F (s + m) 2} (hv : v.toDistribution = u.toDistribution) :
    ‖v‖ ^ 2 ≤ (1 + R ^ 2) ^ m * ‖u‖ ^ 2 + 2 ^ m / c ^ 2 * ‖w‖ ^ 2 :=
  norm_sq_le_of_fourierRep_ae_eq hm hc hR hQ
    (fourierRep_ae_eq_of_fourier_eq hQt hwu) hv

end BesselPotentialSpace

/-- **Elliptic regularity for distributional Fourier multipliers.** If `|Q(ξ)| ≥ c ‖ξ‖^m` for
`‖ξ‖ ≥ R ≥ 1` (`m ≥ 0`), `Q` has temperate growth, `u, w ∈ H^s` and `𝓕w = Q · 𝓕u` as tempered
distributions, then `u ∈ H^{s+m}`. -/
theorem memSobolev_add_of_fourier_eq_smulLeftCLM {s m c R : ℝ} {Q : E → ℂ} (hm : 0 ≤ m)
    (hc : 0 < c) (hR : 1 ≤ R) (hQt : Q.HasTemperateGrowth)
    (hQ : ∀ ξ, R ≤ ‖ξ‖ → c * ‖ξ‖ ^ m ≤ ‖Q ξ‖) {u w : 𝓢'(E, F)} (hu : MemSobolev s 2 u)
    (hw : MemSobolev s 2 w) (hwu : 𝓕 w = smulLeftCLM F Q (𝓕 u)) :
    MemSobolev (s + m) 2 u :=
  BesselPotentialSpace.memSobolev_add_of_fourierRep_ae_eq (u := .ofMemSobolev hu)
    (w := .ofMemSobolev hw) hm hc hR hQ
    (BesselPotentialSpace.fourierRep_ae_eq_of_fourier_eq hQt hwu)

end Multiplier

/-! ### Constant-coefficient elliptic operators -/

section ConstCoeff

open EllipticSymbol TemperedConstCoeff

variable {d : ℕ}

local notation "Eᵈ" => EuclideanSpace ℝ (Fin d)

/-- **The Fourier transform of `P(∂)u`** is `P(2πiξ) 𝓕u` almost everywhere: if `𝓕u` and
`𝓕(P(∂)u)` are the locally integrable functions `g` and `h`, then `h(ξ) = P(2πiξ) g(ξ)` for
almost every `ξ`. -/
theorem ae_eq_symbol_mul_of_constCoeffOp (c : (Fin d → ℕ) → ℝ) (m : ℕ) {u : 𝓢'(Eᵈ, ℂ)}
    {g h : Eᵈ → ℂ} (hgl : LocallyIntegrable g volume)
    (hg : ∀ φ : 𝓢(Eᵈ, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) (hhl : LocallyIntegrable h volume)
    (hh : ∀ φ : 𝓢(Eᵈ, ℂ), 𝓕 (constCoeffOp c m u) φ = ∫ ξ, φ ξ • h ξ) :
    h =ᵐ[volume] fun ξ => symbol (fourierCoeff c) m ((2 * Real.pi) • ξ) * g ξ :=
  ae_eq_mul_of_fourier_eq_smulLeftCLM hgl (by simpa only [smul_eq_mul] using hg) hhl
    (by simpa only [smul_eq_mul] using hh)
    (hasTemperateGrowth_symbol_smul (fourierCoeff c) m (2 * Real.pi))
    (fourier_constCoeffOp c m u)

/-- **The Fourier transform of `P(∂)u`** in Bessel potential spaces: if `u ∈ H^s` and
`v = P(∂)u ∈ H^t`, then `𝓕v = P(2πiξ) 𝓕u` almost everywhere. -/
theorem BesselPotentialSpace.fourierRep_constCoeffOp_ae_eq (c : (Fin d → ℕ) → ℝ) (m : ℕ)
    {s t : ℝ} {u : BesselPotentialSpace Eᵈ ℂ s 2} {v : BesselPotentialSpace Eᵈ ℂ t 2}
    (hv : v.toDistribution = constCoeffOp c m u.toDistribution) :
    (fourierRep v : Eᵈ → ℂ) =ᵐ[volume]
      fun ξ => symbol (fourierCoeff c) m ((2 * Real.pi) • ξ) * fourierRep u ξ :=
  ae_eq_symbol_mul_of_constCoeffOp c m u.locallyIntegrable_fourierRep
    u.fourier_apply_eq_integral v.locallyIntegrable_fourierRep
    (hv ▸ v.fourier_apply_eq_integral)

/-- **Elliptic regularity (gain of `m` derivatives).** If `P(∂) = Σ_{|α| ≤ m} c_α ∂^α` is
elliptic of order `m ≥ 1`, `u ∈ H^s(ℝᵈ)` and `P(∂)u ∈ H^s(ℝᵈ)`, then `u ∈ H^{s+m}(ℝᵈ)`. -/
theorem memSobolev_add_of_constCoeffOp {c : (Fin d → ℕ) → ℝ} {m : ℕ} (hm : 0 < m)
    (hc : IsElliptic c m) {s : ℝ} {u : 𝓢'(Eᵈ, ℂ)} (hu : MemSobolev s 2 u)
    (hPu : MemSobolev s 2 (constCoeffOp c m u)) : MemSobolev (s + m) 2 u := by
  obtain ⟨C, R, hC, hR, hQ⟩ :=
    (isElliptic_fourierCoeff hc).exists_lower_bound_smul hm Real.two_pi_pos
  exact memSobolev_add_of_fourier_eq_smulLeftCLM (m := (m : ℝ)) m.cast_nonneg hC hR
    (hasTemperateGrowth_symbol_smul (fourierCoeff c) m (2 * Real.pi))
    (fun ξ hξ => by simpa only [Real.rpow_natCast] using hQ ξ hξ) hu hPu
    (fourier_constCoeffOp c m u)

/-- **Elliptic estimate for constant-coefficient operators.** If `P(∂) = Σ_{|α| ≤ m} c_α ∂^α` is
elliptic of order `m ≥ 1`, there are `C > 0` and `R ≥ 1` such that for every `u ∈ H^s(ℝᵈ)` with
`P(∂)u ∈ H^s(ℝᵈ)`, viewing `u` in `H^{s+m}` (as `v`, see `memSobolev_add_of_constCoeffOp`),
`‖v‖²_{H^{s+m}} ≤ (1 + R²)^m ‖u‖²_{H^s} + (2^m / C²) ‖P(∂)u‖²_{H^s}`. -/
theorem exists_norm_sq_le_of_constCoeffOp {c : (Fin d → ℕ) → ℝ} {m : ℕ} (hm : 0 < m)
    (hc : IsElliptic c m) (s : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ (u Pu : BesselPotentialSpace Eᵈ ℂ s 2)
      (v : BesselPotentialSpace Eᵈ ℂ (s + m) 2),
      Pu.toDistribution = constCoeffOp c m u.toDistribution →
      v.toDistribution = u.toDistribution →
      ‖v‖ ^ 2 ≤ (1 + R ^ 2) ^ m * ‖u‖ ^ 2 + 2 ^ m / C ^ 2 * ‖Pu‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, hQ⟩ :=
    (isElliptic_fourierCoeff hc).exists_lower_bound_smul hm Real.two_pi_pos
  refine ⟨C, R, hC, hR, fun u Pu v hPu hv => ?_⟩
  have h := BesselPotentialSpace.norm_sq_le_of_fourierRep_ae_eq (m := (m : ℝ)) m.cast_nonneg
    hC hR (fun ξ hξ => by simpa only [Real.rpow_natCast] using hQ ξ hξ)
    (BesselPotentialSpace.fourierRep_constCoeffOp_ae_eq c m hPu) hv
  simpa only [Real.rpow_natCast] using h

end ConstCoeff

end PDEResLib

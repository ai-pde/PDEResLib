import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation
import PDEResLib.Toolkit.FunctionalInequalities.Elementary
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic

/-!
# Ingredients of the vanishing lemma

Lions' vanishing lemma states that a sequence `(uₖ)` bounded in `W^{1,p}(E)`, `1 ≤ p < n = dim E`,
with `sup_y ∫_{B(y,R)} |uₖ|^q → 0` for some `p ≤ q < p* = np/(n - p)`, tends to `0` in `L^r(E)`
for every `q < r < p*`. This file provides its domain-independent ingredients. The lemma itself is
`PDEResLib.tendsto_eLpNorm_zero_of_ball`, in `PDE/WeakLimits/Concentration/VanishingLemma.lean`.

* **Exponent arithmetic** for the intermediate exponent `p₀ = p + pq/n`
  (`PDEResLib.vanishingExponent`): `q < p₀ < p*`, `(p₀ - p)/q = p/n` and
  `1/p₀ = (1 - θ)/q + θ/p*` with `θ = p/p₀`.
* **Interpolation**: `fₖ → 0` in `Lˢ` and `(fₖ)` bounded in `L^t` give `fₖ → 0` in `L^r` for every
  `r` between `s` and `t` (`PDEResLib.tendsto_eLpNorm_zero_of_interpolate`,
  `Sobolev/Compactness/Convex/RellichLq.lean`; the inequality itself is
  `Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`).
* **Global bounds**: `‖f‖_{L^r} ≤ C (‖f‖_{Lᵖ} + ‖Df‖_{Lᵖ})` on `W^{1,p}(E; F)` for all
  `p ≤ r ≤ p*`, with `C` independent of `r`
  (`PDEResLib.MemWkp.exists_eLpNorm_le_of_le_sobolevConjugate`), from the
  Gagliardo–Nirenberg–Sobolev inequality and interpolation.
* **Local bounds**: the uniform bounds on balls of a fixed radius,
  `PDEResLib.exists_eLpNorm_le_ball` (`Sobolev/Compactness/Convex/RellichLq.lean`, every `q < p*`)
  and `PDEResLib.exists_eLpNorm_sobolevConjugate_le_ball`
  (`Sobolev/Compactness/Convex/Sobolev.lean`, `q = p*`, real-valued, `p > 1`).

## Main results

* `PDEResLib.vanishingExponent`, `PDEResLib.lt_vanishingExponent`,
  `PDEResLib.vanishingExponent_lt`, `PDEResLib.vanishingExponent_sub_div`,
  `PDEResLib.inv_vanishingExponent`.
* `PDEResLib.MemWkp.exists_eLpNorm_le_of_le_sobolevConjugate`.

## Implementation notes

The exponents `p` follow Core's Sobolev conjugate (`sobolevConjugate n p : ℝ≥0`); `q` and `p₀`
are real. For `p = 2` the exponent is the classical `p₀ = 2 + 2q/n`.
-/

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Exponent arithmetic -/

/-- The intermediate exponent `p₀ = p + pq/n` of the vanishing lemma, for `W^{1,p}` in dimension
`n` and the concentration exponent `q`. -/
def vanishingExponent (n : ℕ) (p : ℝ≥0) (q : ℝ) : ℝ := p + p * q / n

variable {n : ℕ} {p : ℝ≥0} {q : ℝ}

/-- `q < p₀` for `q < p*` (`0 < p < n`). -/
theorem lt_vanishingExponent (hp : 0 < p) (hpn : p < n) (hq : q < sobolevConjugate n p) :
    q < vanishingExponent n p q := by
  have hp' : (0 : ℝ) < p := hp
  have hpn' : (p : ℝ) < n := by exact_mod_cast hpn
  have hn : (0 : ℝ) < n := hp'.trans hpn'
  rw [coe_sobolevConjugate hpn.le, lt_div_iff₀ (sub_pos.2 hpn')] at hq
  rw [vanishingExponent, ← sub_pos]
  have e : (p : ℝ) + p * q / n - q = (n * p - q * (n - p)) / n := by field_simp; ring
  rw [e]
  exact div_pos (by linarith) hn

/-- `p₀ < p*` for `q < p*` (`0 < p < n`). -/
theorem vanishingExponent_lt (hp : 0 < p) (hpn : p < n) (hq : q < sobolevConjugate n p) :
    vanishingExponent n p q < sobolevConjugate n p := by
  have hp' : (0 : ℝ) < p := hp
  have hpn' : (p : ℝ) < n := by exact_mod_cast hpn
  have hn : (0 : ℝ) < n := hp'.trans hpn'
  rw [coe_sobolevConjugate hpn.le] at hq ⊢
  rw [lt_div_iff₀ (sub_pos.2 hpn')] at hq
  rw [vanishingExponent, lt_div_iff₀ (sub_pos.2 hpn')]
  have e : ((p : ℝ) + p * q / n) * (n - p) = p * (n - p) + p * (q * (n - p)) / n := by
    field_simp
  rw [e]
  have h1 : (p : ℝ) * (q * (n - p)) / n < p * (n * p) / n :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hq hp') hn
  have h2 : (p : ℝ) * (n * p) / n = p * p := by field_simp
  nlinarith

/-- `(p₀ - p)/q = p/n` (`q ≠ 0`, `n ≠ 0`). -/
theorem vanishingExponent_sub_div (hn : 0 < n) (hq : q ≠ 0) :
    (vanishingExponent n p q - p) / q = p / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [vanishingExponent]
  field_simp
  ring

/-- **Interpolation identity** `1/p₀ = (1 - θ)/q + θ/p*` with `θ = p/p₀` (`0 < p < n`, `q > 0`). -/
theorem inv_vanishingExponent (hp : 0 < p) (hpn : p < n) (hq : 0 < q) :
    1 / vanishingExponent n p q = (1 - p / vanishingExponent n p q) / q +
      (p / vanishingExponent n p q) / sobolevConjugate n p := by
  have hp' : (0 : ℝ) < p := hp
  have hpn' : (p : ℝ) < n := by exact_mod_cast hpn
  have hn : (0 : ℝ) < n := hp'.trans hpn'
  have hp0 : 0 < vanishingExponent n p q := by rw [vanishingExponent]; positivity
  rw [coe_sobolevConjugate hpn.le]
  have hnp : (n : ℝ) - p ≠ 0 := (sub_pos.2 hpn').ne'
  unfold vanishingExponent at hp0 ⊢
  field_simp
  ring

/-! ### Global bounds in `L^r`, `p ≤ r ≤ p*` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Bounded sets of `W^{1,p}(E; F)` are bounded in `L^r` for all `p ≤ r ≤ p*`**: for
`1 ≤ p < n = dim E` and `F` finite-dimensional there is `C < ∞` with
`‖f‖_{L^r} ≤ C (‖f‖_{Lᵖ} + ‖Df‖_{Lᵖ})` for every `f ∈ W^{1,p}(E; F)` and every `r` between `p`
and `p* = np/(n - p)`; `C` does not depend on `r`. -/
theorem MemWkp.exists_eLpNorm_le_of_le_sobolevConjugate (hp : 1 ≤ p) (hpn : p < finrank ℝ E) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → F, MemWkp μ ⊤ p 1 f → ∀ r : ℝ≥0∞, (p : ℝ≥0∞) ≤ r →
      r ≤ sobolevConjugate (finrank ℝ E) p →
        eLpNorm f r μ ≤ C * (eLpNorm f p μ + eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨max 1 (SNormLESNormFDerivOfEqConst F μ p), max_ne_top ENNReal.one_ne_top
    ENNReal.coe_ne_top, fun f hf r hpr hrs ↦ ?_⟩
  refine (Inequalities.eLpNorm_le_add_of_le_of_le hf.memLp_top.aestronglyMeasurable
    (by simpa using hp0.ne') hpr hrs).trans ?_
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left zero_le (le_max_left _ _))
    ((hf.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp (by exact_mod_cast hp0.trans hpn)
      (inv_sobolevConjugate hp0 hpn)).trans (mul_le_mul_left (le_max_right _ _) _))

end PDEResLib

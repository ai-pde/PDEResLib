import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Gagliardo–Nirenberg–Sobolev inequality for `C¹_c` functions

Let `E` be a real normed space of finite dimension `n`, equipped with a Haar measure `μ`
(in particular `ℝⁿ = EuclideanSpace ℝ (Fin n)` or `Fin n → ℝ` with Lebesgue measure). For
`1 ≤ p < n` and the Sobolev conjugate `p* = np/(n−p)` (`Inequalities.sobolevConjugate`) there is
`C = C(n,p)` such that every `u ∈ C¹_c(E)` satisfies

  `‖u‖_{L^{p*}} ≤ C ‖Du‖_{L^p}`

(`pde_latex/PDE/FunctionSpaces/SobolevSpace/SobolevInequalities.tex`). The heavy lifting is Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` (general `p`) and
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one` (the endpoint `p = 1`, `p* = n/(n−1)`), proved
there by the classical Evans/Gagliardo "grid-lines" argument (Fubini along coordinate lines and
the fundamental theorem of calculus). This module repackages them in the conventions used by the
problem files:

* `Inequalities.gns_endpoint_eLpNorm`, `Inequalities.gns_endpoint` — the endpoint
  `‖u‖_{L^{n/(n−1)}} ≤ C ‖Du‖_{L¹}` (`n ≥ 2`) in `eLpNorm` form and in the real-integral form
  `(∫ |u|^{n/(n−1)})^{(n−1)/n} ≤ C ∫ ‖Du‖`;
* `Inequalities.gns_eLpNorm`, `Inequalities.gns` — the general case `1 ≤ p < n`,
  `(∫ |u|^{p*})^{1/p*} ≤ C (∫ ‖Du‖^p)^{1/p}`;
* `Inequalities.gns_le_eLpNorm` — for functions supported in a bounded set `s`, the
  Poincaré–Sobolev bound `‖u‖_{L^q} ≤ C(s,p,q) ‖Du‖_{L^p}` for every `0 < q ≤ p*` (Hölder on `s`);
* `Inequalities.gns_of_endpoint` — Evans' derivation of the general case from the endpoint
  inequality, applied to `|u|^γ` with `γ = p(n−1)/(n−p)` (chain rule and Hölder); the endpoint
  inequality is taken as a hypothesis, so this is a self-contained formalization of the classical
  argument;
* specialisations to `EuclideanSpace ℝ (Fin n)` (`gns_euclidean`, `gns_endpoint_euclidean`) and
  to `Fin n → ℝ` (`gns_pi`, `gns_endpoint_pi`); here `‖fderiv ℝ u x‖` is the operator norm of the
  derivative for the norm of the ambient space.

The constants are existential (`∃ C > 0`); they depend only on `E`, `μ`, `p` (and `s`, `q`).
-/

open MeasureTheory Module
open scoped ENNReal NNReal

namespace Inequalities

/-- The Sobolev conjugate exponent `p* = n p / (n − p)`. -/
noncomputable def sobolevConjugate (n : ℕ) (p : ℝ) : ℝ := n * p / (n - p)

theorem sobolevConjugate_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    0 < sobolevConjugate n p := by
  unfold sobolevConjugate
  have hnp : (0 : ℝ) < n - p := by linarith
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  exact div_pos (mul_pos hn hp) hnp

theorem lt_sobolevConjugate {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    p < sobolevConjugate n p := by
  unfold sobolevConjugate
  have hnp : (0 : ℝ) < n - p := by linarith
  rw [lt_div_iff₀ hnp]
  nlinarith

/-- `1/p* = 1/p − 1/n`. -/
theorem inv_sobolevConjugate {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    (sobolevConjugate n p)⁻¹ = p⁻¹ - (n : ℝ)⁻¹ := by
  unfold sobolevConjugate
  have hnp : (0 : ℝ) < n - p := by linarith
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  field_simp

/-- The endpoint exponent: `sobolevConjugate n 1 = n/(n−1)`. -/
theorem sobolevConjugate_one (n : ℕ) : sobolevConjugate n 1 = (n : ℝ) / ((n : ℝ) - 1) := by
  simp [sobolevConjugate]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- `C¹_c` functions lie in every `Lᵖ`. -/
theorem memLp_of_contDiff_hasCompactSupport {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) (q : ℝ≥0∞) : MemLp u q μ :=
  hu.continuous.memLp_of_hasCompactSupport h2u

omit [FiniteDimensional ℝ E] in
/-- The derivative of a `C¹_c` function lies in every `Lᵖ`. -/
theorem memLp_fderiv_of_contDiff_hasCompactSupport {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) (q : ℝ≥0∞) : MemLp (fderiv ℝ u) q μ :=
  (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (h2u.fderiv (𝕜 := ℝ))

omit [FiniteDimensional ℝ E] in
/-- Real-integral expression of `eLpNorm` for `C¹_c` functions and `0 < q < ∞`. -/
theorem eLpNorm_eq_ofReal_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) {q : ℝ} (hq : 0 < q) :
    eLpNorm u (ENNReal.ofReal q) μ = ENNReal.ofReal ((∫ x, |u x| ^ q ∂μ) ^ q⁻¹) := by
  rw [(memLp_of_contDiff_hasCompactSupport μ hu h2u _).eLpNorm_eq_integral_rpow_norm
    (by simpa using hq) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  simp only [Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
/-- Real-integral expression of `eLpNorm (fderiv ℝ u)` for `C¹_c` functions and `0 < p < ∞`. -/
theorem eLpNorm_fderiv_eq_ofReal_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) μ
      = ENNReal.ofReal ((∫ x, ‖fderiv ℝ u x‖ ^ p ∂μ) ^ p⁻¹) := by
  rw [(memLp_fderiv_of_contDiff_hasCompactSupport μ hu h2u _).eLpNorm_eq_integral_rpow_norm
    (by simpa using hp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

omit [FiniteDimensional ℝ E] in
/-- The `L¹` norm of the derivative of a `C¹_c` function as a real integral. -/
theorem eLpNorm_fderiv_one_eq_ofReal_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) :
    eLpNorm (fderiv ℝ u) 1 μ = ENNReal.ofReal (∫ x, ‖fderiv ℝ u x‖ ∂μ) := by
  have h := memLp_fderiv_of_contDiff_hasCompactSupport μ hu h2u 1
  rw [eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_enorm]
  exact memLp_one_iff_integrable.mp h

/-- **Gagliardo–Nirenberg–Sobolev, endpoint `p = 1`** (`eLpNorm` form): if `n = dim E ≥ 2`,
there is `C > 0` with `‖u‖_{L^{n/(n−1)}} ≤ C ‖Du‖_{L¹}` for all `u ∈ C¹_c(E)`. -/
theorem gns_endpoint_eLpNorm (hn : 2 ≤ finrank ℝ E) {q : ℝ}
    (hq : q = (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ u) 1 μ := by
  set n := finrank ℝ E with hn_def
  have hn1 : (1 : ℝ≥0) < n := by exact_mod_cast hn
  have hconj : NNReal.HolderConjugate (n : ℝ≥0) (NNReal.conjExponent n) :=
    NNReal.HolderConjugate.conjExponent hn1
  set K : ℝ≥0 := eLpNormLESNormFDerivOneConst μ (NNReal.conjExponent n)
  refine ⟨(K : ℝ) + 1, by positivity, fun u hu h2u ↦ ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_one μ hu h2u hconj
  have hqq : ENNReal.ofReal q = ((NNReal.conjExponent n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [hq, NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hn1.le]
    simp
  rw [hqq]
  refine le_trans h ?_
  gcongr
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_one]
  exact le_self_add

/-- **Gagliardo–Nirenberg–Sobolev, endpoint `p = 1`** (real-integral form): if `n = dim E ≥ 2`
and `q = n/(n−1)`, there is `C > 0` with `(∫ |u|^q)^{1/q} ≤ C ∫ ‖Du‖` for all `u ∈ C¹_c(E)`. -/
theorem gns_endpoint (hn : 2 ≤ finrank ℝ E) {q : ℝ}
    (hq : q = (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ q ∂μ) ^ q⁻¹ ≤ C * ∫ x, ‖fderiv ℝ u x‖ ∂μ := by
  obtain ⟨C, hC, h⟩ := gns_endpoint_eLpNorm μ hn hq
  have hq0 : 0 < q := by
    rw [hq]
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    apply div_pos <;> linarith
  refine ⟨C, hC, fun u hu h2u ↦ ?_⟩
  have h1 := h u hu h2u
  rw [eLpNorm_eq_ofReal_of_contDiff μ hu h2u hq0, eLpNorm_fderiv_one_eq_ofReal_of_contDiff μ hu h2u,
    ← ENNReal.ofReal_mul hC.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- **Gagliardo–Nirenberg–Sobolev** (`eLpNorm` form): for `1 ≤ p < n = dim E` and
`q = p* = np/(n−p)` there is `C > 0` with `‖u‖_{L^{p*}} ≤ C ‖Du‖_{L^p}` for all `u ∈ C¹_c(E)`. -/
theorem gns_eLpNorm {p q : ℝ} (hp : 1 ≤ p) (hpn : p < finrank ℝ E)
    (hq : q = sobolevConjugate (finrank ℝ E) p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) μ := by
  set n := finrank ℝ E with hn_def
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le hp0 hpn.le
    exact_mod_cast this
  have hq0 : 0 < q := hq ▸ sobolevConjugate_pos hp0 hpn
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp0.le]; simpa using hp
  have hp' : ((q.toNNReal : ℝ≥0) : ℝ)⁻¹ = ((p.toNNReal : ℝ≥0) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ hp0.le, hq]
    exact inv_sobolevConjugate hp0 hpn
  set K : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ p.toNNReal
  refine ⟨(K : ℝ) + 1, by positivity, fun u hu h2u ↦ ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq μ hu h2u hp1 hn0 hp'
  show eLpNorm u (q.toNNReal : ℝ≥0∞) μ
    ≤ ENNReal.ofReal ((K : ℝ) + 1) * eLpNorm (fderiv ℝ u) (p.toNNReal : ℝ≥0∞) μ
  refine le_trans h ?_
  gcongr
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_one]
  exact le_self_add

/-- **Gagliardo–Nirenberg–Sobolev** (real-integral form): for `1 ≤ p < n = dim E` and
`q = p* = np/(n−p)` there is `C > 0` with `(∫ |u|^{p*})^{1/p*} ≤ C (∫ ‖Du‖^p)^{1/p}` for all
`u ∈ C¹_c(E)`. -/
theorem gns {p q : ℝ} (hp : 1 ≤ p) (hpn : p < finrank ℝ E)
    (hq : q = sobolevConjugate (finrank ℝ E) p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ q ∂μ) ^ q⁻¹ ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ p ∂μ) ^ p⁻¹ := by
  obtain ⟨C, hC, h⟩ := gns_eLpNorm μ hp hpn hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hq ▸ sobolevConjugate_pos hp0 hpn
  refine ⟨C, hC, fun u hu h2u ↦ ?_⟩
  have h1 := h u hu h2u
  rw [eLpNorm_eq_ofReal_of_contDiff μ hu h2u hq0, eLpNorm_fderiv_eq_ofReal_of_contDiff μ hu h2u hp0,
    ← ENNReal.ofReal_mul hC.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- **Poincaré–Sobolev on a bounded set** (`eLpNorm` form): for `1 ≤ p < n = dim E`,
`0 < q ≤ p*` and a bounded set `s`, there is `C > 0` with `‖u‖_{L^q} ≤ C ‖Du‖_{L^p}` for all
`C¹` functions `u` supported in `s`. -/
theorem gns_le_eLpNorm {s : Set E} (hs : Bornology.IsBounded s) {p q : ℝ} (hp : 1 ≤ p)
    (hpn : p < finrank ℝ E) (hq0 : 0 < q) (hq : q ≤ sobolevConjugate (finrank ℝ E) p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → Function.support u ⊆ s →
      eLpNorm u (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) μ := by
  set n := finrank ℝ E with hn_def
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp0.le]; simpa using hp
  have hpn' : p.toNNReal < n := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0.le]; simpa using hpn
  have hpq : (p.toNNReal : ℝ)⁻¹ - (n : ℝ)⁻¹ ≤ ((q.toNNReal : ℝ≥0) : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ hp0.le, ← inv_sobolevConjugate hp0 hpn]
    exact inv_anti₀ hq0 hq
  set K : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ μ s p.toNNReal q.toNNReal
  refine ⟨(K : ℝ) + 1, by positivity, fun u hu h2u ↦ ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_le μ hu h2u hp1 hpn' hpq hs
  show eLpNorm u (q.toNNReal : ℝ≥0∞) μ
    ≤ ENNReal.ofReal ((K : ℝ) + 1) * eLpNorm (fderiv ℝ u) (p.toNNReal : ℝ≥0∞) μ
  refine le_trans h ?_
  gcongr
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_one]
  exact le_self_add

end General

section Euclidean

variable {n : ℕ}

/-- GNS on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, real-integral form. -/
theorem gns_euclidean {p q : ℝ} (hp : 1 ≤ p) (hpn : p < n) (hq : q = sobolevConjugate n p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ q) ^ q⁻¹ ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ p) ^ p⁻¹ :=
  gns volume hp (by rwa [finrank_euclideanSpace_fin]) (by rwa [finrank_euclideanSpace_fin])

/-- The endpoint GNS inequality on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n ≥ 2`:
`(∫ |u|^{n/(n−1)})^{(n−1)/n} ≤ C ∫ ‖Du‖`. -/
theorem gns_endpoint_euclidean (hn : 2 ≤ n) {q : ℝ} (hq : q = (n : ℝ) / ((n : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ q) ^ q⁻¹ ≤ C * ∫ x, ‖fderiv ℝ u x‖ :=
  gns_endpoint volume (by rwa [finrank_euclideanSpace_fin]) (by rwa [finrank_euclideanSpace_fin])

/-- GNS on `Fin n → ℝ`, real-integral form (`‖fderiv ℝ u x‖` is the operator norm for the
sup norm on `Fin n → ℝ`). -/
theorem gns_pi {p q : ℝ} (hp : 1 ≤ p) (hpn : p < n) (hq : q = sobolevConjugate n p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ q) ^ q⁻¹ ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ p) ^ p⁻¹ :=
  gns volume hp (by rwa [Module.finrank_fin_fun]) (by rwa [Module.finrank_fin_fun])

/-- The endpoint GNS inequality on `Fin n → ℝ`, `n ≥ 2`. -/
theorem gns_endpoint_pi (hn : 2 ≤ n) {q : ℝ} (hq : q = (n : ℝ) / ((n : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, |u x| ^ q) ^ q⁻¹ ≤ C * ∫ x, ‖fderiv ℝ u x‖ :=
  gns_endpoint volume (by rwa [Module.finrank_fin_fun]) (by rwa [Module.finrank_fin_fun])

end Euclidean

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|u|^γ` is `C¹` for `u ∈ C¹` and `γ > 1`. -/
theorem contDiff_norm_rpow_comp {u : E → ℝ} (hu : ContDiff ℝ 1 u) {γ : ℝ} (hγ : 1 < γ) :
    ContDiff ℝ 1 (fun x ↦ ‖u x‖ ^ γ) :=
  (contDiff_norm_rpow hγ).comp hu

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|u|^γ` has compact support if `u` does (`γ > 0`). -/
theorem hasCompactSupport_norm_rpow_comp {u : E → ℝ} (h2u : HasCompactSupport u) {γ : ℝ}
    (hγ : 0 < γ) : HasCompactSupport (fun x ↦ ‖u x‖ ^ γ) :=
  h2u.comp_left (g := fun t : ℝ ↦ ‖t‖ ^ γ) (by simp [Real.zero_rpow hγ.ne'])

omit [FiniteDimensional ℝ E] in
/-- **GNS from the endpoint inequality** (Evans' argument). If the endpoint inequality
`‖v‖_{L^{n/(n−1)}} ≤ Cₙ ‖Dv‖_{L¹}` holds for all `v ∈ C¹_c(E)` (`n = dim E`), then for
`1 < p < n` and `p* = np/(n−p)` every `u ∈ C¹_c(E)` satisfies
`‖u‖_{L^{p*}} ≤ |Cₙ| γ ‖Du‖_{L^p}` with `γ = p(n−1)/(n−p)`.

Proof: apply the endpoint inequality to `v = |u|^γ ∈ C¹_c`, use
`|D(|u|^γ)| ≤ γ |u|^{γ−1} |Du|` and Hölder with exponents `p' = p/(p−1)`, `p`; since
`γ n/(n−1) = (γ−1) p' = p*`, this gives `‖u‖_{p*}^γ ≤ |Cₙ| γ ‖u‖_{p*}^{γ−1} ‖Du‖_p`. -/
theorem gns_of_endpoint {Cn q₁ : ℝ} (hq₁ : q₁ = (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 1))
    (hend : ∀ v : E → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      (∫ x, |v x| ^ q₁ ∂μ) ^ q₁⁻¹ ≤ Cn * ∫ x, ‖fderiv ℝ v x‖ ∂μ)
    {p q : ℝ} (hp : 1 < p) (hpn : p < finrank ℝ E) (hq : q = sobolevConjugate (finrank ℝ E) p)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    (∫ x, |u x| ^ q ∂μ) ^ q⁻¹
      ≤ |Cn| * (p * ((finrank ℝ E : ℝ) - 1) / ((finrank ℝ E : ℝ) - p))
        * (∫ x, ‖fderiv ℝ u x‖ ^ p ∂μ) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hq ▸ sobolevConjugate_pos hp0 hpn
  have hq' : q = (finrank ℝ E : ℝ) * p / ((finrank ℝ E : ℝ) - p) := hq
  clear hq
  set nr : ℝ := (finrank ℝ E : ℝ) with hnr
  have hnp : 0 < nr - p := by linarith
  have hn1 : 1 < nr := lt_trans hp hpn
  have hp1 : 0 < p - 1 := by linarith
  have hnp' : nr - p ≠ 0 := hnp.ne'
  have hn1' : nr - 1 ≠ 0 := by linarith
  have hp1' : p - 1 ≠ 0 := hp1.ne'
  have hnr0 : nr ≠ 0 := by linarith
  set γ : ℝ := p * (nr - 1) / (nr - p) with hγ_def
  have hγ : 1 < γ := by
    rw [hγ_def, lt_div_iff₀ hnp]; nlinarith
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  -- exponents
  set p' : ℝ := p / (p - 1) with hp'_def
  have hconj : p'.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hγq : γ * q₁ = q := by
    rw [hγ_def, hq₁, hq']; field_simp
  have hγp' : (γ - 1) * p' = q := by
    rw [hγ_def, hp'_def, hq']; field_simp; ring
  have hexp : q⁻¹ = q₁⁻¹ - p'⁻¹ := by
    rw [hq', hq₁, hp'_def]; field_simp; ring
  -- the function `v = |u|^γ`
  set v : E → ℝ := fun x ↦ ‖u x‖ ^ γ with hv_def
  have hv : ContDiff ℝ 1 v := contDiff_norm_rpow_comp hu hγ
  have h2v : HasCompactSupport v := hasCompactSupport_norm_rpow_comp h2u hγ0
  have hvq : ∀ x, |v x| ^ q₁ = |u x| ^ q := by
    intro x
    rw [hv_def]; dsimp only
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _), hγq,
      Real.norm_eq_abs]
  -- pointwise derivative bound
  have hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ γ * ‖u x‖ ^ (γ - 1) * ‖fderiv ℝ u x‖ :=
    fun x ↦ norm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) hγ
  -- integrability
  set w : E → ℝ := fun x ↦ ‖u x‖ ^ (γ - 1) with hw_def
  have hw_cont : Continuous w := (Real.continuous_rpow_const hγ1.le).comp hu.continuous.norm
  have hw_cs : HasCompactSupport w := hasCompactSupport_norm_rpow_comp h2u hγ1
  have hDu_cont : Continuous fun x ↦ ‖fderiv ℝ u x‖ := (hu.continuous_fderiv one_ne_zero).norm
  have hDu_cs : HasCompactSupport fun x ↦ ‖fderiv ℝ u x‖ := (h2u.fderiv (𝕜 := ℝ)).norm
  have hwDu_int : Integrable (fun x ↦ w x * ‖fderiv ℝ u x‖) μ :=
    (hw_cont.mul hDu_cont).integrable_of_hasCompactSupport (hw_cs.mul_right)
  have hDv_int_nonneg : 0 ≤ ∫ x, ‖fderiv ℝ v x‖ ∂μ := integral_nonneg fun x ↦ norm_nonneg _
  -- step 1: the endpoint inequality for `v`
  have h1 := hend v hv h2v
  simp_rw [hvq] at h1
  -- step 2: `∫ ‖Dv‖ ≤ γ ∫ |u|^{γ−1} ‖Du‖`
  have h2 : ∫ x, ‖fderiv ℝ v x‖ ∂μ ≤ γ * ∫ x, w x * ‖fderiv ℝ u x‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
      (hwDu_int.const_mul γ) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc]; exact hDv x
  -- step 3: Hölder
  have h3 : ∫ x, w x * ‖fderiv ℝ u x‖ ∂μ
      ≤ (∫ x, w x ^ p' ∂μ) ^ (1 / p') * (∫ x, ‖fderiv ℝ u x‖ ^ p ∂μ) ^ (1 / p) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
      (hw_cont.memLp_of_hasCompactSupport hw_cs) (hDu_cont.memLp_of_hasCompactSupport hDu_cs)
  have hwp' : ∀ x, w x ^ p' = |u x| ^ q := by
    intro x; rw [hw_def]; dsimp only
    rw [← Real.rpow_mul (norm_nonneg _), hγp', Real.norm_eq_abs]
  simp_rw [hwp', one_div] at h3
  -- combine
  set X : ℝ := ∫ x, |u x| ^ q ∂μ with hX
  set B : ℝ := (∫ x, ‖fderiv ℝ u x‖ ^ p ∂μ) ^ p⁻¹ with hB
  have hX0 : 0 ≤ X := integral_nonneg fun x ↦ by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmain : X ^ q₁⁻¹ ≤ (|Cn| * γ) * (X ^ p'⁻¹ * B) := by
    calc X ^ q₁⁻¹ ≤ Cn * ∫ x, ‖fderiv ℝ v x‖ ∂μ := h1
      _ ≤ |Cn| * ∫ x, ‖fderiv ℝ v x‖ ∂μ :=
          mul_le_mul_of_nonneg_right (le_abs_self Cn) hDv_int_nonneg
      _ ≤ |Cn| * (γ * (X ^ p'⁻¹ * B)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hγ0.le)) (abs_nonneg _)
      _ = (|Cn| * γ) * (X ^ p'⁻¹ * B) := by ring
  rcases hX0.eq_or_lt with hX0' | hXpos
  · rw [← hX0', Real.zero_rpow (inv_ne_zero hq0.ne')]
    positivity
  · rw [hexp, Real.rpow_sub hXpos, div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)]
    calc X ^ q₁⁻¹ ≤ (|Cn| * γ) * (X ^ p'⁻¹ * B) := hmain
      _ = |Cn| * γ * B * X ^ p'⁻¹ := by ring

end Endpoint

end Inequalities

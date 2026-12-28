import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.CriticalOne
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzDomain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Sharpness.LogLogCounterexample

/-!
# Sobolev embeddings on bounded `C^m` domains, `m ≥ 1`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ` and `Ω ⊆ E` a bounded open set with `C^m` boundary (`PDEResLib.HasCkBoundary m Ω`), `m ≥ 1`.
A `C^m` boundary with `m ≥ 1` is a Lipschitz boundary
(`PDEResLib.HasCkBoundary.hasLipschitzBoundary`), and bounded Lipschitz domains have the cone
condition (`PDEResLib.HasLipschitzBoundary.hasConeCondition`), so the embedding theorems for
these classes apply. This file states them for `C^m` domains.

## Main results

* `PDEResLib.HasCkBoundary.exists_eLpNorm_sobolevConjugate_le` (`1 < p < n`, any Banach space of
  values) and `PDEResLib.HasCkBoundary.exists_eLpNorm_sobolevConjugate_one_le` (`p = 1`, real
  values, `n ≥ 2`): **the critical Sobolev embedding** `W^{1,p}(Ω) ↪ L^{p*}(Ω)`,
  `‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`; membership forms
  `PDEResLib.MemWkp.memLp_sobolevConjugate_of_hasCkBoundary` and
  `PDEResLib.MemWkp.memLp_sobolevConjugate_one_of_hasCkBoundary`.
* `PDEResLib.HasCkBoundary.exists_lipschitzOnWith_ae_eq_top`: `f ∈ W^{1,∞}(Ω; F)` has a
  representative which is bounded by `‖f‖_{L^∞(Ω)}` and Lipschitz on `closure Ω` with constant
  `C (‖f‖_{L^∞(Ω)} + ‖Df‖_{L^∞(Ω)})`; `PDEResLib.HasCkBoundary.exists_lipschitzWith_ae_eq_top`:
  for real `f`, one which is bounded and Lipschitz on all of `E`.
* `PDEResLib.exists_hasCkBoundary_memWkp_not_memLp_top`: **the endpoint embedding
  `W^{1,n} ⊆ L^∞` fails on bounded `C^∞` domains** (the ball `B(0, e⁻¹)`, with
  `log log (1/|x|)`), `n ≥ 2`.
-/

open MeasureTheory TopologicalSpace Module Metric
open scoped ENNReal NNReal

namespace PDEResLib

section Critical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Ω : Opens E} {m : ℕ∞}

/-- **The critical Sobolev embedding `W^{1,p}(Ω) ↪ L^{p*}(Ω)` on bounded `C^m` domains**,
`m ≥ 1`, `1 < p < n`: there is `C < ∞` with
`‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for all `f ∈ W^{1,p}(Ω; F)`. -/
theorem HasCkBoundary.exists_eLpNorm_sobolevConjugate_le (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hm : 1 ≤ m) (hΩ : HasCkBoundary m (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0} (hp : 1 < p)
    (hpn : (p : ℝ) < finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    exact_mod_cast (zero_le_one.trans (le_of_lt (by exact_mod_cast hp))).trans_lt hpn)
  exact ((hΩ.hasLipschitzBoundary hm).hasConeCondition hΩb).exists_eLpNorm_sobolevConjugate_le
    μ F hp hpn

/-- **`W^{1,p}(Ω) ⊆ L^{p*}(Ω)`** on bounded `C^m` domains, `m ≥ 1`, `1 < p < n`. -/
theorem MemWkp.memLp_sobolevConjugate_of_hasCkBoundary {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0}
    (hp : 1 < p) (hpn : (p : ℝ) < finrank ℝ E) {f : E → F} (hf : MemWkp μ Ω p 1 f) :
    MemLp f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_le μ F hm hΩb hp hpn
  refine (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2
    (sobolevConjugate_pos (zero_lt_one.trans hp) (by exact_mod_cast hpn)).ne')).2
    ((hmain f hf).trans_lt (ENNReal.mul_lt_top hC ?_))
  exact ENNReal.add_lt_top.2 ⟨hf.memLp.eLpNorm_lt_top,
    (hf.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩

/-- **The critical Sobolev embedding `W^{1,1}(Ω) ↪ L^{n/(n-1)}(Ω)` on bounded `C^m` domains**,
`m ≥ 1`, `n = dim E ≥ 2`: there is `C < ∞` with
`‖f‖_{L^{n/(n-1)}(Ω)} ≤ C (‖f‖_{L¹(Ω)} + ‖Df‖_{L¹(Ω)})` for every real `f ∈ W^{1,1}(Ω)`. -/
theorem HasCkBoundary.exists_eLpNorm_sobolevConjugate_one_le (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → ℝ, MemWkp μ Ω 1 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) ≤
        C * (eLpNorm f 1 (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) 1 (μ.restrict Ω)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact ((hΩ.hasLipschitzBoundary hm).hasConeCondition hΩb).exists_eLpNorm_sobolevConjugate_one_le
    μ hn

/-- **`W^{1,1}(Ω) ⊆ L^{n/(n-1)}(Ω)`** on bounded `C^m` domains, `m ≥ 1`, `n = dim E ≥ 2` (real
values). -/
theorem MemWkp.memLp_sobolevConjugate_one_of_hasCkBoundary {μ : Measure E} [μ.IsAddHaarMeasure]
    (hm : 1 ≤ m) (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hn : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : MemWkp μ Ω 1 1 f) :
    MemLp f (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_one_le μ hm hΩb hn
  refine (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2
    (sobolevConjugate_pos one_pos (by exact_mod_cast Nat.lt_of_succ_le hn)).ne')).2
    ((hmain f hf).trans_lt (ENNReal.mul_lt_top hC ?_))
  exact ENNReal.add_lt_top.2 ⟨hf.memLp.eLpNorm_lt_top,
    (hf.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩

end Critical

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {m : ℕ∞}

/-- **Lipschitz representatives of `W^{1,∞}` functions on bounded `C^m` domains**, `m ≥ 1`: there
is `C ≥ 0` such that every `f ∈ W^{1,∞}(Ω; F)` agrees a.e. on `Ω` with a function `g` which is
bounded on `closure Ω` by `‖f‖_{L^∞(Ω)}` and Lipschitz on `closure Ω` with constant
`C (‖f‖_{L^∞(Ω)} + ‖Df‖_{L^∞(Ω)})`. -/
theorem HasCkBoundary.exists_lipschitzOnWith_ae_eq_top (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ f : E → F, MemWkp μ Ω ⊤ 1 f →
      ∃ g : E → F, g =ᵐ[μ.restrict Ω] f ∧
        (∀ x ∈ closure (Ω : Set E), ‖g x‖ₑ ≤ eLpNorm f ⊤ (μ.restrict Ω)) ∧
        LipschitzOnWith (C * (eLpNorm f ⊤ (μ.restrict Ω) +
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) ⊤ (μ.restrict Ω)).toNNReal) g
          (closure (Ω : Set E)) :=
  (hΩ.hasLipschitzBoundary hm).exists_lipschitzOnWith_ae_eq_top hΩb

/-- **Globally Lipschitz representatives of real `W^{1,∞}` functions on bounded `C^m` domains**,
`m ≥ 1`: there is `C ≥ 0` such that every real `f ∈ W^{1,∞}(Ω)` agrees a.e. on `Ω` with a
function `g : E → ℝ` which is bounded on `E` by `‖f‖_{L^∞(Ω)}` and Lipschitz on `E` with
constant `C (‖f‖_{L^∞(Ω)} + ‖Df‖_{L^∞(Ω)})`. -/
theorem HasCkBoundary.exists_lipschitzWith_ae_eq_top (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ f : E → ℝ, MemWkp μ Ω ⊤ 1 f →
      ∃ g : E → ℝ, g =ᵐ[μ.restrict Ω] f ∧ (∀ x, ‖g x‖ₑ ≤ eLpNorm f ⊤ (μ.restrict Ω)) ∧
        LipschitzWith (C * (eLpNorm f ⊤ (μ.restrict Ω) +
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) ⊤ (μ.restrict Ω)).toNNReal) g :=
  (hΩ.hasLipschitzBoundary hm).exists_lipschitzWith_ae_eq_top hΩb

end Lipschitz

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The endpoint embedding `W^{1,n} ⊆ L^∞` fails on bounded `C^∞` domains**: for
`n = dim E ≥ 2` and every `m`, there is a bounded open `Ω` with `C^m` boundary (the ball
`B(0, e⁻¹)`) and `f ∈ W^{1,n}(Ω)` with `f ∉ L^∞(Ω)`; and no `C < ∞` satisfies
`‖v‖_{L^∞(Ω)} ≤ C (‖v‖_{Lⁿ(Ω)} + ‖Dv‖_{Lⁿ(Ω)})` for all `v ∈ W^{1,n}(Ω)`. -/
theorem exists_hasCkBoundary_memWkp_not_memLp_top (hn : 2 ≤ finrank ℝ E) (m : ℕ∞) :
    ∃ Ω : Opens E, Bornology.IsBounded (Ω : Set E) ∧ HasCkBoundary m (Ω : Set E) ∧
      (∃ f : E → ℝ, MemWkp μ Ω (finrank ℝ E) 1 f ∧ ¬ MemLp f ⊤ (μ.restrict Ω)) ∧
      ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : E → ℝ, MemWkp μ Ω (finrank ℝ E) 1 v →
        eLpNorm v ⊤ (μ.restrict Ω) ≤ C * (eLpNorm v (finrank ℝ E) (μ.restrict Ω) +
          eLpNorm (weakFDeriv μ Ω v) (finrank ℝ E) (μ.restrict Ω)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact ⟨⟨ball 0 (Real.exp (-1)), isOpen_ball⟩, isBounded_ball, hasCkBoundary_ball 0 _ m,
    ⟨_, memWkp_log_neg_log_norm hn, not_memLp_top_log_neg_log_norm⟩, not_exists_eLpNorm_top_le hn⟩

end Endpoint

end PDEResLib

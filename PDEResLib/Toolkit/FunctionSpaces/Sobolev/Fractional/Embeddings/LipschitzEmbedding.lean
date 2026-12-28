import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.ConvexEmbedding
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.LipschitzPaths

/-!
# `W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` on bounded Lipschitz domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. On a bounded open set `Ω` with Lipschitz boundary, every
`f ∈ W^{1,p}(Ω; F)` has finite Gagliardo seminorm of every order `0 ≤ σ < 1`, with
`[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, and `W^{m,p}(Ω) ⊆ W^{s,p}(Ω)` for real
`0 ≤ s ≤ m`.

## Main results

* `PDEResLib.HasLipschitzBoundary.exists_fracDiffENorm_le`: the uniform bound.
* `PDEResLib.MemWkp.fracDiffENorm_lt_top_of_hasLipschitzBoundary`: `[f]_{W^{σ,p}(Ω)} < ∞`.
* `PDEResLib.MemWkp.memWsp_of_hasLipschitzBoundary`: `W^{m,p}(Ω) ⊆ W^{s,p}(Ω)`, `0 ≤ s ≤ m`.

## Implementation notes

* The proof is the shift-cover step `PDEResLib.exists_fracDiffENorm_le_of_shift_cover`
  (`Fractional/Embeddings/ConvexEmbedding.lean`) fed with the shift cover of a bounded Lipschitz
  domain, `PDEResLib.HasLipschitzBoundary.exists_shift_cover` (`Domains/Cone/LipschitzPaths.lean`).
* Domain hypothesis (`Design-Note/FRACTIONAL-DESIGN.md` §9, decided 24 Nov 2026): Lipschitz. The
  cone condition alone does not suffice (on a slit disk a `W^{1,p}` function may jump across the
  slit, which is not allowed in `W^{σ,p}` for `σp ≥ 1`). The sharp class is the `W^{1,p}`-extension
  domains.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f : E → F} {p : ℝ≥0∞}

/-- **`W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` on bounded Lipschitz domains, uniformly, `0 ≤ σ < 1`**: there
is `C < ∞` with `[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every
`f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`. -/
theorem HasLipschitzBoundary.exists_fracDiffENorm_le (hL : HasLipschitzBoundary (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      fracDiffENorm μ Ω p σ f ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  obtain ⟨ι, _, R, d, Λ, r₀, hr₀, hΛ, hRo, hd, hcov, hpath⟩ := hL.exists_shift_cover hb
  refine exists_fracDiffENorm_le_of_shift_cover hb.measure_lt_top.ne
    (fun i ↦ (hRo i).measurableSet) (subset_closure.trans hcov) (fun _ ↦ Λ) hr₀
    (fun ρ hρ hρr ↦ ⟨fun i ↦ (Λ * ρ) • d i, fun i ↦ ?_,
      fun i x hx y hy hxy ↦ hpath i ρ ⟨hρ, hρr⟩ x hx y hy hxy⟩) hp1 hp hσ0 hσ1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hd i)

/-- `W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` on bounded Lipschitz domains: `[f]_{W^{σ,p}(Ω)} < ∞` for
`f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, `0 ≤ σ < 1`. -/
theorem MemWkp.fracDiffENorm_lt_top_of_hasLipschitzBoundary (hf : MemWkp μ Ω p 1 f)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    fracDiffENorm μ Ω p σ f < ⊤ := by
  obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_le (μ := μ) (F := F) hb hp1 hp hσ0 hσ1
  exact (hle f hf).trans_lt (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2
    ⟨hf.memLp.eLpNorm_lt_top, (hf.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩))

/-- **`W^{m,p}(Ω) ⊆ W^{s,p}(Ω)` on bounded Lipschitz domains** for real `0 ≤ s ≤ m`,
`1 ≤ p < ∞`: for noninteger `s`, `k = ⌊s⌋₊ < m`, so `D^k f ∈ W^{1,p}(Ω)` and
`[D^k f]_{W^{fract s, p}(Ω)} < ∞`. -/
theorem MemWkp.memWsp_of_hasLipschitzBoundary {m : ℕ} {s : ℝ} (hf : MemWkp μ Ω p m f)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 ≤ s) (hsm : s ≤ m) : MemWsp μ Ω p s f := by
  refine ⟨hf.of_le (Nat.floor_le_of_le hsm), fun hfr ↦ ?_⟩
  have hlt : (⌊s⌋₊ : ℝ) < s := (Nat.floor_le hs0).lt_of_ne fun h ↦ hfr (by
    rw [← h, Int.fract_natCast])
  have hk : ⌊s⌋₊ + 1 ≤ m := by exact_mod_cast hlt.trans_le hsm
  exact (hf.weakIteratedFDeriv_memWkp hk).fracDiffENorm_lt_top_of_hasLipschitzBoundary hL hb hp1
    hp (Int.fract_nonneg s) (Int.fract_lt_one s)

end PDEResLib

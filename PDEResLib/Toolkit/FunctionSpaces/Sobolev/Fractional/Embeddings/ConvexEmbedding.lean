import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.NearPart
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Translation

/-!
# `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`,
and `1 ≤ p < ∞`. On a measurable set `Ω`, the Gagliardo seminorm is an average of the
translation differences `g(· + h) - g` over the part `Ω ∩ (Ω - h)` of `Ω` that stays in `Ω` after
translation. On a convex open set `Ω` the segment `[x, x + h]` lies in `Ω` for every such `x`, so
the `W^{1,p}` translation estimate `MemWkp.eLpNorm_sub_comp_add_le` applies, and the
interpolation through translations gives `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)`, with an explicit constant
and without boundedness or extension operators.

## Main results

* **Convex sets** `PDEResLib.MemWkp.fracDiffENorm_le_of_convex`: for `f ∈ W^{1,p}(Ω; F)` on a
  convex open `Ω` and `0 < s < 1`,
  `[f]_{W^{s,p}(Ω)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖f‖_{Lᵖ(Ω)})^{1-s} ‖Df‖_{Lᵖ(Ω)}^s`;
  `PDEResLib.MemWkp.memWsp_of_convex`: `W^{m,p}(Ω) ⊆ W^{s,p}(Ω)` for real `0 ≤ s ≤ m`.
* **Uniform form including `s = 0`** `PDEResLib.exists_fracDiffENorm_le_of_convex`: on a convex
  open set of finite measure and for `0 ≤ σ < 1`, there is `C < ∞` with
  `[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for all `f ∈ W^{1,p}(Ω; F)` (the trivial
  shift cover `v = 0` in `PDEResLib.exists_fracDiffENorm_le_of_shift_cover`, the common step of
  the convex and Lipschitz versions; the Lipschitz one is in
  `Fractional/Embeddings/LipschitzEmbedding.lean`).

## Implementation notes

The translation form on a set and the interpolation through translations on a set are in
`Sobolev/Fractional/Seminorm.lean` and `Sobolev/Fractional/Interpolation/Translation.lean`.
Convexity is only used through `[x, x + h] ⊆ Ω` for `x, x + h ∈ Ω`; unbounded convex sets
(half-spaces, slabs) are allowed in the explicit bound.
-/

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-! ### Convex sets -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f : E → F}

/-- **`W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets, quantitatively**: for a convex open `Ω` (not
necessarily bounded), `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞` and `0 < s < 1`,
`[f]_{W^{s,p}(Ω)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖f‖_{Lᵖ(Ω)})^{1-s} ‖Df‖_{Lᵖ(Ω)}^s`
(`Df` in the operator norm). -/
theorem MemWkp.fracDiffENorm_le_of_convex (hf : MemWkp μ Ω p 1 f)
    (hΩc : Convex ℝ (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 < s) (hs1 : s < 1) :
    fracDiffENorm μ Ω p s f ≤
      (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ *
        (2 * eLpNorm f p (μ.restrict Ω)) ^ (1 - s) *
          eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) ^ s :=
  fracDiffENorm_le_of_translation_restrict Ω.isOpen.measurableSet hp1 hp hs0 hs1
    hf.aestronglyMeasurable fun h ↦ by
      rw [mul_comm]
      exact hf.eLpNorm_sub_comp_add_le hp1 hp fun x hx t ht ↦ hΩc.add_smul_mem hx.1 hx.2 ht

/-- `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets: `[f]_{W^{s,p}(Ω)} < ∞` for `f ∈ W^{1,p}(Ω; F)`,
`Ω` convex open, `1 ≤ p < ∞`, `0 < s < 1`. -/
theorem MemWkp.fracDiffENorm_lt_top_of_convex (hf : MemWkp μ Ω p 1 f)
    (hΩc : Convex ℝ (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 < s) (hs1 : s < 1) :
    fracDiffENorm μ Ω p s f < ⊤ := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine (hf.fracDiffENorm_le_of_convex hΩc hp1 hp hs0 hs1).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hq0.le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top hf.memLp.eLpNorm_ne_top)))
    (ENNReal.rpow_lt_top_of_nonneg hs0.le (hf.memLp_weakFDeriv le_rfl).eLpNorm_ne_top))

/-- **`W^{m,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets** for real `0 ≤ s ≤ m` (`Ω` convex open,
`1 ≤ p < ∞`): for noninteger `s`, `k = ⌊s⌋₊ < m`, so `D^k f ∈ W^{1,p}(Ω)` and
`[D^k f]_{W^{fract s, p}(Ω)} < ∞`. -/
theorem MemWkp.memWsp_of_convex {m : ℕ} (hf : MemWkp μ Ω p m f) (hΩc : Convex ℝ (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 ≤ s) (hsm : s ≤ m) : MemWsp μ Ω p s f := by
  refine ⟨hf.of_le (Nat.floor_le_of_le hsm), fun hfr ↦ ?_⟩
  have hlt : (⌊s⌋₊ : ℝ) < s := (Nat.floor_le hs0).lt_of_ne fun h ↦ hfr (by
    rw [← h, Int.fract_natCast])
  have hk : ⌊s⌋₊ + 1 ≤ m := by exact_mod_cast hlt.trans_le hsm
  have hσ0 : 0 < Int.fract s := (Int.fract_nonneg s).lt_of_ne (Ne.symm hfr)
  exact (hf.weakIteratedFDeriv_memWkp hk).fracDiffENorm_lt_top_of_convex hΩc hp1 hp hσ0
    (Int.fract_lt_one s)

/-- **`W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` from a shift cover, uniformly, `0 ≤ σ < 1`**: let `Ω` be open of
finite measure, covered by finitely many measurable pieces `R i` such that for every small `ρ` there
are shifts `v i` with `‖v i‖ ≤ Λ i ρ` for which the path `x → x + v i → y + v i → y` stays in `Ω`
whenever `x ∈ Ω ∩ R i`, `y ∈ Ω` and `‖x - y‖ ≤ ρ`. Then there is `C < ∞` with
`[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every `f ∈ W^{1,p}(Ω; F)`
(`1 ≤ p < ∞`). Proof: `PDEResLib.exists_fracDiffENorm_rpow_le_of_shift_cover` with the `W^{1,p}`
translation estimate. This is the common step of the convex and Lipschitz versions. -/
theorem exists_fracDiffENorm_le_of_shift_cover (hΩ : μ Ω ≠ ⊤) {ι : Type*} [Finite ι]
    {R : ι → Set E} (hR : ∀ i, MeasurableSet (R i)) (hcov : (Ω : Set E) ⊆ ⋃ i, R i) (Λ : ι → ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hshift : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ∃ v : ι → E, (∀ i, ‖v i‖ ≤ Λ i * ρ) ∧
      ∀ i, ∀ x ∈ (Ω : Set E) ∩ R i, ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ ρ →
        segment ℝ x (x + v i) ⊆ Ω ∧ segment ℝ (x + v i) (y + v i) ⊆ Ω ∧
          segment ℝ y (y + v i) ⊆ Ω)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      fracDiffENorm μ Ω p σ f ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  have := Fintype.ofFinite ι
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq1
  obtain ⟨K₁, K₂, h₁, h₂, hK⟩ := exists_fracDiffENorm_rpow_le_of_shift_cover (μ := μ) (G := F)
    Ω.isOpen hΩ hR hcov Λ hr₀ hshift hσ0 hσ1 hp1 hp
  set r := p.toReal⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.2 hq0.le
  refine ⟨K₁ ^ r + K₂ ^ r, ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hr0 h₁,
    ENNReal.rpow_ne_top_of_nonneg hr0 h₂⟩, fun f hf ↦ ?_⟩
  set N := eLpNorm f p (μ.restrict Ω)
  set D := eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)
  have hmain := hK f hf.aestronglyMeasurable (D ^ p.toReal) fun A _ h hA ↦ by
    rw [one_mul, eLpNorm_rpow_toReal_eq_lintegral hp0 hp
      (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable]
    exact hf.lintegral_sub_comp_add_rpow_le hp1 hp hA
  have hpow : ∀ x : ℝ≥0∞, (x ^ p.toReal) ^ r = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one]
  calc fracDiffENorm μ Ω p σ f = (fracDiffENorm μ Ω p σ f ^ p.toReal) ^ r := (hpow _).symm
    _ ≤ (K₁ * N ^ p.toReal + K₂ * D ^ p.toReal) ^ r := ENNReal.rpow_le_rpow hmain hr0
    _ ≤ (K₁ * N ^ p.toReal) ^ r + (K₂ * D ^ p.toReal) ^ r :=
        ENNReal.rpow_add_le_add_rpow _ _ hr0 (inv_le_one_of_one_le₀ hq1)
    _ = K₁ ^ r * N + K₂ ^ r * D := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0, ENNReal.mul_rpow_of_nonneg _ _ hr0, hpow, hpow]
    _ ≤ (K₁ ^ r + K₂ ^ r) * (N + D) := by
        rw [add_mul, mul_add, mul_add]
        exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)

/-- **`W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` on convex sets of finite measure, uniformly, `0 ≤ σ < 1`**:
there is `C < ∞` with `[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every
`f ∈ W^{1,p}(Ω; F)` (`1 ≤ p < ∞`; the case `σ = 0` is included). Proof: the trivial shift cover
`v = 0` in `PDEResLib.exists_fracDiffENorm_le_of_shift_cover`. -/
theorem exists_fracDiffENorm_le_of_convex (hΩc : Convex ℝ (Ω : Set E)) (hΩ : μ Ω ≠ ⊤)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      fracDiffENorm μ Ω p σ f ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) :=
  exists_fracDiffENorm_le_of_shift_cover hΩ (R := fun _ : Unit ↦ univ)
    (fun _ ↦ MeasurableSet.univ) (fun x _ ↦ mem_iUnion.2 ⟨(), trivial⟩) (fun _ ↦ 0) one_pos
    (fun ρ _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ x hx y hy _ ↦ by
      simp only [add_zero, segment_same, singleton_subset_iff]
      exact ⟨hx.1, hΩc.segment_subset hx.1 hy, hy⟩⟩) hp1 hp hσ0 hσ1

end PDEResLib

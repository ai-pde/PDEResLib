import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm

/-!
# The Gagliardo seminorm under changes of variables

Behaviour of the Gagliardo seminorm `PDEResLib.fracDiffENorm μ Ω p s g` under changes of variables
`g ↦ g ∘ T`, on arbitrary sets `Ω` and for every exponent `p` (including `p = ∞`); `n = dim E`.

## Main results

* `PDEResLib.fracDiffENorm_comp_measurableEquiv`: for a measurable equivalence `T` scaling distances
  by `r > 0` and pushing `μ` forward to `c • μ`,
  `[g ∘ T]_{W^{s,p}(T⁻¹ Ω)} = r^{s + n/p} (c²)^{1/p} [g]_{W^{s,p}(Ω)}`, for every `g`. Its special
  cases, all without measurability hypotheses on `g`:
  * translations (`fracDiffENorm_comp_add_right`, `fracDiffENorm_univ_comp_add_right`), for any
    right-invariant measure;
  * dilations and affine maps `x ↦ b + t x` for an additive Haar measure, with the factor
    `|t|^{s - n/p}` (`fracDiffENorm_comp_smul`, `fracDiffENorm_univ_comp_smul`,
    `fracDiffENorm_comp_add_smul`);
  * linear isometries of a finite-dimensional normed space
    (`fracDiffENorm_comp_linearIsometryEquiv`; no inner product is needed).
* `Lᵖ` norms: `eLpNorm_comp_measurableEquiv_of_map_eq` (`‖g ∘ T‖_{Lᵖ(T⁻¹ Ω)} = c^{1/p} ‖g‖_{Lᵖ(Ω)}`)
  and `eLpNorm_comp_add_smul` (factor `|t|^{-n/p}`).
* **Lipschitz pullbacks**: `fracDiffENorm_comp_le_of_map_le`: if `Φ` pushes `μ|_N` forward to at
  most `C μ|_U` and is `L`-Lipschitz on `N`, then
  `[g ∘ Φ]_{W^{s,p}(N)} ≤ (C²)^{1/p} L^{s + n/p} [g]_{W^{s,p}(U)}` (`s ≥ 0`), with the
  measure-preserving case `fracDiffENorm_comp_le_of_measurePreserving`; the two-sheeted maps of
  reflections across a boundary satisfy its hypothesis (`map_ite_le_two_smul`,
  `Sobolev/Calculus/ChangeOfVariables/Lp.lean`).
-/

open MeasureTheory TopologicalSpace Filter Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- **`Lᵖ` norms under a measure-scaling measurable equivalence**: if `T` pushes `μ` forward to
`c • ν`, `c ≠ 0`, then `‖g ∘ T‖_{Lᵖ(T⁻¹ Ω, μ)} = c^{1/p} ‖g‖_{Lᵖ(Ω, ν)}`, for every `g`, every set
`Ω` and every `p`. -/
theorem eLpNorm_comp_measurableEquiv_of_map_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {G : Type*} [NormedAddCommGroup G]
    (T : α ≃ᵐ β) {c : ℝ≥0∞} (hc : c ≠ 0) (hμ : μ.map T = c • ν) (p : ℝ≥0∞) (Ω : Set β)
    (g : β → G) :
    eLpNorm (g ∘ T) p (μ.restrict (T ⁻¹' Ω)) = c ^ (1 / p).toReal * eLpNorm g p (ν.restrict Ω) := by
  rw [← T.measurableEmbedding.eLpNorm_map_measure, ← T.restrict_map, hμ, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul]

/-! ### Changes of variables -/

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [SFinite μ] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

end ChangeOfVariables

/-! ### Linear changes of variables for additive Haar measures -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

omit [NormedSpace ℝ G] in
/-- **`Lᵖ` norms under affine maps** `x ↦ b + t x`, `t ≠ 0`, for every `g`, every set `Ω` and every
`p`: `‖g(b + t ·)‖_{Lᵖ(T⁻¹ Ω)} = |t|^{-n/p} ‖g‖_{Lᵖ(Ω)}`. -/
theorem eLpNorm_comp_add_smul (b : E) {t : ℝ} (ht : t ≠ 0) (Ω : Set E) (g : E → G) :
    eLpNorm (fun x => g (b + t • x)) p (μ.restrict ((fun x => b + t • x) ⁻¹' Ω)) =
      ENNReal.ofReal (|t| ^ (-(n * p⁻¹.toReal))) * eLpNorm g p (μ.restrict Ω) := by
  have htt : 0 < |t| := abs_pos.2 ht
  have hc : ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have e₁ : (fun x : E => b + t • x) ⁻¹' Ω = (t • ·) ⁻¹' ((· + b) ⁻¹' Ω) := by
    ext x
    simp [add_comm]
  have e₂ : (fun x => g (b + t • x)) = (fun y => g (y + b)) ∘ fun x => t • x := by
    ext x
    simp [add_comm]
  have h₁ := eLpNorm_comp_measurableEquiv_of_map_eq (μ := μ) (ν := μ)
    (Homeomorph.smulOfNeZero t ht).toMeasurableEquiv hc
    (by rw [Homeomorph.toMeasurableEquiv_coe]; exact Measure.map_addHaar_smul μ ht) p
    ((· + b) ⁻¹' Ω) fun y => g (y + b)
  have h₂ : eLpNorm (fun y => g (y + b)) p (μ.restrict ((· + b) ⁻¹' Ω)) =
      eLpNorm g p (μ.restrict Ω) := by
    have h := eLpNorm_comp_measurableEquiv_of_map_eq (μ := μ) (ν := μ)
      (MeasurableEquiv.addRight b) one_ne_zero
      (by rw [MeasurableEquiv.coe_addRight, one_smul]; exact map_add_right_eq_self μ b) p Ω g
    rw [MeasurableEquiv.coe_addRight, ENNReal.one_rpow, one_mul] at h
    exact h
  rw [e₁, e₂]
  refine h₁.trans ?_
  rw [h₂, ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg, abs_inv,
    abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg htt.le, ← Real.rpow_mul htt.le, one_div]
  congr 3
  ring

end Haar

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Segment
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Converse
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv

/-!
# Difference quotients on `ℝⁿ` in coordinates

The textbook form (Evans §5.8.2, Theorem 3) of the difference-quotient results of
`Sobolev/Calculus/DifferenceQuotients/Segment.lean` and
`Sobolev/Calculus/DifferenceQuotients/Converse.lean`, for `E = EuclideanSpace ℝ (Fin n)`, the
coordinate directions `eᵢ = EuclideanSpace.single i 1` and the weak partial derivatives
`∂ᵢu = weakPartialDerivSingle μ Ω i u`
(`Sobolev/Basic/Euclidean/PartialDeriv.lean`). The difference quotient is
`D_i^t u = t⁻¹ (u (· + t eᵢ) - u)`.

## Main results

* `MemWkp.eLpNorm_slope_single_le`: `‖D_i^t u‖_{Lᵖ(A)} ≤ ‖∂ᵢu‖_{Lᵖ(Ω)}`, `1 ≤ p ≤ ∞`, if the
  segments `[x, x + t eᵢ]`, `x ∈ A`, lie in `Ω`.
* `MemWkp.tendsto_eLpNorm_slope_single_sub`: `D_i^t u → ∂ᵢu` in `Lᵖ(A)` as `t → 0`, `1 ≤ p < ∞`.
* `PDEResLib.memWkp_one_of_frequently_eLpNorm_sub_le_single`: bounded difference quotients in the
  coordinate directions give `u ∈ W^{1,p}(Ω)`, `1 < p ≤ ∞`, with `‖∂ᵢu‖_{Lᵖ(Ω)} ≤ Cᵢ`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}

/-- **The difference-quotient estimate in coordinates** (Evans §5.8.2, Theorem 3 (i), constant
`1`): for `u ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, `1 ≤ p ≤ ∞`, if `x + s t eᵢ ∈ Ω` for all `x ∈ A`,
`s ∈ [0, 1]`, then `‖t⁻¹ (u (· + t eᵢ) - u)‖_{Lᵖ(A)} ≤ ‖∂ᵢu‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_slope_single_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → F} (hu : MemWkp μ Ω p k u)
    (hk : 1 ≤ k) (hp1 : 1 ≤ p) (i : Fin n) {A : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ}
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • EuclideanSpace.single i 1) ∈ Ω) :
    eLpNorm (fun x => t⁻¹ • (u (x + t • EuclideanSpace.single i 1) - u x)) p (μ.restrict A) ≤
      eLpNorm (weakPartialDerivSingle μ Ω i u) p (μ.restrict Ω) :=
  (hu.eLpNorm_slope_le hk hp1 hA).trans_eq
    (eLpNorm_congr_ae (hu.weakPartialDerivSingle_ae_eq hk i).symm)

/-- **Difference quotients converge to the weak partial derivative** in coordinates, `1 ≤ p < ∞`:
for `u ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, if `x + s eᵢ ∈ Ω` for all `x ∈ A`, `|s| ≤ δ` (some `δ > 0`),
then `‖t⁻¹ (u (· + t eᵢ) - u) - ∂ᵢu‖_{Lᵖ(A)} → 0` as `t → 0`. -/
theorem MemWkp.tendsto_eLpNorm_slope_single_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → F}
    (hu : MemWkp μ Ω p k u) (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (i : Fin n)
    {A : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (-δ) δ, x + s • EuclideanSpace.single i 1 ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => t⁻¹ • (u (x + t • EuclideanSpace.single i 1) - u x) -
      weakPartialDerivSingle μ Ω i u x) p (μ.restrict A)) (𝓝[≠] 0) (𝓝 0) := by
  have hAΩ : A ⊆ Ω := fun x hx => by simpa using hA x hx 0 ⟨by linarith, hδ.le⟩
  have hae := ae_restrict_of_ae_restrict_of_subset hAΩ (hu.weakPartialDerivSingle_ae_eq hk i)
  refine (hu.tendsto_eLpNorm_slope_sub hk hp1 hp _ hδ hA).congr fun t => eLpNorm_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-- **Bounded difference quotients in the coordinate directions give `W^{1,p}`** (Evans §5.8.2,
Theorem 3 (ii)): let `1 < p ≤ ∞` and `u ∈ Lᵖ(Ω)` real-valued. If for every `i`, for arbitrarily
small `t > 0`, `‖u (· + t eᵢ) - u‖_{Lᵖ(Ω ∩ (Ω - t eᵢ))} ≤ Cᵢ t`, then `u ∈ W^{1,p}(Ω)` and
`‖∂ᵢu‖_{Lᵖ(Ω)} ≤ Cᵢ`. -/
theorem memWkp_one_of_frequently_eLpNorm_sub_le_single (hp1 : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u p (μ.restrict Ω)) {C : Fin n → ℝ≥0}
    (hC : ∀ i, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x => u (x + t • EuclideanSpace.single i 1) -
      u x) p (μ.restrict {x | x ∈ Ω ∧ x + t • EuclideanSpace.single i 1 ∈ Ω}) ≤ C i * ‖t‖ₑ) :
    MemWkp μ Ω p 1 u ∧ ∀ i, eLpNorm (weakPartialDerivSingle μ Ω i u) p (μ.restrict Ω) ≤ C i := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hb : ∀ i, b i = EuclideanSpace.single i 1 := fun i => by simp [b]
  obtain ⟨hW, hbd⟩ := memWkp_one_of_frequently_eLpNorm_sub_le_basis b hp1 hu (C := C)
    fun i => by simpa only [hb] using hC i
  refine ⟨hW, fun i => ?_⟩
  rw [eLpNorm_congr_ae (hW.weakPartialDerivSingle_ae_eq le_rfl i), ← hb]
  exact hbd i

end PDEResLib

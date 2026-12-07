import PDEResearchLib.Toolkit.Calculus.Library.LipschitzRegularizedDistance
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The Stein extension operator for special Lipschitz domains

Let `γ : ℝᵐ → ℝ` be Lipschitz, `D = {p : EM m × ℝ | p.2 < γ p.1}` the open subgraph and
`D⁺ = {γ p.1 < p.2}` the open supergraph. With the regularized distance `δ` of
`LipschitzGraph.regDist_spec`, nodes `λᵢ = 32 + i` (`i ≤ K`) and coefficients `aᵢ` with the moment
conditions `Σᵢ aᵢ λᵢʲ = [j = 0]` (`j ≤ K`), the (discrete) Stein extension of `F` is

  `𝔈F(x) = Σᵢ aᵢ F(x − λᵢ δ(x) e)`,   `e = (0, 1)`,   `x ∈ D⁺`.

This file proves the structural formula for the iterated derivatives of `𝔈F` on `D⁺`
(a main term plus finitely many terms carrying vanishing moments).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace Library

/-! ## L84: Internal apparatus of the Sobolev extension theorem (L86): the Stein extension operator across a Lipschitz graph -/

namespace SteinExtension

open LipschitzGraph GeneralizedDivergenceStandalone

variable {m : ℕ}

/-! ### Directions, reflections, nodes -/

/-- The vertical unit vector `e = (0, 1)`. -/
def vUnit : EM m × ℝ := (0, 1)

/-- The vertical shift `x ↦ x − μ δ(x) e`. -/
noncomputable def refl (δ : EM m × ℝ → ℝ) (μ : ℝ) (x : EM m × ℝ) : EM m × ℝ :=
  x - (μ * δ x) • vUnit

/-- `(refl δ μ x).1` equals `x.1`. -/
@[simp] theorem refl_fst (δ : EM m × ℝ → ℝ) (μ : ℝ) (x : EM m × ℝ) :
    (refl δ μ x).1 = x.1 := by
  simp [refl, vUnit]

/-- `(refl δ μ x).2` equals `x.2 - μ * δ x`. -/
@[simp] theorem refl_snd (δ : EM m × ℝ → ℝ) (μ : ℝ) (x : EM m × ℝ) :
    (refl δ μ x).2 = x.2 - μ * δ x := by
  simp [refl, vUnit]

/-! ### Derivatives along lists of directions -/

/-! ### The structural derivative formula -/

/-- A term `sgn · C_Γ(x) · S_{l,β}(x)` of the derivative formula for `𝔈F`. -/
structure Term (m : ℕ) where
  /-- The scalar prefactor of the term in the extension derivative formula. -/
  sgn : ℝ
  /-- The order index of the factor indexed by `β` in the derivative formula. -/
  l : ℕ
  /-- The ordered derivative directions of the factor indexed by `β`. -/
  β : List (EM m × ℝ)
  /-- The groups of derivative directions contributing to the coefficient of the term. -/
  Γs : List (List (EM m × ℝ))

/-! ### Bookkeeping invariants of the terms -/

/-! ### The vanishing-moment estimate -/

/-! ### Pointwise bounds -/

/-- `|Σ_{τ ∈ ts} f τ| ≤ |ts| · M` when every `|f τ| ≤ M`. -/
theorem abs_list_sum_le {α : Type*} (f : α → ℝ) {M : ℝ} :
    ∀ ts : List α, (∀ τ ∈ ts, |f τ| ≤ M) → |(ts.map f).sum| ≤ ts.length * M
  | [] => fun _ => by simp
  | τ :: ts => fun h => by
    have h1 := h τ (List.mem_cons_self ..)
    have h2 := abs_list_sum_le f ts fun τ' h' => h τ' (List.mem_cons_of_mem _ h')
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc |f τ + (ts.map f).sum| ≤ |f τ| + |(ts.map f).sum| := abs_add_le _ _
      _ ≤ M + ts.length * M := add_le_add h1 h2
      _ = (ts.length + 1) * M := by ring

/-! ### Boundary behaviour -/

/-! ### Change of variables along vertical lines -/

/-! ### The `L²` estimate on the supergraph -/

/-- Jensen on `[0, 1]`: `(∫₀¹ f)² ≤ ∫₀¹ f²` for continuous `f`. -/
theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  set c := ∫ t in (0 : ℝ)..1, f t with hc
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..1, (f t - c) ^ 2
      = (∫ t in (0 : ℝ)..1, f t ^ 2) - 2 * c * (∫ t in (0 : ℝ)..1, f t) + c ^ 2 := by
    have e : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - 2 * c * f t) + c ^ 2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · simp
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hf).intervalIntegrable _ _
    · exact ((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [hexp, ← hc] at h0
  nlinarith

/-! ### Gluing across a Lipschitz graph -/

/-! ### The special Lipschitz domain extension -/

end SteinExtension
end Library

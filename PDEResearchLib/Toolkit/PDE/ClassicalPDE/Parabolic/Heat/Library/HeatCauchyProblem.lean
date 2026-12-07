import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatSemigroupLp
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Library.ParabolicEnergy
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.SubharmonicFunctions
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatMaximumPrinciple.Library.HeatMaximumPrinciple
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.MaximumPrinciples
import PDEResearchLib.Toolkit.Calculus.Library.RealAnalyticFunctions
import PDEResearchLib.Toolkit.Calculus.Library.RectangleIntegrals
import PDEResearchLib.Toolkit.Calculus.Library.IntervalIntegrals
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.Distributions
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelL2DataApparatus

/-! ## L137: The Cauchy problem for the heat equation on ℝⁿ: existence for bounded continuous data, the compatibility condition at `t = 0`, maximum principles and uniqueness of bounded solutions, Tychonoff's example -/

/-!
# The Cauchy problem for the heat equation on `ℝⁿ`

Classical solutions on `ℝⁿ × [0, ∞)`: continuous there, `C²` in `x` and `u_t = Δu` for `t > 0`.

* `isClassicalSolution_heatConvolutionHKND` — **existence**: for bounded continuous data `g` and
  `α > 0`, the heat convolution (`g` at `t = 0`) is a classical solution of `u_t = αΔu`,
  `u(·, 0) = g`; `heat_eq_heatConvolutionHK_of_bounded` — its one-dimensional form on `ℝ`
  (`heatConvolutionHK`) for bounded measurable data;
* `hasDerivWithinAt_Ici_zero_eq_laplacian_of_contDiffOn` — the compatibility condition: a solution
  `C²` up to `t = 0` with `u(·, 0) = f` has one-sided initial velocity `u_t(x, 0) = Δf(x)`;
* `parabolicCylinder`, `parabolicBoundary`, `heat_equation_max_principle_of_slice_regularity` —
  the weak maximum principle on `Ω × (0, T]` for bounded open `Ω`;
  `le_of_bounded_heat_solution` — its whole-space form for bounded solutions;
  `not_isMaxOn_of_strict_subsolution_interior`, `not_isMaxOn_of_strict_subsolution_top` — a
  strict subsolution `v_t − αΔv < 0` on a general finite-dimensional `E` (Mathlib `Δ`) has no
  maximiser in `Ω × (0,T)` nor on the open top `Ω × {T}`; `Library.nonneg_derivWithin_Iic_of_isLocalMaxOn`
  — the left-derivative test at the right endpoint;
* `eq_of_bounded_heat` — **uniqueness** of bounded solutions;
  `eq_heatConvolutionHKND_of_bounded` — every bounded solution with bounded continuous data is
  the heat convolution of its data; `IsBoundedHeatSolutionND` bundles the hypotheses;
* `Tychonoff.tychonoff`, `exists_heat_solution_zero_data_ne_zero` — **Tychonoff's example**: a
  nonzero solution with zero initial data, so uniqueness fails without a growth condition.
* `IsHeatSolution1DOn` — classical solutions of `u_t = u_xx` on a slab `ℝ × [0, T]`;
  `eq_zero_of_gaussian_growth` — **uniqueness in the Gaussian growth class** `|u| ≤ A e^{ax²}`
  (Evans §2.3 Thm 7, `n = 1`);
* `gaussBarrier`, `gaussBarrier_supersolution`, `laplacian_le_deriv_gaussBarrier` — the Gaussian
  barrier `(T₁ − t)^{−n} exp(‖x − y‖²/(4Λ(T₁ − t)))`, a supersolution of `∂ₜ − Σᵢⱼ aᵢⱼ∂ᵢⱼ`;
  `le_of_heat_subsolution_gaussian_growth` — the **maximum principle in the Gaussian-growth
  class** on `ℝⁿ × [0, T]` (Evans §2.3 Thm 6): `u ≤ C e^{α|x|²}` and `u(·, 0) ≤ M` give `u ≤ M`;
* `Tychonoff.ansatz_coeff_eq`, `Tychonoff.odd_coeff_eq_zero` — the power-series ansatz recursion
  gives the coefficients `g⁽ⁿ⁾/(2n)!` and no odd powers; `Tychonoff.tendsto_tychonoff_zero`,
  `Tychonoff.tychonoffExt_zero` — zero initial trace; `Tychonoff.isHeatSolution1DOn_tychonoffExt`,
  `Tychonoff.not_gaussian_bound_tychonoffExt` — Tychonoff's solution is a slab solution outside
  the Gaussian class.

L175 (end of file), **Kovalevskaya's example**: `u_t = u_xx`, `u(x, 0) = 1/(1 + x²)` has no
solution real analytic near `(0, 0)` (`no_analytic_heat_solution_inv_one_add_sq_of_isOpen`), via
`∂ₜᵏu = ∂ₓ²ᵏu` for smooth solutions (`iteratedDeriv_t_eq_iteratedDeriv_x_of_isOpen`), the forced
Taylor coefficients (`iteratedDeriv_t_zero_of_heat_inv_one_add_sq_of_isOpen`,
`iteratedDeriv_inv_one_add_sq_zero`) and the divergence of `Σ (−1)ᵏ (2k)!/k! tᵏ`
(`summable_kovalevskaya_series_iff`, `not_analyticAt_zero_of_iteratedDeriv_eq_kovalevskaya`).

Adapted from the reference modules `PDE/Basics/Heat/{HeatMaximumPrincipleND,
HeatMaximumPrincipleWholeSpace, HeatBoundedUniquenessND, HeatWholeSpaceCauchyBoundedND,
HeatWholeSpaceCauchyClassicalND, HeatTychonoff, HeatTychonoffSolution,
HeatTychonoffUniquenessClass, HeatGaussianGrowthUniqueness1D, HeatNonAnalyticSolution,
HeatNonAnalyticSolutionLocal}.lean` and
`PDE/Equations/Parabolic/DirichletHeatCauchyComparison.lean`.
-/

section

namespace Library
open RefRoot

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval
namespace Heat
variable (n : ℕ) (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)
/-- The **parabolic cylinder** `Ω_T = Ω × (0, T]` over a spatial domain `Ω`
with time horizon `T` (blueprint `def:parabolic-cylinder`). It contains the
open top edge `Ω × {T}` but neither the bottom `Ω × {0}` nor any lateral
point. -/
def parabolicCylinder (Ω : Set (E n)) (T : ℝ) : Set (E n × ℝ) :=
  Ω ×ˢ Set.Ioc 0 T

/-- The **parabolic boundary** `Γ_T = closure Ω_T \ Ω_T` (blueprint
`def:parabolic-boundary`). For `Ω` open and bounded it decomposes as the
bottom plus the lateral boundary,
`Γ_T = (closure Ω × {0}) ∪ (frontier Ω × [0, T])`; in particular the open
top edge `Ω × {T}` does NOT belong to `Γ_T`. -/
def parabolicBoundary (Ω : Set (E n)) (T : ℝ) : Set (E n × ℝ) :=
  closure (parabolicCylinder n Ω T) \ parabolicCylinder n Ω T

/-- Compactness and nonemptiness of the closed parabolic cylinder and of the
parabolic boundary (blueprint `lem:heat-parabolic-compact`). Consequently
every function continuous on `closure Ω_T` attains finite extrema on both
sets. -/
lemma parabolic_compact_nonempty
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {T : ℝ} (hT : 0 < T) :
    IsCompact (closure (parabolicCylinder n Ω T)) ∧
      (closure (parabolicCylinder n Ω T)).Nonempty ∧
      IsCompact (parabolicBoundary n Ω T) ∧
      (parabolicBoundary n Ω T).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have h_cl_eq : closure (parabolicCylinder n Ω T) = closure Ω ×ˢ Icc 0 T := by
    unfold parabolicCylinder
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have h_cl_comp : IsCompact (closure (parabolicCylinder n Ω T)) := by
    rw [h_cl_eq]
    exact hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have h_bot : (x₀, (0 : ℝ)) ∈ closure (parabolicCylinder n Ω T) := by
    rw [h_cl_eq]
    exact ⟨subset_closure hx₀, le_rfl, hT.le⟩
  have h_bot_not : (x₀, (0 : ℝ)) ∉ parabolicCylinder n Ω T := fun h ↦ lt_irrefl 0 h.2.1
  -- the closed decomposition Γ_T = (closure Ω × {0}) ∪ (frontier Ω × [0,T])
  have h_Γ_eq : parabolicBoundary n Ω T =
      (closure Ω ×ˢ {(0 : ℝ)}) ∪ (frontier Ω ×ˢ Icc 0 T) := by
    unfold parabolicBoundary
    rw [h_cl_eq]
    ext ⟨x, t⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Icc, Set.mem_Ioc, parabolicCylinder, hΩ_open.frontier_eq]
    constructor
    · rintro ⟨⟨hx, ht0, htT⟩, hnot⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨⟨hx, fun hxΩ ↦ hnot ⟨hxΩ, ht0', htT⟩⟩, ht0, htT⟩
    · rintro (⟨hx, rfl⟩ | ⟨⟨hx, hxn⟩, ht⟩)
      · exact ⟨⟨hx, le_rfl, hT.le⟩, fun h ↦ lt_irrefl 0 h.2.1⟩
      · exact ⟨⟨hx, ht⟩, fun h ↦ hxn h.1⟩
  have h_Γ_closed : IsClosed (parabolicBoundary n Ω T) := by
    rw [h_Γ_eq]
    exact (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have h_Γ_sub : parabolicBoundary n Ω T ⊆ closure (parabolicCylinder n Ω T) :=
    fun p hp ↦ hp.1
  exact ⟨h_cl_comp, ⟨_, h_bot⟩, h_cl_comp.of_isClosed_subset h_Γ_closed h_Γ_sub,
    ⟨(x₀, 0), h_bot, h_bot_not⟩⟩

/-- Three-piece decomposition of the closed parabolic cylinder (blueprint
`lem:heat-parabolic-closure-decompose`): every point of
`closure (Ω × (0, T])` lies in the parabolic boundary
`closure (Ω × (0, T]) \ (Ω × (0, T])`, in the open interior `Ω × (0, T)`,
or on the open top edge `Ω × {T}`. -/
lemma parabolic_closure_decompose
    {n : ℕ} {Ω : Set (E n)} {T : ℝ} (hT : 0 < T) :
    closure (Ω ×ˢ Set.Ioc 0 T) ⊆
      (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))
        ∪ Ω ×ˢ Set.Ioo 0 T ∪ Ω ×ˢ ({T} : Set ℝ) := by
  intro p hp
  by_cases hp' : p ∈ Ω ×ˢ Set.Ioc 0 T
  · rcases eq_or_lt_of_le hp'.2.2 with heq | hlt
    · exact Or.inr ⟨hp'.1, heq⟩
    · exact Or.inl (Or.inr ⟨hp'.1, hp'.2.1, hlt⟩)
  · exact Or.inl (Or.inl ⟨hp, hp'⟩)

/-- Attainment of the maximum on the parabolic boundary (blueprint
`lem:heat-parabolic-max-on-boundary`): a function continuous on the closed
cylinder whose maximum is excluded from the open interior and from the open
top edge (the conclusions of `parabolic_no_interior_max` and
`parabolic_no_top_edge_max`) attains its maximum over the closed cylinder at
a point of the parabolic boundary `closure (Ω × (0, T]) \ (Ω × (0, T])`. -/
lemma parabolic_max_on_boundary
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {T : ℝ} (hT : 0 < T)
    {v : E n → ℝ → ℝ}
    (h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_no_int : ∀ x₀ t₀, (x₀, t₀) ∈ Ω ×ˢ Set.Ioo 0 T →
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀))
    (h_no_top : ∀ x₀ ∈ Ω,
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, T)) :
    ∃ s ∈ closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T),
      ∀ p ∈ closure (Ω ×ˢ Set.Ioc 0 T), v p.1 p.2 ≤ v s.1 s.2 := by
  obtain ⟨h_cl_comp, h_cl_ne, -, -⟩ :=
    parabolic_compact_nonempty n hΩ_open hΩ_bdd hΩ_ne hT
  have h_cl_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cl_comp
  have h_cl_ne' : (closure (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_cl_ne
  obtain ⟨⟨x₀, t₀⟩, hp_in, hp_max⟩ :=
    h_cl_comp'.exists_isMaxOn h_cl_ne' h_v_cont
  rcases parabolic_closure_decompose hT hp_in with (h_Γ | h_int) | h_top
  · exact ⟨(x₀, t₀), h_Γ, hp_max⟩
  · exact absurd hp_max (h_no_int x₀ t₀ h_int)
  · obtain ⟨hx₀, ht₀⟩ := h_top
    rw [Set.mem_singleton_iff] at ht₀
    subst ht₀
    exact absurd hp_max (h_no_top x₀ hx₀)

/-- One-sided first-derivative test at the right endpoint of `Iic T`: a
function differentiable within `Iic T` at `T` with a local max relative to
`Iic T` at `T` has nonnegative one-sided derivative there. Same
`posTangentConeAt` argument as `deriv_nonneg_of_isLocalMaxOn_Icc_right_S`,
with tangent direction `-1`, but requiring differentiability only at the
single point `T` (within `Iic T`) instead of `C¹` on a whole interval. -/
lemma derivWithin_Iic_nonneg_of_isLocalMaxOn
    {f : ℝ → ℝ} {T : ℝ}
    (hdiff : DifferentiableWithinAt ℝ f (Iic T) T)
    (hmax : IsLocalMaxOn f (Iic T) T) :
    0 ≤ derivWithin f (Iic T) T := by
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Iic T) T := by
    apply mem_posTangentConeAt_of_segment_subset
    rintro _ ⟨c, d, hc, hd, hsum, rfl⟩
    simp only [smul_eq_mul, mem_Iic]
    nlinarith [(by linear_combination T * hsum : c * T + d * T = T)]
  have h_eq : fderivWithin ℝ f (Iic T) T (-1 : ℝ)
      = derivWithin f (Iic T) T * (-1) := by
    rw [show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp, map_smul]
    simp [fderivWithin_derivWithin, mul_comm]
  have hnonpos := hmax.hasFDerivWithinAt_nonpos hdiff.hasFDerivWithinAt hy
  rw [h_eq] at hnonpos
  nlinarith

end Heat

end Library

end

section

namespace Library

open Set Filter Topology
open scoped Laplacian

/-- [tbnode: ref:4154c7ff1570cdd6d40a559e] **Left-derivative test at the right endpoint**: if
`f : ℝ → ℝ` is differentiable within `(−∞,T]` at `T` and has a local maximum relative to
`(−∞,T]` at `T`, then its left derivative `derivWithin f (Iic T) T` is nonnegative.
The same statement as `Library.Heat.derivWithin_Iic_nonneg_of_isLocalMaxOn` (L137), under its
Mathlib-style name.
Reference: `Heat.derivWithin_Iic_nonneg_of_isLocalMaxOn`
(`PDE/Basics/Heat/HeatMaximumPrincipleND.lean`, lines 1324–1340).
[uses: Library.Heat.derivWithin_Iic_nonneg_of_isLocalMaxOn] -/
theorem nonneg_derivWithin_Iic_of_isLocalMaxOn {f : ℝ → ℝ} {T : ℝ}
    (hdiff : DifferentiableWithinAt ℝ f (Iic T) T) (hmax : IsLocalMaxOn f (Iic T) T) :
    0 ≤ derivWithin f (Iic T) T :=
  Heat.derivWithin_Iic_nonneg_of_isLocalMaxOn hdiff hmax

namespace Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Heat

end Library

end

section

namespace Library
open RefRoot

open Set Filter Topology Heat
namespace Heat
variable {n : ℕ}
/-- The barrier `q(x,t) = |x|² + (2n+1)t`. -/
noncomputable def barrier (n : ℕ) (x : E n) (t : ℝ) : ℝ := ‖x‖ ^ 2 + (2 * n + 1) * t

end Heat

end Library

end

section

namespace Library
open RefRoot

open MeasureTheory Filter Topology Set InnerProductSpace
namespace Heat
variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

/-- A **bounded solution** of `u_t = α Δu` on `ℝⁿ × (0,∞)`: continuous on `ℝⁿ × [0,∞)`, bounded,
`C²` in space and differentiable in time with `u_t = α Δu` for `t > 0`. -/
structure IsBoundedHeatSolutionND (α : ℝ) (u : E n → ℝ → ℝ) : Prop where
  /-- `(fun p : E n × ℝ => u p.1 p.2)` is continuous on `univ ×ˢ Ici 0`. -/
  cont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)
  /-- There exists `B : ℝ` such that for every `x t`, if `t` is nonnegative, then the absolute
  value of `u x t` is bounded above by `B`. -/
  bdd : ∃ B : ℝ, ∀ x t, 0 ≤ t → |u x t| ≤ B
  /-- For every `x t`, if `t` is positive, then the map `fun y => u y t` is twice continuously
  differentiable at `x`. -/
  space : ∀ x t, 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  /-- For every `x t`, if `t` is positive, then the derivative of `u x` at `t` is `α * laplacian
  (fun y => u y t) x`. -/
  time : ∀ x t, 0 < t → HasDerivAt (u x) (α * laplacian (fun y => u y t) x) t

end Heat

end Library

end

section

namespace Library
open RefRoot

open Set Filter Topology InnerProductSpace MeasureTheory
open scoped Laplacian
namespace Heat
variable {n : ℕ} {α : ℝ} {g : E n → ℝ}


end Heat

end Library

end

section

namespace Library
open RefRoot

open Set Filter Topology InnerProductSpace MeasureTheory
open scoped Laplacian
namespace Heat
variable {n : ℕ} {α B : ℝ} {g : E n → ℝ}

end Heat

end Library

end

section

namespace Library
open RefRoot

open Set Filter Topology InnerProductSpace MeasureTheory
open scoped Laplacian
namespace Heat
variable {n : ℕ} {α B : ℝ} {g : E n → ℝ}

end Heat

end Library

end

section

namespace Library
open RefRoot

open Real Filter Topology Set
namespace Heat.Tychonoff
/-- `g(t) = exp(−t^{−α})` for `t > 0`, `0` for `t ≤ 0`. -/
noncomputable def tychonoffData (α : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(t ^ (-α))) else 0

/-- The holomorphic extension `G(z) = exp(−z^{−α})` (principal branch). -/
noncomputable def tychonoffDataC (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ (-(α : ℂ))))

/-- The coefficients `h_n(t) = g^{(n)}(t) / (2n)!`. -/
noncomputable def coeff (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv n (tychonoffData α) t / (2 * n).factorial

/-- If `0 < t`, then `tychonoffData α t` equals the exponential of `-(t ^ (-α))`. -/
theorem tychonoffData_of_pos {α t : ℝ} (ht : 0 < t) :
    tychonoffData α t = Real.exp (-(t ^ (-α))) := if_pos ht

/-- [tbnode: ref:a8259e5c0b3f2feaec812d1d] There is `δ ∈ (0,1)` with `Re (1+w)^{−α} ≥ 1/2` for `|w| ≤ δ` (continuity of `cpow` at `1`). -/
theorem exists_delta (α : ℝ) :
    ∃ δ : ℝ, δ ∈ Ioo (0:ℝ) 1 ∧ ∀ w : ℂ, ‖w‖ ≤ δ → 1 / 2 ≤ ((1 + w) ^ (-(α : ℂ))).re := by
  have hcont : ContinuousAt (fun w : ℂ => (1 + w) ^ (-(α : ℂ))) 0 := by
    have h1 : (1 : ℂ) + 0 ∈ Complex.slitPlane := by simp
    exact (continuousAt_cpow_const h1).comp (continuous_const.add continuous_id).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ε, hε, hεball⟩ := hcont (1 / 2) (by norm_num)
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, fun w hw => ?_⟩
  have hw' : dist w 0 < ε := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have h := hεball hw'
  simp only [add_zero, Complex.one_cpow] at h
  rw [Complex.dist_eq] at h
  have hre : |((1 + w) ^ (-(α : ℂ))).re - 1| ≤ ‖(1 + w) ^ (-(α : ℂ)) - 1‖ := by
    have := Complex.abs_re_le_norm ((1 + w) ^ (-(α : ℂ)) - 1)
    simpa using this
  have := abs_le.mp (le_trans hre h.le)
  linarith [this.1]

/-- `z^{−α} = t^{−α} (1+w)^{−α}` for `z = t(1+w)`, `t > 0`. -/
theorem cpow_ofReal_mul {α t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 1 + w ≠ 0) :
    ((t : ℂ) * (1 + w)) ^ (-(α : ℂ)) = ((t ^ (-α) : ℝ) : ℂ) * (1 + w) ^ (-(α : ℂ)) := by
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero htne hw), Complex.log_ofReal_mul ht hw,
    Complex.ofReal_cpow ht.le, Complex.cpow_def_of_ne_zero htne,
    Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_log ht.le, Complex.ofReal_neg]
  ring

/-- [tbnode: ref:149ab789f41d10d4b7661987] **Disc bound.** If `Re (1+w)^{−α} ≥ 1/2` for `|w| ≤ δ` (`δ < 1`), then for `t > 0` and
`|z − t| ≤ δ t`: `‖G(z)‖ ≤ exp(−t^{−α}/2)`. -/
theorem norm_tychonoffDataC_le {α t δ : ℝ} (ht : 0 < t) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hRe : ∀ w : ℂ, ‖w‖ ≤ δ → 1 / 2 ≤ ((1 + w) ^ (-(α : ℂ))).re)
    {z : ℂ} (hz : ‖z - t‖ ≤ δ * t) :
    ‖tychonoffDataC α z‖ ≤ Real.exp (-(t ^ (-α)) / 2) := by
  set w : ℂ := (z - t) / t with hw
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hzw : z = (t : ℂ) * (1 + w) := by
    rw [hw]
    field_simp
    ring
  have hwn : ‖w‖ ≤ δ := by
    rw [hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    exact hz
  have h1w : 1 + w ≠ 0 := by
    intro h0
    have : ‖w‖ = 1 := by
      have : w = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one]
    linarith [hδ.2]
  have hre : (t ^ (-α)) / 2 ≤ (z ^ (-(α : ℂ))).re := by
    rw [hzw, cpow_ofReal_mul ht h1w, Complex.re_ofReal_mul]
    have hpos : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht _
    have := hRe w hwn
    nlinarith
  unfold tychonoffDataC
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.mpr (by linarith)

/-- [tbnode: ref:2829cc571e701819cdba173a] `G` is holomorphic on the open right half-plane. -/
theorem differentiableOn_tychonoffDataC (α : ℝ) :
    DifferentiableOn ℂ (tychonoffDataC α) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (-(α : ℂ))) z :=
    (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.differentiableAt
  exact (Complex.differentiable_exp.differentiableAt.comp z h1.neg).differentiableWithinAt

/-- [tbnode: ref:baadfb170aa515f15bc1e68e] The closed disc `|z − t| ≤ δ t` (`0 < δ < 1`, `t > 0`) lies in the right half-plane. -/
theorem closedBall_subset_halfPlane {t δ : ℝ} (ht : 0 < t) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    Metric.closedBall (t : ℂ) (δ * t) ⊆ {z : ℂ | 0 < z.re} := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have hre : |(z - t).re| ≤ δ * t := le_trans (Complex.abs_re_le_norm _) hz
  have := (abs_le.mp hre).1
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  show 0 < z.re
  nlinarith [hδ.2]

/-- [tbnode: ref:4747aed5ea7cd8d8a9ec9bba] **Cauchy's estimate for `G`:** `‖G^{(n)}(t)‖ ≤ n! e^{−t^{−α}/2} / (δt)^n`. -/
theorem norm_iteratedDeriv_tychonoffDataC_le {α t δ : ℝ} (ht : 0 < t) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hRe : ∀ w : ℂ, ‖w‖ ≤ δ → 1 / 2 ≤ ((1 + w) ^ (-(α : ℂ))).re) (n : ℕ) :
    ‖iteratedDeriv n (tychonoffDataC α) t‖
      ≤ n.factorial * Real.exp (-(t ^ (-α)) / 2) / (δ * t) ^ n := by
  have hR : 0 < δ * t := mul_pos hδ.1 ht
  have hsub : closure (Metric.ball (t : ℂ) (δ * t)) ⊆ {z : ℂ | 0 < z.re} :=
    Metric.closure_ball_subset_closedBall.trans (closedBall_subset_halfPlane ht hδ)
  have hdiff : DiffContOnCl ℂ (tychonoffDataC α) (Metric.ball (t : ℂ) (δ * t)) :=
    ((differentiableOn_tychonoffDataC α).mono hsub).diffContOnCl
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff fun z hz => ?_
  rw [Metric.mem_sphere, Complex.dist_eq] at hz
  exact norm_tychonoffDataC_le ht hδ hRe hz.le

/-- `G` is analytic on the open right half-plane, hence so are all its iterated derivatives. -/
theorem analyticOnNhd_iteratedDeriv_tychonoffDataC (α : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n (tychonoffDataC α)) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [iteratedDeriv_eq_iterate]
  exact ((differentiableOn_tychonoffDataC α).analyticOnNhd hopen).iterated_deriv n

/-- If `0 < t`, then `((tychonoffData α t : ℝ) : ℂ)` equals `tychonoffDataC α t`. -/
theorem tychonoffData_eq_re {α t : ℝ} (ht : 0 < t) :
    ((tychonoffData α t : ℝ) : ℂ) = tychonoffDataC α t := by
  rw [tychonoffData_of_pos ht, tychonoffDataC, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_cpow ht.le, Complex.ofReal_neg]

/-- [tbnode: ref:2a29325d75319c7556c1bd05] **Bridge:** for `t > 0`, `g^{(n)}(t) = G^{(n)}(t)` (the latter is real). -/
theorem iteratedDeriv_data_eq (α : ℝ) (n : ℕ) :
    ∀ t : ℝ, 0 < t →
      ((iteratedDeriv n (tychonoffData α) t : ℝ) : ℂ) = iteratedDeriv n (tychonoffDataC α) t := by
  induction n with
  | zero =>
    intro t ht
    simpa using tychonoffData_eq_re (α := α) ht
  | succ n ih =>
    intro t ht
    set Fn : ℂ → ℂ := iteratedDeriv n (tychonoffDataC α) with hFn
    set fn : ℝ → ℝ := iteratedDeriv n (tychonoffData α) with hfn
    -- `Fn` is differentiable at `t`
    have hFd : HasDerivAt Fn (deriv Fn t) t := by
      have := (analyticOnNhd_iteratedDeriv_tychonoffDataC α n) t (by simpa using ht)
      exact this.differentiableAt.hasDerivAt
    have hFR : HasDerivAt (fun y : ℝ => Fn y) (deriv Fn t) t := hFd.comp_ofReal
    -- `↑(fn y) = Fn y` near `t`
    have hev : (fun y : ℝ => ((fn y : ℝ) : ℂ)) =ᶠ[𝓝 t] fun y : ℝ => Fn y := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact ih y hy
    have hfC : HasDerivAt (fun y : ℝ => ((fn y : ℝ) : ℂ)) (deriv Fn t) t :=
      hFR.congr_of_eventuallyEq hev
    -- real part: `fn` is differentiable with derivative `(deriv Fn t).re`
    have hfR : HasDerivAt fn (deriv Fn t).re t := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfC
      exact h
    -- uniqueness of the complex derivative: `deriv Fn t` is real
    have hreal : deriv Fn t = ((deriv Fn t).re : ℂ) := hfC.unique hfR.ofReal_comp
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ← hfn, ← hFn, hfR.deriv, ← hreal]

/-- [tbnode: ref:a2da1a5b9e2d4e050bf0ed5f] **Cauchy's estimate for the coefficients:**
`|h_n(t)| ≤ n! / ((2n)! (δt)^n) · e^{−t^{−α}/2}` for `t > 0`. -/
theorem abs_coeff_le {α t δ : ℝ} (ht : 0 < t) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hRe : ∀ w : ℂ, ‖w‖ ≤ δ → 1 / 2 ≤ ((1 + w) ^ (-(α : ℂ))).re) (n : ℕ) :
    |coeff α n t| ≤ n.factorial / ((2 * n).factorial * (δ * t) ^ n)
      * Real.exp (-(t ^ (-α)) / 2) := by
  have h1 : |iteratedDeriv n (tychonoffData α) t| ≤ ‖iteratedDeriv n (tychonoffDataC α) t‖ := by
    rw [← iteratedDeriv_data_eq α n t ht, Complex.norm_real, Real.norm_eq_abs]
  have h2 := norm_iteratedDeriv_tychonoffDataC_le ht hδ hRe n
  have hfac : (0 : ℝ) < (2 * n).factorial := by positivity
  have hR : 0 < (δ * t) ^ n := pow_pos (mul_pos hδ.1 ht) n
  unfold coeff
  rw [abs_div, abs_of_pos hfac, div_le_iff₀ hfac]
  calc |iteratedDeriv n (tychonoffData α) t|
      ≤ n.factorial * Real.exp (-(t ^ (-α)) / 2) / (δ * t) ^ n := h1.trans h2
    _ = n.factorial / ((2 * n).factorial * (δ * t) ^ n) * Real.exp (-(t ^ (-α)) / 2)
          * (2 * n).factorial := by
        field_simp

/-- [tbnode: ref:b21c7bcef1f9b9b83fc9a63e] `(n!)² ≤ (2n)!`. -/
theorem factorial_sq_le_factorial_two_mul (n : ℕ) :
    (n.factorial : ℝ) * n.factorial ≤ (2 * n).factorial := by
  have h := Nat.factorial_mul_factorial_dvd_factorial_add n n
  rw [← two_mul] at h
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) h

end Heat.Tychonoff

end Library

end

section

namespace Library
open RefRoot

open Real Filter Topology Set InnerProductSpace
open scoped Laplacian
namespace Heat.Tychonoff
/-- A fixed `δ ∈ (0,1)` with `Re (1+w)^{−α} ≥ 1/2` for `|w| ≤ δ` (from `exists_delta`). -/
noncomputable def delta (α : ℝ) : ℝ := Classical.choose (exists_delta α)

/-- `delta α` belongs to `Ioo (0:ℝ) 1`. -/
theorem delta_mem (α : ℝ) : delta α ∈ Ioo (0:ℝ) 1 := (Classical.choose_spec (exists_delta α)).1

/-- For every `w : ℂ`, if the norm of `w` is bounded above by `delta α`, then `1 / 2` is bounded
above by `((1 + w) ^ (-(α : ℂ))).re`. -/
theorem delta_spec (α : ℝ) :
    ∀ w : ℂ, ‖w‖ ≤ delta α → 1 / 2 ≤ ((1 + w) ^ (-(α : ℂ))).re :=
  (Classical.choose_spec (exists_delta α)).2

/-- `delta α` is positive. -/
theorem delta_pos (α : ℝ) : 0 < delta α := (delta_mem α).1

/-- `|h_n(s)| ≤ 1 / (n! (δa)^n)` for `0 < a ≤ s`. -/
theorem abs_coeff_le_of_le (α : ℝ) {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (n : ℕ) :
    |coeff α n s| ≤ 1 / (n.factorial * (delta α * a) ^ n) := by
  have hs : 0 < s := ha.trans_le has
  have h := abs_coeff_le hs (delta_mem α) (delta_spec α) n
  have hexp : Real.exp (-(s ^ (-α)) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < s ^ (-α) := Real.rpow_pos_of_pos hs _
    linarith
  have hδ := delta_pos α
  have hda : 0 < delta α * a := mul_pos hδ ha
  have hds : delta α * a ≤ delta α * s := mul_le_mul_of_nonneg_left has hδ.le
  have hpow : (delta α * a) ^ n ≤ (delta α * s) ^ n := pow_le_pow_left₀ hda.le hds n
  have hsq := factorial_sq_le_factorial_two_mul n
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hfac2 : (0:ℝ) < (2 * n).factorial := by positivity
  have hpa : 0 < (delta α * a) ^ n := pow_pos hda n
  have hps : 0 < (delta α * s) ^ n := pow_pos (hda.trans_le hds) n
  calc |coeff α n s|
      ≤ n.factorial / ((2 * n).factorial * (delta α * s) ^ n) * Real.exp (-(s ^ (-α)) / 2) := h
    _ ≤ n.factorial / ((2 * n).factorial * (delta α * s) ^ n) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 1 / (n.factorial * (delta α * a) ^ n) := by
        rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (n.factorial : ℝ) * n.factorial * (delta α * a) ^ n
            ≤ (2 * n).factorial * (delta α * s) ^ n :=
          mul_le_mul hsq hpow hpa.le (by positivity)
        linarith [h1]

/-- The summable majorant `16 (4q)^n / n!`. -/
noncomputable def maj (q : ℝ) (n : ℕ) : ℝ := 16 * (4 * q) ^ n / n.factorial

/-- `(2n+2)² ≤ 16 · 4ⁿ`. -/
theorem sq_two_mul_add_two_le (n : ℕ) : ((2 * n + 2 : ℝ)) ^ 2 ≤ 16 * 4 ^ n := by
  have h : (n + 1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h0 : (0:ℝ) ≤ n + 1 := by positivity
  have h4 : ((2:ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4n : (0:ℝ) ≤ 4 ^ n := by positivity
  calc ((2 * n + 2 : ℝ)) ^ 2 = 4 * (n + 1) ^ 2 := by ring
    _ ≤ 4 * (2 ^ n) ^ 2 := by gcongr
    _ = 4 * 4 ^ n := by rw [h4]
    _ ≤ 16 * 4 ^ n := by linarith

/-- **Uniform term bound.** For `0 < a ≤ s`, `1 ≤ R`, `|x| ≤ R`, `k ≤ 2n` and `|c| ≤ (2n+2)²`:
`|h_n(s)| |c| |x|^k ≤ maj (R²/(δa)) n`. -/
theorem term_bound (α : ℝ) {a s R x : ℝ} (ha : 0 < a) (has : a ≤ s) (hR : 1 ≤ R)
    (hx : |x| ≤ R) (n k : ℕ) (hk : k ≤ 2 * n) {c : ℝ} (hc : |c| ≤ (2 * n + 2) ^ 2) :
    |coeff α n s| * |c| * |x| ^ k ≤ maj (R ^ 2 / (delta α * a)) n := by
  have hda : 0 < delta α * a := mul_pos (delta_pos α) ha
  have hcoef := abs_coeff_le_of_le α ha has n
  have hxk : |x| ^ k ≤ R ^ (2 * n) :=
    (pow_le_pow_left₀ (abs_nonneg x) hx k).trans (pow_le_pow_right₀ hR hk)
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  calc |coeff α n s| * |c| * |x| ^ k
      ≤ 1 / (n.factorial * (delta α * a) ^ n) * (2 * n + 2) ^ 2 * R ^ (2 * n) :=
        mul_le_mul (mul_le_mul hcoef hc (abs_nonneg _) (by positivity)) hxk
          (by positivity) (by positivity)
    _ = (2 * n + 2) ^ 2 * (R ^ 2 / (delta α * a)) ^ n / n.factorial := by
        rw [div_pow, pow_mul]
        field_simp
    _ ≤ 16 * 4 ^ n * (R ^ 2 / (delta α * a)) ^ n / n.factorial := by
        gcongr
        exact sq_two_mul_add_two_le n
    _ = maj (R ^ 2 / (delta α * a)) n := by
        unfold maj
        rw [mul_pow]
        ring

end Heat.Tychonoff

end Library

end

section

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian

variable {n : ℕ}

end Heat

end Library

end

section

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace

section Pointwise

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

end Pointwise


variable {n : ℕ}

end Heat

end Library

end

section

namespace Library

namespace Heat

open Filter Topology Set

/-- A **classical solution of the heat equation `u_t = u_xx` on the slab `ℝ × [0, T]`**:
continuous on `ℝ × [0, T]`, `C²` in `x` and `∂ₜu = u_xx` (two-sided time derivative) for
`t ∈ (0, T]`. No initial condition is built in (unlike `Heat.IsSolutionHeatSource1D`, which lives
on `ℝ × [0, ∞)` with zero initial data). It is the hypothesis of the Gaussian-growth uniqueness
theorem `eq_zero_of_gaussian_growth` and the conclusion of `Tychonoff.isHeatSolution1DOn_tychonoffExt`.
Reference: `Heat.IsHeatSolution1DOn` (`PDE/Basics/Heat/HeatGrowthUniqueness1D.lean`, line 70). -/
structure IsHeatSolution1DOn (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `(fun p : ℝ × ℝ => u p.1 p.2)` is continuous on `univ ×ˢ Icc 0 T`. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T)
  /-- For every `x t`, if `t` belongs to `Ioc 0 T`, then the map `fun y => u y t` is twice
  continuously differentiable at `x`. -/
  space : ∀ x t, t ∈ Ioc 0 T → ContDiffAt ℝ 2 (fun y => u y t) x
  /-- For every `x t`, if `t` belongs to `Ioc 0 T`, then the derivative of `u x` at `t` is `deriv
  (fun y => deriv (fun y' => u y' t) y) x`. -/
  time : ∀ x t, t ∈ Ioc 0 T →
    HasDerivAt (u x) (deriv (fun y => deriv (fun y' => u y' t) y) x) t

namespace Tychonoff

end Tychonoff

end Heat

end Library

end

section
open Set Filter Topology
open scoped Laplacian

namespace Library

namespace Heat

variable {n : ℕ}

/-- **The Gaussian barrier** `φ(x,t) = (T₁ − t)^{−n} exp(‖x − y‖² / (4Λ(T₁ − t)))` centred at
`y ∈ ℝⁿ`, blowing up at time `T₁` (Evans §2.3, proof of Theorem 6, with diffusivity bound `Λ`).
Meaningful for `t < T₁`, `Λ > 0`. The exponent `n` is the dimension: it makes `φ` a
supersolution (`gaussBarrier_supersolution`). The heat case is `Λ = 1`.
Reference: `Parabolic.gaussBarrier`
(`PDE/Equations/Parabolic/MaximumPrinciples/GaussianGrowthMaximumPrinciple.lean`, line 86). -/
noncomputable def gaussBarrier (y : EuclideanSpace ℝ (Fin n)) (T₁ Λ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (T₁ - t)⁻¹ ^ n * Real.exp ((4 * Λ * (T₁ - t))⁻¹ * ‖x - y‖ ^ 2)

end Heat

end Library

end


section

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set

variable {α t : ℝ}

end Heat

end Library

end

section

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian

variable {n : ℕ} {α c B : ℝ} {g : E n → ℝ}

/-! ### Bounded classical solutions on the line -/

/-- A **bounded classical solution** of `u_t = α u_xx` on `ℝ × (0,∞)`: continuous on
`ℝ × [0,∞)`, bounded there, `C²` in `x` for `t > 0`, and `∂ₜu = α ∂ₓₓu` for `t > 0`.
Encoding: the one-dimensional twin of `IsBoundedHeatSolutionND` on the line (`u x t`, slice
`deriv`s), with fields that are exactly the hypotheses of the unbundled
`Library.Heat.eq_heatConvolutionHK_of_bounded`, so `hu.cont hu.bdd hu.space hu.time` feed it
verbatim. Exit: `IsBoundedHeatSolution1D.eq_heatConvolutionHK` (uniqueness / representation);
existence: `isBoundedHeatSolution1D_heatExt`. Data enter only as `u x 0`: continuity and boundedness of the initial datum are
consequences (`cont`, `bdd` at `t = 0`), never extra hypotheses. -/
structure IsBoundedHeatSolution1D (α : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `(fun p : ℝ × ℝ => u p.1 p.2)` is continuous on `univ ×ˢ Ici 0`. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)
  /-- There exists `M : ℝ` such that for every `x t`, if `t` is nonnegative, then the absolute
  value of `u x t` is bounded above by `M`. -/
  bdd : ∃ M : ℝ, ∀ x t, 0 ≤ t → |u x t| ≤ M
  /-- For every `x t`, if `t` is positive, then the map `fun y => u y t` is twice continuously
  differentiable at `x`. -/
  space : ∀ x t, 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  /-- For every `x t`, if `t` is positive, then the derivative of `u x` at `t` is `α * deriv
  (deriv fun y => u y t) x`. -/
  time : ∀ x t, 0 < t → HasDerivAt (u x) (α * deriv (deriv fun y => u y t) x) t

end Heat

end Library

end

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set

variable {α t : ℝ}

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian

section IntegratingFactor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

end IntegratingFactor

variable {n : ℕ} {α B : ℝ} {g : E n → ℝ}

section TimeDependentDamping

variable {f : ℝ → ℝ}

end TimeDependentDamping

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set

variable {α t : ℝ}

end Heat

end Library

namespace Library

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Laplacian Distributions

namespace Heat

/-! ### Uniqueness for `u_t = Δu + cu` under decay; the heat kernel tends to `δ₀` in `𝓓'(ℝ)` -/

end Heat

end Library

namespace Library

open MeasureTheory Filter Topology Set

namespace Heat

variable {n : ℕ} {α : ℝ} {g : E n → ℝ}

end Heat

end Library

namespace Library

open Set Filter Topology

namespace Heat

/-! ### The whole-line maximum principle in the curried encoding; the separated sine mode -/

end Heat

end Library

/-!
### The damped heat evolution of bounded measurable data

`w = e^{−ct}(Φ_α(·,t) ∗ g)` for `g` a.e.-strongly measurable and bounded (equal to
`dampedHeatExtND α c g` for `t > 0`, which is developed above for continuous data): the equation
`w_t = αΔw − cw`, the initial trace at continuity points of `g`, and the `L¹_loc` initial trace.
-/

namespace Library

namespace Heat

section
open MeasureTheory Filter Topology Set
open scoped Laplacian

variable {n : ℕ} {α B c : ℝ} {g : E n → ℝ}

end

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set
open scoped Laplacian

end Heat

end Library

namespace Library

open MeasureTheory Filter Topology Set Metric
open scoped Laplacian

namespace Heat

variable {n : ℕ} {α B : ℝ} {g : E n → ℝ}

end Heat

end Library

/-! ## L175: Kovalevskaya's example: no analytic solution of the heat equation with data `1/(1+x²)` -/

section

namespace Library

namespace Heat

open Filter Topology Set
open scoped ContDiff

end Heat

end Library

end

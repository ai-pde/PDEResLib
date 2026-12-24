import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Euclidean space `EN m`, coordinates, and domains with smooth boundary

Adapted from the reference PDE snapshot:
`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean` (selected:
`EM`, `EN`, `horiz`, `vert`, `cylinder`, `CylinderChart`, `HasC1Boundary`),
`PDE/Background/CalculusMeasureTheory/ENCoordinates.lean` (whole, with proofs),
`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothBoundary.lean` (`HasCkBoundary`,
`HasSmoothBoundary`).

Encoding decision (frozen): Euclidean `ℝⁿ`, `n = m + 1`, is `EN m = WithLp 2 (EM m × ℝ)` with
`EM m = EuclideanSpace ℝ (Fin m)` (graph-friendly split `x = (x', xₙ)`); a domain has `C^k`
boundary when every boundary point lies in a rigid-motion image of a graph cylinder of a `C^k`
function (`CylinderChart`).  Sobolev spaces on `Ω ⊆ EN m` are taken on the coordinate image
`toPi m '' Ω ⊆ RN m = Fin (dN m) → ℝ` (`toPi` is a measure-preserving linear isometry onto the
Euclidean structure), so that the `Fin d → ℝ` Sobolev library applies verbatim.

The last section collects facts on Sobolev functions on such domains (zero boundary values and
`H¹₀`, `C^∞(Ω̄)` representatives of functions in every `Hᵏ`), adapted from
`PDE/FunctionSpaces/SobolevSpace/BoundaryCkRepresentative.lean` and
`PDE/Regularity/Elliptic/DirichletEigenfunctionSpanBounds.lean`.
-/

namespace Library

/-! ## L4: Euclidean space `EN m`, coordinates `toPi`, domains with `C^k`/smooth boundary -/

section
-- Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean` (selected declarations)
noncomputable section
namespace GeneralizedDivergenceStandalone
section
variable (m : ℕ)
/-- Euclidean ℝᵐ — the base space over which graphs are taken. -/
abbrev EM : Type := EuclideanSpace ℝ (Fin m)

/-- Euclidean ℝᵐ⁺¹, realized as the ℓ²-product of the base ℝᵐ and a
vertical line ℝ.  Isometric to `EuclideanSpace ℝ (Fin (m+1))`, but the
product form keeps the horizontal/vertical split visible: a point is
`(z, t)` with `z : ℝᵐ` horizontal and `t : ℝ` vertical. -/
abbrev EN : Type := WithLp 2 (EM m × ℝ)

variable {m}
variable (f : EM m → ℝ) (U : Set (EM m))
variable {f U}
end
section
open MeasureTheory Measure Module Matrix
open scoped RealInnerProductSpace
variable {m : ℕ} (p : EM m) (c : ℝ)
end
section
open MeasureTheory Measure
open scoped ENNReal NNReal
variable {m : ℕ} (f : EM m → ℝ)
variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}
end
section
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal
variable {m : ℕ}
section Dyadic
variable {U : Set (EM m)} {σ : ℝ}
end Dyadic
end
section
open MeasureTheory Measure Set
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
/-- Horizontal part `x'` of `x = (x', xₙ) ∈ ℝⁿ`. -/
def horiz (x : (EN m)) : (EM m) := (WithLp.ofLp x).1

/-- Vertical part `xₙ` of `x = (x', xₙ) ∈ ℝⁿ`. -/
def vert (x : (EN m)) : ℝ := (WithLp.ofLp x).2

/-- `WithLp.toLp 2 (horiz x, vert x)` equals `x`. -/
@[simp] lemma toLp_horiz_vert (x : (EN m)) : WithLp.toLp 2 (horiz x, vert x) = x := rfl

/-- The real inner product in the `horiz`/`vert` coordinates. -/
lemma inner_eq (x y : (EN m)) :
    ⟪x, y⟫ = ⟪horiz x, horiz y⟫ + vert x * vert y := by
  rw [WithLp.prod_inner_apply (𝕜 := ℝ) x y]
  congr 1
  exact mul_comm _ _

/-- The open graph cylinder `{x : |x'| < r and |xₙ - g x'| < ht}`
(the paper's neighborhood `U` from proof step 2, before the rigid
motion). -/
def cylinder (g : (EM m) → ℝ) (r ht : ℝ) : Set (EN m) :=
  {x | ‖horiz x‖ < r ∧ |vert x - g (horiz x)| < ht}

/-- A cylinder chart for `Ω`: a rigid motion `T` and a globally-C¹
function `g` such that, inside the cylinder of radius `r` and height
`ht` around the graph, the three displayed implications of the paper's
proof step 2 hold — on the graph lies `∂Ω`, strictly below lies `Ω`,
strictly above lies the complement of `Ω`.

The chart's neighborhood in space is `c.U = T '' cylinder`. -/
structure CylinderChart (Ω : Set (EN m)) where
  /-- The rigid motion (rotation + translation + possibly a reflection). -/
  T : (EN m) ≃ᵃⁱ[ℝ] (EN m)
  /-- The boundary is locally the graph of `g`. -/
  g : (EM m) → ℝ
  /-- Radius of the cylinder. -/
  r : ℝ
  /-- Half-height of the cylinder. -/
  ht : ℝ
  /-- `r` is positive. -/
  hr : 0 < r
  /-- `ht` is positive. -/
  hht : 0 < ht
  /-- `g` is C¹ on all of ℝⁿ⁻¹ (the paper's `g : ℝ^{n-1} → ℝ` C¹). -/
  hg : ContDiff ℝ 1 g
  /-- `xₙ = g x'  ⟹  T x ∈ ∂Ω` inside the cylinder. -/
  mem_frontier : ∀ x ∈ cylinder g r ht, vert x = g (horiz x) → T x ∈ frontier Ω
  /-- `xₙ < g x'  ⟹  T x ∈ Ω` inside the cylinder. -/
  mem_inside : ∀ x ∈ cylinder g r ht, vert x < g (horiz x) → T x ∈ Ω
  /-- `xₙ > g x'  ⟹  T x ∉ Ω` inside the cylinder. -/
  mem_outside : ∀ x ∈ cylinder g r ht, g (horiz x) < vert x → T x ∉ Ω

variable {Ω : Set (EN m)}
namespace CylinderChart
/-- The chart's neighborhood in space: the image of the cylinder under
the rigid motion. -/
def U (c : CylinderChart Ω) : Set (EN m) := c.T '' cylinder c.g c.r c.ht

end CylinderChart
/-- **The C¹-boundary hypothesis** (paper: "Ω̄ has C¹ boundary", made
precise in proof step 2): every boundary point admits a cylinder
chart. -/
def HasC1Boundary (Ω : Set (EN m)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ c : CylinderChart Ω, x₀ ∈ c.U

section NormalTheory
variable (c : CylinderChart Ω) {z : (EM m)}
end NormalTheory
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
end Generic
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
variable {Ω : Set (EN m)}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
variable {Ω : Set (EN m)}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ} {Ω : Set (EN m)}
/-- `⟪∇u(x), w⟫ = Du(x)·w` — the gradient is the Riesz representative of
the Fréchet derivative (ambient-space version of `inner_gradient_eq`). -/
lemma inner_gradient_apply (u : EN m → ℝ) (x w : EN m) :
    ⟪gradient u x, w⟫ = fderiv ℝ u x w := by
  rw [gradient]
  exact InnerProductSpace.toDual_symm_apply

variable {ν : EN m → EN m}
end
end GeneralizedDivergenceStandalone
end
end

section
-- Adapted from reference `PDE/Background/CalculusMeasureTheory/ENCoordinates.lean`
/-!
# Coordinates on `EN m`: the bridge `ℝⁿ = EN m ≃ (Fin (m+1) → ℝ)`

The divergence-theorem framework (`GeneralizedDivergence`) models `ℝⁿ`, `n = m + 1`, as the
ℓ²-product `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`, while the Sobolev-space library
(`WkpU`, `HkU`, …) lives on the coordinate model `Fin d → ℝ`. This module provides the linear
coordinate chart identifying the two:

* `toPi m : EN m ≃L[ℝ] RN m` (`RN m = Fin (dN m : ℕ) → ℝ = Fin (m+1) → ℝ`, spelled through the
  positive natural `dN m = m + 1` so that the `WkpU`/`HkU` instances apply verbatim),
  `x = (x', xₙ) ↦ (x'₁, …, x'ₘ, xₙ)` (`Fin.snoc`), with the
  component formulas `toPi_apply_castSucc`, `toPi_apply_last` and the inverse `toPi_symm_apply`;
* `measurePreserving_toPi`, `measurePreserving_toPi_symm`: the chart carries Lebesgue measure to
  Lebesgue measure (it is the composition of the three measure-preserving identifications
  `WithLp.ofLp`, `PiLp.ofLp × id`, and `Fin.snoc`), hence `setIntegral_image_toPi`:
  `∫_{toPi '' s} F ∘ toPi⁻¹ = ∫_s F`;
* `enBasis m i = toPi⁻¹ (eᵢ)`: the standard orthonormal basis of `EN m` in these coordinates;
  `inner_enBasis : ⟪x, enBasis i⟫ = (toPi x) i`, `inner_eq_sum_toPi : ⟪x, y⟫ = Σᵢ (toPi x)ᵢ (toPi y)ᵢ`
  (so the chart is an isometry for the Euclidean structure of `EN m`, even though `Fin (m+1) → ℝ`
  carries the sup norm);
* calculus transport: `fderiv_comp_toPi_symm` identifies the coordinate partial derivatives of
  `u ∘ toPi⁻¹` with the directional derivatives of `u` along `enBasis`, and
  `inner_gradient_eq_sum`, `norm_gradient_sq_eq_sum` express `⟪∇u, ∇v⟫` and `‖∇u‖²` as sums of
  products of these partials; `contDiffOn_comp_toPi_symm`, `isOpen_image_toPi`,
  `isBounded_image_toPi` transport regularity and the domain.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- The dimension `n = m + 1` as a positive natural number: the `d` of the Sobolev spaces
`WkpU d k p U hU`. -/
abbrev dN (m : ℕ) : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩

/-- The coordinate model `ℝⁿ = Fin n → ℝ` of the Sobolev layer, written with `n = (dN m : ℕ)` so
that the `WkpU`/`HkU` instances (which are stated for `Fin (d : ℕ+) → ℝ`) apply verbatim; it is
definitionally `Fin (m + 1) → ℝ`. -/
abbrev RN (m : ℕ) : Type := Fin ((dN m : ℕ+) : ℕ) → ℝ

/-! ### The coordinate chart -/

/-- The coordinate map `(x', xₙ) ↦ (x'₁, …, x'ₘ, xₙ)`, on the `Fin (m + 1)` spelling of `ℝⁿ`. -/
def toPiFun (x : EN m) : Fin (m + 1) → ℝ := Fin.snoc (fun j => horiz x j) (vert x)

/-- The inverse coordinate map `y ↦ ((y₁, …, yₘ), yₙ)`. -/
def ofPiFun (y : Fin (m + 1) → ℝ) : EN m :=
  WithLp.toLp 2 (WithLp.toLp 2 (Fin.init y), y (Fin.last m))

/-- `toPiFun` preserves addition. -/
theorem toPiFun_add (x y : EN m) : toPiFun (x + y) = toPiFun x + toPiFun y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [toPiFun, Fin.snoc_last, vert]
  · simp [toPiFun, Fin.snoc_castSucc, horiz]

/-- `toPiFun` preserves scalar multiplication. -/
theorem toPiFun_smul (c : ℝ) (x : EN m) : toPiFun (c • x) = c • toPiFun x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [toPiFun, Fin.snoc_last, vert]
  · simp [toPiFun, Fin.snoc_castSucc, horiz]

/-- `ofPiFun (toPiFun x)` equals `x`. -/
theorem ofPiFun_toPiFun (x : EN m) : ofPiFun (toPiFun x) = x := by
  simp only [ofPiFun, toPiFun, Fin.init_snoc, Fin.snoc_last]
  rw [← toLp_horiz_vert x]
  rfl

/-- `toPiFun (ofPiFun y)` equals `y`. -/
theorem toPiFun_ofPiFun (y : Fin (m + 1) → ℝ) : toPiFun (ofPiFun y) = y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [toPiFun, ofPiFun, Fin.snoc_last, vert]
  · simp [toPiFun, ofPiFun, Fin.snoc_castSucc, horiz, Fin.init]

/-- The coordinate chart `EN m ≃ₗ RN m`, `(x', xₙ) ↦ (x'₁, …, x'ₘ, xₙ)`. -/
def toPiLinear (m : ℕ) : EN m ≃ₗ[ℝ] RN m where
  toFun x := toPiFun x
  invFun y := ofPiFun y
  map_add' x y := toPiFun_add x y
  map_smul' c x := toPiFun_smul c x
  left_inv x := ofPiFun_toPiFun x
  right_inv y := toPiFun_ofPiFun y

/-- The coordinate chart `EN m ≃L[ℝ] (Fin (m+1) → ℝ)` as a continuous linear equivalence. -/
def toPi (m : ℕ) : EN m ≃L[ℝ] RN m :=
  (toPiLinear m).toContinuousLinearEquiv

/-- `toPi m x` equals `toPiFun x`. -/
theorem toPi_apply (x : EN m) : toPi m x = toPiFun x := rfl

/-- `toPi m x (Fin.castSucc j)` equals `horiz x j`. -/
theorem toPi_apply_castSucc (x : EN m) (j : Fin m) :
    toPi m x (Fin.castSucc j) = horiz x j := by
  rw [toPi_apply, toPiFun, Fin.snoc_castSucc]

/-- `toPi m x (Fin.last m)` equals `vert x`. -/
theorem toPi_apply_last (x : EN m) : toPi m x (Fin.last m) = vert x := by
  rw [toPi_apply, toPiFun, Fin.snoc_last]

/-- `horiz ((toPi m).symm y) j` equals `y (Fin.castSucc j)`. -/
theorem horiz_toPi_symm (y : RN m) (j : Fin m) :
    horiz ((toPi m).symm y) j = y (Fin.castSucc j) := rfl

/-- `vert ((toPi m).symm y)` equals `y (Fin.last m)`. -/
theorem vert_toPi_symm (y : RN m) : vert ((toPi m).symm y) = y (Fin.last m) := rfl

/-- The chart as a measurable equivalence. -/
def toPiMeasurable (m : ℕ) : EN m ≃ᵐ RN m :=
  (toPi m).toHomeomorph.toMeasurableEquiv

/-- `toPi m` is a measurable embedding. -/
theorem measurableEmbedding_toPi : MeasurableEmbedding (toPi m) :=
  (toPiMeasurable m).measurableEmbedding

/-! ### Measure preservation -/

/-- The chart is the composition of `WithLp.ofLp`, `PiLp.ofLp × id` and `Fin.snoc` (the inverse
of `Fin.insertNth (Fin.last m)` after swapping the factors). -/
theorem toPi_eq_comp :
    ⇑(toPi m) =
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm ∘ Prod.swap)
        ∘ (Prod.map (WithLp.ofLp : EM m → Fin m → ℝ) (id : ℝ → ℝ))
        ∘ (WithLp.ofLp : EN m → EM m × ℝ) := by
  funext x
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Prod.swap, Prod.map, Fin.insertNth_last']
  rfl

/-- **The chart preserves Lebesgue measure.** -/
theorem measurePreserving_toPi : MeasurePreserving (toPi m) volume volume := by
  rw [toPi_eq_comp]
  have h1 : MeasurePreserving (WithLp.ofLp : EN m → EM m × ℝ) volume volume :=
    WithLp.volume_preserving_ofLp (EM m) ℝ
  have h2 : MeasurePreserving (Prod.map (WithLp.ofLp : EM m → Fin m → ℝ) (id : ℝ → ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin m)).prod (MeasurePreserving.id _)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm ∘ Prod.swap)
      volume volume := by
    refine MeasurePreserving.comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm) ?_
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

/-- `toPiMeasurable m` pushes `volume` forward to `volume`. -/
theorem measurePreserving_toPiMeasurable : MeasurePreserving (toPiMeasurable m) volume volume :=
  measurePreserving_toPi

/-- The inverse coordinate equivalence for the product realization preserves volume. -/
theorem measurePreserving_toPi_symm : MeasurePreserving (toPi m).symm volume volume :=
  (measurePreserving_toPiMeasurable (m := m)).symm _

/-- Transport of set integrals along the chart: `∫_{toPi '' s} F ∘ toPi⁻¹ = ∫_s F`. -/
theorem setIntegral_image_toPi (F : EN m → ℝ) (s : Set (EN m)) :
    ∫ y in toPi m '' s, F ((toPi m).symm y) = ∫ x in s, F x := by
  rw [measurePreserving_toPi.setIntegral_image_emb measurableEmbedding_toPi
    (fun y => F ((toPi m).symm y)) s]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- If `s` is open, then `toPi m '' s` is open. -/
theorem isOpen_image_toPi {s : Set (EN m)} (hs : IsOpen s) : IsOpen (toPi m '' s) :=
  (toPi m).toHomeomorph.isOpenMap _ hs

/-- If `s` is bounded, then `toPi m '' s` is bounded. -/
theorem isBounded_image_toPi {s : Set (EN m)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (toPi m '' s) :=
  (toPi m).lipschitzWith.isBounded_image hs

/-- `toPi m '' s` equals `(toPi m).symm ⁻¹' s`. -/
theorem image_toPi_eq_preimage (s : Set (EN m)) : toPi m '' s = (toPi m).symm ⁻¹' s :=
  (toPi m).toEquiv.image_eq_preimage_symm s

/-- `y` belongs to `toPi m '' s` if and only if `(toPi m).symm y` belongs to `s`. -/
theorem mem_image_toPi_iff {s : Set (EN m)} {y : RN m} :
    y ∈ toPi m '' s ↔ (toPi m).symm y ∈ s := by
  rw [image_toPi_eq_preimage]; rfl

/-- The closure of `toPi m '' s` equals `toPi m '' closure s`. -/
theorem closure_image_toPi (s : Set (EN m)) : closure (toPi m '' s) = toPi m '' closure s :=
  ((toPi m).toHomeomorph.image_closure s).symm

/-! ### The orthonormal basis in chart coordinates -/

/-- The standard orthonormal basis of `EN m` seen through the chart: `enBasis m i = toPi⁻¹ eᵢ`. -/
def enBasis (m : ℕ) (i : Fin (dN m : ℕ)) : EN m := (toPi m).symm (Pi.single i 1)

/-- `toPi m (enBasis m i)` equals `Pi.single i 1`. -/
@[simp] theorem toPi_enBasis (i : Fin (dN m : ℕ)) : toPi m (enBasis m i) = Pi.single i 1 :=
  (toPi m).apply_symm_apply _

/-- `⟪x, y⟫ = Σᵢ (toPi x)ᵢ (toPi y)ᵢ`: the chart is a Euclidean isometry. -/
theorem inner_eq_sum_toPi (x y : EN m) : ⟪x, y⟫ = ∑ i, toPi m x i * toPi m y i := by
  show ⟪x, y⟫ = ∑ i : Fin (m + 1), toPi m x i * toPi m y i
  rw [inner_eq, Fin.sum_univ_castSucc]
  simp only [toPi_apply_castSucc, toPi_apply_last]
  congr 1
  simp [PiLp.inner_apply, mul_comm]

/-- The chart coordinates are the inner products with the basis vectors. -/
theorem inner_enBasis (x : EN m) (i : Fin (dN m : ℕ)) : ⟪x, enBasis m i⟫ = toPi m x i := by
  rw [inner_eq_sum_toPi, toPi_enBasis, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The squared norm of `x` expands as the sum `∑ i, toPi m x i ^ 2`. -/
theorem norm_sq_eq_sum_toPi (x : EN m) : ‖x‖ ^ 2 = ∑ i, toPi m x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_toPi]
  simp [sq]

/-! ### Calculus transport -/

/-- The coordinate partial derivatives of `u ∘ toPi⁻¹` are the directional derivatives of `u`
along the basis `enBasis`. (Unconditional: both sides are `0` when `u` is not differentiable.) -/
theorem fderiv_comp_toPi_symm (u : EN m → ℝ) (x : EN m) (i : Fin (dN m : ℕ)) :
    fderiv ℝ (u ∘ (toPi m).symm) (toPi m x) (Pi.single i 1) = fderiv ℝ u x (enBasis m i) := by
  rw [(toPi m).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- `⟪∇u, ∇v⟫ = Σᵢ ∂ᵢu ∂ᵢv` with `∂ᵢ = D(·)(enBasis i)`. -/
theorem inner_gradient_eq_sum (u v : EN m → ℝ) (x : EN m) :
    ⟪gradient u x, gradient v x⟫
      = ∑ i, fderiv ℝ u x (enBasis m i) * fderiv ℝ v x (enBasis m i) := by
  rw [inner_eq_sum_toPi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_enBasis, ← inner_enBasis, inner_gradient_apply, inner_gradient_apply]

/-- `‖∇u‖² = Σᵢ (∂ᵢu)²`. -/
theorem norm_gradient_sq_eq_sum (u : EN m → ℝ) (x : EN m) :
    ‖gradient u x‖ ^ 2 = ∑ i, fderiv ℝ u x (enBasis m i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum]
  simp [sq]

/-- If `u` is of differentiability order `n`, then `u ∘ (toPi m).symm` is of differentiability
order `n`. -/
theorem contDiff_comp_toPi_symm {n : WithTop ℕ∞} {u : EN m → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (u ∘ (toPi m).symm) :=
  hu.comp (toPi m).symm.contDiff

/-- If `u` is of differentiability order `n` on `O`, then `u ∘ (toPi m).symm` is of
differentiability order `n` on `toPi m '' O`. -/
theorem contDiffOn_comp_toPi_symm {n : WithTop ℕ∞} {u : EN m → ℝ} {O : Set (EN m)}
    (hu : ContDiffOn ℝ n u O) : ContDiffOn ℝ n (u ∘ (toPi m).symm) (toPi m '' O) := by
  rw [image_toPi_eq_preimage]
  exact ((toPi m).symm.contDiffOn_comp_iff).mpr hu

end GeneralizedDivergenceStandalone

end
end

section
-- Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothBoundary.lean` (selected declarations)
open scoped ContDiff
namespace GeneralizedDivergenceStandalone
variable {m : ℕ} {Ω : Set (EN m)}
/-- **`Cᵏ` boundary**: every boundary point has a cylinder chart whose graph function is `Cᵏ`. -/
def HasCkBoundary (k : WithTop ℕ∞) (Ω : Set (EN m)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ c : CylinderChart Ω, ContDiff ℝ k c.g ∧ x₀ ∈ c.U

/-- **Smooth (`C^∞`) boundary**: every boundary point has a cylinder chart with a `C^∞` graph
function. -/
def HasSmoothBoundary (Ω : Set (EN m)) : Prop :=
  HasCkBoundary ∞ Ω

end GeneralizedDivergenceStandalone
end

section
-- Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/LipschitzBoundary.lean`
namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- A **Lipschitz cylinder chart** for `Ω`: a rigid motion `T` and a globally `L`-Lipschitz
function `g : ℝⁿ⁻¹ → ℝ` such that inside the cylinder of radius `r` and height `ht` around the
graph, the graph lies on `∂Ω`, the strict subgraph in `Ω`, and the strict supergraph outside `Ω`.
Encoding: the Library's `CylinderChart` with `ContDiff ℝ 1 g` replaced by `LipschitzWith L g`
(a function Lipschitz on the disc extends globally Lipschitz, McShane), so a `C¹` chart with
Lipschitz graph function is a Lipschitz chart field by field. -/
structure LipschitzCylinderChart (Ω : Set (EN m)) where
  /-- The rigid motion (rotation + translation + possibly a reflection). -/
  T : (EN m) ≃ᵃⁱ[ℝ] (EN m)
  /-- The boundary is locally the graph of `g`. -/
  g : (EM m) → ℝ
  /-- Radius of the cylinder. -/
  r : ℝ
  /-- Half-height of the cylinder. -/
  ht : ℝ
  /-- `r` is positive. -/
  hr : 0 < r
  /-- `ht` is positive. -/
  hht : 0 < ht
  /-- The Lipschitz constant of `g`. -/
  L : NNReal
  /-- `g` is globally `L`-Lipschitz. -/
  hg : LipschitzWith L g
  /-- `xₙ = g x'  ⟹  T x ∈ ∂Ω` inside the cylinder. -/
  mem_frontier : ∀ x ∈ cylinder g r ht, vert x = g (horiz x) → T x ∈ frontier Ω
  /-- `xₙ < g x'  ⟹  T x ∈ Ω` inside the cylinder. -/
  mem_inside : ∀ x ∈ cylinder g r ht, vert x < g (horiz x) → T x ∈ Ω
  /-- `xₙ > g x'  ⟹  T x ∉ Ω` inside the cylinder. -/
  mem_outside : ∀ x ∈ cylinder g r ht, g (horiz x) < vert x → T x ∉ Ω

/-- The chart's neighbourhood in space: the image of the cylinder under the rigid motion. -/
def LipschitzCylinderChart.U {Ω : Set (EN m)} (c : LipschitzCylinderChart Ω) : Set (EN m) :=
  c.T '' cylinder c.g c.r c.ht

end GeneralizedDivergenceStandalone
end

section

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone
end

section
/-! ## L13: Balls are smooth domains -/

namespace GeneralizedDivergenceStandalone.BallND

variable {m : ℕ}

end GeneralizedDivergenceStandalone.BallND

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`
open MeasureTheory
open ENNReal
open Filter Topology
open NNReal
section Sobolev
variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Background.FunctionalAnalysis.TestFunctionPairingND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The directional derivative of `φ` is supported in the support of `φ`.
-/
theorem tsupport_dirDeriv_subset (φ : E → ℝ) (v : E) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ v

/-- A directional derivative of a compactly supported function is compactly supported.
-/
theorem hasCompactSupport_dirDeriv {φ : E → ℝ} (hφ : HasCompactSupport φ) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  hφ.mono' ((subset_tsupport _).trans (tsupport_dirDeriv_subset φ v))

/-- The directional derivative of a `C^{n+1}` function is `C^n`.
-/
theorem contDiff_dirDeriv {n : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ (n + 1) φ) (v : E) :
    ContDiff ℝ n (fun x => fderiv ℝ φ x v) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

/-- On an open set, the directional derivative of a `C¹` function is continuous.
-/
theorem continuousOn_dirDeriv_of_isOpen {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (v : E) :
    ContinuousOn (fun x => fderiv ℝ g x v) U :=
  (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

omit [NormedSpace ℝ E] in
/-- If `g` is continuous on the open set `U` and `h` is continuous with `tsupport h ⊆ U`, then
`g · h` is continuous on the whole space (it vanishes near every point outside `U`).
-/
theorem continuous_mul_of_continuousOn_of_tsupport_subset {U : Set E} (hU : IsOpen U)
    {g h : E → ℝ} (hg : ContinuousOn g U) (hh : Continuous h) (hhU : tsupport h ⊆ U) :
    Continuous (fun x => g x * h x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hg.continuousAt (hU.mem_nhds hx)).mul hh.continuousAt
  · have hx' : x ∉ tsupport h := fun h' => hx (hhU h')
    have hev : (fun _ : E => (0 : ℝ)) =ᶠ[𝓝 x] fun y => g y * h y := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
      simp [hy]
    exact continuousAt_const.congr hev

omit [NormedSpace ℝ E] in
/-- If `g` is continuous on the open set `U` and `h` is continuous, compactly supported with
`tsupport h ⊆ U`, then `g · h` is integrable for any locally finite measure.
-/
theorem integrable_mul_of_continuousOn_of_tsupport_subset [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {g h : E → ℝ} (hg : ContinuousOn g U) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hhU : tsupport h ⊆ U) :
    Integrable (fun x => g x * h x) μ :=
  (continuous_mul_of_continuousOn_of_tsupport_subset hU hg hh hhU).integrable_of_hasCompactSupport
    hhc.mul_left

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
/-- **First-order integration by parts against a test function.**  For `g ∈ C¹(U)` and a `C¹`
compactly supported `φ` with `tsupport φ ⊆ U`, `∫ g ∂_vφ = −∫ (∂_v g) φ`; no boundary terms
appear.
-/
theorem integral_mul_dirDeriv_eq_neg {U : Set E} (hU : IsOpen U) {g φ : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (v : E) :
    ∫ x, g x * fderiv ℝ φ x v ∂μ = - ∫ x, fderiv ℝ g x v * φ x ∂μ := by
  have hφ' : Continuous (fun x => fderiv ℝ φ x v) := (contDiff_dirDeriv (n := 0) hφ v).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU
      (continuousOn_dirDeriv_of_isOpen hU hg v) hφ.continuous hφc hφU
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU (hg.continuousOn) hφ'
      (hasCompactSupport_dirDeriv hφc v) ((tsupport_dirDeriv_subset φ v).trans hφU)
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU (hg.continuousOn) hφ.continuous
      hφc hφU
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hφU hx))
  · intro x _
    exact (hφ.differentiable one_ne_zero).differentiableAt

end Background.FunctionalAnalysis.TestFunctionPairingND
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ContDiffOnWeakDerivative.lean`
open MeasureTheory Set
open scoped ENNReal
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The `L¹_loc(U)` class of a measurable function bounded on `U`.
-/
noncomputable def boundedClass (_hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
    (hM : ∀ x ∈ U, |u x| ≤ M) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk u hm.aestronglyMeasurable, fun C hC hCU => by
    haveI : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC.measure_lt_top⟩
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk u _))).mpr ?_
    refine MemLp.of_bound hm.aestronglyMeasurable M ?_
    rw [ae_restrict_iff' hC.measurableSet]
    exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hM x (hCU hx)⟩

/-- Assume `U` is open, `u` is measurable, and `∀ x ∈ U, |u x| ≤ M`. Then `((boundedClass hU hm hM
: Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)` agrees with `u` almost everywhere with respect to `μU d U`.
-/
theorem boundedClass_coe (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
    (hM : ∀ x ∈ U, |u x| ≤ M) :
    ((boundedClass hU hm hM : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] u :=
  AEEqFun.coeFn_mk u _

/-- Assume `U` is open, `u` is measurable, and `∀ x ∈ U, |u x| ≤ M`. Then `((boundedClass hU hm hM
: Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)` belongs to $L^\infty$ with respect to `μU d U`. -/
theorem boundedClass_memLp_top (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
    (hM : ∀ x ∈ U, |u x| ≤ M) :
    MemLp ((boundedClass hU hm hM : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) ⊤ (μU d U) := by
  refine (memLp_congr_ae (boundedClass_coe hU hm hM)).mpr ?_
  refine memLp_top_of_bound hm.aestronglyMeasurable M ?_
  unfold μU
  rw [ae_restrict_iff' hU.measurableSet]
  exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx

/-- [tbnode: ref:988fa989848f34bf1b1196d5] **Integration by parts on `U`** for `u ∈ C¹(U)` against `φ ∈ C_c^∞(U)`:
`∫_U u ∂ᵢφ = −∫_U ∂ᵢu φ`.
Reference: `Sobolev.integral_mul_fderiv_eq_neg_of_contDiffOn`
(`PDE/FunctionSpaces/SobolevSpace/ContDiffOnWeakDerivative.lean`, lines 54–67). -/
theorem integral_mul_fderiv_eq_neg_of_contDiffOn (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (v : Fin d → ℝ) :
    ∫ x in U, u x * fderiv ℝ φ x v = -∫ x in U, fderiv ℝ u x v * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : ∫ x in U, u x * fderiv ℝ φ x v = ∫ x, u x * fderiv ℝ φ x v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : x ∉ tsupport φ := fun h => hx (hφ.2.1 h)
    rw [fderiv_of_notMem_tsupport ℝ this, ContinuousLinearMap.zero_apply, mul_zero]
  have h2 : ∫ x in U, fderiv ℝ u x v * φ x = ∫ x, fderiv ℝ u x v * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : x ∉ tsupport φ := fun h => hx (hφ.2.1 h)
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  rw [h1, h2]
  exact integral_mul_dirDeriv_eq_neg hU hu hφ1 hφ.1 hφ.2.1 v

/-- **The weak derivative of a bounded `C¹(U)` function is classical.**
-/
theorem isWeakMultiDerivU_boundedClass (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hm : Measurable u) {M : ℝ} (hM : ∀ x ∈ U, |u x| ≤ M)
    (i : Fin d) {M' : ℝ} (hM' : ∀ x ∈ U, |fderiv ℝ u x (Pi.single i 1)| ≤ M') :
    IsWeakMultiDerivU U (fun _ : Fin 1 => i) (boundedClass hU hm hM)
      (boundedClass hU (measurable_fderiv_apply_const ℝ u (Pi.single i 1)) hM') := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have e1 : ∫ x in U, ((boundedClass hU hm hM : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ φ x (Pi.single i 1) = ∫ x in U, u x * fderiv ℝ φ x (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [boundedClass_coe hU hm hM] with x hx
    rw [hx]
  have e2 : ∫ x in U, ((boundedClass hU (measurable_fderiv_apply_const ℝ u (Pi.single i 1)) hM' :
      Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x * φ x
      = ∫ x in U, fderiv ℝ u x (Pi.single i 1) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [boundedClass_coe hU (measurable_fderiv_apply_const ℝ u (Pi.single i 1)) hM']
      with x hx
    rw [hx]
  rw [e1, e2]
  exact integral_mul_fderiv_eq_neg_of_contDiffOn hU hu hφ _

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/MollificationCore.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- If `U` is measurable, then `extZ U f` agrees with the underlying function of `f` almost
everywhere with respect to `μU d U`. -/
lemma extZ_ae_eq (hU : MeasurableSet U) (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
    extZ U f =ᵐ[μU d U] ⇑f := by
  filter_upwards [ae_restrict_mem hU] with x hx
  exact Set.indicator_of_mem hx _

/-- Right-peeling form of `iteratedFDeriv_succ_apply_right`, with the evaluation pushed
inside: the `(n+1)`-st derivative applied to `m` is the `n`-th derivative of the directional
derivative along the last entry of `m`.
-/
lemma iteratedFDeriv_succ_apply_right' {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (n : ℕ) (x : Fin d → ℝ)
    (m : Fin (n + 1) → (Fin d → ℝ)) :
    iteratedFDeriv ℝ (n + 1) F x m
      = iteratedFDeriv ℝ n (fun y => fderiv ℝ F y (m (Fin.last n))) x (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by exact_mod_cast le_top)
  have hcomp : iteratedFDeriv ℝ n (fun y => fderiv ℝ F y (m (Fin.last n))) x
      = (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last n))).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fderiv ℝ F) x) :=
    ContinuousLinearMap.iteratedFDeriv_comp_left
      (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last n))) hfd.contDiffAt
      (by exact_mod_cast le_top)
  rw [hcomp]
  rfl

/-- **Iterated directional derivatives of a convolution hit the smooth factor**:
`D^m (f ⋆ g) = f ⋆ D^m g` for `f` locally integrable and `g` smooth with compact support.
-/
lemma iteratedFDeriv_convolution_right (n : ℕ) :
    ∀ {f g : (Fin d → ℝ) → ℝ}, LocallyIntegrable f volume →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
      ∀ (x : Fin d → ℝ) (m : Fin n → (Fin d → ℝ)),
        iteratedFDeriv ℝ n (f ⋆ g) x m
          = (f ⋆ fun z => iteratedFDeriv ℝ n g z m) x := by
  induction n with
  | zero =>
    intro f g hf hg hgs x m
    have h0 : (fun z => iteratedFDeriv ℝ 0 g z m) = g :=
      funext fun z => iteratedFDeriv_zero_apply m
    rw [iteratedFDeriv_zero_apply, h0]
  | succ n ih =>
    intro f g hf hg hgs x m
    have hconv_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ⋆ g) :=
      HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hgs hf hg
    rw [iteratedFDeriv_succ_apply_right' hconv_smooth n x m]
    have hgd_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => fderiv ℝ g z (m (Fin.last n))) :=
      (hg.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    have hgd_supp : HasCompactSupport (fun z => fderiv ℝ g z (m (Fin.last n))) :=
      HasCompactSupport.comp_left
        (g := fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (m (Fin.last n)))
        (hgs.fderiv ℝ) rfl
    have hfd : (fun y => fderiv ℝ (f ⋆ g) y (m (Fin.last n)))
        = fun y => (f ⋆ fun z => fderiv ℝ g z (m (Fin.last n))) y := by
      funext y
      rw [(hgs.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hf
        (hg.of_le (by exact_mod_cast le_top)) y).fderiv]
      exact convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ) hf
        (hgs.fderiv ℝ) (hg.continuous_fderiv (by simp)) y (m (Fin.last n))
    rw [hfd, ih hf hgd_smooth hgd_supp x (Fin.init m)]
    congr 1
    funext z
    exact (iteratedFDeriv_succ_apply_right' hg n z m).symm

/-- Iterated derivatives of the reflected function `z ↦ g (x − z)`: composing with the
negation continuous linear map and a translation; the multilinear sign is `(−1)ⁿ`.
-/
lemma iteratedFDeriv_comp_const_sub {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (n : ℕ) (x y : Fin d → ℝ)
    (m : Fin n → (Fin d → ℝ)) :
    iteratedFDeriv ℝ n (fun z => g (x - z)) y m
      = (-1 : ℝ) ^ n • iteratedFDeriv ℝ n g (x - y) m := by
  have hdecomp : (fun z : Fin d → ℝ => g (x - z))
      = (fun w : Fin d → ℝ => g (x + w)) ∘ ⇑(-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) := by
    funext z
    simp [sub_eq_add_neg]
  have htrans : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin d → ℝ => g (x + w)) :=
    hg.comp (contDiff_const.add contDiff_id)
  rw [hdecomp,
    ContinuousLinearMap.iteratedFDeriv_comp_right
      (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) htrans y (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have harg : (fun i => (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) (m i))
      = fun i => (-1 : ℝ) • m i := by
    funext i
    simp
  have hpt : (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) y = -y := by simp
  rw [harg, hpt, iteratedFDeriv_comp_add_left n x (-y),
    ContinuousMultilinearMap.map_smul_univ]
  rw [show x + -y = x - y from (sub_eq_add_neg x y).symm]
  congr 1
  simp

/-- For `x` with `closedBall x φ.rOut ⊆ U`, the reflected bump `y ↦ φ.normed (x − y)` is a
`Cc_inftyU` test function on `U`.
-/
lemma bumpReflect_mem_Cc_inftyU (φ : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ)
    (hx : Metric.closedBall x φ.rOut ⊆ U) :
    (fun y => φ.normed volume (x - y)) ∈ Cc_inftyU d U := by
  have hsupp : Function.support (fun y => φ.normed volume (x - y))
      ⊆ Metric.ball x φ.rOut := by
    intro y hy
    have hmem : x - y ∈ Function.support (φ.normed volume) := hy
    rw [φ.support_normed_eq (μ := volume), Metric.mem_ball, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hmem
  have htsupp : tsupport (fun y => φ.normed volume (x - y))
      ⊆ Metric.closedBall x φ.rOut :=
    (closure_mono hsupp).trans Metric.closure_ball_subset_closedBall
  refine ⟨?_, htsupp.trans hx, ?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall x φ.rOut)
      (isClosed_tsupport _) htsupp
  · exact φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:f07e08637c353c4550c1a17a] **Bounded sets have finite measure**: if `U ⊆ ℝᵈ` is
bounded, Lebesgue measure restricted to `U` is finite, `|U| = (μU d U) univ < ∞`.
Reference: `Sobolev.measure_lt_top_of_isBounded`
(`PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`, lines 29–31). -/
theorem measure_lt_top_of_isBounded (hb : Bornology.IsBounded U) : (μU d U) univ < ⊤ := by
  rw [μU, Measure.restrict_apply_univ]
  exact hb.measure_lt_top

/-- A continuous function on `ℝᵈ` as an element of `Lp_locU d 1 U`.
-/
noncomputable def contClass {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk φ hφ.aestronglyMeasurable, fun C hC hCU =>
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) (AEEqFun.coeFn_mk φ _))).mpr
      (memLp_one_iff_integrable.mpr (hφ.continuousOn.integrableOn_compact hC))⟩

/-- If `φ` is continuous, then `((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ)
→ ℝ)` agrees with `φ` almost everywhere with respect to `μU d U`. -/
theorem contClass_coe {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    ((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  AEEqFun.coeFn_mk _ _

/-- The classical derivative of `φ` along the multi-index `s : Fin 1 → Fin d`:
`derivAlong φ s x = D¹φ(x)[e_{s 0}]`.
-/
noncomputable def derivAlong (φ : (Fin d → ℝ) → ℝ) (s : Fin 1 → Fin d) (x : Fin d → ℝ) : ℝ :=
  iteratedFDeriv ℝ 1 φ x (unitSeq s)

/-- If `φ` is continuously differentiable, then `derivAlong φ s` is continuous. -/
theorem continuous_derivAlong {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (s : Fin 1 → Fin d) :
    Continuous (derivAlong φ s) := by
  unfold derivAlong
  exact (ContinuousMultilinearMap.apply ℝ (fun _ => Fin d → ℝ) ℝ (unitSeq s)).continuous.comp
    (hφ.continuous_iteratedFDeriv le_rfl)

/-- **Weak derivative of a `C¹` function** on an open set: the classical derivative.
-/
theorem isWeakMultiDerivU_contClass (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (contClass (U := U) hφ.continuous)
      (contClass (U := U) (continuous_derivAlong hφ s)) := by
  intro ψ hψ
  have hψcomp : HasCompactSupport ψ := hψ.1
  have hψsupp : tsupport ψ ⊆ U := hψ.2.1
  have hψsmooth := hψ.2.2
  have hψc1 : ContDiff ℝ 1 ψ := hψsmooth.of_le (by exact_mod_cast le_top)
  have hDψ : (fun x => (iteratedFDeriv ℝ 1 ψ x) (unitSeq s)) ∈ Cc_inftyU d U :=
    FderivCcinfty s hψ
  calc ∫ x, (contClass (U := U) hφ.continuous : (Fin d → ℝ) → ℝ) x •
          (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U
      = ∫ x, φ x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U := by
        refine integral_congr_ae ((contClass_coe hφ.continuous).mono fun x hx => ?_)
        dsimp only; rw [hx]
    _ = ∫ x, (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) • φ x ∂μU d U := by
        congr 1; funext x; rw [smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ∫ x, (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) • φ x ∂volume :=
        integral_muU_eq_volume_of_Cc hU hDψ φ
    _ = ∫ x, φ x * fderiv ℝ ψ x (Pi.single (s 0) 1) ∂volume := by
        congr 1; funext x
        rw [smul_eq_mul, mul_comm, iteratedFDeriv_one_apply]
        simp [unitSeq]
    _ = - ∫ x, fderiv ℝ φ x (Pi.single (s 0) 1) * ψ x ∂volume :=
        integral_mul_dirDeriv_eq_neg hU hφ.contDiffOn hψc1 hψcomp hψsupp _
    _ = - ∫ x, ψ x • derivAlong φ s x ∂volume := by
        congr 2; funext x
        rw [smul_eq_mul, mul_comm]; congr 1
        simp [derivAlong, iteratedFDeriv_one_apply, unitSeq]
    _ = - ∫ x, ψ x • derivAlong φ s x ∂μU d U := by
        rw [← integral_muU_eq_volume_of_Cc hU hψ (derivAlong φ s)]
    _ = (-1 : ℝ) ^ (1 : ℕ) •
        ∫ x, ψ x • (contClass (U := U) (continuous_derivAlong hφ s) : (Fin d → ℝ) → ℝ) x
          ∂μU d U := by
        rw [pow_one, neg_smul, one_smul]; congr 1
        refine integral_congr_ae ((contClass_coe (continuous_derivAlong hφ s)).mono fun x hx => ?_)
        dsimp only; rw [hx]

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean`
open MeasureTheory Set
open scoped ENNReal
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The classical derivative of `φ` along the ordered multi-index `s : Fin n → Fin d`:
`Dⁿφ(x)[e_{s 0}, …, e_{s (n-1)}]`.
-/
noncomputable def iterDerivAlong {n : ℕ} (φ : (Fin d → ℝ) → ℝ) (s : Fin n → Fin d)
    (x : Fin d → ℝ) : ℝ :=
  iteratedFDeriv ℝ n φ x (unitSeq s)

/-- `iterDerivAlong φ s x` equals `fderiv ℝ φ x (Pi.single (s 0) 1)`. -/
theorem iterDerivAlong_one (φ : (Fin d → ℝ) → ℝ) (s : Fin 1 → Fin d) (x : Fin d → ℝ) :
    iterDerivAlong φ s x = fderiv ℝ φ x (Pi.single (s 0) 1) := by
  simp [iterDerivAlong, iteratedFDeriv_one_apply, unitSeq]

/-- **Left peeling**: `∂ˢφ = ∂_{s 0} (∂^{tail s} φ)` (the first entry is the outermost derivative).
-/
theorem iterDerivAlong_succ_left {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ (n + 1) φ)
    (s : Fin (n + 1) → Fin d) (x : Fin d → ℝ) :
    iterDerivAlong φ s x = fderiv ℝ (iterDerivAlong φ (Fin.tail s)) x (Pi.single (s 0) 1) := by
  unfold iterDerivAlong
  rw [iteratedFDeriv_succ_apply_left]
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n φ) x :=
    (hφ.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin d → ℝ) ℝ
    (unitSeq (Fin.tail s))).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have e : (fun y => iteratedFDeriv ℝ n φ y (unitSeq (Fin.tail s))) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin d → ℝ) ℝ (unitSeq (Fin.tail s))) ∘
        iteratedFDeriv ℝ n φ := rfl
  rw [e, h]
  rfl

/-- The classical derivative of a test function along `s` is again a test function.
-/
theorem iterDerivAlong_mem_Cc_inftyU {n : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U)
    (s : Fin n → Fin d) : iterDerivAlong ψ s ∈ Cc_inftyU d U :=
  FderivCcinfty s hψ

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/Mollification.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
variable {hU : IsOpen U}
/-- **The mollified weak derivative is the mollifier convolved with the weak derivative**
(Evans §5.3.1, step 2): for `u ∈ W^{k,p}(U)` and every `x` whose closed `φ.rOut`-ball lies in
`U`, `D^s (mollify φ U u) x = mollify φ U (D^s_weak u) x`.
-/
theorem mollify_weakDeriv {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : ContDiffBump (0 : Fin d → ℝ)) (u : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (x : Fin d → ℝ) (hx : Metric.closedBall x φ.rOut ⊆ U) :
    iteratedFDeriv ℝ n (mollify φ U u.val.val) x (unitSeq s)
      = mollify φ U (WkpU.weakDeriv u n hn s) x := by
  have hloc : LocallyIntegrable (extZ U u.val.val) volume :=
    extZ_locallyIntegrable hU (WkpU.memLp u)
  have hclass := iteratedFDeriv_convolution_right n hloc
    (φ.contDiff_normed (μ := volume)) (φ.hasCompactSupport_normed (μ := volume)) x
    (unitSeq s)
  -- reduce both sides to integrals over `μU d U`
  have hind : ∀ (g : (Fin d → ℝ) →ₘ[μU d U] ℝ) (K : (Fin d → ℝ) → ℝ),
      (∫ t, ContinuousLinearMap.lsmul ℝ ℝ (extZ U g t) (K (x - t)) ∂volume)
        = ∫ t, (g : (Fin d → ℝ) → ℝ) t • K (x - t) ∂μU d U := by
    intro g K
    have heq : (fun t => ContinuousLinearMap.lsmul ℝ ℝ (extZ U g t) (K (x - t)))
        = U.indicator fun t => (g : (Fin d → ℝ) → ℝ) t • K (x - t) := by
      funext t
      by_cases ht : t ∈ U
      · simp [extZ, Set.indicator_of_mem ht]
      · simp [extZ, Set.indicator_of_notMem ht]
    rw [heq, integral_indicator hU.measurableSet]
    rfl
  simp only [mollify]
  rw [hclass, convolution_def,
    hind u.val.val (fun z => iteratedFDeriv ℝ n (φ.normed volume) z (unitSeq s)),
    convolution_def, hind (WkpU.weakDeriv u n hn s) (φ.normed volume)]
  -- the IBP identity with the reflected bump as test function
  have hspec := WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s)
    (fun y => φ.normed volume (x - y)) (bumpReflect_mem_Cc_inftyU φ x hx)
  -- reflect the iterated derivative of the test function
  have hrefl : (fun t => (u.val : (Fin d → ℝ) → ℝ) t •
        (iteratedFDeriv ℝ n (fun y => φ.normed volume (x - y)) t) (unitSeq s))
      =ᵐ[μU d U] fun t => (-1 : ℝ) ^ (n : ℕ) • ((u.val : (Fin d → ℝ) → ℝ) t •
        iteratedFDeriv ℝ n (φ.normed volume) (x - t) (unitSeq s)) := by
    refine Eventually.of_forall (fun t => ?_)
    dsimp only
    rw [iteratedFDeriv_comp_const_sub (φ.contDiff_normed (μ := volume)) n x t (unitSeq s)]
    simp only [smul_eq_mul]
    ring
  rw [integral_congr_ae hrefl, integral_smul] at hspec
  -- cancel the (−1)ⁿ and finish by commuting the product
  have hmain := smul_right_injective ℝ
    (pow_ne_zero (n : ℕ) (neg_ne_zero.mpr (one_ne_zero (α := ℝ)))) hspec
  rw [hmain]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  simp only [smul_eq_mul, WkpU.weakDeriv]
  ring

end

section
-- [B1 prover port] Adapted from reference `PDE/Background/MeasureTheory/MollifiersAndConvolution.lean`
open MeasureTheory Metric Filter Topology Set
open scoped Convolution
namespace Mollifier
variable {d : ℕ+}
/-- Local notation for `(Fin d → ℝ)`. -/
local notation "X" => (Fin d → ℝ)
/-- The standard family of bumps `η_ε` with inner radius `ε/2` and outer radius `ε`.
-/
noncomputable def stdBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : X) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

/-- The `n`-th bump of the standard sequence, `ε = 1/(n+1)`.
-/
noncomputable def stdBumpSeq (n : ℕ) : ContDiffBump (0 : X) :=
  stdBump (1 / ((n : ℝ) + 1)) (by positivity)

/-- `(stdBumpSeq (d := d) n).rOut` equals `1 / ((n : ℝ) + 1)`. -/
theorem stdBumpSeq_rOut (n : ℕ) : (stdBumpSeq (d := d) n).rOut = 1 / ((n : ℝ) + 1) := rfl

/-- `(stdBumpSeq (d := d) n).rIn` equals `1 / ((n : ℝ) + 1) / 2`. -/
theorem stdBumpSeq_rIn (n : ℕ) : (stdBumpSeq (d := d) n).rIn = 1 / ((n : ℝ) + 1) / 2 := rfl

/-- The map `fun n => (stdBumpSeq (d := d) n).rOut` converges to `0` at infinity. -/
theorem tendsto_stdBumpSeq_rOut : Tendsto (fun n => (stdBumpSeq (d := d) n).rOut) atTop (𝓝 0) := by
  simp only [stdBumpSeq_rOut]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Mollification on `U`** with the normalised bump `φ`: `u^φ(x) = ∫_U u(y) η(x − y) dy`.
-/
noncomputable def mollify (φ : ContDiffBump (0 : X)) (u : X → ℝ) (U : Set X) (x : X) : ℝ :=
  ∫ y in U, u y * φ.normed volume (x - y)

/-- Inside `U` the mollification is the convolution of `η` with the cut-off `1_K u`.
-/
theorem mollify_eq_convolution (φ : ContDiffBump (0 : X)) (u : X → ℝ) {U K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) {x : X} (hx : closedBall x φ.rOut ⊆ K) :
    mollify φ u U x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator u) x := by
  simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  -- RHS = ∫ t, φ.normed volume (x - t) * K.indicator u t
  -- LHS = ∫ t in U, u t * φ.normed volume (x - t)
  -- Key: φ.normed volume (x - t) ≠ 0 ⟹ t ∈ K
  have hsupp : ∀ t, φ.normed volume (x - t) ≠ 0 → t ∈ K := by
    intro t ht
    have : x - t ∈ Function.support (φ.normed volume) := Function.mem_support.mpr ht
    rw [φ.support_normed_eq] at this
    simp only [mem_ball, dist_zero_right] at this
    apply hx
    simp only [mem_closedBall, dist_comm]
    rw [dist_eq_norm]
    linarith [this]
  rw [show (∫ t, φ.normed volume (x - t) * K.indicator u t) =
        ∫ t, K.indicator (fun t => φ.normed volume (x - t) * u t) t from by
    congr 1; ext t; simp only [indicator]; split_ifs with h <;> [rfl; ring]]
  rw [integral_indicator hK.measurableSet]
  rw [show (∫ t in U, u t * φ.normed volume (x - t)) =
        ∫ t in U, φ.normed volume (x - t) * u t from by
    congr 1; ext t; ring]
  have hvan : ∀ t, t ∉ K → φ.normed volume (x - t) * u t = 0 := by
    intro t ht; simp [show φ.normed volume (x - t) = 0 from by
      by_contra h; exact ht (hsupp t h)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hvan t (fun h => ht (hKU h)))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan]

/-- **A.e. convergence of mollifications** (Lebesgue differentiation): for `u ∈ L¹_loc(U)`,
`u^{η_n}(x) → u(x)` for a.e. `x ∈ U` along the standard bump sequence.
-/
theorem ae_tendsto_mollify {u : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U volume) :
    ∀ᵐ x ∂volume, x ∈ U → Tendsto (fun n => mollify (stdBumpSeq n) u U x) atTop (𝓝 (u x)) := by
  -- Ratio bound for stdBumpSeq: rOut ≤ 2 * rIn
  have hratio : ∀ᶠ n in atTop, (stdBumpSeq (d := d) n).rOut ≤ 2 * (stdBumpSeq (d := d) n).rIn := by
    apply Filter.Eventually.of_forall; intro n
    simp only [stdBumpSeq_rOut, stdBumpSeq_rIn]; ring_nf; rfl
  -- Countable exhaustion: suffices to show a.e. convergence on each "good" set
  suffices hkey : ∀ m : ℕ, ∀ᵐ x ∂volume,
      (x ∈ ball (0 : X) (m : ℝ) ∧ closedBall x (1 / ((m : ℝ) + 1)) ⊆ U) →
      Tendsto (fun n => mollify (stdBumpSeq n) u U x) atTop (𝓝 (u x)) by
    have hae := ae_all_iff.mpr hkey
    filter_upwards [hae] with x hx hxU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (1 / r))
    apply hx m ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (le_max_left _ _) hm), ?_⟩
    intro y hy
    apply hrU; rw [mem_closedBall] at hy; rw [mem_ball]
    have h1 : 1 / ((m : ℝ) + 1) < r := by
      have h2 := lt_of_le_of_lt (le_max_right ‖x‖ (1 / r)) hm
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      calc 1 = 1 / r * r := by rw [div_mul_cancel₀ 1 (ne_of_gt hr)]
        _ < (m : ℝ) * r := by nlinarith
        _ ≤ r * ((m : ℝ) + 1) := by nlinarith
    linarith
  -- Prove the key lemma for each m
  intro m
  set rm := 1 / ((m : ℝ) + 1) with hrm_def
  have hrm_pos : 0 < rm := by positivity
  -- Define S = {y | ball y (rm/2) ⊆ U} — a closed set
  set S : Set X := {y | ball y (rm / 2) ⊆ U} with hS_def
  have hS_closed : IsClosed S := by
    have : S = ⋂ z ∈ Uᶜ, {y : X | rm / 2 ≤ dist z y} := by
      ext y; simp only [S, mem_setOf_eq, mem_iInter, mem_compl_iff]
      constructor
      · intro h z hz; exact not_lt.mp (fun hlt => hz (h (mem_ball.mpr hlt)))
      · intro h z hz; by_contra hzU; exact absurd (h z hzU) (not_le.mpr (mem_ball.mp hz))
    rw [this]
    exact isClosed_biInter fun z _ =>
      isClosed_le continuous_const (continuous_const.dist continuous_id)
  -- Compact set K = closedBall 0 (m+1) ∩ S, a compact subset of U
  set K : Set X := closedBall 0 ((m : ℝ) + 1) ∩ S with hK_def
  have hK_compact : IsCompact K := (isCompact_closedBall _ _).inter_right hS_closed
  have hKU : K ⊆ U := fun y ⟨_, hy⟩ => hy (mem_ball_self (by positivity : 0 < rm / 2))
  -- K.indicator u is integrable hence locally integrable
  have hK_int : IntegrableOn u K volume := hu.integrableOn_compact_subset hKU hK_compact
  have hg_li : LocallyIntegrable (K.indicator u) volume :=
    ((integrable_indicator_iff hK_compact.measurableSet).mpr hK_int).locallyIntegrable
  -- A.e. convergence of convolution with K.indicator u
  have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := stdBumpSeq (d := d)) (l := atTop) (K := 2)
    tendsto_stdBumpSeq_rOut hratio hg_li
  -- Transfer to mollification
  filter_upwards [hae_conv] with x hconv hx_good
  obtain ⟨hxm, hx_cb⟩ := hx_good
  -- Show x ∈ K
  have hxK : x ∈ K := by
    refine ⟨mem_closedBall.mpr ?_, fun z hz => ?_⟩
    · simp only [dist_zero_right]
      exact le_of_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hxm) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1))
    · have : dist z x < rm / 2 := mem_ball.mp hz
      exact hx_cb (mem_closedBall.mpr (by linarith))
  -- K.indicator u x = u x since x ∈ K
  rw [indicator_of_mem hxK] at hconv
  -- Eventually mollify = convolution (for n large)
  have h_eq : (fun n => mollify (stdBumpSeq n) u U x) =ᶠ[atTop]
      (fun n => ((stdBumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        K.indicator u) x) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ici (2 * m + 1), Ici_mem_atTop _, fun n hn => ?_⟩
    rw [mem_Ici] at hn
    have hrOut : (stdBumpSeq (d := d) n).rOut ≤ rm / 2 := by
      rw [stdBumpSeq_rOut, hrm_def, div_div]
      have h_le : ((m : ℝ) + 1) * 2 ≤ (n : ℝ) + 1 := by
        have := Nat.cast_le (α := ℝ).mpr hn; push_cast at this ⊢; linarith
      exact one_div_le_one_div_of_le (by positivity) h_le
    have hrm_le : rm ≤ 1 := by
      rw [hrm_def]; exact (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
    exact mollify_eq_convolution (stdBumpSeq n) u hK_compact hKU (fun y hy => by
      have hdy : dist y x ≤ (stdBumpSeq n).rOut := mem_closedBall.mp hy
      have hnx : ‖x‖ < (m : ℝ) := mem_ball_zero_iff.mp hxm
      refine ⟨mem_closedBall.mpr ?_, fun z hz => ?_⟩
      · simp only [dist_zero_right]
        have hni : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
        rw [dist_eq_norm] at hdy
        linarith [hrOut, hnx, hrm_le]
      · have hdz : dist z y < rm / 2 := mem_ball.mp hz
        apply hx_cb; rw [mem_closedBall]
        have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
        linarith [hrOut])
  -- Combine: convergence of convolution implies convergence of mollification
  exact Filter.Tendsto.congr' h_eq.symm hconv

end Mollifier
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/MollificationConvergence.lean`
open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- Commutativity of the convolution with a normalized bump.
-/
theorem convolution_normed_comm (φ : ContDiffBump (0 : Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume
      = φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [convolution_eq_swap, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

private theorem lintegral_convolution_normed_le (φ : ContDiffBump (0 : Fin d → ℝ))
    {q : ℝ} (hq : 1 ≤ q) {g : (Fin d → ℝ) → ℝ} (hg : StronglyMeasurable g) :
    ∫⁻ x, ‖∫ t, g t • φ.normed volume (x - t)‖ₑ ^ q ≤ ∫⁻ x, ‖g x‖ₑ ^ q := by
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_convolution_pow_le hq
    φ.continuous_normed.measurable.eNorm hg.measurable.eNorm (lintegral_enorm_normed φ))
  refine ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans ?_) (by linarith)
  exact le_of_eq (lintegral_congr fun t => eNorm_smul _ _)

/-- **Young's inequality for the normalized bump** on functions:
`‖g ⋆ η‖_{Lᵖ(ℝᵈ)} ≤ ‖g‖_{Lᵖ(ℝᵈ)}` for `1 ≤ p < ∞`.
-/
theorem eLpNorm_convolution_normed_le (φ : ContDiffBump (0 : Fin d → ℝ))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hp1 : 1 ≤ p)
    {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) p volume
      ≤ eLpNorm g p volume := by
  let g₀ := hg.mk g
  have hg₀ : StronglyMeasurable g₀ := hg.stronglyMeasurable_mk
  have hconv : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume)
      = fun x => ∫ t, g₀ t • φ.normed volume (x - t) := by
    funext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    exact integral_congr_ae (hg.ae_eq_mk.mono fun t ht => by dsimp only; rw [ht])
  have hm₁ : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => g₀ z.2) :=
    hg₀.measurable.comp measurable_snd
  have hm₂ : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => φ.normed volume (z.1 - z.2)) :=
    φ.continuous_normed.measurable.comp (measurable_fst.sub measurable_snd)
  have hm : AEStronglyMeasurable (fun x => ∫ t, g₀ t • φ.normed volume (x - t)) volume :=
    (hm₁.smul hm₂).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp1
  rw [hconv, eLpNorm_congr_ae hg.ae_eq_mk, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg₀.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (lintegral_convolution_normed_le φ hpR hg₀) (by positivity)

/-- The convolution of a bounded function with a normalized bump is bounded by the same
constant.
-/
theorem abs_convolution_normed_le (φ : ContDiffBump (0 : Fin d → ℝ))
    {g : (Fin d → ℝ) → ℝ} (_hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (x : Fin d → ℝ) :
    |(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x| ≤ C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : Integrable (fun t => C * φ.normed volume (x - t)) volume :=
    (integrable_normed_shift φ x).const_mul C
  have hbound : ∀ t, ‖g t * φ.normed volume (x - t)‖ ≤ C * φ.normed volume (x - t) := by
    intro t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_right (hC t) (φ.nonneg_normed _)
  calc |∫ t, g t * φ.normed volume (x - t)|
      = ‖∫ t, g t * φ.normed volume (x - t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, C * φ.normed volume (x - t) :=
        norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
    _ = C := by rw [integral_const_mul, integral_normed_shift, mul_one]

/-- The convolution with a bump of outer radius `≤ 1` of a compactly supported function is
supported in the closed `1`-thickening of its support.
-/
theorem convolution_normed_eq_zero_of_notMem (φ : ContDiffBump (0 : Fin d → ℝ))
    (hr : φ.rOut ≤ 1) {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hx : x ∉ cthickening 1 (tsupport g)) :
    (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) :=
    hne
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := g) (g := φ.normed volume) hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsub
  rw [φ.support_normed_eq] at hb
  apply hx
  refine mem_cthickening_of_dist_le x a 1 _ (subset_tsupport g ha) ?_
  rw [← hab, dist_eq_norm, add_sub_cancel_left]
  exact le_trans (le_of_lt (mem_ball_zero_iff.mp hb)) hr

/-- **Convergence for continuous compactly supported functions**: `h ⋆ η_n → h` in `Lᵖ(ℝᵈ)`
(`p < ∞`), by dominated convergence.
-/
theorem tendsto_eLpNorm_convolution_sub_of_continuous
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
    Tendsto (fun n => eLpNorm (fun x =>
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x - h x)
      p volume) atTop (𝓝 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  -- bound on `h`
  obtain ⟨C₀, hC₀⟩ := hhc.isCompact.exists_bound_of_continuousOn hh.continuousOn
  set C : ℝ := max C₀ 0 with hCdef
  have hC : ∀ x, |h x| ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport h
    · exact le_trans (hC₀ x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hC0 : 0 ≤ C := le_max_right _ _
  set K' := cthickening 1 (tsupport h) with hK'def
  have hK'c : IsCompact K' := hhc.isCompact.cthickening
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  -- the sequence of functions and its convolution
  set conv : ℕ → (Fin d → ℝ) → ℝ := fun n =>
    h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume with hconv
  have hconv_cont : ∀ n, Continuous (conv n) := fun n =>
    (Mollifier.stdBumpSeq n).hasCompactSupport_normed.continuous_convolution_right _
      hh.locallyIntegrable (Mollifier.stdBumpSeq n).continuous_normed
  have hrOut : ∀ n, (Mollifier.stdBumpSeq (d := d) n).rOut ≤ 1 := by
    intro n
    rw [Mollifier.stdBumpSeq_rOut]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hvanish : ∀ n, ∀ x, x ∉ K' → conv n x - h x = 0 := by
    intro n x hx
    have h1 : conv n x = 0 := convolution_normed_eq_zero_of_notMem _ (hrOut n) hx
    have h2 : h x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm => hx (self_subset_cthickening _ hm))
    rw [h1, h2, sub_zero]
  have hbdd : ∀ n, ∀ x, ‖conv n x - h x‖ₑ ^ p.toReal ≤
      K'.indicator (fun _ => (ENNReal.ofReal (2 * C)) ^ p.toReal) x := by
    intro n x
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.rpow_le_rpow ?_ hpR.le
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |conv n x - h x| ≤ |conv n x| + |h x| := abs_sub _ _
        _ ≤ C + C := add_le_add
            (abs_convolution_normed_le _ hh.aestronglyMeasurable hC x) (hC x)
        _ = 2 * C := by ring
    · rw [Set.indicator_of_notMem hx, hvanish n x hx, enorm_zero, ENNReal.zero_rpow_of_pos hpR]
  -- dominated convergence at the `lintegral` level
  have hlint : Tendsto (fun n => ∫⁻ x, ‖conv n x - h x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    have h0 : (∫⁻ (x : Fin d → ℝ), ‖(0 : ℝ)‖ₑ ^ p.toReal) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hpR]
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence
      (K'.indicator (fun _ => (ENNReal.ofReal (2 * C)) ^ p.toReal)) ?_ ?_ ?_ ?_
    · intro n
      exact ((hconv_cont n).sub hh).measurable.enorm.pow_const _
    · intro n; exact Eventually.of_forall (hbdd n)
    · rw [lintegral_indicator hK'm, setLIntegral_const]
      exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpR.le ENNReal.ofReal_ne_top)
        hK'c.measure_lt_top).ne
    · refine Eventually.of_forall (fun x => ?_)
      have hpt' : Tendsto (fun n => conv n x) atTop (𝓝 (h x)) := by
        have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
          (φ := fun n => Mollifier.stdBumpSeq (d := d) n)
          Mollifier.tendsto_stdBumpSeq_rOut hh x
        refine this.congr (fun n => ?_)
        show ((Mollifier.stdBumpSeq (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x
          = (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x
        rw [convolution_normed_comm]
      have hsub : Tendsto (fun n => conv n x - h x) atTop (𝓝 0) := by
        have := hpt'.sub (tendsto_const_nhds (x := h x))
        rwa [sub_self] at this
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_enorm.tendsto _).comp hsub)
  -- pass to the `eLpNorm`
  have heq : ∀ n, eLpNorm (fun x => conv n x - h x) p volume
      = (∫⁻ x, ‖conv n x - h x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := fun n =>
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt ((hconv_cont n).sub hh).aestronglyMeasurable
  show Tendsto (fun n => eLpNorm (fun x => conv n x - h x) p volume) atTop (𝓝 0)
  simp_rw [heq]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint

/-- **Convergence of mollifications in `Lᵖ(ℝᵈ)`**: for `g ∈ Lᵖ(ℝᵈ)`, `1 ≤ p < ∞`,
`‖g ⋆ η_n − g‖_{Lᵖ} → 0` along the standard bump sequence.
-/
theorem tendsto_eLpNorm_convolution_normed_sub
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p volume) :
    Tendsto (fun n => eLpNorm (fun x =>
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x - g x)
      p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, hε.ne']
  -- continuous compactly supported approximation
  obtain ⟨h, hhc, hgh, hh, hhLp⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hpt hε3
  have hloc_g : LocallyIntegrable g volume := hg.locallyIntegrable hp1
  have hloc_h : LocallyIntegrable h volume := hhLp.locallyIntegrable hp1
  have hloc_gh : LocallyIntegrable (g - h) volume := hloc_g.sub hloc_h
  -- convergence of the continuous piece
  have hcont := tendsto_eLpNorm_convolution_sub_of_continuous hp0 hpt hh hhc
  rw [ENNReal.tendsto_nhds_zero] at hcont
  filter_upwards [hcont (ε / 3) (pos_iff_ne_zero.mpr hε3)] with n hn
  set φ := Mollifier.stdBumpSeq (d := d) n with hφ
  -- pointwise decomposition
  have hex_g : ConvolutionExists g (φ.normed volume) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right _ hloc_g φ.continuous_normed
  have hex_h : ConvolutionExists h (φ.normed volume) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right _ hloc_h φ.continuous_normed
  have hsplit : ∀ x,
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - g x
      = ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
        + ((h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x)
        + (h x - g x) := by
    intro x
    have hsub : ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
        = (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
          - (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, Pi.sub_apply, sub_smul]
      exact integral_sub (hex_g x) (hex_h x)
    rw [hsub]; ring
  -- measurability of the pieces
  have hm1 : AEStronglyMeasurable
      ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) volume :=
    (φ.hasCompactSupport_normed.continuous_convolution_right _ hloc_gh
      φ.continuous_normed).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x =>
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) volume :=
    ((φ.hasCompactSupport_normed.continuous_convolution_right _ hloc_h
      φ.continuous_normed).sub hh).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun x => h x - g x) volume :=
    hhLp.aestronglyMeasurable.sub hg.aestronglyMeasurable
  -- Young for the first piece
  have h1 : eLpNorm ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) p volume
      ≤ ε / 3 :=
    (eLpNorm_convolution_normed_le φ hp0 hpt hp1
      (hg.aestronglyMeasurable.sub hhLp.aestronglyMeasurable)).trans hgh
  have h3 : eLpNorm (fun x => h x - g x) p volume ≤ ε / 3 := by
    have : (fun x => h x - g x) = h - g := rfl
    rw [this, eLpNorm_sub_comm]; exact hgh
  calc eLpNorm (fun x =>
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - g x) p volume
      = eLpNorm (fun x =>
          ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
          + ((h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x)
          + (h x - g x)) p volume := by
        congr 1; funext x; exact hsplit x
    _ ≤ eLpNorm (fun x =>
          ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
          + ((h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x)) p volume
        + eLpNorm (fun x => h x - g x) p volume :=
        eLpNorm_add_le hp1
    _ ≤ (eLpNorm ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) p volume
          + eLpNorm (fun x =>
            (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) p volume)
        + eLpNorm (fun x => h x - g x) p volume :=
        add_le_add (eLpNorm_add_le hp1) le_rfl
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add h1 hn) h3
    _ = ε := ENNReal.add_thirds ε

/-- **Convergence of the class mollification in `Lᵖ(U)`**: for an `Lᵖ(U)` class `f`
(`1 ≤ p < ∞`), `‖mollify η_n U f − f‖_{Lᵖ(U)} → 0`.
-/
theorem tendsto_eLpNorm_mollify_sub (hU : IsOpen U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} (hf : MemLp f p (μU d U)) :
    Tendsto (fun n => eLpNorm (fun x => mollify (Mollifier.stdBumpSeq n) U f x - f x) p (μU d U))
      atTop (𝓝 0) := by
  have hext : MemLp (extZ U f) p volume := by
    rw [extZ, memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet]; exact hf
  have hglob := tendsto_eLpNorm_convolution_normed_sub hp1 hpt hext
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglob
    (fun _ => bot_le) (fun n => ?_)
  calc eLpNorm (fun x => mollify (Mollifier.stdBumpSeq n) U f x - f x) p (μU d U)
      = eLpNorm (fun x => mollify (Mollifier.stdBumpSeq n) U f x - extZ U f x) p (μU d U) := by
        refine eLpNorm_congr_ae ((extZ_ae_eq hU.measurableSet f).mono fun x hx => ?_)
        dsimp only; rw [hx]
    _ ≤ eLpNorm (fun x => mollify (Mollifier.stdBumpSeq n) U f x - extZ U f x) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := rfl

/-- **A.e. convergence of the class mollification** on `U` for a locally integrable class.
-/
theorem ae_tendsto_mollify_class (hU : IsOpen U) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : LocallyIntegrableOn (f : (Fin d → ℝ) → ℝ) U volume) :
    ∀ᵐ x ∂(μU d U), Tendsto (fun n => mollify (Mollifier.stdBumpSeq n) U f x) atTop
      (𝓝 ((f : (Fin d → ℝ) → ℝ) x)) := by
  have h := Mollifier.ae_tendsto_mollify hU hf
  unfold μU
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [h] with x hx hxU
  refine (hx hxU).congr (fun n => ?_)
  rw [mollify_eq_integral_muU _ hU]
  rfl

/-- **First-order case of `mollify_weakDeriv`**: `∂ᵢ(mollify η U u) x = mollify η U (∂ᵢu) x`
whenever the closed `rOut`-ball around `x` lies in `U`.
-/
theorem fderiv_mollify_eq_mollify_weakDeriv {p : ℝ≥0∞} [Fact (1 ≤ p)] {hU : IsOpen U}
    (φ : ContDiffBump (0 : Fin d → ℝ)) (u : WkpU d 1 p U hU) (i : Fin d)
    (x : Fin d → ℝ) (hx : Metric.closedBall x φ.rOut ⊆ U) :
    fderiv ℝ (mollify φ U u.val.val) x (Pi.single i 1)
      = mollify φ U (WkpU.weakDeriv u 1 le_rfl (fun _ => i)) x := by
  have h := mollify_weakDeriv φ u 1 le_rfl (fun _ => i) x hx
  have h1 : (iteratedFDeriv ℝ ((1 : ℕ+) : ℕ) (mollify φ U u.val.val) x) (unitSeq (fun _ => i))
      = fderiv ℝ (mollify φ U u.val.val) x (Pi.single i 1) := by
    show (iteratedFDeriv ℝ 1 (mollify φ U u.val.val) x) (unitSeq (n := 1) (fun _ => i)) = _
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [← h1]
  exact h

/-- Support of the convolution with a bump of radius `≤ δ` of a function supported in `K'`:
contained in `cthickening δ K'` (variant of `tsupport_convolution_normed_subset` without the
compactness of `K'`).
-/
theorem tsupport_convolution_normed_subset' {K' : Set (Fin d → ℝ)} {h : (Fin d → ℝ) → ℝ}
    (hh : Function.support h ⊆ K') (φ : ContDiffBump (0 : Fin d → ℝ)) {δ : ℝ}
    (hδ : φ.rOut ≤ δ) :
    tsupport (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) ⊆ cthickening δ K' := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := h) (g := φ.normed volume) hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsub
  rw [φ.support_normed_eq] at hb
  refine mem_cthickening_of_dist_le x a δ _ (hh ha) ?_
  rw [← hab, dist_eq_norm, add_sub_cancel_left]
  exact le_trans (le_of_lt (mem_ball_zero_iff.mp hb)) hδ

/-- **Locality of the mollification**: if the open `rOut`-ball around `x` lies in `K'`, then
`mollify φ U f x` only sees `f` on `K'`.
-/
theorem mollify_eq_convolution_indicator (φ : ContDiffBump (0 : Fin d → ℝ))
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) {K' : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : ball x φ.rOut ⊆ K') :
    mollify φ U f x
      = (K'.indicator (extZ U f) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x := by
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  by_cases ht : t ∈ K'
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    have h0 : φ.normed volume (x - t) = 0 := by
      have hnot : x - t ∉ Function.support (φ.normed volume) := by
        rw [φ.support_normed_eq]
        intro hmem
        apply ht
        apply hx
        rw [mem_ball, dist_comm, dist_eq_norm]
        exact mem_ball_zero_iff.mp hmem
      exact Function.notMem_support.mp hnot
    rw [h0, smul_zero, smul_zero]

/-- [tbnode: ref:39cde6e1fd1c52bc36f0d608] **Local `L¹` convergence of mollifications**: for a
locally integrable class `f` on `U` and a compact `K ⊆ U`, `∫_K |mollify η_n U f − f| → 0` along
the standard bumps `η_n` of radius `1/(n+1)`.
Reference: `Sobolev.tendsto_setIntegral_abs_mollify_sub`
(`PDE/FunctionSpaces/SobolevSpace/MollificationConvergence.lean`). -/
theorem tendsto_setIntegral_abs_mollify_sub (hU : IsOpen U) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : LocallyIntegrableOn (f : (Fin d → ℝ) → ℝ) U volume) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun n => ∫ x in K, |mollify (Mollifier.stdBumpSeq n) U f x - f x|) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening δ K with hK'
  have hK'c : IsCompact K' := hK.cthickening
  have hK'U : K' ⊆ U := hKδ
  set h : (Fin d → ℝ) → ℝ := K'.indicator (extZ U f) with hhdef
  -- `h ∈ L¹(ℝᵈ)`
  have hh : MemLp h 1 volume := by
    rw [hhdef, memLp_indicator_iff_restrict hK'c.isClosed.measurableSet.nullMeasurableSet, memLp_one_iff_integrable]
    have h1 : IntegrableOn (f : (Fin d → ℝ) → ℝ) K' volume :=
      hf.integrableOn_compact_subset hK'U hK'c
    exact h1.congr_fun (fun x hx => (Set.indicator_of_mem (hK'U hx) _).symm)
      hK'c.isClosed.measurableSet
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable le_rfl
  have hconv := tendsto_eLpNorm_convolution_normed_sub le_rfl ENNReal.one_ne_top hh
  -- the global `L¹` error dominates the local one, eventually
  have hev : ∀ᶠ n in atTop, ∫ x in K, |mollify (Mollifier.stdBumpSeq n) U f x - f x|
      ≤ (eLpNorm (fun x =>
          (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x
          - h x) 1 volume).toReal := by
    have hr := (Mollifier.tendsto_stdBumpSeq_rOut (d := d)).eventually (gt_mem_nhds hδ)
    filter_upwards [hr] with n hn
    set φ := Mollifier.stdBumpSeq (d := d) n with hφ
    have hloc : ∀ x ∈ K, mollify φ U f x - f x
        = (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x := by
      intro x hx
      have hball : ball x φ.rOut ⊆ K' :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall hn.le).trans
          (closedBall_subset_cthickening hx δ))
      rw [mollify_eq_convolution_indicator φ f hball]
      congr 1
      rw [hhdef, Set.indicator_of_mem (self_subset_cthickening _ hx), extZ,
        Set.indicator_of_mem (hKU hx)]
    have hcont : Continuous (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) :=
      φ.hasCompactSupport_normed.continuous_convolution_right _ hh_loc φ.continuous_normed
    have hint : Integrable (fun x =>
        (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) volume :=
      (hcont.integrable_of_hasCompactSupport ?_).sub (memLp_one_iff_integrable.mp hh)
    swap
    · exact HasCompactSupport.of_support_subset_isCompact hK'c.cthickening
        ((subset_tsupport _).trans
          (tsupport_convolution_normed_subset' Set.support_indicator_subset φ hn.le))
    calc ∫ x in K, |mollify φ U f x - f x|
        = ∫ x in K, |(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x| :=
          setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => by rw [hloc x hx]
      _ ≤ ∫ x, |(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x| :=
          setIntegral_le_integral hint.norm (ae_of_all _ fun x => abs_nonneg _)
      _ = (eLpNorm (fun x =>
            (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) 1 volume).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable, ← integral_norm_eq_lintegral_eNorm hint.1]
          simp [Real.norm_eq_abs]
  have hlim : Tendsto (fun n => (eLpNorm (fun x =>
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x
        - h x) 1 volume).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    rw [ENNReal.toReal_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => setIntegral_nonneg hK.isClosed.measurableSet
      fun x _ => abs_nonneg _) hev

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChainRuleLipschitz.lean`
open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:3ad0305078067449059f1402] **Lipschitz bound from a derivative bound**: if
`F ∈ C¹(ℝ)` with `|F'| ≤ M`, then `|F a − F b| ≤ M |a − b|`.
Reference: `Sobolev.abs_sub_le_of_deriv_bound` (`ChainRuleLipschitz.lean`, lines 36–42). -/
theorem abs_sub_le_of_deriv_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ s, |deriv F s| ≤ M) (a b : ℝ) : |F a - F b| ≤ M * |a - b| := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hbound : ∀ y, ‖deriv F y‖ ≤ M := fun y => by rw [Real.norm_eq_abs]; exact hM y
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hd y) (fun y _ => hbound y)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- [tbnode: ref:bb9380e9c29e9591ecb471ac] A function in `Lᵖ(U)` (`1 ≤ p`) is locally integrable on `U`.
-/
theorem locallyIntegrableOn_of_memLp (hU : IsOpen U) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f p (μU d U)) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable hp

/-- The product of a locally integrable function on `U` with a continuous function compactly
supported in `U` is integrable on `U`.
-/
theorem integrable_mul_of_locallyIntegrableOn {f c : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hc : Continuous c) (hcc : HasCompactSupport c)
    (hcU : tsupport c ⊆ U) : Integrable (fun x => f x * c x) (μU d U) := by
  have h1 : IntegrableOn (fun x => f x * c x) (tsupport c) volume :=
    (hf.integrableOn_compact_subset hcU hcc.isCompact).mul_continuousOn hc.continuousOn
      hcc.isCompact
  have hsupp : Function.support (fun x => f x * c x) ⊆ tsupport c := by
    intro x hx
    have : c x ≠ 0 := fun h => hx (by simp [h])
    exact subset_tsupport c this
  have h2 : Integrable (fun x => f x * c x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp h1
  exact h2.mono_measure (by unfold μU; exact Measure.restrict_le_self)

/-- `F ∘ u` is locally integrable on `U` when `F` is Lipschitz and `u` is locally integrable.
-/
theorem locallyIntegrableOn_comp_of_lipschitz (hU : IsOpen U) {F : ℝ → ℝ} (hF : Continuous F)
    {M : ℝ} (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrableOn u U volume) :
    LocallyIntegrableOn (fun x => F (u x)) U volume := by
  have hum : AEStronglyMeasurable u (volume.restrict U) := hu.aestronglyMeasurable
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hKU hK
  refine Integrable.mono' ((integrable_const |F 0|).add (huK.norm.const_mul M)) ?_ ?_
  · exact hF.comp_aestronglyMeasurable (hum.mono_measure (Measure.restrict_mono hKU le_rfl))
  · refine ae_of_all _ (fun x => ?_)
    simp only [Real.norm_eq_abs]
    calc |F (u x)| = |F 0 + (F (u x) - F 0)| := by ring_nf
      _ ≤ |F 0| + |F (u x) - F 0| := abs_add_le _ _
      _ ≤ |F 0| + M * |u x - 0| := add_le_add le_rfl (hLip _ _)
      _ = |F 0| + M * |u x| := by rw [sub_zero]

/-- The product of a bounded a.e.-measurable function with a locally integrable function is
locally integrable.
-/
theorem locallyIntegrableOn_mul_of_bounded (hU : IsOpen U) {c g : (Fin d → ℝ) → ℝ}
    (hc : AEStronglyMeasurable c (μU d U)) {M : ℝ} (hcM : ∀ x, |c x| ≤ M)
    (hg : LocallyIntegrableOn g U volume) :
    LocallyIntegrableOn (fun x => c x * g x) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hgK : IntegrableOn g K volume := hg.integrableOn_compact_subset hKU hK
  refine Integrable.mono' (hgK.norm.const_mul M) ?_ ?_
  · exact (hc.mono_measure (Measure.restrict_mono hKU le_rfl)).mul
      (hgK.aestronglyMeasurable)
  · exact ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcM x) (abs_nonneg _)

/-- The partial derivative `∂ᵢψ` of a test function is a test function.
-/
theorem fderiv_single_mem_Cc_inftyU {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) (i : Fin d) :
    (fun x => fderiv ℝ ψ x (Pi.single i 1)) ∈ Cc_inftyU d U := by
  have := FderivCcinfty (fun _ : Fin 1 => i) hψ
  rwa [show (fun x => (iteratedFDeriv ℝ 1 ψ x) (unitSeq (fun _ : Fin 1 => i))) =
      (fun x => fderiv ℝ ψ x (Pi.single i 1)) from by
    ext x; simp [iteratedFDeriv_one_apply, unitSeq]] at this

/-- **Pairing with a test function from local `L¹` convergence**: if `∫_K |hₙ| → 0` on a compact
`K ⊆ U` containing the support of the continuous `c`, then `∫_U hₙ c → 0`.
-/
theorem tendsto_integral_mul_of_tendsto_setIntegral_abs (hU : IsOpen U)
    {h : ℕ → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hc : Continuous c) (hcK : tsupport c ⊆ K)
    (hint : ∀ n, IntegrableOn (h n) K volume)
    (hconv : Tendsto (fun n => ∫ x in K, |h n x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, h n x * c x ∂(μU d U)) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  set C := max C₀ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCb : ∀ x ∈ K, |c x| ≤ C := fun x hx => le_trans (hC₀ x hx) (le_max_left _ _)
  have hloc : ∀ n, ∫ x, h n x * c x ∂(μU d U) = ∫ x in K, h n x * c x := by
    intro n
    unfold μU
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hKU fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hcK hm)), mul_zero]
  have hbound : ∀ n, |∫ x in K, h n x * c x| ≤ C * ∫ x in K, |h n x| := by
    intro n
    have hint' : IntegrableOn (fun x => h n x * c x) K volume :=
      (hint n).mul_continuousOn hc.continuousOn hK
    calc |∫ x in K, h n x * c x|
        ≤ ∫ x in K, |h n x * c x| := by
          have := norm_integral_le_integral_norm (μ := volume.restrict K) (fun x => h n x * c x)
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∫ x in K, C * |h n x| := by
          refine setIntegral_mono_on hint'.norm ((hint n).norm.const_mul C)
            hK.isClosed.measurableSet fun x hx => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hCb x hx) (abs_nonneg _)
      _ = C * ∫ x in K, |h n x| := integral_const_mul _ _
  simp_rw [hloc]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun n => C * ∫ x in K, |h n x|) (fun n => norm_nonneg _)
    (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]; exact hbound n
  · have := hconv.const_mul C
    rwa [mul_zero] at this

/-- **Sobolev chain rule (defining identity)**: for `u ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`), `F ∈ C¹(ℝ)`
with `|F'| ≤ M`, and every test function `ψ ∈ C_c^∞(U)`,
`∫_U F(u) ∂ᵢψ = −∫_U F'(u) ∂ᵢu ψ`.
-/
theorem integral_comp_mul_fderiv_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ s, |deriv F s| ≤ M) (i : Fin d) {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) :
    ∫ x, F ((u : (Fin d → ℝ) → ℝ) x) * fderiv ℝ ψ x (Pi.single i 1) ∂(μU d U)
      = -∫ x, deriv F ((u : (Fin d → ℝ) → ℝ) x) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * ψ x ∂(μU d U) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨hψc, hψU, hψs⟩ := id hψ
  have hψ1 : ContDiff ℝ 1 ψ := hψs.of_le (by exact_mod_cast le_top)
  have hψcont : Continuous ψ := hψs.continuous
  -- notation
  set uf : (Fin d → ℝ) → ℝ := (u : (Fin d → ℝ) → ℝ) with huf
  set g : (Fin d → ℝ) →ₘ[μU d U] ℝ := WkpU.weakDeriv u 1 le_rfl (fun _ => i) with hg
  set Dψ : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ ψ x (Pi.single i 1) with hDψ
  have hDψ_mem : Dψ ∈ Cc_inftyU d U := fderiv_single_mem_Cc_inftyU hψ i
  have hDψcont : Continuous Dψ := hDψ_mem.2.2.continuous
  have hDψK : tsupport Dψ ⊆ tsupport ψ :=
    Background.FunctionalAnalysis.TestFunctionPairingND.tsupport_dirDeriv_subset ψ _
  have hu_mem : MemLp uf p (μU d U) := WkpU.memLp u
  have hg_mem : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U) := WkpU.weakDeriv_memLp u 1 le_rfl _
  have hu_loc : LocallyIntegrableOn uf U volume := locallyIntegrableOn_of_memLp hU hp1 hu_mem
  have hg_loc : LocallyIntegrableOn (g : (Fin d → ℝ) → ℝ) U volume :=
    locallyIntegrableOn_of_memLp hU hp1 hg_mem
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFc : Continuous F := hF.continuous
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hLip : ∀ a b, |F a - F b| ≤ M * |a - b| := abs_sub_le_of_deriv_bound hF hM
  -- the mollified sequence
  set un : ℕ → (Fin d → ℝ) → ℝ := fun n => mollify (Mollifier.stdBumpSeq n) U u.val.val with hun
  set gn : ℕ → (Fin d → ℝ) → ℝ := fun n => mollify (Mollifier.stdBumpSeq n) U g with hgn
  have hun_smooth : ∀ n, ContDiff ℝ 1 (un n) := fun n => mollify_contDiff _ hU hu_mem
  have hun_cont : ∀ n, Continuous (un n) := fun n => (hun_smooth n).continuous
  have hgn_cont : ∀ n, Continuous (gn n) := fun n =>
    (mollify_contDiff _ hU hg_mem (n := 0)).continuous
  have hun_loc : ∀ n, LocallyIntegrableOn (un n) U volume := fun n =>
    (hun_cont n).locallyIntegrable.locallyIntegrableOn U
  have hgn_loc : ∀ n, LocallyIntegrableOn (gn n) U volume := fun n =>
    (hgn_cont n).locallyIntegrable.locallyIntegrableOn U
  have hu_ae : ∀ᵐ x ∂(μU d U), Tendsto (fun n => un n x) atTop (𝓝 (uf x)) :=
    ae_tendsto_mollify_class hU hu_loc
  -- localization near the support of `ψ`
  set K := tsupport ψ with hK
  have hKc : IsCompact K := hψc.isCompact
  obtain ⟨δ, hδ, hKδ⟩ := hKc.exists_cthickening_subset_open hU hψU
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (Mollifier.stdBumpSeq (d := d) n).rOut ≤ δ := by
    have h := Mollifier.tendsto_stdBumpSeq_rOut (d := d)
    have h2 := h.eventually (gt_mem_nhds hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    exact ⟨N, fun n hn => (hN n hn).le⟩
  have hball : ∀ n ≥ N, ∀ x ∈ K,
      closedBall x (Mollifier.stdBumpSeq (d := d) n).rOut ⊆ U := fun n hn x hx =>
    (closedBall_subset_closedBall (hN n hn)).trans
      ((closedBall_subset_cthickening hx δ).trans hKδ)
  -- local `L¹` convergence of the mollifications
  have hu_conv : Tendsto (fun n => ∫ x in K, |un n x - uf x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hu_loc hKc hψU
  have hg_conv : Tendsto (fun n => ∫ x in K, |gn n x - g x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hg_loc hKc hψU
  -- vanishing off the support of `ψ`
  have hψ0 : ∀ x, x ∉ tsupport ψ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hDψ0 : ∀ x, x ∉ tsupport ψ → Dψ x = 0 := by
    intro x hx
    simp [hDψ, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  -- the identity for the smooth approximants
  have hid : ∀ n ≥ N, ∫ x, F (un n x) * Dψ x ∂(μU d U)
      = -∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U) := by
    intro n hn
    have hchain : ∀ x, fderiv ℝ (fun y => F (un n y)) x (Pi.single i 1)
        = deriv F (un n x) * fderiv ℝ (un n) x (Pi.single i 1) := by
      intro x
      have h1 : HasFDerivAt (un n) (fderiv ℝ (un n) x) x :=
        ((hun_smooth n).differentiable one_ne_zero x).hasFDerivAt
      have h2 : HasDerivAt F (deriv F (un n x)) (un n x) := (hFd (un n x)).hasDerivAt
      have h3 : HasFDerivAt (fun y => F (un n y)) (deriv F (un n x) • fderiv ℝ (un n) x) x :=
        h2.comp_hasFDerivAt x h1
      rw [h3.fderiv]
      simp [smul_eq_mul]
    have hcomp : ContDiffOn ℝ 1 (fun y => F (un n y)) U := (hF.comp (hun_smooth n)).contDiffOn
    have hibp := Background.FunctionalAnalysis.TestFunctionPairingND.integral_mul_dirDeriv_eq_neg
      (μ := volume) hU hcomp hψ1 hψc hψU (Pi.single i 1)
    -- pass from `volume` to `μU d U`
    have hl : ∫ x, F (un n x) * Dψ x ∂(μU d U) = ∫ x, F (un n x) * Dψ x := by
      unfold μU
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hDψ0 x (fun h => hx (hψU h)), mul_zero]
    have hr : ∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U)
        = ∫ x, fderiv ℝ (fun y => F (un n y)) x (Pi.single i 1) * ψ x := by
      unfold μU
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψ0 x (fun h => hx (hψU h)), mul_zero]]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show deriv F (un n x) * gn n x * ψ x
        = fderiv ℝ (fun y => F (un n y)) x (Pi.single i 1) * ψ x
      by_cases hx : x ∈ tsupport ψ
      · rw [hchain, fderiv_mollify_eq_mollify_weakDeriv _ u i x (hball n hn x hx)]
      · rw [hψ0 x hx, mul_zero, mul_zero]
    rw [hl, hr]
    exact hibp
  -- integrability facts
  have hFu_loc : LocallyIntegrableOn (fun x => F (uf x)) U volume :=
    locallyIntegrableOn_comp_of_lipschitz hU hFc hLip hu_loc
  have hFun_loc : ∀ n, LocallyIntegrableOn (fun x => F (un n x)) U volume := fun n =>
    (hFc.comp (hun_cont n)).locallyIntegrable.locallyIntegrableOn U
  have hFun_int : ∀ n, Integrable (fun x => F (un n x) * Dψ x) (μU d U) := fun n =>
    integrable_mul_of_locallyIntegrableOn (hFun_loc n) hDψcont hDψ_mem.1 hDψ_mem.2.1
  have hFu_int : Integrable (fun x => F (uf x) * Dψ x) (μU d U) :=
    integrable_mul_of_locallyIntegrableOn hFu_loc hDψcont hDψ_mem.1 hDψ_mem.2.1
  -- LHS convergence
  have hLHS : Tendsto (fun n => ∫ x, F (un n x) * Dψ x ∂(μU d U)) atTop
      (𝓝 (∫ x, F (uf x) * Dψ x ∂(μU d U))) := by
    have hdiff_int : ∀ n, IntegrableOn (fun x => F (un n x) - F (uf x)) K volume := fun n =>
      ((hFun_loc n).sub hFu_loc).integrableOn_compact_subset hψU hKc
    have hdiff_conv : Tendsto (fun n => ∫ x in K, |F (un n x) - F (uf x)|) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => M * ∫ x in K, |un n x - uf x|)
        (fun n => setIntegral_nonneg hKc.isClosed.measurableSet fun x _ => abs_nonneg _)
        (fun n => ?_) ?_
      · calc ∫ x in K, |F (un n x) - F (uf x)|
            ≤ ∫ x in K, M * |un n x - uf x| := by
              refine setIntegral_mono_on (hdiff_int n).norm
                ((((hun_loc n).sub hu_loc).integrableOn_compact_subset hψU hKc).norm.const_mul M)
                hKc.isClosed.measurableSet fun x _ => hLip _ _
          _ = M * ∫ x in K, |un n x - uf x| := integral_const_mul _ _
      · have := hu_conv.const_mul M
        rwa [mul_zero] at this
    have h := tendsto_integral_mul_of_tendsto_setIntegral_abs hU hKc hψU hDψcont hDψK
      hdiff_int hdiff_conv
    have heq : ∀ n, ∫ x, (F (un n x) - F (uf x)) * Dψ x ∂(μU d U)
        = (∫ x, F (un n x) * Dψ x ∂(μU d U)) - ∫ x, F (uf x) * Dψ x ∂(μU d U) := by
      intro n
      rw [← integral_sub (hFun_int n) hFu_int]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    simp_rw [heq] at h
    have h2 := h.add (tendsto_const_nhds (x := ∫ x, F (uf x) * Dψ x ∂(μU d U)))
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    ring
  -- RHS convergence
  have hRHS : Tendsto (fun n => ∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U)) atTop
      (𝓝 (∫ x, deriv F (uf x) * g x * ψ x ∂(μU d U))) := by
    -- the three pieces
    set T1 : ℕ → (Fin d → ℝ) → ℝ := fun n x => deriv F (un n x) * (gn n x - g x) with hT1
    set T2 : ℕ → (Fin d → ℝ) → ℝ := fun n x => (deriv F (un n x) - deriv F (uf x)) * g x with hT2
    set T3 : (Fin d → ℝ) → ℝ := fun x => deriv F (uf x) * g x with hT3
    have hFun_meas : ∀ n, AEStronglyMeasurable (fun x => deriv F (un n x)) (μU d U) := fun n =>
      hF'.comp_aestronglyMeasurable (hun_cont n).aestronglyMeasurable
    have hFu_meas : AEStronglyMeasurable (fun x => deriv F (uf x)) (μU d U) :=
      hF'.comp_aestronglyMeasurable hu_mem.aestronglyMeasurable
    have hT1_loc : ∀ n, LocallyIntegrableOn (T1 n) U volume := fun n =>
      locallyIntegrableOn_mul_of_bounded hU (hFun_meas n) (fun x => hM _)
        ((hgn_loc n).sub hg_loc)
    have hT2_loc : ∀ n, LocallyIntegrableOn (T2 n) U volume := fun n =>
      locallyIntegrableOn_mul_of_bounded hU ((hFun_meas n).sub hFu_meas) (M := 2 * M)
        (fun x => by
          calc |deriv F (un n x) - deriv F (uf x)| ≤ |deriv F (un n x)| + |deriv F (uf x)| :=
                abs_sub _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring) hg_loc
    have hT3_loc : LocallyIntegrableOn T3 U volume :=
      locallyIntegrableOn_mul_of_bounded hU hFu_meas (fun x => hM _) hg_loc
    have hT1_int : ∀ n, Integrable (fun x => T1 n x * ψ x) (μU d U) := fun n =>
      integrable_mul_of_locallyIntegrableOn (hT1_loc n) hψcont hψc hψU
    have hT2_int : ∀ n, Integrable (fun x => T2 n x * ψ x) (μU d U) := fun n =>
      integrable_mul_of_locallyIntegrableOn (hT2_loc n) hψcont hψc hψU
    have hT3_int : Integrable (fun x => T3 x * ψ x) (μU d U) :=
      integrable_mul_of_locallyIntegrableOn hT3_loc hψcont hψc hψU
    have hgψ_int : Integrable (fun x => (g : (Fin d → ℝ) → ℝ) x * ψ x) (μU d U) :=
      integrable_mul_of_locallyIntegrableOn hg_loc hψcont hψc hψU
    -- decomposition
    have hdecomp : ∀ n, ∫ x, deriv F (un n x) * gn n x * ψ x ∂(μU d U)
        = (∫ x, T1 n x * ψ x ∂(μU d U)) + (∫ x, T2 n x * ψ x ∂(μU d U))
          + ∫ x, T3 x * ψ x ∂(μU d U) := by
      intro n
      have hA : Integrable (fun x => T1 n x * ψ x + T2 n x * ψ x) (μU d U) :=
        (hT1_int n).add (hT2_int n)
      rw [← integral_add (hT1_int n) (hT2_int n), ← integral_add hA hT3_int]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hT1, hT2, hT3]
      ring
    -- term 1 → 0 (local `L¹` convergence of `gn`)
    have h1 : Tendsto (fun n => ∫ x, T1 n x * ψ x ∂(μU d U)) atTop (𝓝 0) := by
      have hT1_intK : ∀ n, IntegrableOn (T1 n) K volume := fun n =>
        (hT1_loc n).integrableOn_compact_subset hψU hKc
      refine tendsto_integral_mul_of_tendsto_setIntegral_abs hU hKc hψU hψcont le_rfl hT1_intK ?_
      refine squeeze_zero (g := fun n => M * ∫ x in K, |gn n x - g x|)
        (fun n => setIntegral_nonneg hKc.isClosed.measurableSet fun x _ => abs_nonneg _)
        (fun n => ?_) ?_
      · calc ∫ x in K, |T1 n x|
            ≤ ∫ x in K, M * |gn n x - g x| := by
              refine setIntegral_mono_on (hT1_intK n).norm
                ((((hgn_loc n).sub hg_loc).integrableOn_compact_subset hψU hKc).norm.const_mul M)
                hKc.isClosed.measurableSet fun x _ => ?_
              simp only [hT1, abs_mul]
              exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
          _ = M * ∫ x in K, |gn n x - g x| := integral_const_mul _ _
      · have := hg_conv.const_mul M
        rwa [mul_zero] at this
    -- term 2 → 0 (dominated convergence)
    have h2 : Tendsto (fun n => ∫ x, T2 n x * ψ x ∂(μU d U)) atTop (𝓝 0) := by
      have hbound_int : Integrable (fun x => 2 * M * |(g : (Fin d → ℝ) → ℝ) x * ψ x|)
          (μU d U) := by
        have := hgψ_int.norm.const_mul (2 * M)
        simpa [Real.norm_eq_abs] using this
      have h := tendsto_integral_of_dominated_convergence
        (fun x => 2 * M * |(g : (Fin d → ℝ) → ℝ) x * ψ x|)
        (F := fun n x => T2 n x * ψ x) (f := fun _ => (0 : ℝ))
        (fun n => (hT2_int n).1) hbound_int ?_ ?_
      · simpa using h
      · intro n
        refine ae_of_all _ fun x => ?_
        simp only [hT2, Real.norm_eq_abs, abs_mul]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        calc |deriv F (un n x) - deriv F (uf x)| ≤ |deriv F (un n x)| + |deriv F (uf x)| :=
              abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      · filter_upwards [hu_ae] with x hx
        have hd : Tendsto (fun n => deriv F (un n x)) atTop (𝓝 (deriv F (uf x))) :=
          (hF'.tendsto _).comp hx
        have h0 : Tendsto (fun n => (deriv F (un n x) - deriv F (uf x)) * g x * ψ x) atTop
            (𝓝 ((deriv F (uf x) - deriv F (uf x)) * g x * ψ x)) :=
          ((hd.sub tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds
        simpa [hT2] using h0
    have h3 := (h1.add h2).add (tendsto_const_nhds (x := ∫ x, T3 x * ψ x ∂(μU d U)))
    rw [add_zero, zero_add] at h3
    exact h3.congr fun n => (hdecomp n).symm
  -- pass to the limit in the identity
  exact tendsto_nhds_unique hLHS
    (hRHS.neg.congr' (eventually_atTop.2 ⟨N, fun n hn => (hid n hn).symm⟩))

/-- A locally integrable function on `U` as an `L¹_loc(U)` class.
-/
noncomputable def Lp_locU.ofLocallyIntegrableOn (_hU : IsOpen U) {f : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk f (hf.aestronglyMeasurable), fun C hC hCU => by
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr ?_
    rw [memLp_one_iff_integrable]
    exact hf.integrableOn_compact_subset hCU hC⟩

/-- If `U` is open and `f` is locally integrable on `U` with respect to `volume`, then
`((Lp_locU.ofLocallyIntegrableOn hU hf : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` agrees with
`f` almost everywhere with respect to `μU d U`. -/
theorem Lp_locU.ofLocallyIntegrableOn_coe (hU : IsOpen U) {f : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) :
    ((Lp_locU.ofLocallyIntegrableOn hU hf : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] f :=
  AEEqFun.coeFn_mk _ _

/-- The composition `F ∘ u` of a Lipschitz `F` with an `L¹_loc(U)` class, as an `L¹_loc(U)`
/-- 
-/
class. -/
noncomputable def compClass (hU : IsOpen U) {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ}
    (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  Lp_locU.ofLocallyIntegrableOn hU
    (locallyIntegrableOn_comp_of_lipschitz hU hF hLip (LplocLocallyIntegU d 1 le_rfl U hU u.2))

/-- Assume `U` is open, `F` is continuous, and `∀ a b, |F a - F b| ≤ M * |a - b|`. Then
`((compClass hU hF hLip u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` agrees with `fun x => F
((u : (Fin d → ℝ) → ℝ) x)` almost everywhere with respect to `μU d U`. -/
theorem compClass_coe (hU : IsOpen U) {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ}
    (hLip : ∀ a b, |F a - F b| ≤ M * |a - b|) (u : Lp_locU d 1 U) :
    ((compClass hU hF hLip u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => F ((u : (Fin d → ℝ) → ℝ) x) :=
  Lp_locU.ofLocallyIntegrableOn_coe hU _

/-- The weak derivative of `u ∈ W^{k,p}(U)` along `s`, as an `L¹_loc(U)` class.
-/
noncomputable def WkpU.weakDerivClass {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (u : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) : Lp_locU d 1 U :=
  WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PositivePart.lean`
open MeasureTheory ENNReal Filter Topology
namespace Sobolev
/-- `F_ε'(t) = t⁺ / √(t² + ε²)`.
-/
noncomputable def posApproxDeriv (ε t : ℝ) : ℝ := max t 0 / Real.sqrt (t ^ 2 + ε ^ 2)

/-- `F_ε(z) = ∫_0^z t⁺ / √(t² + ε²) dt`.
-/
noncomputable def posApprox (ε z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, posApproxDeriv ε t

/-- If `ε ≠ 0`, then the square root of `t ^ 2 + ε ^ 2` is positive. -/
theorem sqrt_sq_add_sq_pos {ε t : ℝ} (hε : ε ≠ 0) : 0 < Real.sqrt (t ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

/-- If `ε ≠ 0`, then `posApproxDeriv ε` is continuous. -/
theorem continuous_posApproxDeriv {ε : ℝ} (hε : ε ≠ 0) : Continuous (posApproxDeriv ε) := by
  unfold posApproxDeriv
  refine (continuous_id.max continuous_const).div
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)) fun t => ?_
  exact (sqrt_sq_add_sq_pos hε).ne'

/-- `posApproxDeriv ε t` is nonnegative. -/
theorem posApproxDeriv_nonneg {ε : ℝ} (t : ℝ) : 0 ≤ posApproxDeriv ε t :=
  div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

/-- If `ε ≠ 0`, then `posApproxDeriv ε t` is bounded above by `1`. -/
theorem posApproxDeriv_le_one {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : posApproxDeriv ε t ≤ 1 := by
  unfold posApproxDeriv
  rw [div_le_one (sqrt_sq_add_sq_pos hε)]
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht]; exact Real.sqrt_nonneg _
  · rw [max_eq_left ht.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

/-- If `ε ≠ 0`, then the absolute value of `posApproxDeriv ε t` is bounded above by `1`. -/
theorem abs_posApproxDeriv_le_one {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : |posApproxDeriv ε t| ≤ 1 := by
  rw [abs_of_nonneg (posApproxDeriv_nonneg t)]
  exact posApproxDeriv_le_one hε t

/-- If `t ≤ 0`, then `posApproxDeriv ε t` vanishes. -/
theorem posApproxDeriv_of_nonpos {ε t : ℝ} (ht : t ≤ 0) : posApproxDeriv ε t = 0 := by
  unfold posApproxDeriv
  rw [max_eq_right ht, zero_div]

/-- `F_ε' = posApproxDeriv ε` (fundamental theorem of calculus). -/
theorem hasDerivAt_posApprox {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    HasDerivAt (posApprox ε) (posApproxDeriv ε z) z := by
  have hc := continuous_posApproxDeriv hε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- If `ε ≠ 0`, then the derivative of `posApprox ε` equals `posApproxDeriv ε`. -/
theorem deriv_posApprox {ε : ℝ} (hε : ε ≠ 0) : deriv (posApprox ε) = posApproxDeriv ε :=
  funext fun z => (hasDerivAt_posApprox hε z).deriv

/-- [tbnode: ref:8f29726afc7d0f19f2d06ef2] For `ε ≠ 0`, Evans' approximation
`F_ε(z) = ∫₀^z t⁺/√(t² + ε²) dt` of the positive part is `C¹`.
Reference: `Sobolev.contDiff_posApprox` (`PositivePart.lean`, lines 75–78). -/
theorem contDiff_posApprox {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 1 (posApprox ε) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun z => (hasDerivAt_posApprox hε z).differentiableAt,
    by rw [deriv_posApprox hε]; exact continuous_posApproxDeriv hε⟩

/-- [tbnode: ref:32872cc57be792ae80900543] For `ε ≠ 0`, `|F_ε'| ≤ 1`.
Reference: `Sobolev.abs_deriv_posApprox_le_one` (`PositivePart.lean`, lines 80–81). -/
theorem abs_deriv_posApprox_le_one {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) : |deriv (posApprox ε) s| ≤ 1 := by
  rw [deriv_posApprox hε]; exact abs_posApproxDeriv_le_one hε s

/-- `F_ε = 0` on `(-∞, 0]`. -/
theorem posApprox_of_nonpos {ε z : ℝ} (hz : z ≤ 0) : posApprox ε z = 0 := by
  unfold posApprox
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [Set.uIcc_of_ge hz] at ht
    exact posApproxDeriv_of_nonpos ht.2

/-- [tbnode: ref:86a151df30cd9a9197593901] For `ε ≠ 0`, `t ↦ √(t² + ε²)` has derivative
`t/√(t² + ε²)` at every `t`.
Reference: `Sobolev.hasDerivAt_sqrt_sq_add` (`PositivePart.lean`, lines 90–99). -/
theorem hasDerivAt_sqrt_sq_add {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => Real.sqrt (t ^ 2 + ε ^ 2)) (t / Real.sqrt (t ^ 2 + ε ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * t) t := by
    have := ((hasDerivAt_pow 2 t).add_const (ε ^ 2))
    simpa using this
  have h2 := Real.hasDerivAt_sqrt (x := t ^ 2 + ε ^ 2) (by positivity)
  have h3 : HasDerivAt (fun t => Real.sqrt (t ^ 2 + ε ^ 2))
      (1 / (2 * Real.sqrt (t ^ 2 + ε ^ 2)) * (2 * t)) t := h2.comp t h1
  refine h3.congr_deriv ?_
  rw [div_mul_eq_mul_div, one_mul, mul_div_mul_left _ _ (two_ne_zero)]

/-- If `ε ≠ 0` and `0 ≤ z`, then `posApprox ε z` equals `Real.sqrt (z ^ 2 + ε ^ 2) - |ε|`. -/
theorem posApprox_of_nonneg {ε z : ℝ} (hε : ε ≠ 0) (hz : 0 ≤ z) :
    posApprox ε z = Real.sqrt (z ^ 2 + ε ^ 2) - |ε| := by
  unfold posApprox
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.sqrt (t ^ 2 + ε ^ 2)) (f' := fun t => t / Real.sqrt (t ^ 2 + ε ^ 2))
    (a := 0) (b := z) (fun t _ => hasDerivAt_sqrt_sq_add hε t)
    ((continuous_id.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      fun t => (sqrt_sq_add_sq_pos hε).ne').intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr (g := fun t => t / Real.sqrt (t ^ 2 + ε ^ 2)) fun t ht => ?_, h]
  · simp [Real.sqrt_sq_eq_abs]
  · rw [Set.uIcc_of_le hz] at ht
    unfold posApproxDeriv
    rw [max_eq_left ht.1]

/-- [tbnode: ref:68f0a070a89a88a66ec98ca4] For `ε ≠ 0`, `0 ≤ F_ε(z)`.
Reference: `Sobolev.posApprox_nonneg` (`PositivePart.lean`, lines 115–119). -/
theorem posApprox_nonneg {ε z : ℝ} (hε : ε ≠ 0) : 0 ≤ posApprox ε z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [posApprox_of_nonpos hz]
  · rw [posApprox_of_nonneg hε hz.le, sub_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])

/-- [tbnode: ref:9bc70562b5f4fe209462da39] For `ε ≠ 0`, `F_ε(z) ≤ z⁺ = max(z, 0)`.
Reference: `Sobolev.posApprox_le_posPart` (`PositivePart.lean`, lines 121–126). -/
theorem posApprox_le_posPart {ε z : ℝ} (hε : ε ≠ 0) : posApprox ε z ≤ max z 0 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [posApprox_of_nonpos hz, max_eq_right hz]
  · rw [posApprox_of_nonneg hε hz.le, max_eq_left hz.le, sub_le_iff_le_add]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg ε, sq_abs ε]

/-- For nonzero smoothing scale, the smooth positive part approximates the positive part with
pointwise error at most `|ε|`. -/
theorem abs_posApprox_sub_posPart_le {ε z : ℝ} (hε : ε ≠ 0) :
    |posApprox ε z - max z 0| ≤ |ε| := by
  rcases le_or_gt z 0 with hz | hz
  · rw [posApprox_of_nonpos hz, max_eq_right hz, sub_zero, abs_zero]; exact abs_nonneg _
  · rw [posApprox_of_nonneg hε hz.le, max_eq_left hz.le, abs_le]
    constructor
    · have : z ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq hz.le]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε, Real.sq_sqrt (sq_nonneg z)])
      have hz' : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
      nlinarith [Real.sqrt_le_sqrt (show z ^ 2 ≤ z ^ 2 + ε ^ 2 by nlinarith [sq_nonneg ε])]
    · have : Real.sqrt (z ^ 2 + ε ^ 2) ≤ z + |ε| := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [abs_nonneg ε, sq_abs ε]
      linarith [abs_nonneg ε]

/-- Pointwise convergence of `F_{εₙ}(z) → z⁺` along `εₙ = 1/(n+1)`.
-/
theorem tendsto_posApprox (z : ℝ) :
    Tendsto (fun n : ℕ => posApprox (1 / ((n : ℝ) + 1)) z) atTop (𝓝 (max z 0)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hε : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_posApprox_sub_posPart_le hε) ?_
  rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hδ] at hN
  nlinarith

/-- [tbnode: ref:abd92a0a09a0ea42bbddacbd] Along `εₙ = 1/(n+1)`,
`F_{εₙ}'(t) = t⁺/√(t² + εₙ²) → 1_{t>0}` for every real `t`.
Reference: `Sobolev.tendsto_posApproxDeriv` (`PositivePart.lean`, lines 160–179). -/
theorem tendsto_posApproxDeriv (t : ℝ) :
    Tendsto (fun n : ℕ => posApproxDeriv (1 / ((n : ℝ) + 1)) t) atTop
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [if_neg (not_lt.mpr ht)]
    exact tendsto_const_nhds.congr fun n => (posApproxDeriv_of_nonpos ht).symm
  · rw [if_pos ht]
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (Real.sqrt (t ^ 2 + 0 ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hlim.pow 2))
    have h2 : Real.sqrt (t ^ 2 + 0 ^ 2) = t := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht.le]
    rw [h2] at h1
    have h3 := (tendsto_const_nhds (x := t)).div h1 ht.ne'
    rw [div_self ht.ne'] at h3
    refine h3.congr fun n => ?_
    simp only [Pi.div_apply, posApproxDeriv, max_eq_left ht.le]

variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- If `u` is almost everywhere strongly measurable with respect to `μ`, then `fun x => if 0 < u x
then (1 : ℝ) else 0` is almost everywhere strongly measurable with respect to `μ`. -/
theorem aestronglyMeasurable_indicator_pos {μ : Measure (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => if 0 < u x then (1 : ℝ) else 0) μ := by
  have hm : Measurable (fun t : ℝ => if 0 < t then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  exact (hm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable

/-- `|if 0` is strictly less than `t then (1 : ℝ) else 0| ≤ 1`. -/
theorem abs_indicator_pos_le_one (t : ℝ) : |if 0 < t then (1 : ℝ) else 0| ≤ 1 := by
  split_ifs <;> simp

/-- [tbnode: ref:4364cd89c93b68c0de8a86cb] **The positive part is `1`-Lipschitz**:
`|a⁺ − b⁺| ≤ 1 · |a − b|` for all reals.
Reference: `Sobolev.abs_max_zero_sub_le` (`PDE/FunctionSpaces/SobolevSpace/PositivePart.lean`). -/
theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ 1 * |a - b| := by
  rw [one_mul]; exact abs_max_sub_max_le_abs a b 0

/-- [tbnode: ref:1147240a54e5a77af0363fea] **Weak identity for the positive part**: for
`u ∈ W^{1,p}(U)` and `ψ ∈ C_c^∞(U)`, `∫_U u⁺ ∂ᵢψ = −∫_U 1_{u>0} ∂ᵢu ψ`.
Reference: `Sobolev.integral_posPart_mul_fderiv_eq` (`PositivePart.lean`, lines 201–269). -/
theorem integral_posPart_mul_fderiv_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) :
    ∫ x, max ((u : (Fin d → ℝ) → ℝ) x) 0 * fderiv ℝ ψ x (Pi.single i 1) ∂(μU d U)
      = -∫ x, (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * ψ x ∂(μU d U) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨hψc, hψU, hψs⟩ := id hψ
  have hψcont : Continuous ψ := hψs.continuous
  set uf : (Fin d → ℝ) → ℝ := (u : (Fin d → ℝ) → ℝ) with huf
  set g : (Fin d → ℝ) →ₘ[μU d U] ℝ := WkpU.weakDeriv u 1 le_rfl (fun _ => i) with hg
  set Dψ : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ ψ x (Pi.single i 1) with hDψ
  have hDψ_mem : Dψ ∈ Cc_inftyU d U := fderiv_single_mem_Cc_inftyU hψ i
  have hDψcont : Continuous Dψ := hDψ_mem.2.2.continuous
  have hu_mem : MemLp uf p (μU d U) := WkpU.memLp u
  have hg_mem : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U) := WkpU.weakDeriv_memLp u 1 le_rfl _
  have hu_loc : LocallyIntegrableOn uf U volume := locallyIntegrableOn_of_memLp hU hp1 hu_mem
  have hg_loc : LocallyIntegrableOn (g : (Fin d → ℝ) → ℝ) U volume :=
    locallyIntegrableOn_of_memLp hU hp1 hg_mem
  have hεne : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := fun n => by positivity
  -- the chain rule for `F_ε`
  have hid : ∀ n : ℕ, ∫ x, posApprox (1 / ((n : ℝ) + 1)) (uf x) * Dψ x ∂(μU d U)
      = -∫ x, posApproxDeriv (1 / ((n : ℝ) + 1)) (uf x) * g x * ψ x ∂(μU d U) := by
    intro n
    have h := integral_comp_mul_fderiv_eq u (contDiff_posApprox (hεne n))
      (abs_deriv_posApprox_le_one (hεne n)) i hψ
    rw [deriv_posApprox (hεne n)] at h
    exact h
  -- integrable dominating functions
  have hbound1 : Integrable (fun x => |uf x| * |Dψ x|) (μU d U) := by
    have := (integrable_mul_of_locallyIntegrableOn hu_loc hDψcont hDψ_mem.1 hDψ_mem.2.1).norm
    simpa [Real.norm_eq_abs, abs_mul] using this
  have hbound2 : Integrable (fun x => |(g : (Fin d → ℝ) → ℝ) x| * |ψ x|) (μU d U) := by
    have := (integrable_mul_of_locallyIntegrableOn hg_loc hψcont hψc hψU).norm
    simpa [Real.norm_eq_abs, abs_mul] using this
  -- LHS limit
  have hLHS : Tendsto (fun n : ℕ => ∫ x, posApprox (1 / ((n : ℝ) + 1)) (uf x) * Dψ x ∂(μU d U))
      atTop (𝓝 (∫ x, max (uf x) 0 * Dψ x ∂(μU d U))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |uf x| * |Dψ x|) ?_ hbound1 ?_ ?_
    · intro n
      exact ((contDiff_posApprox (hεne n)).continuous.comp_aestronglyMeasurable hu_mem.aestronglyMeasurable).mul
        hDψcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (posApprox_nonneg (hεne n))]
      exact (posApprox_le_posPart (hεne n)).trans (max_le (le_abs_self _) (abs_nonneg _))
    · refine ae_of_all _ fun x => ?_
      exact (tendsto_posApprox (uf x)).mul tendsto_const_nhds
  -- RHS limit
  have hRHS : Tendsto (fun n : ℕ =>
      ∫ x, posApproxDeriv (1 / ((n : ℝ) + 1)) (uf x) * g x * ψ x ∂(μU d U)) atTop
      (𝓝 (∫ x, (if 0 < uf x then (1 : ℝ) else 0) * g x * ψ x ∂(μU d U))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |(g : (Fin d → ℝ) → ℝ) x| * |ψ x|) ?_ hbound2 ?_ ?_
    · intro n
      exact (((continuous_posApproxDeriv (hεne n)).comp_aestronglyMeasurable hu_mem.aestronglyMeasurable).mul
        hg_mem.aestronglyMeasurable).mul hψcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := abs_posApproxDeriv_le_one (hεne n) (uf x)
      calc |posApproxDeriv (1 / ((n : ℝ) + 1)) (uf x)| * |g x| * |ψ x|
          ≤ 1 * |g x| * |ψ x| := by gcongr
        _ = |g x| * |ψ x| := by ring
    · refine ae_of_all _ fun x => ?_
      exact ((tendsto_posApproxDeriv (uf x)).mul tendsto_const_nhds).mul tendsto_const_nhds
  exact tendsto_nhds_unique hLHS (hRHS.neg.congr fun n => (hid n).symm)

/-- The positive part `u⁺ = max(u, 0)` of an `L¹_loc(U)` class.
-/
noncomputable def posPartClass (hU : IsOpen U) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  compClass hU (continuous_id.max continuous_const) abs_max_zero_sub_le u

/-- If `U` is open, then `((posPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)`
agrees with `fun x => max ((u : (Fin d → ℝ) → ℝ) x) 0` almost everywhere with respect to `μU d U`.
-/
theorem posPartClass_coe (hU : IsOpen U) (u : Lp_locU d 1 U) :
    ((posPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => max ((u : (Fin d → ℝ) → ℝ) x) 0 :=
  compClass_coe hU _ _ u

/-- The class `1_{u>0} · g`.
-/
noncomputable def indicatorPosMulClass (hU : IsOpen U) (u g : Lp_locU d 1 U) : Lp_locU d 1 U :=
  Lp_locU.ofLocallyIntegrableOn hU
    (locallyIntegrableOn_mul_of_bounded hU
      (aestronglyMeasurable_indicator_pos (u : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable)
      (fun x => abs_indicator_pos_le_one _) (LplocLocallyIntegU d 1 le_rfl U hU g.2))

/-- If `U` is open, then `((indicatorPosMulClass hU u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ)
→ ℝ)` agrees with `fun x => (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) * (g : (Fin d →
ℝ) → ℝ) x` almost everywhere with respect to `μU d U`. -/
theorem indicatorPosMulClass_coe (hU : IsOpen U) (u g : Lp_locU d 1 U) :
    ((indicatorPosMulClass hU u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
        (g : (Fin d → ℝ) → ℝ) x :=
  Lp_locU.ofLocallyIntegrableOn_coe hU _

/-- If `U` is open and `(u : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$ with respect to `μU d U`, then
`((posPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$ with
respect to `μU d U`. -/
theorem memLp_posPartClass (hU : IsOpen U) {p : ℝ≥0∞} (u : Lp_locU d 1 U)
    (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((posPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  refine (memLp_congr_ae (posPartClass_coe hU u)).mpr ?_
  refine MemLp.mono' hu.norm ((continuous_id.max continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- If `U` is open and `(g : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$ with respect to `μU d U`, then
`((indicatorPosMulClass hU u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$
with respect to `μU d U`. -/
theorem memLp_indicatorPosMulClass (hU : IsOpen U) {p : ℝ≥0∞} (u g : Lp_locU d 1 U)
    (hg : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((indicatorPosMulClass hU u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      p (μU d U) := by
  refine (memLp_congr_ae (indicatorPosMulClass_coe hU u g)).mpr ?_
  refine MemLp.mono' hg.norm
    ((aestronglyMeasurable_indicator_pos
      (u : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable).mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  calc |if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0| * |(g : (Fin d → ℝ) → ℝ) x|
      ≤ 1 * |(g : (Fin d → ℝ) → ℝ) x| :=
        mul_le_mul_of_nonneg_right (abs_indicator_pos_le_one _) (abs_nonneg _)
    _ = |(g : (Fin d → ℝ) → ℝ) x| := one_mul _

/-- **Weak derivative of the positive part, class form**: `∂ᵢ(u⁺) = 1_{u>0} ∂ᵢu` weakly.
-/
theorem isWeakMultiDerivU_posPartClass {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (posPartClass hU u.val)
      (indicatorPosMulClass hU u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => s 0))) := by
  have hs : (fun _ : Fin 1 => s 0) = s := funext fun j => by rw [Subsingleton.elim j 0]
  rw [← hs, isWeakMultiDerivU_fin_one_iff]
  intro ψ hψ
  have h := integral_posPart_mul_fderiv_eq u (s 0) hψ
  have hl : ∫ x in U, (posPartClass hU u.val : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ ψ x (Pi.single (s 0) 1)
      = ∫ x, max ((u : (Fin d → ℝ) → ℝ) x) 0 * fderiv ℝ ψ x (Pi.single (s 0) 1) ∂(μU d U) := by
    refine integral_congr_ae ((posPartClass_coe hU u.val).mono fun x hx => ?_)
    dsimp only; rw [hx]
  rw [hl, h]
  congr 1
  refine (integral_congr_ae ((indicatorPosMulClass_coe hU u.val
    (WkpU.weakDerivClass u 1 le_rfl (fun _ => s 0))).mono fun x hx => ?_)).symm
  have hx' := congrArg (fun t => t * ψ x) hx
  exact hx'

/-- [tbnode: ref:f8f2885f8daa91622f5376c7] **Positive part in `W^{1,p}`**: for open `U ⊆ ℝᵈ`,
`1 ≤ p ≤ ∞` and `u ∈ W^{1,p}(U)`, `u⁺ = max(u, 0) ∈ W^{1,p}(U)`.
Reference: `Sobolev.posPartClass_mem_WkpU` (`PositivePart.lean`, lines 339–349). -/
theorem posPartClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    posPartClass hU u.val ∈ WkpU d 1 p U hU := by
  refine ⟨memLp_posPartClass hU u.val (WkpU.memLp u), fun n hn s => ?_⟩
  have hn1 : n = 1 := le_antisymm hn ((PNat.coe_le_coe 1 n).mp n.pos)
  subst hn1
  let g := indicatorPosMulClass hU u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => s 0))
  have hw : IsWeakMultiDerivU U s (posPartClass hU u.val) g :=
    isWeakMultiDerivU_posPartClass u s
  refine ⟨⟨g, hw⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s _ ⟨g, hw⟩ g hw)).mpr ?_⟩
  exact memLp_indicatorPosMulClass hU u.val _ (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => s 0))

/-- [tbnode: ref:e3cb0d9fe54a73c50aab7b5e] **`Du⁺ = 1_{u>0} Du` a.e.**: for open `U ⊆ ℝᵈ`,
`1 ≤ p ≤ ∞` and `u ∈ W^{1,p}(U)`, the positive part `u⁺ ∈ W^{1,p}(U)` has weak partial
derivatives `∂ᵢ(u⁺) = 1_{u > 0} ∂ᵢu` a.e. on `U`.
Reference: `Sobolev.weakDeriv_posPartClass_ae`
(`PDE/FunctionSpaces/SobolevSpace/PositivePart.lean`, lines 352–361).
-/
theorem weakDeriv_posPartClass_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x := by
  have hw := isWeakMultiDerivU_posPartClass u (fun _ => i)
  set v : WkpU d 1 p U hU := ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ with hv
  have h1 := WeakmultiderivU_unique hU (fun _ => i) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw
  exact h1.trans (indicatorPosMulClass_coe hU u.val _)

/-- [tbnode: ref:a820adbd282c53d3328cd879] **Subtraction of weak derivatives**:
`Dˢ(f − g) = Dˢf − Dˢg` a.e. on `U` for `f, g ∈ W^{k,p}(U)`, `1 ≤ |s| ≤ k`.
Reference: `Sobolev.WkpU.weakDeriv_sub` (`PositivePart.lean`, lines 366–376). -/
theorem WkpU.weakDeriv_sub {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (f g : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ((WkpU.weakDeriv (f - g) n hn s) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) x
        - (WkpU.weakDeriv g n hn s : (Fin d → ℝ) → ℝ) x := by
  have h1 : f - g = f + (-1 : ℝ) • g := by module
  rw [h1]
  filter_upwards [WkpU.weakDeriv_add f ((-1 : ℝ) • g) n hn s,
    WkpU.weakDeriv_smul (-1 : ℝ) g n hn s] with x hx1 hx2
  rw [hx1, hx2]
  simp [sub_eq_add_neg]

/-- The negative part `u⁻ = max(−u, 0)` of an `L¹_loc(U)` class.
-/
noncomputable def negPartClass (hU : IsOpen U) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  posPartClass hU (-u)

/-- If `U` is open, then `((negPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)`
agrees with `fun x => max (-(u : (Fin d → ℝ) → ℝ) x) 0` almost everywhere with respect to `μU d
U`. -/
theorem negPartClass_coe (hU : IsOpen U) (u : Lp_locU d 1 U) :
    ((negPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => max (-(u : (Fin d → ℝ) → ℝ) x) 0 := by
  filter_upwards [posPartClass_coe hU (-u),
    AEEqFun.coeFn_neg (u : (Fin d → ℝ) →ₘ[μU d U] ℝ)] with x h1 h2
  rw [negPartClass, h1]
  change max ((-(u : (Fin d → ℝ) →ₘ[μU d U] ℝ)) x) 0 = _
  rw [h2, Pi.neg_apply]

/-- [tbnode: ref:ce1deb621e303ac050fec47f] **Negative part in `W^{1,p}`**: `u⁻ = max(−u, 0)`
belongs to `W^{1,p}(U)` for `u ∈ W^{1,p}(U)`.
Reference: `Sobolev.negPartClass_mem_WkpU` (`PositivePart.lean`, lines 392–395). -/
theorem negPartClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    negPartClass hU u.val ∈ WkpU d 1 p U hU :=
  posPartClass_mem_WkpU (-u)

/-- [tbnode: ref:9130e9736912c3f4d64e3b42] **`Du⁻ = −1_{u<0} Du` a.e.** for `u ∈ W^{1,p}(U)`.
Reference: `Sobolev.weakDeriv_negPartClass_ae` (`PositivePart.lean`, lines 398–416). -/
theorem weakDeriv_negPartClass_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (if (u : (Fin d → ℝ) → ℝ) x < 0 then (-1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x := by
  have h1 := weakDeriv_posPartClass_ae (-u) i
  have hneg : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  have h2 := WkpU.weakDeriv_smul (-1 : ℝ) u 1 le_rfl (fun _ => i)
  rw [← hneg] at h2
  filter_upwards [h1, h2, WkpU.coeFn_smul (-1 : ℝ) u] with x hx1 hx2 hx3
  rw [← hneg] at hx3
  have hx1' : (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ :
      WkpU d 1 p U hU) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
      = (if 0 < ((-u : WkpU d 1 p U hU) : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
        (WkpU.weakDeriv (-u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x := hx1
  rw [hx1', hx2, hx3]
  simp only [smul_eq_mul, neg_one_mul, neg_pos]
  split_ifs <;> ring

/-- `u = u⁺ − u⁻` as elements of `W^{1,p}(U)`.
-/
theorem posPart_sub_negPart_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    (⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
      - ⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ = u := by
  apply Subtype.ext
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_sub (posPartClass hU u.val).1 (negPartClass hU u.val).1,
    posPartClass_coe hU u.val, negPartClass_coe hU u.val] with x hsub h1 h2
  change ((posPartClass hU u.val).1 - (negPartClass hU u.val).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [hsub, Pi.sub_apply, h1, h2]
  exact max_zero_sub_max_neg_zero_eq_self _

/-- [tbnode: ref:2f997fa824ab6e5941be9318] **`Du = 0` a.e. on `{u = 0}`** for `u ∈ W^{1,p}(U)`,
`U` open, `1 ≤ p ≤ ∞`.
Reference: `Sobolev.weakDeriv_eq_zero_of_eq_zero_ae` (`PositivePart.lean`, lines 472–486). -/
theorem weakDeriv_eq_zero_of_eq_zero_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U), (u : (Fin d → ℝ) → ℝ) x = 0 →
      (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x = 0 := by
  set P : WkpU d 1 p U hU := ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ with hP
  set N : WkpU d 1 p U hU := ⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ with hN
  have hu : P - N = u := posPart_sub_negPart_eq u
  have hsub := WkpU.weakDeriv_sub P N 1 le_rfl (fun _ => i)
  rw [hu] at hsub
  filter_upwards [hsub, weakDeriv_posPartClass_ae u i, weakDeriv_negPartClass_ae u i]
    with x h1 h2 h3 hx0
  have h2' : (WkpU.weakDeriv P 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x = _ := h2
  have h3' : (WkpU.weakDeriv N 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x = _ := h3
  rw [h1, h2', h3', hx0]
  simp

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TestFunctionsDenseWkp.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric Set
open scoped Convolution
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The `L¹_loc(U)` class of a continuous compactly supported function.
-/
noncomputable def testClass {φ : (Fin d → ℝ) → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    Lp_locU d 1 U :=
  ⟨AEEqFun.mk φ hφc.aestronglyMeasurable, fun _C _hC hCU =>
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) (AEEqFun.coeFn_mk _ _))).mpr
      ((hφc.memLp_of_hasCompactSupport hφs).mono_measure Measure.restrict_le_self)⟩

/-- If `φ` is continuous and `φ` has compact support, then `(((testClass (U := U) hφc hφs :
Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` agrees with `φ` almost everywhere
with respect to `μU d U`. -/
theorem testClass_coe {φ : (Fin d → ℝ) → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    (((testClass (U := U) hφc hφs : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  AEEqFun.coeFn_mk _ _

/-- If `φ` is continuous and `φ` has compact support, then `(((testClass (U := U) hφc hφs :
Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$ with respect to
`μU d U`. -/
theorem testClass_memLp {φ : (Fin d → ℝ) → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    {p : ℝ≥0∞} :
    MemLp (((testClass (U := U) hφc hφs : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) p (μU d U) :=
  (memLp_congr_ae (testClass_coe hφc hφs)).mpr
    ((hφc.memLp_of_hasCompactSupport hφs).mono_measure Measure.restrict_le_self)

/-- A test-function class lies in `W^{1,p}(U)` for every `p`.
-/
theorem testClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    testClass (U := U) hφ.2.2.continuous hφ.1 ∈ WkpU d 1 p U hU := by
  refine ⟨testClass_memLp hφ.2.2.continuous hφ.1, ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have h1 : nv = 1 := by
    have h2 : nv ≤ 1 := hn
    omega
  subst h1
  have hDCc := FderivCcinfty s hφ
  have hIs : IsWeakMultiDerivU U s (testClass (U := U) hφ.2.2.continuous hφ.1)
      (testClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ s
      (testClass_coe hφ.2.2.continuous hφ.1) (testClass_coe hDCc.2.2.continuous hDCc.1)
  refine ⟨⟨testClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU s (testClass (U := U) hφ.2.2.continuous hφ.1)
    ⟨testClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩
    (testClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  exact (memLp_congr_ae huniq).mpr (testClass_memLp hDCc.2.2.continuous hDCc.1)

/-- A test function `φ ∈ C_c^∞(U)` as an element of `W^{1,p}(U)`.
-/
noncomputable def testElem {hU : IsOpen U} (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) : WkpU d 1 p U hU :=
  ⟨testClass (U := U) hφ.2.2.continuous hφ.1, testClass_mem_WkpU hφ⟩

/-- If `φ ∈ Cc_inftyU d U`, then `((testElem (hU := hU) p hφ : WkpU d 1 p U hU) : (Fin d → ℝ) →
ℝ)` agrees with `φ` almost everywhere with respect to `μU d U`. -/
theorem testElem_coe {hU : IsOpen U} (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    ((testElem (hU := hU) p hφ : WkpU d 1 p U hU) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
  testClass_coe hφ.2.2.continuous hφ.1

/-- If `φ ∈ Cc_inftyU d U`, then `testElem (hU := hU) p hφ` belongs to `WkpU0.baseSet d 1 p U hU`.
-/
theorem testElem_mem_baseSet {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    testElem (hU := hU) p hφ ∈ WkpU0.baseSet d 1 p U hU :=
  ⟨φ, hφ, testElem_coe p hφ⟩

/-- The weak derivative of a test-function element is its classical partial derivative.
-/
theorem weakDeriv_testElem_ae {hU : IsOpen U} (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (i : Fin d) :
    (WkpU.weakDeriv (testElem (hU := hU) p hφ) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hDCc := FderivCcinfty (fun _ : Fin 1 => i) hφ
  have hIs : IsWeakMultiDerivU U (fun _ : Fin 1 => i) (testElem (hU := hU) p hφ).val
      (testClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ (fun _ => i) (testElem_coe p hφ)
      (testClass_coe hDCc.2.2.continuous hDCc.1)
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => i) (testElem (hU := hU) p hφ).val
    (WkpU.hasWeakDeriv _ 1 le_rfl (fun _ => i))
    (testClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  refine huniq.trans ((testClass_coe hDCc.2.2.continuous hDCc.1).trans (.of_forall fun x => ?_))
  dsimp only
  rw [iteratedFDeriv_one_apply]
  rfl

/-- [tbnode: ref:8e56a90c67c1273ec27e2d61] `‖g‖_{W^{k,p}} ≤ ∑_{|s| ≤ k} ‖D^s g‖_p` (real parts):
for `1 ≤ p ≤ ∞` the Sobolev norm is at most the sum of the `Lᵖ(U)` norms of all weak derivatives.
-/
theorem WkpU.norm_le_sum_derivELpNorm {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : WkpU d k p U hU) :
    ‖g‖ ≤ ∑ n : Fin (k + 1), ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm g n.val s).toReal := by
  show (WkpU.eNorm k p g).toReal ≤ _
  simp only [WkpU.eNorm]
  split_ifs with hp_top
  · have hmono := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun n _ => ENNReal.sum_ne_top.mpr fun s _ =>
        WkpU.derivELpNorm_ne_top g n s)
      (iSup_le fun n => iSup_le fun s =>
        (Finset.single_le_sum (f := fun s' : Fin n.val → Fin ↑d => WkpU.derivELpNorm g n.val s')
          (fun _ _ => zero_le) (Finset.mem_univ s)).trans
        (Finset.single_le_sum (f := fun n' : Fin (k+1) =>
          ∑ s' : Fin n'.val → Fin ↑d, WkpU.derivELpNorm g n'.val s')
          (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le) (Finset.mem_univ n)))
    simp_rw [ENNReal.toReal_sum (fun n _ => ENNReal.sum_ne_top.mpr fun s _ =>
        WkpU.derivELpNorm_ne_top g n s),
      ENNReal.toReal_sum (fun s _ => WkpU.derivELpNorm_ne_top g _ s)] at hmono; exact hmono
  · have hp1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun n _ => ENNReal.sum_ne_top.mpr fun s _ =>
        ENNReal.rpow_ne_top_of_nonneg hp_pos.le (WkpU.derivELpNorm_ne_top g n s))]
    simp_rw [ENNReal.toReal_sum (fun s _ => ENNReal.rpow_ne_top_of_nonneg hp_pos.le
        (WkpU.derivELpNorm_ne_top g _ s)), ← ENNReal.toReal_rpow]
    haveI : Nonempty (Σ n : Fin (k+1), Fin n.val → Fin ↑d) := ⟨⟨⟨0, k.succ_pos⟩, Fin.elim0⟩⟩
    let e := Fintype.equivFin (Σ n : Fin (k + 1), Fin n.val → Fin ↑d)
    rw [(Fintype.sum_sigma (fun i : Σ n : Fin (k+1), Fin n.val → Fin ↑d =>
            (WkpU.derivELpNorm g i.1.val i.2).toReal ^ p.toReal)).symm,
        (Fintype.sum_sigma (fun i : Σ n : Fin (k+1), Fin n.val → Fin ↑d =>
            (WkpU.derivELpNorm g i.1.val i.2).toReal)).symm,
        ← e.symm.sum_comp _, ← e.symm.sum_comp _]
    exact nnreal_rpow_sum_le_sum hp1 _ Fintype.card_pos
      (fun j => ⟨(WkpU.derivELpNorm g (e.symm j).1.val (e.symm j).2).toReal,
                  ENNReal.toReal_nonneg⟩)

/-- **`W^{1,p}` norm bound by components**: `‖g‖ ≤ ‖g‖_p + ∑ᵢ ‖∂ᵢg‖_p`.
-/
theorem WkpU.norm_le_eLpNorm_add_sum {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : WkpU d 1 p U hU) :
    ‖g‖ ≤ (eLpNorm (g : (Fin d → ℝ) → ℝ) p (μU d U)).toReal +
      ∑ i, (eLpNorm (WkpU.weakDeriv g 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  refine (WkpU.norm_le_sum_derivELpNorm g).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  congr 1
  · simp only [Fin.val_zero]
    rw [Fintype.sum_unique]
    rfl
  · simp only [Fin.val_one]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun s => ?_
    have hs : s = fun _ => s 0 := funext fun j => by rw [Fin.fin_one_eq_zero j]
    rw [WkpU.eLpNorm_weakDeriv_eq g 1 le_rfl]
    congr 2

/-- [tbnode: ref:6609eda8b74a8fefcfc0db50] If all component `L^p` norms of `g j` tend to `0`, so
does `‖g j‖_{W^{1,p}}`.
-/
theorem WkpU.tendsto_norm_zero_of_components {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} {g : ι → WkpU d 1 p U hU}
    (h0 : Tendsto (fun j => eLpNorm (g j : (Fin d → ℝ) → ℝ) p (μU d U)) l (𝓝 0))
    (h1 : ∀ i : Fin d, Tendsto (fun j =>
      eLpNorm (WkpU.weakDeriv (g j) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U)) l (𝓝 0)) :
    Tendsto (fun j => ‖g j‖) l (𝓝 0) := by
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => WkpU.norm_le_eLpNorm_add_sum (g j)) ?_
  have hA : Tendsto (fun j => (eLpNorm (g j : (Fin d → ℝ) → ℝ) p (μU d U)).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal zero_ne_top).comp h0
  have hB : Tendsto (fun j => ∑ i, (eLpNorm
      (WkpU.weakDeriv (g j) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      (ENNReal.tendsto_toReal zero_ne_top).comp (h1 i)
    simp only [ENNReal.toReal_zero, Finset.sum_const_zero] at this
    exact this
  have := hA.add hB
  rw [add_zero] at this
  exact this

/-- The underlying function of `f - g` agrees with the map `fun x => f x - g x` almost everywhere
with respect to `μU d U`. -/
theorem WkpU.coeFn_sub' {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (f g : WkpU d k p U hU) :
    ⇑(f - g) =ᵐ[μU d U] fun x => f x - g x :=
  AEEqFun.coeFn_sub f.val.val g.val.val

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WkpUSuccInduction.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- **Adding one weak derivative**: if `g` is the weak `∂_{s 0}`-derivative of `u` and `h` is the
weak `∂^{tail s}`-derivative of `g`, then `h` is the weak `∂^s`-derivative of `u`.
-/
theorem isWeakMultiDerivU_cons {n : ℕ} (s : Fin (n + 1) → Fin d) {u g h : Lp_locU d 1 U}
    (hg : IsWeakMultiDerivU U (fun _ : Fin 1 => s 0) u g)
    (hh : IsWeakMultiDerivU U (Fin.tail s) g h) :
    IsWeakMultiDerivU U s u h := by
  intro ψ hψ
  have hψn : ContDiff ℝ (n + 1) ψ := hψ.2.2.of_le (by exact_mod_cast le_top)
  have hθ : iterDerivAlong ψ (Fin.tail s) ∈ Cc_inftyU d U := iterDerivAlong_mem_Cc_inftyU hψ _
  have e1 := hg (iterDerivAlong ψ (Fin.tail s)) hθ
  have e2 := hh ψ hψ
  -- `∂_{s 0} (∂^{tail s} ψ) = ∂^s ψ`
  have hpt : ∀ x, iteratedFDeriv ℝ 1 (iterDerivAlong ψ (Fin.tail s)) x
      (unitSeq (fun _ : Fin 1 => s 0)) = iteratedFDeriv ℝ (n + 1) ψ x (unitSeq s) := by
    intro x
    change iterDerivAlong (iterDerivAlong ψ (Fin.tail s)) (fun _ : Fin 1 => s 0) x
      = iterDerivAlong ψ s x
    rw [iterDerivAlong_one, iterDerivAlong_succ_left hψn s x]
  simp only [hpt] at e1
  have e3 : ∫ x, iterDerivAlong ψ (Fin.tail s) x • (g : (Fin d → ℝ) → ℝ) x ∂μU d U
      = ∫ x, (g : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ n ψ x (unitSeq (Fin.tail s)) ∂μU d U := by
    congr 1
    funext x
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  rw [e1, e3, e2]
  simp only [smul_eq_mul]
  ring

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainElementsLp.lean`
open MeasureTheory Set
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- A continuous function is in `L^p(U)` for every `p` when `U` is bounded.
-/
theorem contClass_memLp' (hb : Bornology.IsBounded U) (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) :
    MemLp ((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  haveI : IsFiniteMeasure (μU d U) := ⟨measure_lt_top_of_isBounded hb⟩
  refine (memLp_congr_ae (contClass_coe hφ)).mpr ?_
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable M ?_
  exact ae_mono (Measure.restrict_mono subset_closure le_rfl)
    ((ae_restrict_iff' hb.isCompact_closure.isClosed.measurableSet).mpr
      (ae_of_all _ (fun x hx => hM x hx)))

/-- The `C¹` function `φ` as an element of `W^{1,p}(U)` (`U` bounded open, any `p`).
-/
noncomputable def smoothClassP (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) : WkpU d 1 p U hU :=
  ⟨contClass (U := U) hφ.continuous, by
    refine ⟨contClass_memLp' hb p hφ.continuous, ?_⟩
    rintro ⟨nv, hpos⟩ hn s
    have h1 : nv = 1 := by
      have h2 : nv ≤ 1 := hn
      omega
    subst h1
    refine ⟨⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s (contClass (U := U) hφ.continuous)
      ⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩
      (contClass (U := U) (continuous_derivAlong hφ s)) (isWeakMultiDerivU_contClass hU hφ s)
    exact (memLp_congr_ae huniq).mpr (contClass_memLp' hb p (continuous_derivAlong hφ s))⟩

/-- Assume `U` is open, `U` is bounded, and `φ` is continuously differentiable. Then the
underlying function of `smoothClassP hU hb p hφ` agrees with `φ` almost everywhere with respect to
`μU d U`. -/
theorem smoothClassP_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) : ⇑(smoothClassP hU hb p hφ) =ᵐ[μU d U] φ :=
  contClass_coe hφ.continuous

/-- The constant function `c` as an element of `W^{1,p}(U)` (`U` bounded open, any `p`).
-/
noncomputable def constClassP (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞) (c : ℝ) :
    WkpU d 1 p U hU :=
  smoothClassP hU hb p (contDiff_const (c := c))

/-- If `U` is open and `U` is bounded, then the underlying function of `constClassP hU hb p c`
agrees with the map `fun _ => c` almost everywhere with respect to `μU d U`. -/
theorem constClassP_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) (p : ℝ≥0∞) (c : ℝ) :
    ⇑(constClassP hU hb p c) =ᵐ[μU d U] fun _ => c :=
  smoothClassP_coe hU hb p _

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ContDiffOnClosureSobolev.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
section Bounded
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
/-- **Boundedness of the derivatives on `U`**: if `u` is `Cⁿ` on `closure U` (compact) then
`iteratedFDeriv ℝ k u` is bounded on the open set `U` for every `k ≤ n`.
-/
theorem exists_norm_iteratedFDeriv_le_of_contDiffOn_closure {U : Set E} (hU : IsOpen U)
    (hc : IsCompact (closure U)) {u : E → F} {n : ℕ} (hu : ContDiffOn ℝ n u (closure U)) {k : ℕ}
    (hk : k ≤ n) : ∃ M : ℝ, ∀ x ∈ U, ‖iteratedFDeriv ℝ k u x‖ ≤ M := by
  have key : ∀ x ∈ closure U, ∃ t ∈ 𝓝[closure U] x,
      ∃ M : ℝ, ∀ y ∈ t ∩ U, ‖iteratedFDeriv ℝ k u y‖ ≤ M := by
    intro x hx
    obtain ⟨w, hw, p, hp⟩ := contDiffWithinAt_nat.mp (hu x hx)
    rw [insert_eq_of_mem hx] at hw
    have hxw : x ∈ w := mem_of_mem_nhdsWithin hx hw
    have hcont : ContinuousWithinAt (fun y => p y k) w x :=
      hp.cont k (by exact_mod_cast hk) x hxw
    have hev : ∀ᶠ y in 𝓝[w] x, ‖p y k‖ < ‖p x k‖ + 1 :=
      hcont.norm.eventually (gt_mem_nhds (lt_add_one _))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hev
    obtain ⟨W, hWo, hxW, hWw⟩ := mem_nhdsWithin.mp hw
    refine ⟨V ∩ W, mem_nhdsWithin_of_mem_nhds ((hVo.inter hWo).mem_nhds ⟨hxV, hxW⟩),
      ‖p x k‖ + 1, fun y hy => ?_⟩
    have hyw : y ∈ w := hWw ⟨hy.1.2, subset_closure hy.2⟩
    have hO : IsOpen (V ∩ W ∩ U) := (hVo.inter hWo).inter hU
    have hOw : V ∩ W ∩ U ⊆ w := fun z hz => hWw ⟨hz.1.2, subset_closure hz.2⟩
    have heq : p y k = iteratedFDeriv ℝ k u y := by
      rw [(hp.mono hOw).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk)
        hO.uniqueDiffOn hy, iteratedFDerivWithin_of_isOpen k hO hy]
    rw [← heq]
    exact (hVsub hy.1.1 hyw).le
  obtain ⟨M, hM⟩ := hc.induction_on
    (p := fun t => ∃ M : ℝ, ∀ y ∈ t ∩ U, ‖iteratedFDeriv ℝ k u y‖ ≤ M)
    ⟨0, fun y hy => absurd hy.1 (notMem_empty y)⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun y hy => hM y ⟨hst hy.1, hy.2⟩⟩)
    (fun s t ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ => ⟨max M₁ M₂, fun y hy => by
      rcases hy.1 with h | h
      · exact (h₁ y ⟨h, hy.2⟩).trans (le_max_left _ _)
      · exact (h₂ y ⟨h, hy.2⟩).trans (le_max_right _ _)⟩)
    key
  exact ⟨M, fun x hx => hM x ⟨subset_closure hx, hx⟩⟩

end Bounded
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The partial derivative `∂ᵢu = Du(·)(eᵢ)`.
-/
noncomputable def dirDeriv (i : Fin d) (u : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => fderiv ℝ u x (Pi.single i 1)

/-- The iterated partial derivative `∂^s u = ∂^{tail s} (∂_{s 0} u)` along `s : Fin n → Fin d`
(the derivative in the direction `s 0` is taken first).
-/
noncomputable def multiDeriv : {n : ℕ} → (Fin n → Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)
  | 0, _, u => u
  | _ + 1, s, u => multiDeriv (Fin.tail s) (dirDeriv (s 0) u)

/-- `multiDeriv s u` equals `u`. -/
theorem multiDeriv_zero (s : Fin 0 → Fin d) (u : (Fin d → ℝ) → ℝ) : multiDeriv s u = u := rfl

/-- `multiDeriv s u` equals `multiDeriv (Fin.tail s) (dirDeriv (s 0) u)`. -/
theorem multiDeriv_succ {n : ℕ} (s : Fin (n + 1) → Fin d) (u : (Fin d → ℝ) → ℝ) :
    multiDeriv s u = multiDeriv (Fin.tail s) (dirDeriv (s 0) u) := rfl

/-- `multiDeriv (Fin.cons i t) u` equals `multiDeriv t (dirDeriv i u)`. -/
theorem multiDeriv_cons {n : ℕ} (i : Fin d) (t : Fin n → Fin d) (u : (Fin d → ℝ) → ℝ) :
    multiDeriv (Fin.cons i t) u = multiDeriv t (dirDeriv i u) := by
  rw [multiDeriv_succ, Fin.tail_cons, Fin.cons_zero]

/-- If `u` is measurable, then `multiDeriv s u` is measurable. -/
theorem measurable_multiDeriv {n : ℕ} (s : Fin n → Fin d) {u : (Fin d → ℝ) → ℝ}
    (hm : Measurable u) : Measurable (multiDeriv s u) := by
  induction n generalizing u with
  | zero => exact hm
  | succ n ih => exact ih (Fin.tail s) (measurable_fderiv_apply_const ℝ u _)

/-- If `U` is open and `u` is of differentiability order `k + 1` on `U`, then `dirDeriv i u` is of
differentiability order `k` on `U`. -/
theorem contDiffOn_dirDeriv (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ (k + 1) u U) (i : Fin d) : ContDiffOn ℝ k (dirDeriv i u) U :=
  (hu.fderiv_of_isOpen hU (le_of_eq (Nat.cast_succ k).symm)).clm_apply contDiffOn_const

/-- `∂^s u (x) = Dⁿu(x)[e_{s (n-1)}, …, e_{s 0}]` for `u ∈ Cⁿ(U)`, `x ∈ U` (`U` open).
-/
theorem multiDeriv_eq_iteratedFDeriv (hU : IsOpen U) {n : ℕ} (s : Fin n → Fin d)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ n u U) {x : Fin d → ℝ} (hx : x ∈ U) :
    multiDeriv s u x =
      iteratedFDeriv ℝ n u x (fun i => Pi.single (s (Fin.rev i)) (1 : ℝ)) := by
  induction n generalizing u with
  | zero => simp [multiDeriv_zero, iteratedFDeriv_zero_apply]
  | succ n ih =>
    set v : Fin d → ℝ := Pi.single (s 0) (1 : ℝ) with hv
    have hu' : ContDiffOn ℝ n (fderiv ℝ u) U :=
      hu.fderiv_of_isOpen hU (le_of_eq (Nat.cast_succ n).symm)
    have hd : ContDiffOn ℝ n (dirDeriv (s 0) u) U := contDiffOn_dirDeriv hU hu (s 0)
    have h1 : iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ u) x =
        (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fderiv ℝ u) x) := by
      rw [← iteratedFDerivWithin_of_isOpen n hU hx, ← iteratedFDerivWithin_of_isOpen n hU hx]
      exact ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hu' x hx) hU.uniqueDiffOn hx
        le_rfl
    have e2 : Fin.init (fun i => Pi.single (s (Fin.rev i)) (1 : ℝ) : Fin (n + 1) → Fin d → ℝ)
        = fun i => Pi.single (Fin.tail s (Fin.rev i)) (1 : ℝ) := by
      funext i
      simp only [Fin.init, Fin.tail, Fin.rev_castSucc]
    have e3 : (Pi.single (s (Fin.rev (Fin.last n))) (1 : ℝ) : Fin d → ℝ) = v := by
      rw [Fin.rev_last]
    rw [multiDeriv_succ, ih (Fin.tail s) hd, iteratedFDeriv_succ_apply_right, e2, e3]
    show iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ u) x _ = _
    rw [h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]

/-- `|∂^s u (x)| ≤ ‖Dⁿu(x)‖` for `u ∈ Cⁿ(U)`, `x ∈ U`.
-/
theorem abs_multiDeriv_le (hU : IsOpen U) {n : ℕ} (s : Fin n → Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ n u U) {x : Fin d → ℝ} (hx : x ∈ U) :
    |multiDeriv s u x| ≤ ‖iteratedFDeriv ℝ n u x‖ := by
  rw [multiDeriv_eq_iteratedFDeriv hU s hu hx, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h1 : ∀ i : Fin n, ‖(Pi.single (s (Fin.rev i)) (1 : ℝ) : Fin d → ℝ)‖ = 1 := fun i => by
    rw [Pi.norm_single, norm_one]
  simp [h1]

/-- The iterated derivatives of `u ∈ Cⁿ(Ū)` are bounded on `U`.
-/
theorem exists_abs_multiDeriv_le_of_contDiffOn_closure (hU : IsOpen U) (hb : IsBounded U)
    {u : (Fin d → ℝ) → ℝ} {n : ℕ} (hu : ContDiffOn ℝ n u (closure U)) {k : ℕ}
    (s : Fin k → Fin d) (hk : k ≤ n) : ∃ M : ℝ, ∀ x ∈ U, |multiDeriv s u x| ≤ M := by
  obtain ⟨M, hM⟩ :=
    exists_norm_iteratedFDeriv_le_of_contDiffOn_closure hU hb.isCompact_closure hu hk
  exact ⟨M, fun x hx => (abs_multiDeriv_le hU s ((hu.mono subset_closure).of_le
    (by exact_mod_cast hk)) hx).trans (hM x hx)⟩

/-- Functions agreeing on the open set `U` have the same iterated derivatives on `U`.
-/
theorem multiDeriv_eqOn (hU : IsOpen U) {u v : (Fin d → ℝ) → ℝ} (h : EqOn u v U) {n : ℕ}
    (s : Fin n → Fin d) : EqOn (multiDeriv s u) (multiDeriv s v) U := by
  induction n generalizing u v with
  | zero => exact h
  | succ n ih =>
    rw [multiDeriv_succ, multiDeriv_succ]
    refine ih ?_ (Fin.tail s)
    intro x hx
    simp only [dirDeriv]
    rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

/-- The `L¹_loc(U)` class of a measurable function bounded on `U` (bound given existentially).
-/
noncomputable def locClass (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u)
    (hbd : ∃ M : ℝ, ∀ x ∈ U, |u x| ≤ M) : Lp_locU d 1 U :=
  boundedClass hU hm (Classical.choose_spec hbd)

/-- Assume `U` is open, `u` is measurable, and `∃ M : ℝ, ∀ x ∈ U, |u x| ≤ M`. Then `((locClass hU
hm hbd : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)` agrees with `u` almost everywhere with respect to `μU
d U`. -/
theorem locClass_coe (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hm : Measurable u)
    (hbd : ∃ M : ℝ, ∀ x ∈ U, |u x| ≤ M) :
    ((locClass hU hm hbd : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] u :=
  boundedClass_coe hU hm _

/-- Assume `U` is open, `U` is bounded, `u` is measurable, and `∃ M : ℝ, ∀ x ∈ U, |u x| ≤ M`. Then
`((locClass hU hm hbd : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$ with respect to `μU
d U`. -/
theorem locClass_memLp (hU : IsOpen U) (hb : IsBounded U) {u : (Fin d → ℝ) → ℝ}
    (hm : Measurable u) (hbd : ∃ M : ℝ, ∀ x ∈ U, |u x| ≤ M) (p : ℝ≥0∞) :
    MemLp ((locClass hU hm hbd : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  haveI : IsFiniteMeasure (μU d U) := ⟨measure_lt_top_of_isBounded hb⟩
  exact (boundedClass_memLp_top hU hm _).mono_exponent le_top

/-- The weak derivative of order `0` is the function itself.
-/
theorem isWeakMultiDerivU_zero (s : Fin 0 → Fin d) (f : Lp_locU d 1 U) :
    IsWeakMultiDerivU U s f f := by
  intro ψ hψ
  simp only [iteratedFDeriv_zero_apply, pow_zero, one_smul, smul_eq_mul, one_mul]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    mul_comm ((f : (Fin d → ℝ) → ℝ) x) (ψ x))

/-- **Weak derivatives of a `Cⁿ(U)` function are classical**: if `u` is `Cⁿ` on the open set
`U`, measurable, with all iterated derivatives of order `≤ n` bounded on `U`, then the weak
derivative along `s : Fin n → Fin d` of the class of `u` is the class of `∂^s u`.
-/
theorem isWeakMultiDerivU_locClass (hU : IsOpen U) {n : ℕ} (s : Fin n → Fin d)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ n u U) (hm : Measurable u)
    (hB : ∀ (k : ℕ) (t : Fin k → Fin d), k ≤ n → ∃ M : ℝ, ∀ x ∈ U, |multiDeriv t u x| ≤ M) :
    IsWeakMultiDerivU U s (locClass hU hm (hB 0 Fin.elim0 (Nat.zero_le n)))
      (locClass hU (measurable_multiDeriv s hm) (hB n s le_rfl)) := by
  induction n generalizing u with
  | zero => exact isWeakMultiDerivU_zero s _
  | succ n ih =>
    set g : (Fin d → ℝ) → ℝ := dirDeriv (s 0) u with hg
    have hg1 : ContDiffOn ℝ n g U := contDiffOn_dirDeriv hU hu (s 0)
    have hgm : Measurable g := measurable_fderiv_apply_const ℝ u _
    have hBg : ∀ (k : ℕ) (t : Fin k → Fin d), k ≤ n → ∃ M : ℝ, ∀ x ∈ U, |multiDeriv t g x| ≤ M := by
      intro k t hk
      have := hB (k + 1) (Fin.cons (s 0) t) (by omega)
      rwa [multiDeriv_cons] at this
    have hh := ih (Fin.tail s) hg1 hgm hBg
    have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hM₀ := Classical.choose_spec (hB 0 Fin.elim0 (Nat.zero_le (n + 1)))
    have hM₁ := Classical.choose_spec (hB 1 (fun _ => s 0) (by omega))
    have hM₁' : ∀ x ∈ U, |fderiv ℝ u x (Pi.single (s 0) 1)| ≤
        Classical.choose (hB 1 (fun _ => s 0) (by omega)) := hM₁
    have hgw : IsWeakMultiDerivU U (fun _ : Fin 1 => s 0)
        (locClass hU hm (hB 0 Fin.elim0 (Nat.zero_le (n + 1))))
        (locClass hU hgm (hBg 0 Fin.elim0 (Nat.zero_le n))) := by
      have h := isWeakMultiDerivU_boundedClass hU hu1 hm hM₀ (s 0) hM₁'
      have e : boundedClass hU (measurable_fderiv_apply_const ℝ u (Pi.single (s 0) 1)) hM₁'
          = locClass hU hgm (hBg 0 Fin.elim0 (Nat.zero_le n)) :=
        Subtype.ext (AEEqFun.ext ((boundedClass_coe hU _ hM₁').trans (locClass_coe hU _ _).symm))
      rw [e] at h
      exact h
    exact isWeakMultiDerivU_cons s hgw hh

section Elem
open scoped Classical in
/-- `u` on `U`, extended by `0` outside `U`.
-/
noncomputable def cutOff (U : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  U.piecewise u 0

/-- `cutOff U u` agrees with `u` on `U`. -/
theorem cutOff_eqOn (u : (Fin d → ℝ) → ℝ) : EqOn (cutOff U u) u U := fun x hx => by
  classical
  simp [cutOff, Set.piecewise_eq_of_mem _ _ _ hx]

/-- If `U` is open and `u` is continuous on `U`, then `cutOff U u` is measurable. -/
theorem measurable_cutOff (hU : IsOpen U) {u : (Fin d → ℝ) → ℝ} (hu : ContinuousOn u U) :
    Measurable (cutOff U u) := by
  classical
  exact hu.measurable_piecewise continuousOn_const hU.measurableSet

/-- If `u` is of differentiability order `n` on `U`, then `cutOff U u` is of differentiability
order `n` on `U`. -/
theorem contDiffOn_cutOff {n : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (cutOff U u) U :=
  hu.congr fun x hx => cutOff_eqOn u hx

variable (hU : IsOpen U) (hb : IsBounded U) {n : ℕ} {u : (Fin d → ℝ) → ℝ}
  (hu : ContDiffOn ℝ n u (closure U))
include hU hb hu in
/-- If `k ≤ n`, then there exists `M : ℝ` such that for every `x ∈ U`, the absolute value of
`multiDeriv t (cutOff U u) x` is bounded above by `M`. -/
theorem exists_abs_multiDeriv_cutOff_le (k : ℕ) (t : Fin k → Fin d) (hk : k ≤ n) :
    ∃ M : ℝ, ∀ x ∈ U, |multiDeriv t (cutOff U u) x| ≤ M := by
  obtain ⟨M, hM⟩ := exists_abs_multiDeriv_le_of_contDiffOn_closure hU hb hu t hk
  exact ⟨M, fun x hx => by rw [multiDeriv_eqOn hU (cutOff_eqOn u) t hx]; exact hM x hx⟩

/-- The `L¹_loc(U)` class of `u ∈ Cⁿ(Ū)`.
-/
noncomputable def closureClass : Lp_locU d 1 U :=
  locClass hU (measurable_cutOff hU (hu.continuousOn.mono subset_closure))
    (exists_abs_multiDeriv_cutOff_le hU hb hu 0 Fin.elim0 (Nat.zero_le n))

/-- Passing to the closure representative preserves the indicated weak multi-derivative relation.
-/
theorem isWeakMultiDerivU_closureClass {k : ℕ} (hk : k ≤ n) (s : Fin k → Fin d) :
    IsWeakMultiDerivU U s (closureClass hU hb hu)
      (locClass hU (measurable_multiDeriv s (measurable_cutOff hU (hu.continuousOn.mono subset_closure)))
        (exists_abs_multiDeriv_cutOff_le hU hb hu k s hk)) :=
  isWeakMultiDerivU_locClass hU s
    ((contDiffOn_cutOff (hu.mono subset_closure)).of_le (by exact_mod_cast hk))
    (measurable_cutOff hU (hu.continuousOn.mono subset_closure))
    (fun j t hj => exists_abs_multiDeriv_cutOff_le hU hb hu j t (hj.trans hk))

/-- [tbnode: ref:5eb003248e07441c37e4e040] `u ∈ Cⁿ(Ū)` lies in `W^{n,2}(U)`: for `U ⊆ ℝᵈ` bounded
open and `u ∈ Cⁿ(Ū)` (no assumption outside `Ū`), the class of `u` on `U` lies in `Hⁿ(U)`.
-/
theorem closureClass_mem_WkpU : closureClass hU hb hu ∈ WkpU d n 2 U hU := by
  refine ⟨locClass_memLp hU hb _ _ 2, fun k hk s => ?_⟩
  have hw := isWeakMultiDerivU_closureClass hU hb hu (k := k) hk s
  refine ⟨⟨_, hw⟩, ?_⟩
  exact (memLp_congr_ae (WeakmultiderivU_unique hU s _ ⟨_, hw⟩ _ hw)).mpr
    (locClass_memLp hU hb _ _ 2)

/-- **The Sobolev element of `u ∈ Cⁿ(Ū)`** in `W^{n,2}(U)`.
-/
noncomputable def closureElem : WkpU d n 2 U hU :=
  ⟨closureClass hU hb hu, closureClass_mem_WkpU hU hb hu⟩

end Elem
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/CompactSupportInW0.lean`
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {p : ℝ≥0∞}
/-- If `f` vanishes a.e. outside `K`, then `mollify φ U f` vanishes off the `rOut`-thickening of
`K`.
-/
theorem mollify_eq_zero_of_ae_zero_outside_compact (hU : IsOpen U)
    (φ : ContDiffBump (0 : Fin d → ℝ)) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {K : Set (Fin d → ℝ)}
    (hf : ∀ᵐ t ∂(μU d U), t ∉ K → f t = 0) {x : Fin d → ℝ}
    (hx : x ∉ thickening φ.rOut K) :
    mollify φ U f x = 0 := by
  rw [mollify_eq_integral_muU φ hU]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with t ht
  by_cases htK : t ∈ K
  · have h0 : φ.normed volume (x - t) = 0 := by
      have hns : x - t ∉ Function.support (φ.normed volume) := by
        rw [φ.support_normed_eq, mem_ball, dist_zero_right]
        intro hlt
        exact hx (mem_thickening_iff.mpr ⟨t, htK, by rwa [dist_eq_norm]⟩)
      exact Function.notMem_support.mp hns
    rw [h0, smul_zero]; rfl
  · rw [ht htK, zero_smul]; rfl

/-- Assume `U` is open, `(0 : Fin d → ℝ)` is a smooth bump, and `∀ᵐ t ∂(μU d U), t ∉ K → f t = 0`.
Then the topological support of `mollify φ U f` is contained in `cthickening φ.rOut K`. -/
theorem tsupport_mollify_subset_cthickening (hU : IsOpen U) (φ : ContDiffBump (0 : Fin d → ℝ))
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {K : Set (Fin d → ℝ)}
    (hf : ∀ᵐ t ∂(μU d U), t ∉ K → f t = 0) :
    tsupport (mollify φ U f) ⊆ cthickening φ.rOut K := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  by_contra hxK
  exact hx (mollify_eq_zero_of_ae_zero_outside_compact hU φ hf
    (fun h => hxK (thickening_subset_cthickening _ _ h)))

/-- The mollification of an `Lᵖ(U)` class vanishing a.e. outside a compact `K` is a test function
on `U` as soon as the `rOut`-neighbourhood of `K` lies in `U`.
-/
theorem mollify_mem_Cc_inftyU_of_compact [Fact (1 ≤ p)] (hU : IsOpen U)
    (φ : ContDiffBump (0 : Fin d → ℝ)) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hfp : MemLp f p (μU d U)) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hf : ∀ᵐ t ∂(μU d U), t ∉ K → f t = 0) (hKU : cthickening φ.rOut K ⊆ U) :
    mollify φ U f ∈ Cc_inftyU d U :=
  ⟨HasCompactSupport.intro hK.cthickening fun _x hx =>
      mollify_eq_zero_of_ae_zero_outside_compact hU φ hf
        (fun h => hx (thickening_subset_cthickening _ _ h)),
    (tsupport_mollify_subset_cthickening hU φ hf).trans hKU,
    mollify_contDiff φ hU hfp (n := ⊤)⟩

/-- If `v ∈ W^{1,p}(U)` vanishes a.e. outside a closed set `K`, so do its weak derivatives.
-/
theorem weakDeriv_ae_zero_outside {hU : IsOpen U} (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)}
    (hK : IsClosed K) (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0) (i : Fin d) :
    ∀ᵐ x ∂(μU d U), x ∉ K →
      (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x = 0 := by
  set g : (Fin d → ℝ) → ℝ := ⇑(WkpU.weakDeriv v 1 le_rfl (fun _ => i)) with hg
  have hV : IsOpen (U \ K) := hU.sdiff hK
  have hloc : LocallyIntegrableOn g (U \ K) volume :=
    (LplocLocallyIntegU d 1 le_rfl U hU (WkpU.weakDerivClass v 1 le_rfl (fun _ => i)).prop).mono_set
      sdiff_subset
  have hweak := (isWeakMultiDerivU_fin_one_iff i v.val _).mp
    (WeakmultiderivU_spec U v.val (fun _ : Fin 1 => i) (WkpU.hasWeakDeriv v 1 le_rfl _))
  have hzero : ∀ᵐ x ∂volume, x ∈ U \ K → g x = 0 := by
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro ψ hψ hψc hψs
    have hψU : ψ ∈ Cc_inftyU d U := ⟨hψc, hψs.trans sdiff_subset, hψ⟩
    rw [← integral_muU_eq_volume_of_Cc hU hψU]
    have h1 := hweak ψ hψU
    have h2 : ∫ x in U, (v : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single i 1) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with x hx
      by_cases hxK : x ∈ K
      · have hns : x ∉ tsupport ψ := fun h => (hψs h).2 hxK
        rw [fderiv_of_notMem_tsupport ℝ hns, ContinuousLinearMap.zero_apply, mul_zero]; rfl
      · rw [hx hxK, zero_mul]; rfl
    rw [h2] at h1
    have h3 : ∫ x in U, (WeakmultiderivU U v.val (fun _ : Fin 1 => i)
        (WkpU.hasWeakDeriv v 1 le_rfl _) : (Fin d → ℝ) → ℝ) x * ψ x = 0 := by
      have := h1.symm
      rwa [neg_eq_zero] at this
    rw [← h3]
    congr 1; funext x; rw [smul_eq_mul, mul_comm]
    rfl
  unfold μU
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hzero] with x hx hxU hxK
  exact hx ⟨hxU, hxK⟩

/-- For `x` at distance `> rOut` from `K` both `∂ᵢ(η ⋆ v)(x)` and `(η ⋆ ∂ᵢv)(x)` vanish; for the
other `x` the closed `rOut`-ball lies in `U`. Hence `∂ᵢ(η ⋆ v) = η ⋆ ∂ᵢv` everywhere.
-/
theorem fderiv_mollify_eq_mollify_weakDeriv_of_compact [Fact (1 ≤ p)] {hU : IsOpen U}
    (φ : ContDiffBump (0 : Fin d → ℝ)) (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0)
    (hKU : cthickening (φ.rOut + φ.rOut) K ⊆ U) (i : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (mollify φ U v.val.val) x (Pi.single i 1)
      = mollify φ U (WkpU.weakDeriv v 1 le_rfl (fun _ => i)) x := by
  by_cases hx : x ∈ cthickening φ.rOut K
  · have hsub : closedBall x φ.rOut ⊆ U :=
      (closedBall_subset_cthickening hx φ.rOut).trans
        ((cthickening_cthickening_subset φ.rOut_pos.le φ.rOut_pos.le K).trans hKU)
    exact fderiv_mollify_eq_mollify_weakDeriv φ v i x hsub
  · have hopen : IsOpen (cthickening φ.rOut K)ᶜ := isClosed_cthickening.isOpen_compl
    have hev : mollify φ U v.val.val =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact mollify_eq_zero_of_ae_zero_outside_compact hU φ hv
        (fun h => hy (thickening_subset_cthickening _ _ h))
    rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    rw [mollify_eq_zero_of_ae_zero_outside_compact hU φ (weakDeriv_ae_zero_outside v hK.isClosed hv i)
      (fun h => hx (thickening_subset_cthickening _ _ h))]

/-- [tbnode: ref:1486b27cb20ad586c98869b3] **Compactly supported `W^{1,p}` functions lie in
`W₀^{1,p}(U)`** (`1 ≤ p < ∞`): if
`v ∈ W^{1,p}(U)` vanishes a.e. outside a compact `K ⊆ U`, then `v ∈ W₀^{1,p}(U)`.
-/
theorem mem_WkpU0_of_ae_zero_outside_compact [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {hU : IsOpen U}
    (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ∀ᵐ x ∂(μU d U), x ∉ K → v x = 0) :
    v ∈ WkpU0 d 1 p U hU := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (half_pos hδ)
  -- the bumps `η_{n + n₀}` have radius `< δ/2`
  set φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n => Mollifier.stdBumpSeq (n + n₀) with hφ
  have hr : ∀ n, (φ n).rOut ≤ δ / 2 := by
    intro n
    rw [hφ]; dsimp only
    rw [Mollifier.stdBumpSeq_rOut]
    refine le_trans ?_ hn₀.le
    have : ((n₀ : ℝ) + 1) ≤ ((n + n₀ : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) this
  have hKn : ∀ n, cthickening ((φ n).rOut + (φ n).rOut) K ⊆ U := fun n =>
    (cthickening_mono (by linarith [hr n]) K).trans hδK
  have hKn' : ∀ n, cthickening (φ n).rOut K ⊆ U := fun n =>
    (cthickening_mono (by linarith [hr n, (φ n).rOut_pos]) K).trans hδK
  -- the approximating test-function elements
  have hmem : ∀ n, mollify (φ n) U v.val.val ∈ Cc_inftyU d U := fun n =>
    mollify_mem_Cc_inftyU_of_compact hU (φ n) (WkpU.memLp v) hK hv (hKn' n)
  set w : ℕ → WkpU d 1 p U hU := fun n => testElem p (hmem n) with hw
  have hwbase : ∀ n, w n ∈ WkpU0.baseSet d 1 p U hU := fun n => testElem_mem_baseSet _
  -- convergence `w n → v` in `W^{1,p}(U)`
  have hconv : Tendsto (fun n => ‖w n - v‖) atTop (𝓝 0) := by
    refine WkpU.tendsto_norm_zero_of_components ?_ ?_
    · have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt (WkpU.memLp v)).comp
        (tendsto_add_atTop_nat n₀)
      refine h.congr fun n => ?_
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.coeFn_sub' (w n) v, testElem_coe p (hmem n)] with x hx1 hx2
      have hx2' : (w n) x = mollify (φ n) U v.val.val x := hx2
      rw [hx1, hx2']
    · intro i
      have h := (tendsto_eLpNorm_mollify_sub hU hp1 hpt
        (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => i))).comp (tendsto_add_atTop_nat n₀)
      refine h.congr fun n => ?_
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.weakDeriv_sub (w n) v 1 le_rfl (fun _ => i),
        weakDeriv_testElem_ae p (hmem n) i] with x hx1 hx2
      have hx2' : (WkpU.weakDeriv (w n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
          = fderiv ℝ (mollify (φ n) U v.val.val) x (Pi.single i 1) := hx2
      rw [hx1, hx2', fderiv_mollify_eq_mollify_weakDeriv_of_compact (φ n) v hK hv (hKn n) i x]
  have hlim : Tendsto w atTop (𝓝 v) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hwbase)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean`
open MeasureTheory ENNReal Filter Topology Set
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:5e2502a6d3bbd42391769d86] **Dominated convergence in `Lᵖ`**, `0 < p < ∞`, on any
measure space: `f n → 0` a.e., `‖f n‖ ≤ ‖g‖` a.e., `g ∈ Lᵖ` imply `‖f n‖_p → 0`.
Reference: `Sobolev.tendsto_eLpNorm_zero_of_dominated` (`H1U0Lattice.lean`, lines 42–77). -/
theorem tendsto_eLpNorm_zero_of_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g p μ)
    (hfg : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hlint : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h0 : (∫⁻ (_x : X), ‖(0 : ℝ)‖ₑ ^ p.toReal ∂μ) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hpR]
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ p.toReal) ?_ ?_ ?_ ?_
    · intro n
      exact (hf n).aemeasurable.enorm.pow_const _
    · intro n
      filter_upwards [hfg n] with x hx
      refine ENNReal.rpow_le_rpow ?_ hpR.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    · have := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable] at this
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp this |>.ne
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun n => ‖f n x‖ₑ) atTop (𝓝 ‖(0 : ℝ)‖ₑ) :=
        (continuous_enorm.tendsto _).comp hx
      have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp h1
      have h3 : Tendsto (fun n => ‖f n x‖ₑ ^ p.toReal) atTop (𝓝 (‖(0 : ℝ)‖ₑ ^ p.toReal)) := h2
      exact h3
  have heq : ∀ n, eLpNorm (f n) p μ
      = (∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    fun n => eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hf n)
  simp_rw [heq]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint

variable {hU : IsOpen U} {p : ℝ≥0∞}
/-- The positive part `u⁺ = max(u, 0)` of `u ∈ W^{1,p}(U)`, as an element of `W^{1,p}(U)`.
-/
noncomputable def posPartElem [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩

/-- The underlying function of `posPartElem u` agrees with `fun x => max ((u : (Fin d → ℝ) → ℝ) x)
0` almost everywhere with respect to `μU d U`. -/
theorem posPartElem_coe [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) :
    ⇑(posPartElem u) =ᵐ[μU d U] fun x => max ((u : (Fin d → ℝ) → ℝ) x) 0 :=
  posPartClass_coe hU u.val

/-- [tbnode: ref:e606bd01b977b91f170a7db0] **Chain rule for the positive part in `W^{1,p}(U)`**:
`D u⁺ = 1_{u>0} Du` a.e. on `U`, for the weak-derivative representatives `WkpU.weakDeriv`.
Reference: `Elliptic.gradComp_posPart_ae`
(`PDE/Equations/Elliptic/DivergenceForm/WeakMaximumPrincipleH1.lean`, there for `p = 2` and the
`L²` classes `gradComp`).
-/
theorem weakDeriv_posPartElem_ae [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (posPartElem u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x :=
  weakDeriv_posPartClass_ae u i

/-- [tbnode: ref:8b84b39278463a1fb043994f] `uₙ → u` in `W^{1,p}(U)` implies `‖uₙ − u‖_p → 0`.
-/
theorem tendsto_eLpNorm_sub_of_tendsto [Fact (1 ≤ p)] {u : ℕ → WkpU d 1 p U hU}
    {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => eLpNorm (fun x => (u n : (Fin d → ℝ) → ℝ) x - (u₀ : (Fin d → ℝ) → ℝ) x)
      p (μU d U)) atTop (𝓝 0) := by
  have h0 := (WkpU.tendsto_iff_all_derivELpNorm.mp h) ⟨0, Nat.succ_pos 1⟩ Fin.elim0
  refine h0.congr fun n => ?_
  simp only [WkpU.derivELpNorm]
  exact eLpNorm_congr_ae (WkpU.coeFn_sub' (u n) u₀)

/-- [tbnode: ref:040b498e60f072a93a3ba65e] `uₙ → u` in `W^{1,p}(U)` implies `‖∂ᵢuₙ − ∂ᵢu‖_p → 0`.
-/
theorem tendsto_eLpNorm_weakDeriv_sub_of_tendsto [Fact (1 ≤ p)] {u : ℕ → WkpU d 1 p U hU}
    {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x =>
      (WkpU.weakDeriv (u n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
        - (WkpU.weakDeriv u₀ 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) p (μU d U))
      atTop (𝓝 0) := by
  have h1 := (WkpU.tendsto_iff_all_derivELpNorm.mp h) ⟨1, Nat.lt_succ_self 1⟩ (fun _ => i)
  refine h1.congr fun n => ?_
  have h2 := WkpU.eLpNorm_weakDeriv_eq (u n - u₀) 1 le_rfl (fun _ => i)
  have h3 : eLpNorm (WkpU.weakDeriv (u n - u₀) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      p (μU d U) = eLpNorm (fun x =>
        (WkpU.weakDeriv (u n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
          - (WkpU.weakDeriv u₀ 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) p (μU d U) :=
    eLpNorm_congr_ae (WkpU.weakDeriv_sub (u n) u₀ 1 le_rfl (fun _ => i))
  exact h2.symm.trans h3

/-- [tbnode: ref:5181d719647cbaaa82804c93] A sequence converging in `W^{1,p}(U)` has a subsequence
converging a.e.
-/
theorem exists_subseq_ae_tendsto [Fact (1 ≤ p)] {u : ℕ → WkpU d 1 p U hU}
    {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂(μU d U),
      Tendsto (fun k => (u (ns k) : (Fin d → ℝ) → ℝ) x) atTop (𝓝 ((u₀ : (Fin d → ℝ) → ℝ) x)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hm : TendstoInMeasure (μU d U) (fun n => ((u n : (Fin d → ℝ) → ℝ))) atTop
      (u₀ : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (tendsto_eLpNorm_sub_of_tendsto h)
  exact hm.exists_seq_tendsto_ae

/-- The absolute value of `(if 0 < a then (1 : ℝ) else 0) - (if 0 < b then (1 : ℝ) else 0)` is
bounded above by `1`. -/
theorem abs_indicator_pos_sub_le_one (a b : ℝ) :
    |(if 0 < a then (1 : ℝ) else 0) - (if 0 < b then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- **Continuity of `u ↦ u⁺` along a.e.-convergent sequences**: if `uₙ → u` in `W^{1,p}(U)` and
`uₙ → u` a.e., then `uₙ⁺ → u⁺` in `W^{1,p}(U)` (`1 ≤ p < ∞`).
-/
theorem tendsto_posPartElem_of_ae_tendsto [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {u : ℕ → WkpU d 1 p U hU} {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀))
    (hae : ∀ᵐ x ∂(μU d U),
      Tendsto (fun n => (u n : (Fin d → ℝ) → ℝ) x) atTop (𝓝 ((u₀ : (Fin d → ℝ) → ℝ) x))) :
    Tendsto (fun n => posPartElem (u n)) atTop (𝓝 (posPartElem u₀)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine WkpU.tendsto_norm_zero_of_components ?_ ?_
  · -- `‖uₙ⁺ − u⁺‖_p ≤ ‖uₙ − u‖_p`
    have h0 := tendsto_eLpNorm_sub_of_tendsto h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun n => ?_
    refine eLpNorm_mono_ae (WkpU.aestronglyMeasurable (posPartElem (u n) - posPartElem u₀)) ?_
    filter_upwards [WkpU.coeFn_sub' (posPartElem (u n)) (posPartElem u₀), posPartElem_coe (u n),
      posPartElem_coe u₀] with x h1 h2 h3
    rw [h1, h2, h3, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_sub_max_le_abs _ _ 0
  · intro i
    set Dn : ℕ → (Fin d → ℝ) → ℝ :=
      fun n => (WkpU.weakDeriv (u n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) with hDn
    set D₀ : (Fin d → ℝ) → ℝ :=
      (WkpU.weakDeriv u₀ 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) with hD₀
    set a : ℕ → (Fin d → ℝ) → ℝ :=
      fun n x => if 0 < (u n : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0 with ha
    set a₀ : (Fin d → ℝ) → ℝ :=
      fun x => if 0 < (u₀ : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0 with ha₀
    have hDn_meas : ∀ n, AEStronglyMeasurable (Dn n) (μU d U) :=
      fun n => (WkpU.weakDeriv_memLp (u n) 1 le_rfl (fun _ => i)).aestronglyMeasurable
    have hD₀_mem : MemLp D₀ p (μU d U) := WkpU.weakDeriv_memLp u₀ 1 le_rfl (fun _ => i)
    have ha_meas : ∀ n, AEStronglyMeasurable (a n) (μU d U) :=
      fun n => aestronglyMeasurable_indicator_pos (WkpU.aestronglyMeasurable (u n))
    have ha₀_meas : AEStronglyMeasurable a₀ (μU d U) :=
      aestronglyMeasurable_indicator_pos (WkpU.aestronglyMeasurable u₀)
    -- the two pieces
    set A : ℕ → (Fin d → ℝ) → ℝ := fun n x => a n x * (Dn n x - D₀ x) with hA
    set B : ℕ → (Fin d → ℝ) → ℝ := fun n x => (a n x - a₀ x) * D₀ x with hB
    have hA_meas : ∀ n, AEStronglyMeasurable (A n) (μU d U) :=
      fun n => (ha_meas n).mul ((hDn_meas n).sub hD₀_mem.aestronglyMeasurable)
    have hB_meas : ∀ n, AEStronglyMeasurable (B n) (μU d U) :=
      fun n => ((ha_meas n).sub ha₀_meas).mul hD₀_mem.aestronglyMeasurable
    -- `A n → 0` in `Lᵖ`
    have hAlim : Tendsto (fun n => eLpNorm (A n) p (μU d U)) atTop (𝓝 0) := by
      have h1 := tendsto_eLpNorm_weakDeriv_sub_of_tendsto h i
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
        fun n => ?_
      refine eLpNorm_mono_ae (hA_meas n) (ae_of_all _ fun x => ?_)
      simp only [hA, Real.norm_eq_abs, abs_mul]
      calc |a n x| * |Dn n x - D₀ x| ≤ 1 * |Dn n x - D₀ x| :=
            mul_le_mul_of_nonneg_right (abs_indicator_pos_le_one _) (abs_nonneg _)
        _ = |Dn n x - D₀ x| := one_mul _
    -- `B n → 0` in `Lᵖ` by dominated convergence
    have hBlim : Tendsto (fun n => eLpNorm (B n) p (μU d U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_zero_of_dominated hp0 hpt hB_meas hD₀_mem ?_ ?_
      · intro n
        refine ae_of_all _ fun x => ?_
        simp only [hB, Real.norm_eq_abs, abs_mul]
        calc |a n x - a₀ x| * |D₀ x| ≤ 1 * |D₀ x| :=
              mul_le_mul_of_nonneg_right (abs_indicator_pos_sub_le_one _ _) (abs_nonneg _)
          _ = |D₀ x| := one_mul _
      · filter_upwards [hae, weakDeriv_eq_zero_of_eq_zero_ae u₀ i] with x hx hx0
        rcases lt_trichotomy ((u₀ : (Fin d → ℝ) → ℝ) x) 0 with hneg | hzero | hpos
        · have hev : ∀ᶠ n in atTop, (u n : (Fin d → ℝ) → ℝ) x < 0 :=
            hx.eventually (eventually_lt_nhds hneg)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          simp only [hB, ha, ha₀, if_neg (not_lt.mpr hn.le), if_neg (not_lt.mpr hneg.le),
            sub_self, zero_mul]
        · have hD : D₀ x = 0 := hx0 hzero
          refine tendsto_const_nhds.congr fun n => ?_
          simp only [hB, hD, mul_zero]
        · have hev : ∀ᶠ n in atTop, 0 < (u n : (Fin d → ℝ) → ℝ) x :=
            hx.eventually (eventually_gt_nhds hpos)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          simp only [hB, ha, ha₀, if_pos hn, if_pos hpos, sub_self, zero_mul]
    have hsum := hAlim.add hBlim
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => ?_
    have heq : eLpNorm (WkpU.weakDeriv (posPartElem (u n) - posPartElem u₀) 1 le_rfl
        (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U) = eLpNorm (A n + B n) p (μU d U) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.weakDeriv_sub (posPartElem (u n)) (posPartElem u₀) 1 le_rfl
        (fun _ => i), weakDeriv_posPartElem_ae (u n) i, weakDeriv_posPartElem_ae u₀ i]
        with x h1 h2 h3
      rw [h1, h2, h3]
      simp only [Pi.add_apply, hA, hB, ha, ha₀, hDn, hD₀]
      ring
    rw [heq]
    exact eLpNorm_add_le hp1

/-- **`W^{1,p}`-continuity of the positive part** (`1 ≤ p < ∞`): `uₙ → u` in `W^{1,p}(U)` implies
`uₙ⁺ → u⁺` in `W^{1,p}(U)`.
-/
theorem tendsto_posPartElem [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {u : ℕ → WkpU d 1 p U hU} {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => posPartElem (u n)) atTop (𝓝 (posPartElem u₀)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h' : Tendsto (fun k => u (ns k)) atTop (𝓝 u₀) := h.comp hns
  obtain ⟨ms, hms, hae⟩ := exists_subseq_ae_tendsto h'
  exact ⟨ms, tendsto_posPartElem_of_ae_tendsto hpt (h'.comp hms.tendsto_atTop) hae⟩

/-- The limit of a sequence in `W₀^{1,p}(U)` lies in `W₀^{1,p}(U)`.
-/
theorem mem_WkpU0_of_tendsto [Fact (1 ≤ p)] {v : ℕ → WkpU d 1 p U hU} {v₀ : WkpU d 1 p U hU}
    (hv : ∀ n, v n ∈ WkpU0 d 1 p U hU) (hlim : Tendsto v atTop (𝓝 v₀)) :
    v₀ ∈ WkpU0 d 1 p U hU := by
  have hcl : v₀ ∈ closure (closure (WkpU0.baseSet d 1 p U hU)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall hv)
  rwa [closure_closure] at hcl

/-- **Continuous boundary values.** Let `U` be bounded and `ψ ∈ W^{1,p}(U)` agree a.e. with a
function `ψc` continuous on `closure U` with `ψc ≤ M` on `∂U`. Then `(ψ − M)⁺ ∈ W₀^{1,p}(U)`
(here `c ∈ W^{1,p}(U)` is any element a.e. equal to the constant `M`). Proof: the truncations
`(ψ − M − ε)⁺` vanish outside the compact set `{ψc ≥ M + ε} ⊆ U` and converge to `(ψ − M)⁺` in
`W^{1,p}(U)` as `ε → 0`.
-/
theorem posPartElem_sub_const_mem_WkpU0_of_continuousOn [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hb : Bornology.IsBounded U) (ψ : WkpU d 1 p U hU) {ψc : (Fin d → ℝ) → ℝ}
    (hψc : ContinuousOn ψc (closure U)) (hψ : ⇑ψ =ᵐ[μU d U] ψc) {M : ℝ}
    (hM : ∀ x ∈ frontier U, ψc x ≤ M) (c : WkpU d 1 p U hU)
    (hc : ⇑c =ᵐ[μU d U] fun _ => M) :
    posPartElem (ψ - c) ∈ WkpU0 d 1 p U hU := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hε]; positivity
  set one : WkpU d 1 p U hU := constClassP hU hb p 1 with hone
  have hmemU : ∀ᵐ x ∂(μU d U), x ∈ U := by unfold μU; exact ae_restrict_mem hU.measurableSet
  -- the truncations `(ψ − (M + εₙ))⁺` lie in `W₀^{1,p}(U)`
  have hvmem : ∀ n, posPartElem (ψ - (c + ε n • one)) ∈ WkpU0 d 1 p U hU := by
    intro n
    set K : Set (Fin d → ℝ) := closure U ∩ ψc ⁻¹' Ici (M + ε n) with hK
    have hKc : IsClosed K := hψc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hKcomp : IsCompact K := hb.isCompact_closure.of_isClosed_subset hKc inter_subset_left
    have hKU : K ⊆ U := by
      intro x hx
      by_contra hxU
      have hfr : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hx.1, hxU⟩
      have h1 := hM x hfr
      have h2 : M + ε n ≤ ψc x := hx.2
      linarith [hεpos n]
    refine mem_WkpU0_of_ae_zero_outside_compact hpt _ hKcomp hKU ?_
    filter_upwards [posPartElem_coe (ψ - (c + ε n • one)), WkpU.coeFn_sub' ψ (c + ε n • one),
      WkpU.coeFn_add c (ε n • one), WkpU.coeFn_smul (ε n) one, constClassP_coe hU hb p 1, hψ, hc,
      hmemU] with x h1 h2 h3 h4 h5 h6 h7 hxU hxK
    have h5' : (one : (Fin d → ℝ) → ℝ) x = 1 := h5
    rw [h1, h2, h3, h4, h5', h6, h7]
    have hlt : ψc x < M + ε n := by
      by_contra hcon
      exact hxK ⟨subset_closure hxU, not_lt.mp hcon⟩
    refine max_eq_right ?_
    simp only [smul_eq_mul, mul_one]
    linarith
  -- `ψ − (c + εₙ·1) → ψ − c` in `W^{1,p}(U)`
  have hlim : Tendsto (fun n => ψ - (c + ε n • one)) atTop (𝓝 (ψ - c)) := by
    have h1 : Tendsto (fun n => ε n • one) atTop (𝓝 ((0 : ℝ) • one)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const one
    rw [zero_smul] at h1
    have h2 := (tendsto_const_nhds (x := c)).add h1
    rw [add_zero] at h2
    exact (tendsto_const_nhds (x := ψ)).sub h2
  exact mem_WkpU0_of_tendsto hvmem (tendsto_posPartElem hpt hlim)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothBoundaryVanishingH1U0.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- `max a 0 - max (-a) 0` equals `a`. -/
theorem max_zero_sub_max_neg_zero (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- [tbnode: ref:e0d2545d270a17aba66c786a] **Zero boundary values give zero trace**: `ψ ∈ W^{1,p}(U)` with a representative continuous on
`closure U` vanishing on `∂U` lies in `W₀^{1,p}(U)` (`U` bounded, `p < ∞`).
-/
theorem mem_WkpU0_of_continuousOn_closure_of_frontier_eq_zero [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hb : IsBounded U) (ψ : WkpU d 1 p U hU) {ψc : (Fin d → ℝ) → ℝ}
    (hψc : ContinuousOn ψc (closure U)) (hψ : ⇑ψ =ᵐ[μU d U] ψc)
    (h0 : ∀ x ∈ frontier U, ψc x = 0) : ψ ∈ WkpU0 d 1 p U hU := by
  have hc : ⇑(0 : WkpU d 1 p U hU) =ᵐ[μU d U] fun _ => (0 : ℝ) :=
    AEEqFun.coeFn_zero (α := Fin d → ℝ) (β := ℝ) (μ := μU d U)
  have hpos : posPartElem (ψ - 0) ∈ WkpU0 d 1 p U hU :=
    posPartElem_sub_const_mem_WkpU0_of_continuousOn hpt hb ψ hψc hψ (M := 0)
      (fun x hx => (h0 x hx).le) 0 hc
  have hψneg : ⇑(-ψ) =ᵐ[μU d U] fun x => -ψc x := by
    filter_upwards [AEEqFun.coeFn_neg (ψ : (Fin d → ℝ) →ₘ[μU d U] ℝ), hψ] with x h1 h2
    rw [Pi.neg_apply] at h1
    rw [← h2]
    exact h1
  have hneg : posPartElem (-ψ - 0) ∈ WkpU0 d 1 p U hU :=
    posPartElem_sub_const_mem_WkpU0_of_continuousOn hpt hb (-ψ) hψc.neg hψneg (M := 0)
      (fun x hx => by simp [h0 x hx]) 0 hc
  have heq : ψ = posPartElem (ψ - 0) - posPartElem (-ψ - 0) := by
    apply WkpU.ext_ae
    rw [sub_zero, sub_zero]
    filter_upwards [AEEqFun.coeFn_sub ((posPartElem ψ : WkpU d 1 p U hU) : (Fin d → ℝ) →ₘ[μU d U] ℝ)
      ((posPartElem (-ψ) : WkpU d 1 p U hU) : (Fin d → ℝ) →ₘ[μU d U] ℝ),
      posPartElem_coe ψ, posPartElem_coe (-ψ), hψneg, hψ] with x e1 e2 e3 e4 e5
    have e1' : (⇑(posPartElem ψ - posPartElem (-ψ)) : (Fin d → ℝ) → ℝ) x
        = ⇑(posPartElem ψ) x - ⇑(posPartElem (-ψ)) x := e1
    rw [e1', e2, e3, e4, e5, max_zero_sub_max_neg_zero]
  rw [heq]
  exact Submodule.sub_mem _ hpos hneg

namespace DomainEN
variable {m : ℕ} {Ω : Set (EN m)}

end DomainEN
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletEigenfunctionSpanBounds.lean`
open MeasureTheory Set Filter Topology Bornology InnerProductSpace
open scoped InnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Sobolev.C1Domain
variable {m : ℕ} {Ω : Set (EN m)}
end Sobolev.C1Domain
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
/-- If `g` is of differentiability order `n` on `closure Ω`, then `g ∘ (toPi m).symm` is of
differentiability order `n` on `closure (toPi m '' Ω)`. -/
theorem contDiffOn_comp_toPi_symm_closure {n : WithTop ℕ∞} {g : EN m → ℝ}
    (hg : ContDiffOn ℝ n g (closure Ω)) :
    ContDiffOn ℝ n (g ∘ (toPi m).symm) (closure (toPi m '' Ω)) := by
  rw [closure_image_toPi]
  exact contDiffOn_comp_toPi_symm hg

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) {n : ℕ} {g : EN m → ℝ}
  (hg : ContDiffOn ℝ n g (closure Ω))
/-- **The `Hⁿ(Ω)` element of `g ∈ Cⁿ(Ω̄)`**, in the coordinates `toPi m '' Ω`.
-/
noncomputable def enElem : HkU (dN m) n (toPi m '' Ω) (isOpen_image_toPi hΩ) :=
  closureElem (isOpen_image_toPi hΩ) (isBounded_image_toPi hb) (contDiffOn_comp_toPi_symm_closure hg)

end Sobolev.DomainEN
namespace Elliptic
open Sobolev Sobolev.DomainEN
variable {m : ℕ} {U : Set (EN m)} {lam : ℕ → ℝ} {φ : ℕ → EN m → ℝ}
  {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))}
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`
noncomputable section
namespace GeneralizedDivergenceStandalone
section
variable (m : ℕ)
variable {m}
variable (f : EM m → ℝ) (U : Set (EM m))
/-- The graph map `Φ(z) = (z, f z)` sending a base point to the point of
the hypersurface above it.
-/
def graphMap (z : EM m) : EN m := WithLp.toLp 2 (z, f z)

/-- The graph `Γ_f` of `f` over a set `s ⊆ ℝᵐ` — the hypersurface whose
`m`-dimensional measure the main theorem computes.
-/
def graph (s : Set (EM m)) : Set (EN m) := graphMap f '' s

variable {f U}
end
section
open MeasureTheory Measure Module Matrix
open scoped RealInnerProductSpace
variable {m : ℕ} (p : EM m) (c : ℝ)
/-- The linear part as a bundled linear map `ℝᵐ →ₗ ℝᵐ⁺¹`.
-/
def affGraphLinₗ : EM m →ₗ[ℝ] EN m :=
  (WithLp.linearEquiv 2 ℝ (EM m × ℝ)).symm.toLinearMap.comp
    (LinearMap.prod LinearMap.id (innerSL ℝ p).toLinearMap)

end
section
open MeasureTheory Measure
open scoped ENNReal NNReal
variable {m : ℕ} (f : EM m → ℝ)
variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}
end
section
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal
variable {m : ℕ}
section Dyadic
variable {U : Set (EM m)} {σ : ℝ}
end Dyadic
end
section
open MeasureTheory Measure Set
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
/-- `horiz (WithLp.toLp 2 (z, a))` equals `z`. -/
@[simp] lemma horiz_toLp (z : (EM m)) (a : ℝ) : horiz (WithLp.toLp 2 (z, a)) = z := rfl

/-- `vert (WithLp.toLp 2 (z, a))` equals `a`. -/
@[simp] lemma vert_toLp (z : (EM m)) (a : ℝ) : vert (WithLp.toLp 2 (z, a)) = a := rfl

/-- `horiz (graphMap g z)` equals `z`. -/
@[simp] lemma horiz_graphMap (g : (EM m) → ℝ) (z : (EM m)) : horiz (graphMap g z) = z := rfl

/-- `vert (graphMap g z)` equals `g z`. -/
@[simp] lemma vert_graphMap (g : (EM m) → ℝ) (z : (EM m)) : vert (graphMap g z) = g z := rfl

/-- `horiz` preserves addition. -/
@[simp] lemma horiz_add (x y : (EN m)) : horiz (x + y) = horiz x + horiz y := rfl

/-- `vert` preserves addition. -/
@[simp] lemma vert_add (x y : (EN m)) : vert (x + y) = vert x + vert y := rfl

/-- `horiz` preserves subtraction. -/
@[simp] lemma horiz_sub (x y : (EN m)) : horiz (x - y) = horiz x - horiz y := rfl

/-- `vert` preserves subtraction. -/
@[simp] lemma vert_sub (x y : (EN m)) : vert (x - y) = vert x - vert y := rfl

/-- `horiz` preserves scalar multiplication. -/
@[simp] lemma horiz_smul (t : ℝ) (x : (EN m)) : horiz (t • x) = t • horiz x := rfl

/-- `vert (t • x)` equals `t * vert x`. -/
@[simp] lemma vert_smul (t : ℝ) (x : (EN m)) : vert (t • x) = t * vert x := rfl

/-- `horiz` commutes with negation. -/
@[simp] lemma horiz_neg (x : (EN m)) : horiz (-x) = -horiz x := rfl

/-- `vert` commutes with negation. -/
@[simp] lemma vert_neg (x : (EN m)) : vert (-x) = -vert x := rfl

/-- `(horiz : EN m → EM m)` is continuous. -/
lemma continuous_horiz : Continuous (horiz : EN m → EM m) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)

/-- `(vert : EN m → ℝ)` is continuous. -/
lemma continuous_vert : Continuous (vert : EN m → ℝ) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)

/-- The strict subgraph `Σ_g = {x : xₙ < g x'}` — the region strictly
below the graph of `g`.
-/
def subgraphSet (g : (EM m) → ℝ) : Set (EN m) := {x | vert x < g (horiz x)}

/-- If `g` is continuous, then `cylinder g r ht` is open. -/
lemma isOpen_cylinder {g : (EM m) → ℝ} (hg : Continuous g) (r ht : ℝ) :
    IsOpen (cylinder g r ht) := by
  have h1 : IsOpen {x : (EN m) | ‖horiz x‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_horiz) continuous_const
  have h2 : IsOpen {x : (EN m) | |vert x - g (horiz x)| < ht} :=
    isOpen_lt (continuous_vert.sub (hg.comp continuous_horiz)).abs continuous_const
  exact h1.inter h2

/-- If `0 < ht` and `z ∈ Metric.ball (0 : (EM m)) r`, then `graphMap g z` belongs to `cylinder g r
ht`. -/
lemma graphMap_mem_cylinder {g : (EM m) → ℝ} {r ht : ℝ} (hht : 0 < ht) {z : (EM m)}
    (hz : z ∈ Metric.ball (0 : (EM m)) r) :
    graphMap g z ∈ cylinder g r ht := by
  refine ⟨by simpa [mem_ball_zero_iff] using hz, by simpa using hht⟩

/-- The graph piece inside a cylinder is the graph over the disk:
`{x ∈ cylinder : xₙ = g x'} = Φ_g '' B(0, r)` (for `0 < ht`).
-/
lemma cylinder_inter_graph {g : (EM m) → ℝ} {r ht : ℝ} (hht : 0 < ht) :
    cylinder g r ht ∩ {x | vert x = g (horiz x)}
      = graph g (Metric.ball (0 : (EM m)) r) := by
  ext x
  constructor
  · rintro ⟨⟨hr, -⟩, hx⟩
    refine ⟨horiz x, by simpa [mem_ball_zero_iff] using hr, ?_⟩
    show WithLp.toLp 2 (horiz x, g (horiz x)) = x
    rw [← hx]
    exact toLp_horiz_vert x
  · rintro ⟨z, hz, rfl⟩
    exact ⟨graphMap_mem_cylinder hht hz, by simp⟩

variable {Ω : Set (EN m)}
namespace CylinderChart
/-- The open upper region of a chart's cylinder is disjoint from the
closure of `Ω` (strengthens `mem_outside` from `Ω` to `Ω̄`, which is
what the frontier computation and the ray lemmas need).
-/
lemma image_upper_disjoint_closure (c : CylinderChart Ω) :
    Disjoint (c.T '' (cylinder c.g c.r c.ht ∩ {x | c.g (horiz x) < vert x}))
      (closure Ω) := by
  set W := cylinder c.g c.r c.ht ∩ {x : (EN m) | c.g (horiz x) < vert x} with hW
  have hWopen : IsOpen W :=
    (isOpen_cylinder c.hg.continuous _ _).inter
      (isOpen_lt (c.hg.continuous.comp continuous_horiz) continuous_vert)
  have hTW : IsOpen (c.T '' W) := c.T.toHomeomorph.isOpen_image.mpr hWopen
  have hsub : Ω ⊆ (c.T '' W)ᶜ := by
    intro w hw
    rintro ⟨y, ⟨hyc, hyg⟩, rfl⟩
    exact c.mem_outside y hyc hyg hw
  have hcl : closure Ω ⊆ (c.T '' W)ᶜ :=
    closure_minimal hsub hTW.isClosed_compl
  exact Set.disjoint_left.mpr fun x hx hx' => hcl hx' hx

/-- Inside the chart, the boundary is exactly the (moved) graph over the
disk: `∂Ω ∩ c.U = T '' (Φ_g '' B(0, r))`.  The paper states only the
`⟸` implications; `⟹` follows because the three cases partition the
cylinder while `Ω`, `∂Ω`, exterior partition space (`Ω` open).
-/
lemma frontier_inter_U (hΩ : IsOpen Ω) (c : CylinderChart Ω) :
    frontier Ω ∩ c.U = c.T '' graph c.g (Metric.ball (0 : (EM m)) c.r) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxf, y, hy, rfl⟩
    rcases lt_trichotomy (vert y) (c.g (horiz y)) with h | h | h
    · exact absurd (c.mem_inside y hy h) (hΩ.frontier_eq ▸ hxf).2
    · rw [← cylinder_inter_graph c.hht]
      exact ⟨y, ⟨hy, h⟩, rfl⟩
    · exact absurd (frontier_subset_closure hxf)
        (Set.disjoint_left.mp c.image_upper_disjoint_closure ⟨y, ⟨hy, h⟩, rfl⟩)
  · rintro x ⟨y, hy, rfl⟩
    rw [← cylinder_inter_graph c.hht] at hy
    exact ⟨c.mem_frontier y hy.1 hy.2, Set.mem_image_of_mem _ hy.1⟩

/-- Inside the chart, `Ω` is exactly the (moved) strict subgraph part of
the cylinder: `Ω ∩ c.U = T '' (Σ_g ∩ cylinder)`.
-/
lemma inter_U (hΩ : IsOpen Ω) (c : CylinderChart Ω) :
    Ω ∩ c.U = c.T '' (subgraphSet c.g ∩ cylinder c.g c.r c.ht) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxΩ, y, hy, rfl⟩
    refine ⟨y, ⟨?_, hy⟩, rfl⟩
    rcases lt_trichotomy (vert y) (c.g (horiz y)) with h | h | h
    · exact h
    · exact absurd hxΩ (hΩ.frontier_eq ▸ c.mem_frontier y hy h).2
    · exact absurd hxΩ (c.mem_outside y hy h)
  · rintro x ⟨y, ⟨hlt, hy⟩, rfl⟩
    exact ⟨c.mem_inside y hy hlt, Set.mem_image_of_mem _ hy⟩

end CylinderChart
section NormalTheory
variable (c : CylinderChart Ω) {z : (EM m)}
end NormalTheory
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
end Generic
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
/-- The affine decomposition `T x = T₀ x + T 0` of a rigid motion.
-/
lemma rigid_decomp (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) (x : (EN m)) :
    T x = T.linearIsometryEquiv x + T 0 := by
  simpa [add_comm] using T.map_vadd 0 x

/-- Rigid motions preserve Lebesgue measure: the linear part by
`LinearIsometryEquiv.measurePreserving`, the translation part by
right-invariance of Haar measure.
-/
theorem measurePreserving_rigidMotion (T : (EN m) ≃ᵃⁱ[ℝ] (EN m)) :
    MeasurePreserving T volume volume := by
  have hdec : (T : (EN m) → (EN m)) = fun x => T.linearIsometryEquiv x + T 0 :=
    funext fun x => rigid_decomp T x
  rw [hdec]
  exact (measurePreserving_add_right volume (T 0)).comp
    T.linearIsometryEquiv.measurePreserving

end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
variable {Ω : Set (EN m)}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
variable {Ω : Set (EN m)}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ} {Ω : Set (EN m)}
variable {ν : EN m → EN m}
end
end GeneralizedDivergenceStandalone
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+}
/-- On the whole space the restricted measure `μU d univ` is Lebesgue measure.
-/
theorem μU_univ (d : ℕ+) : μU d univ = volume := Measure.restrict_univ

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- A continuous function is in `L²(U)` when `U` is bounded.
-/
theorem contClass_memLp (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    MemLp ((contClass (U := U) hφ : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) 2 (μU d U) := by
  haveI : IsFiniteMeasure (μU d U) := ⟨measure_lt_top_of_isBounded hb⟩
  refine (memLp_congr_ae (contClass_coe hφ)).mpr ?_
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable M ?_
  exact ae_mono (Measure.restrict_mono subset_closure le_rfl)
    ((ae_restrict_iff' hb.isCompact_closure.isClosed.measurableSet).mpr
      (ae_of_all _ (fun x hx => hM x hx)))

/-- The `C¹` function `φ` as an element of `H¹(U)` (`U` bounded open).
-/
noncomputable def smoothClass (hU : IsOpen U) (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : WkpU d 1 2 U hU :=
  ⟨contClass (U := U) hφ.continuous, by
    refine ⟨contClass_memLp hb hφ.continuous, ?_⟩
    rintro ⟨nv, hpos⟩ hn s
    have h1 : nv = 1 := by
      have h2 : nv ≤ 1 := hn
      omega
    subst h1
    refine ⟨⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s (contClass (U := U) hφ.continuous)
      ⟨contClass (U := U) (continuous_derivAlong hφ s), isWeakMultiDerivU_contClass hU hφ s⟩
      (contClass (U := U) (continuous_derivAlong hφ s)) (isWeakMultiDerivU_contClass hU hφ s)
    exact (memLp_congr_ae huniq).mpr (contClass_memLp hb (continuous_derivAlong hφ s))⟩

/-- Assume `U` is open, `U` is bounded, and `φ` is continuously differentiable. Then the
underlying function of `smoothClass hU hb hφ` agrees with `φ` almost everywhere with respect to
`μU d U`. -/
theorem smoothClass_coe (hU : IsOpen U) (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : ⇑(smoothClass hU hb hφ) =ᵐ[μU d U] φ :=
  contClass_coe hφ.continuous

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothClassNorms.lean`
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `‖toLp φ‖² = ∫ φ²`.
-/
theorem norm_toLp_sq_eq_integral (φ : (Fin d → ℝ) → ℝ) (hφ : MemLp φ 2 (μU d U)) :
    ‖hφ.toLp φ‖ ^ 2 = ∫ x, φ x * φ x ∂(μU d U) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx]

/-- [tbnode: ref:3061d642f2e88e0920cdf1b9] **`H¹` norm split on `W^{1,2}(U)`**:
`‖u‖² = ‖u‖²_{L²} + Σₛ ‖∂ₛu‖²_{L²}` (first-order multi-indices `s : Fin 1 → Fin d`).
Reference: `Sobolev.WkpU_H1_norm_sq_split` (`PDE/FunctionSpaces/SobolevSpace/SmoothClassNorms.lean`,
lines 29–40). -/
theorem WkpU_H1_norm_sq_split (u : WkpU d 1 2 U hU) :
    ‖u‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2
      + ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u (1 : ℕ+) le_rfl s‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = HkU.innerFormula u u := by
    have h := HkU.innerFormula_norm_sq u
    rwa [RCLike.re_to_real] at h
  rw [hnorm]
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  congr 1
  · exact (norm_toLp_sq_eq_integral _ (WkpU.memLp u)).symm
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    exact (norm_toLp_sq_eq_integral _ (WkpU.weakDeriv_memLp u (1 : ℕ+) le_rfl s)).symm

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`
noncomputable section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
/-- **`H¹(Ω)` for `Ω ⊆ ℝⁿ = EN m`**: the Hilbert Sobolev space `HkU (m+1) 1` of the coordinate
image `toPi m '' Ω ⊆ Fin (m+1) → ℝ`.
-/
noncomputable abbrev H1 (Ω : Set (EN m)) (hΩ : IsOpen Ω) : Type :=
  HkU (dN m) 1 (toPi m '' Ω) (isOpen_image_toPi hΩ)

/-- The underlying measure of `H1 Ω hΩ`: Lebesgue measure restricted to `toPi m '' Ω`.
-/
abbrev μΩ (Ω : Set (EN m)) : Measure (RN m) := μU (dN m) (toPi m '' Ω)

/-- Two elements of `H1 Ω hΩ` with a.e. equal underlying functions are equal.
-/
theorem H1.ext_ae {hΩ : IsOpen Ω} {f g : H1 Ω hΩ}
    (h : (⇑f : RN m → ℝ) =ᵐ[μΩ Ω] ⇑g) : f = g :=
  Subtype.ext (Subtype.ext (AEEqFun.ext h))

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)
/-- The `H¹(Ω)` element of a globally `C¹` function `u : ℝⁿ → ℝ`.
-/
def c1Class {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) : H1 Ω hΩ :=
  Sobolev.smoothClass (isOpen_image_toPi hΩ) (isBounded_image_toPi hb) (contDiff_comp_toPi_symm hu)

/-- If `u` is continuously differentiable, then `(⇑(c1Class hΩ hb hu) : RN m → ℝ)` agrees with `u
∘ (toPi m).symm` almost everywhere with respect to `μΩ Ω`. -/
theorem c1Class_coe {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    (⇑(c1Class hΩ hb hu) : RN m → ℝ) =ᵐ[μΩ Ω] u ∘ (toPi m).symm :=
  Sobolev.smoothClass_coe _ _ _

end Sobolev.DomainEN
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/HarmonicAnalysis/FourierL2Integrable.lean`
open MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace FourierL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(-(innerₗ V)).flip` equals `-(innerₗ V)`. -/
lemma neg_innerₗ_flip : (-(innerₗ V)).flip = -(innerₗ V) := by
  ext v w
  simp [real_inner_comm]

/-- `𝓕⁻ f w` is the vector Fourier integral with the bilinear form `-⟪·,·⟫`.
-/
lemma fourierInv_eq_vectorFourier (f : V → ℂ) (w : V) :
    𝓕⁻ f w = VectorFourier.fourierIntegral 𝐞 volume (-(innerₗ V)) f w := rfl

/-- Fubini for the inverse Fourier integral: `∫ (𝓕⁻φ) F = ∫ φ (𝓕⁻F)` for integrable `φ, F`.
-/
theorem integral_fourierInv_mul_eq {φ F : V → ℂ} (hφ : Integrable φ) (hF : Integrable F) :
    ∫ x, 𝓕⁻ φ x * F x = ∫ ξ, φ ξ * 𝓕⁻ F ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume)
    (ν := volume) (L := -(innerₗ V)) Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop)
    hφ hF
  rw [neg_innerₗ_flip] at h
  simpa only [smul_eq_mul, fourierInv_eq_vectorFourier] using h

/-- [tbnode: ref:7b722825f902b1ede0992fc7] The inverse Fourier integral of an integrable function is continuous.
-/
theorem continuous_fourierInv_of_integrable {F : V → ℂ} (hF : Integrable F) :
    Continuous (𝓕⁻ F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) hF

/-- Two locally integrable functions with the same integrals against all complex Schwartz
functions agree a.e.
-/
theorem ae_eq_of_integral_schwartz_mul_eq {f g : V → ℂ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (h : ∀ φ : 𝓢(V, ℂ), ∫ x, φ x * f x = ∫ x, φ x * g x) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg fun ψ hψ hψs => ?_
  have hψC : HasCompactSupport (fun x => (ψ x : ℂ)) :=
    hψs.comp_left (map_zero Complex.ofRealCLM)
  have hψD : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have := h (hψC.toSchwartzMap hψD)
  simp only [Complex.real_smul]
  exact this

/-- **The `L²` inverse Fourier transform of an integrable `L²` function is the Fourier
integral**, almost everywhere.
-/
theorem coeFn_fourierInv_ae_eq (F : Lp ℂ 2 (volume : Measure V)) (hF : Integrable (F : V → ℂ)) :
    ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕⁻ (F : V → ℂ) := by
  refine ae_eq_of_integral_schwartz_mul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourierInv_of_integrable hF).locallyIntegrable fun φ => ?_
  have h1 : ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) φ =
      ∫ x, φ x • ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ φ
  have h2 : ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) = 𝓕⁻ (F : 𝓢'(V, ℂ)) :=
    (Lp.fourierInv_toTemperedDistribution_eq F).symm
  have h3 : (𝓕⁻ (F : 𝓢'(V, ℂ))) φ = (F : 𝓢'(V, ℂ)) (𝓕⁻ φ) := rfl
  have h4 : (F : 𝓢'(V, ℂ)) (𝓕⁻ φ) = ∫ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x • (F : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  simp only [smul_eq_mul] at h1 h4
  rw [← h1, h2, h3, h4, fourierInv_coe]
  exact integral_fourierInv_mul_eq φ.integrable hF

end FourierL2
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SchwartzHsNorm.lean`
open MeasureTheory ENNReal SchwartzMap
namespace SchwartzHs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The Japanese-bracket weight `(1 + |ξ|²)ˢ`, as an extended nonnegative real.
-/
noncomputable def weight (s : ℝ) (ξ : V) : ℝ≥0∞ := ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ s

end SchwartzHs
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/FourierSobolevL2.lean`
open MeasureTheory ENNReal FourierTransform Filter Topology SchwartzMap
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace FourierSobolevL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The `L²` Fourier transform of `f ∈ L²(V)`, as a function `V → ℂ`.
-/
abbrev fourierFn (f : Lp ℂ 2 (volume : Measure V)) : V → ℂ :=
  (𝓕 f : Lp ℂ 2 (volume : Measure V))

/-- `‖f‖²_{Hˢ} = ∫ (1 + |ξ|²)ˢ |𝓕f(ξ)|² dξ` for `f ∈ L²(V)`.
-/
def hsENormSq (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ℝ≥0∞ :=
  ∫⁻ ξ, SchwartzHs.weight s ξ * ‖fourierFn f ξ‖ₑ ^ (2 : ℝ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `(fun ξ : V => SchwartzHs.weight s ξ)` is measurable. -/
theorem measurable_weight [OpensMeasurableSpace V] (s : ℝ) :
    Measurable (fun ξ : V => SchwartzHs.weight s ξ) := by
  unfold SchwartzHs.weight
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const s

/-- `∫ (1 + |ξ|²)^{−s} dξ < ∞` for `s > n/2`.
-/
theorem lintegral_weight_neg_lt_top {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s) :
    ∫⁻ ξ : V, SchwartzHs.weight (-s) ξ < ⊤ := by
  have hint := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) hs
  have heq : (fun ξ : V => SchwartzHs.weight (-s) ξ) =
      fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-(2 * s) / 2)) := by
    funext ξ
    unfold SchwartzHs.weight
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), show -(2 * s) / 2 = -s by ring]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ => by positivity)]
  exact ENNReal.ofReal_lt_top

/-- The exponent two is its own Hölder conjugate. -/
lemma two_holderConjugate_two : (2 : ℝ).HolderConjugate 2 := by
  rw [Real.holderConjugate_iff]
  norm_num

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖ξ‖^k ≤ (1 + ‖ξ‖²)^{k/2}` in `ℝ≥0∞`.
-/
theorem enorm_pow_le_weight (k : ℕ) (ξ : V) :
    ‖ξ‖ₑ ^ (k : ℝ) ≤ SchwartzHs.weight ((k : ℝ) / 2) ξ := by
  have h1 : ‖ξ‖ₑ ≤ SchwartzHs.weight (1 / 2 : ℝ) ξ := by
    unfold SchwartzHs.weight
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith))
  calc ‖ξ‖ₑ ^ (k : ℝ) ≤ SchwartzHs.weight (1 / 2 : ℝ) ξ ^ (k : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = SchwartzHs.weight ((k : ℝ) / 2) ξ := by
        unfold SchwartzHs.weight
        rw [← ENNReal.rpow_mul]
        congr 1
        ring

end FourierSobolevL2
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`
open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate
noncomputable section
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section EuclideanSpace
variable {d : ℕ}
end EuclideanSpace
section Unitary
variable {d : ℕ}
end Unitary
section Gaussian
variable {d : ℕ}
end Gaussian
section Plancherel
end Plancherel
section Symmetries
end Symmetries
section Heisenberg
variable {d : ℕ}
end Heisenberg
section Laplacian
open scoped Laplacian
variable [CompleteSpace E]

end Laplacian
section IntervalIndicator
end IntervalIndicator
end FourierSchwartz
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/EllipticRegularityFourier.lean`
open MeasureTheory ENNReal
noncomputable section
namespace FourierSobolevL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Japanese-bracket weight as an `ofReal`: `weight s ξ = ofReal ((1 + |ξ|²)^s)`.
-/
theorem weight_eq_ofReal (s : ℝ) (ξ : V) :
    SchwartzHs.weight s ξ = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
  unfold SchwartzHs.weight
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]

end FourierSobolevL2
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakLaplacianFourier.lean`
open MeasureTheory FourierTransform Real SchwartzMap
open scoped ENNReal Laplacian
noncomputable section
namespace FourierSobolevL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSobolevL2
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivativeProductRule.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:d984f0c7ace17dfb7b59f1ef] The product of a continuous function with an `L¹_loc(U)`
element, as an `L¹_loc(U)` element; its defining equation is `contMul_coe`.
-/
noncomputable def contMul {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (f : Lp_locU d 1 U) :
    Lp_locU d 1 U :=
  ⟨AEEqFun.mk (fun x => φ x * (f : (Fin d → ℝ) → ℝ) x)
      (hφ.aestronglyMeasurable.mul (f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable),
   fun C hC hCU => by
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr ?_
    haveI : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC.measure_lt_top⟩
    have hfC : Integrable (fun x => (f : (Fin d → ℝ) → ℝ) x) (volume.restrict C) :=
      (f.2 C hC hCU).integrable (hq1 := le_rfl)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
    rw [memLp_one_iff_integrable]
    exact Integrable.bdd_mul hfC hφ.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hC.measurableSet).mpr (ae_of_all _ fun x hx => hM x hx))⟩

/-- If `φ` is continuous, then `((contMul (U := U) hφ f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ)
→ ℝ)` agrees with `fun x => φ x * (f : (Fin d → ℝ) → ℝ) x` almost everywhere with respect to `μU d
U`. -/
theorem contMul_coe {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (f : Lp_locU d 1 U) :
    ((contMul (U := U) hφ f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => φ x * (f : (Fin d → ℝ) → ℝ) x :=
  AEEqFun.coeFn_mk _ _

/-- The partial derivative `D_iφ = x ↦ Dφ(x) eᵢ` of a `C^∞` function is continuous.
-/
theorem continuous_partial {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- `φψ ∈ C_c^∞(U)` for `φ ∈ C^∞` and `ψ ∈ C_c^∞(U)`.
-/
theorem smooth_mul_mem_Cc_inftyU {φ ψ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ψ ∈ Cc_inftyU d U) : (fun x => φ x * ψ x) ∈ Cc_inftyU d U :=
  ⟨hψ.1.mul_left,
   tsupport_mul_subset_right.trans hψ.2.1,
   hφ.mul hψ.2.2⟩

/-- [tbnode: ref:1db0c663d22c4282cfdc66f3] **Product rule**: if `g = D_i f` weakly on `U` and `φ ∈ C^∞(ℝᵈ)`, then
`D_i(φ f) = φ g + f D_i φ` weakly on `U`.
-/
theorem isWeakMultiDerivU_smooth_mul (hU : IsOpen U) {f g : Lp_locU d 1 U} (i : Fin d)
    (hfg : IsWeakMultiDerivU U (fun _ : Fin 1 => i) f g) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => i) (contMul (U := U) hφ.continuous f)
      (contMul (U := U) hφ.continuous g +
        contMul (U := U) (continuous_partial hφ i) f) := by
  rw [isWeakMultiDerivU_fin_one_iff] at hfg ⊢
  intro ψ hψ
  -- Local integrability
  have fint := LplocLocallyIntegU d 1 le_rfl U hU f.2
  have gint := LplocLocallyIntegU d 1 le_rfl U hU g.2
  -- Differentiability
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.2.2.differentiable (by simp)
  -- Diψ ∈ Cc_inftyU
  have hDiψ_mem : (fun x => fderiv ℝ ψ x (Pi.single i 1)) ∈ Cc_inftyU d U := by
    have := FderivCcinfty (fun _ : Fin 1 => i) hψ
    rwa [show (fun x => (iteratedFDeriv ℝ 1 ψ x) (unitSeq (fun _ : Fin 1 => i))) =
        (fun x => fderiv ℝ ψ x (Pi.single i 1)) from by
      ext x; simp [iteratedFDeriv_one_apply, unitSeq]] at this
  -- Product rule for fderiv
  have prod_rule : ∀ x, fderiv ℝ (fun x => φ x * ψ x) x (Pi.single i 1) =
      fderiv ℝ φ x (Pi.single i 1) * ψ x + φ x * fderiv ℝ ψ x (Pi.single i 1) := by
    intro x; change (fderiv ℝ (φ * ψ) x) (Pi.single i 1) = _
    rw [fderiv_mul (hφd x) (hψd x)]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  -- φψ ∈ Cc_inftyU and key equation from hfg
  have hφψ := smooth_mul_mem_Cc_inftyU hφ hψ
  have key := hfg _ hφψ
  simp_rw [prod_rule] at key
  -- Integrabilities (w.r.t. volume, restricted to U)
  have i1 : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1) * ψ x *
      (f : (Fin d → ℝ) → ℝ) x) (volume.restrict U) :=
    (IntMulLocalintComp U fint hψ.1.mul_left (tsupport_mul_subset_right.trans hψ.2.1)
      ((continuous_partial hφ i).mul hψ.2.2.continuous)).mono_measure Measure.restrict_le_self
  have i2 : Integrable (fun x => φ x * fderiv ℝ ψ x (Pi.single i 1) *
      (f : (Fin d → ℝ) → ℝ) x) (volume.restrict U) :=
    (IntMulLocalintComp U fint hDiψ_mem.1.mul_left
      (tsupport_mul_subset_right.trans hDiψ_mem.2.1)
      (hφ.continuous.mul hDiψ_mem.2.2.continuous)).mono_measure Measure.restrict_le_self
  have i3 : Integrable (fun x => φ x * ψ x *
      (g : (Fin d → ℝ) → ℝ) x) (volume.restrict U) :=
    (IntMulLocalintComp U gint hφψ.1 hφψ.2.1 hφψ.2.2.continuous).mono_measure
      Measure.restrict_le_self
  -- Split key into separate integrals
  have key2 : (∫ x in U, fderiv ℝ φ x (Pi.single i 1) * ψ x * (f : (Fin d → ℝ) → ℝ) x) +
      (∫ x in U, φ x * fderiv ℝ ψ x (Pi.single i 1) * (f : (Fin d → ℝ) → ℝ) x) =
      -(∫ x in U, φ x * ψ x * (g : (Fin d → ℝ) → ℝ) x) := by
    rw [← integral_add i1 i2]
    trans ∫ x in U, (f : (Fin d → ℝ) → ℝ) x *
        (fderiv ℝ φ x (Pi.single i 1) * ψ x +
         φ x * fderiv ℝ ψ x (Pi.single i 1))
    · congr 1; ext x; ring
    trans -(∫ x in U, (g : (Fin d → ℝ) → ℝ) x * (φ x * ψ x))
    · exact key
    · congr 2; ext x; ring
  -- Convert LHS of goal using contMul_coe
  have lhs_eq : ∫ x in U, (contMul hφ.continuous f : (Fin d → ℝ) → ℝ) x *
        fderiv ℝ ψ x (Pi.single i 1) =
      ∫ x in U, φ x * fderiv ℝ ψ x (Pi.single i 1) * (f : (Fin d → ℝ) → ℝ) x := by
    apply integral_congr_ae
    filter_upwards [contMul_coe hφ.continuous f] with x hx
    rw [hx]; ring
  -- Convert RHS of goal using ae-equalities for the sum
  have rhs_eq : -(∫ x in U, ((contMul hφ.continuous g +
        contMul (continuous_partial hφ i) f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x * ψ x) =
      -((∫ x in U, φ x * ψ x * (g : (Fin d → ℝ) → ℝ) x) +
        (∫ x in U, fderiv ℝ φ x (Pi.single i 1) * ψ x * (f : (Fin d → ℝ) → ℝ) x)) := by
    congr 1
    rw [← integral_add i3 i1]
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_add (contMul hφ.continuous g).1
        (contMul (continuous_partial hφ i) f).1,
      contMul_coe hφ.continuous g,
      contMul_coe (continuous_partial hφ i) f] with x hadd hcg hcf
    change ((contMul hφ.continuous g).1 +
        (contMul (continuous_partial hφ i) f).1 :
        (Fin d → ℝ) →ₘ[μU d U] ℝ) x * ψ x = _
    simp only [hadd, Pi.add_apply, hcg, hcf]; ring
  rw [lhs_eq, rhs_eq]; linarith [key2]

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`
open MeasureTheory
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:cc3399efe8a79c862ce581e9] A bounded continuous multiplier preserves `Lᵖ(U)`.
-/
theorem memLp_contMul_of_bounded {p : ℝ≥0∞} {c f : (Fin d → ℝ) → ℝ}
    (hc : AEStronglyMeasurable c (μU d U)) {C : ℝ} (hC : ∀ x, |c x| ≤ C)
    (hf : MemLp f p (μU d U)) : MemLp (fun x => c x * f x) p (μU d U) := by
  refine MemLp.mono' (hf.norm.const_mul C) (hc.mul hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

/-- A continuous compactly supported function is bounded.
-/
theorem exists_abs_le_of_hasCompactSupport {c : (Fin d → ℝ) → ℝ} (hc : Continuous c)
    (hcc : HasCompactSupport c) : ∃ C : ℝ, ∀ x, |c x| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hcc.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C₀ 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport c
  · exact le_trans (hC₀ x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

/-- The product `ζ · u` of a test function `ζ ∈ C_c^∞(U)` with an `L¹_loc(U)` class.
-/
noncomputable def smoothMulClass {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  contMul (U := U) hζ.2.2.continuous u

/-- If `ζ ∈ Cc_inftyU d U`, then `((smoothMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ)
→ ℝ)` agrees with `fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x` almost everywhere with respect to `μU d
U`. -/
theorem smoothMulClass_coe {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : Lp_locU d 1 U) :
    ((smoothMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  contMul_coe _ u

/-- `ζu ∈ Lᵖ(U)`.
-/
theorem memLp_smoothMulClass {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((smoothMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.2.2.continuous hζ.1
  exact (memLp_congr_ae (smoothMulClass_coe hζ u)).mpr
    (memLp_contMul_of_bounded hζ.2.2.continuous.aestronglyMeasurable hC hu)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TestFunctionsDenseWkp.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric Set
open scoped Convolution
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- A fixed smooth bump: `= 1` on `closedBall 0 1`, supported in `ball 0 2`, values in `[0,1]`.
-/
noncomputable def cutoffBump (d : ℕ+) : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The rescaled cutoff `ζ_R(x) = χ(x / R)`: `= 1` on `closedBall 0 R`, `= 0` outside `ball 0 (2R)`.
-/
noncomputable def cutoff (R : ℝ) (x : Fin d → ℝ) : ℝ := cutoffBump d (R⁻¹ • x)

/-- `cutoff R x` is nonnegative. -/
theorem cutoff_nonneg (R : ℝ) (x : Fin d → ℝ) : 0 ≤ cutoff R x := (cutoffBump d).nonneg

/-- `cutoff R x` is bounded above by `1`. -/
theorem cutoff_le_one (R : ℝ) (x : Fin d → ℝ) : cutoff R x ≤ 1 := (cutoffBump d).le_one

/-- [tbnode: ref:cb0570ab04f79ee765fb2d9c] For `R > 0` and `‖x‖ ≤ R`, `ζ_R(x) = χ(x/R) = 1`.
-/
theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  apply (cutoffBump d).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  show R⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]; exact hx

/-- [tbnode: ref:e50b14e323f186bbd6effc80] For `R > 0` and `‖x‖ ≥ 2R`, `ζ_R(x) = χ(x/R) = 0`.
-/
theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  apply (cutoffBump d).zero_of_le_dist
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  show (2 : ℝ) ≤ R⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hR]; linarith

/-- `cutoff (d := d) R` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff (d := d) R) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ => R⁻¹ • x) :=
    contDiff_const_smul R⁻¹
  exact (cutoffBump d).contDiff.comp h

/-- If `0 < R`, then `cutoff (d := d) R` has compact support. -/
theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff (d := d) R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) (2 * R)) fun x hx =>
    cutoff_eq_zero hR (by
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le)

/-- If `0 < R`, then `fderiv ℝ (cutoff R) x v` equals `R⁻¹ * fderiv ℝ (cutoffBump d) (R⁻¹ • x) v`.
-/
theorem fderiv_cutoff_apply {R : ℝ} (hR : 0 < R) (x v : Fin d → ℝ) :
    fderiv ℝ (cutoff R) x v = R⁻¹ * fderiv ℝ (cutoffBump d) (R⁻¹ • x) v := by
  have hχ : HasFDerivAt (cutoffBump d) (fderiv ℝ (cutoffBump d) (R⁻¹ • x)) (R⁻¹ • x) :=
    (((cutoffBump d).contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hlin : HasFDerivAt (fun y : Fin d → ℝ => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h := hχ.comp x hlin
  have hR0 : R ≠ 0 := hR.ne'
  rw [show cutoff (d := d) R = (cutoffBump d) ∘ fun y : Fin d → ℝ => R⁻¹ • y from rfl, h.fderiv]
  simp [smul_eq_mul]

/-- [tbnode: ref:a809b7708156387931cd7d26] The partial derivatives of the cutoffs are bounded by
`C / R`.
-/
theorem exists_cutoff_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (x : Fin d → ℝ) (i : Fin d),
      |fderiv ℝ (cutoff R) x (Pi.single i 1)| ≤ C / R := by
  have hcont : Continuous (fderiv ℝ (cutoffBump d)) :=
    ((cutoffBump d).contDiff (n := 1)).continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fderiv ℝ (cutoffBump d)) :=
    (cutoffBump d).hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), fun R hR x i => ?_⟩
  rw [fderiv_cutoff_apply hR, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
  calc |fderiv ℝ (cutoffBump d) (R⁻¹ • x) (Pi.single i 1)|
      = ‖fderiv ℝ (cutoffBump d) (R⁻¹ • x) (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (cutoffBump d) (R⁻¹ • x)‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (cutoffBump d) (R⁻¹ • x)‖ := by rw [Pi.norm_single, norm_one, mul_one]
    _ ≤ C := hC _

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainElementsLp.lean`
open MeasureTheory Set
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:66375fed359f644c5b0d048b] **Membership criterion for `W^{1,p}(U)`**: an `L^p(U)` class `f ∈ L¹_loc(U)` whose first-order
weak derivatives `∂ᵢf = gᵢ` exist and lie in `L^p(U)` belongs to `W^{1,p}(U)`.
-/
theorem mem_WkpU_one_of_weakDerivs {hU : IsOpen U} {p : ℝ≥0∞} (f : Lp_locU d 1 U)
    (hf : MemLp (f : (Fin d → ℝ) → ℝ) p (μU d U)) (g : Fin d → Lp_locU d 1 U)
    (hg : ∀ i, IsWeakMultiDerivU U (fun _ : Fin 1 => i) f (g i))
    (hgp : ∀ i, MemLp ((g i : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) p (μU d U)) :
    f ∈ WkpU d 1 p U hU := by
  refine ⟨hf, ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have h1 : nv = 1 := by
    have h2 : nv ≤ 1 := hn
    omega
  subst h1
  have hs : s = fun _ => s ⟨0, hpos⟩ := funext fun j => congrArg s (Fin.ext (by
    have := j.2
    simp only [PNat.mk_coe] at this
    omega))
  rw [hs]
  refine ⟨⟨g (s ⟨0, hpos⟩), hg _⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU (fun _ => s ⟨0, hpos⟩) f ⟨g (s ⟨0, hpos⟩), hg _⟩
    (g (s ⟨0, hpos⟩)) (hg _)
  exact (memLp_congr_ae huniq).mpr (hgp _)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffExistence.lean`
open Set
open scoped Manifold ContDiff
namespace Sobolev
variable {d : ℕ+}
/-- [tbnode: ref:9defa0229a887aefaf750c69] **Smooth cutoff functions**: for open `V ⊂⊂ U ⊆ ℝᵈ` there is `ζ ∈ C_c^∞(U)`, `0 ≤ ζ ≤ 1`,
with `ζ = 1` on `V`.
-/
theorem exists_cutoff_of_subset {U V : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ ζ : (Fin d → ℝ) → ℝ, ζ ∈ Cc_inftyU d U ∧ EqOn ζ 1 V ∧ ∀ x, ζ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hVc hU hVU
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (𝓘(ℝ, Fin d → ℝ)) (M := Fin d → ℝ) (n := (⊤ : ℕ∞)) hW.isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.mpr hVW)
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun x hx => hf1 (subset_closure hx), hf01⟩
  · -- compact support: `support f ⊆ W`, so `tsupport f ⊆ closure W`
    refine hWc.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    by_contra hxW
    exact hx (hf0 hxW)
  · -- `tsupport f ⊆ closure W ⊆ U`
    refine (closure_mono ?_).trans hWU
    intro x hx
    by_contra hxW
    exact hx (hf0 hxW)
  · exact contMDiff_iff_contDiff.mp f.contMDiff

end Sobolev
namespace Sobolev
variable {d : ℕ+}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`
open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff
namespace Sobolev
variable {d : ℕ+}
/-- Reflection `x ↦ x − 2 (xᵢ − c) eᵢ` across the hyperplane `{x | x i = c}`.
-/
noncomputable def reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x - (2 * (x i - c)) • Pi.single i (1 : ℝ)

/-- The sign `±1` by which `∂ⱼ` transforms under `reflect i c`: `−1` iff `j = i`.
-/
noncomputable def refSign (i j : Fin d) : ℝ := if j = i then -1 else 1

/-- `refSign i i` equals `-1`. -/
theorem refSign_self (i : Fin d) : refSign i i = -1 := by simp [refSign]

/-- `reflect i c x i` equals `2 * c - x i`. -/
theorem reflect_apply_self (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c x i = 2 * c - x i := by
  simp [reflect]; ring

/-- If `j ≠ i`, then `reflect i c x j` equals `x j`. -/
theorem reflect_apply_of_ne (i : Fin d) (c : ℝ) (x : Fin d → ℝ) {j : Fin d} (hj : j ≠ i) :
    reflect i c x j = x j := by
  simp [reflect, hj]

/-- `reflect i c x j` equals `if j = i then 2 * c - x i else x j`. -/
theorem reflect_apply (i : Fin d) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    reflect i c x j = if j = i then 2 * c - x i else x j := by
  split_ifs with h
  · rw [h]; exact reflect_apply_self i c x
  · exact reflect_apply_of_ne i c x h

/-- `reflect i c` is an involution. -/
theorem reflect_involutive (i : Fin d) (c : ℝ) : Function.Involutive (reflect i c) := by
  intro x
  funext j
  by_cases hj : j = i
  · rw [hj, reflect_apply_self, reflect_apply_self]; ring
  · rw [reflect_apply_of_ne _ _ _ hj, reflect_apply_of_ne _ _ _ hj]

/-- `reflect i c (reflect i c x)` equals `x`. -/
theorem reflect_reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c (reflect i c x) = x := reflect_involutive i c x

/-- `reflect i c` is given pointwise by `fun x j => (if j = i then (fun t : ℝ => 2 * c - t) else
id) (x j)`. -/
theorem reflect_eq_pi (i : Fin d) (c : ℝ) :
    reflect i c = fun x j => (if j = i then (fun t : ℝ => 2 * c - t) else id) (x j) := by
  funext x j
  rw [reflect_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- [tbnode: ref:37e2567af74aa97ef90c5f15]
-/
theorem measurePreserving_reflect (i : Fin d) (c : ℝ) :
    MeasurePreserving (reflect i c) (volume : Measure (Fin d → ℝ)) volume := by
  rw [reflect_eq_pi, volume_pi]
  refine measurePreserving_pi (fun _ => volume) (fun _ => volume) fun j => ?_
  split_ifs with h
  · exact Measure.measurePreserving_sub_left volume (2 * c)
  · exact MeasurePreserving.id volume

/-- `reflect i c` is of differentiability order `n`. -/
theorem contDiff_reflect (i : Fin d) (c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (reflect i c) := by
  have h1 : ContDiff ℝ n (fun x : Fin d → ℝ => x i) := contDiff_apply ℝ (fun _ => ℝ) i
  exact contDiff_id.sub (((h1.sub contDiff_const).const_smul (2 : ℝ)).smul contDiff_const)

/-- `reflect i c` is continuous. -/
theorem continuous_reflect (i : Fin d) (c : ℝ) : Continuous (reflect i c) :=
  (contDiff_reflect i c (n := 0)).continuous

/-- `reflect i c` is measurable. -/
theorem measurable_reflect (i : Fin d) (c : ℝ) : Measurable (reflect i c) :=
  (continuous_reflect i c).measurable

/-- The reflection as a measurable equivalence.
-/
noncomputable def reflectEquiv (i : Fin d) (c : ℝ) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
  MeasurableEquiv.ofInvolutive (reflect i c) (reflect_involutive i c) (measurable_reflect i c)

/-- `reflect i c` is a measurable embedding. -/
theorem measurableEmbedding_reflect (i : Fin d) (c : ℝ) :
    MeasurableEmbedding (reflect i c) :=
  (reflectEquiv i c).measurableEmbedding

/-- The Fréchet derivative of `reflect i c` at `x` is `ContinuousLinearMap.id ℝ (Fin d → ℝ) - ((2
: ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight (Pi.single i (1 :
ℝ) : Fin d → ℝ)`. -/
theorem hasFDerivAt_reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (reflect i c)
      (ContinuousLinearMap.id ℝ (Fin d → ℝ) -
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight
          (Pi.single i (1 : ℝ) : Fin d → ℝ)) x := by
  have h0 : HasFDerivAt (fun x : Fin d → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := hasFDerivAt_apply i x
  have h1 : HasFDerivAt (fun x : Fin d → ℝ => 2 * (x i - c))
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
    have := (h0.sub_const c).const_mul (2 : ℝ)
    simpa [mul_sub] using this
  have h2 := h1.smul_const (Pi.single i (1 : ℝ) : Fin d → ℝ)
  exact (hasFDerivAt_id x).sub h2

/-- `fderiv ℝ (reflect i c) x (Pi.single j 1)` equals `refSign i j • Pi.single j (1 : ℝ)`. -/
theorem fderiv_reflect_single (i : Fin d) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (reflect i c) x (Pi.single j 1) = refSign i j • Pi.single j (1 : ℝ) := by
  rw [(hasFDerivAt_reflect i c x).fderiv]
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.proj_apply, refSign]
  split_ifs with h
  · subst h
    simp only [Pi.single_eq_same, smul_eq_mul, mul_one]
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    simp

/-- Chain rule for the reflection: `∂ⱼ(ψ ∘ reflect)(x) = ±(∂ⱼψ)(reflect x)`.
-/
theorem fderiv_comp_reflect_single {ψ : (Fin d → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (i : Fin d) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (fun y => ψ (reflect i c y)) x (Pi.single j 1)
      = refSign i j * fderiv ℝ ψ (reflect i c x) (Pi.single j 1) := by
  have h := (hψ (reflect i c x)).hasFDerivAt.comp x (hasFDerivAt_reflect i c x)
  have h' : HasFDerivAt (fun y => ψ (reflect i c y)) _ x := h
  rw [h'.fderiv, ContinuousLinearMap.comp_apply, ← (hasFDerivAt_reflect i c x).fderiv,
    fderiv_reflect_single, map_smul, smul_eq_mul]

/-- [tbnode: ref:a44678685df778018075bca9] The hyperplane `{x | x i = c}` is Lebesgue-null.
Reference: `Sobolev.volume_hyperplane` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`).
-/
theorem volume_hyperplane (i : Fin d) (c : ℝ) :
    volume {x : Fin d → ℝ | x i = c} = 0 := by
  have hsub : {x : Fin d → ℝ | x i = c} ⊆ Set.pi univ (fun j => if j = i then {c} else univ) := by
    intro x hx
    rw [Set.mem_univ_pi]
    intro j
    split_ifs with h
    · subst h; exact hx
    · trivial
  refine measure_mono_null hsub ?_
  rw [volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- Bounds for the derivative of `Real.smoothTransition`: it vanishes outside `[0,1]` and is
globally bounded.
-/
theorem deriv_smoothTransition_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- If `1 < t`, then the derivative of `Real.smoothTransition` at `t` vanishes. -/
theorem deriv_smoothTransition_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- The derivative of `Real.smoothTransition` is continuous. -/
theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

/-- The derivative of Mathlib's smooth transition function is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_smoothTransition.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [deriv_smoothTransition_eq_zero_of_neg ht, abs_zero]; exact le_max_right _ _
    · rw [deriv_smoothTransition_eq_zero_of_one_lt ht, abs_zero]; exact le_max_right _ _

/-- The derivative of `Real.smoothTransition` at `t` is `deriv Real.smoothTransition t`. -/
theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) t).hasDerivAt

/-- The argument of the one-sided cutoff.
-/
noncomputable def sideArg (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  -(σ * (x i - c)) * ((n : ℝ) + 1) - 1

/-- One-sided smooth cutoff depending only on `xᵢ`: equals `1` where `σ (xᵢ − c) ≤ −2/(n+1)`
and `0` where `σ (xᵢ − c) ≥ −1/(n+1)`.
-/
noncomputable def sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.smoothTransition (sideArg i c σ n x)

/-- `sideCutoff i c σ n x` is nonnegative. -/
theorem sideCutoff_nonneg (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    0 ≤ sideCutoff i c σ n x := Real.smoothTransition.nonneg _

/-- `sideCutoff i c σ n x` is bounded above by `1`. -/
theorem sideCutoff_le_one (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    sideCutoff i c σ n x ≤ 1 := Real.smoothTransition.le_one _

/-- The absolute value of `sideCutoff i c σ n x` is bounded above by `1`. -/
theorem abs_sideCutoff_le_one (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    |sideCutoff i c σ n x| ≤ 1 := by
  rw [abs_of_nonneg (sideCutoff_nonneg i c σ n x)]; exact sideCutoff_le_one i c σ n x

/-- If `-(1 / ((n : ℝ) + 1)) ≤ σ * (x i - c)`, then `sideCutoff i c σ n x` vanishes. -/
theorem sideCutoff_eq_zero (i : Fin d) (c σ : ℝ) (n : ℕ) {x : Fin d → ℝ}
    (h : -(1 / ((n : ℝ) + 1)) ≤ σ * (x i - c)) : sideCutoff i c σ n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold sideArg
  have : -(σ * (x i - c)) * ((n : ℝ) + 1) ≤ 1 := by
    have h2 : -(σ * (x i - c)) ≤ 1 / ((n : ℝ) + 1) := by linarith
    calc -(σ * (x i - c)) * ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 hn.le
      _ = 1 := by field_simp
  linarith

/-- If `σ * (x i - c) ≤ -(2 / ((n : ℝ) + 1))`, then `sideCutoff i c σ n x` equals one. -/
theorem sideCutoff_eq_one (i : Fin d) (c σ : ℝ) (n : ℕ) {x : Fin d → ℝ}
    (h : σ * (x i - c) ≤ -(2 / ((n : ℝ) + 1))) : sideCutoff i c σ n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold sideArg
  have : 2 ≤ -(σ * (x i - c)) * ((n : ℝ) + 1) := by
    have h2 : 2 / ((n : ℝ) + 1) ≤ -(σ * (x i - c)) := by linarith
    calc (2 : ℝ) = 2 / ((n : ℝ) + 1) * ((n : ℝ) + 1) := by field_simp
      _ ≤ -(σ * (x i - c)) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right h2 hn.le
  linarith

/-- The Fréchet derivative of `sideArg i c σ n` at `x` is `((n : ℝ) + 1) • -(σ •
ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)`. -/
theorem hasFDerivAt_sideArg (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    HasFDerivAt (sideArg i c σ n)
      (((n : ℝ) + 1) • -(σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i))
      x := by
  have h0 : HasFDerivAt (fun x : Fin d → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := hasFDerivAt_apply i x
  have h1 := (((h0.sub_const c).const_mul σ).neg.mul_const ((n : ℝ) + 1)).sub_const (1 : ℝ)
  exact h1

/-- `sideArg i c σ n` is smooth. -/
theorem contDiff_sideArg (i : Fin d) (c σ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (sideArg i c σ n) := by
  have h1 : ContDiff ℝ ∞ (fun x : Fin d → ℝ => x i) := contDiff_apply ℝ (fun _ => ℝ) i
  exact ((((h1.sub contDiff_const).const_smul σ).neg).mul contDiff_const).sub contDiff_const

/-- `sideCutoff i c σ n` is smooth. -/
theorem contDiff_sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (sideCutoff i c σ n) :=
  Real.smoothTransition.contDiff.comp (contDiff_sideArg i c σ n)

/-- `sideCutoff i c σ n` is continuous. -/
theorem continuous_sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) : Continuous (sideCutoff i c σ n) :=
  (contDiff_sideCutoff i c σ n).continuous

/-- The Fréchet derivative of `sideCutoff i c σ n` at `x` is `(deriv Real.smoothTransition
(sideArg i c σ n x)) • (((n : ℝ) + 1) • -(σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin
d => ℝ) i))`. -/
theorem hasFDerivAt_sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    HasFDerivAt (sideCutoff i c σ n)
      ((deriv Real.smoothTransition (sideArg i c σ n x)) •
        (((n : ℝ) + 1) • -(σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)))
      x :=
  (hasDerivAt_smoothTransition _).comp_hasFDerivAt x (hasFDerivAt_sideArg i c σ n x)

/-- `fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)` equals `if j = i then deriv
Real.smoothTransition (sideArg i c σ n x) * (-(σ * ((n : ℝ) + 1))) else 0`. -/
theorem fderiv_sideCutoff_single (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)
      = if j = i then deriv Real.smoothTransition (sideArg i c σ n x) * (-(σ * ((n : ℝ) + 1)))
        else 0 := by
  rw [(hasFDerivAt_sideCutoff i c σ n x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp only [Pi.single_eq_same, mul_one]; ring
  · rw [Pi.single_eq_of_ne (Ne.symm h)]; ring

/-- If `j ≠ i`, then `fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)` vanishes. -/
theorem fderiv_sideCutoff_single_of_ne (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) {j : Fin d}
    (hj : j ≠ i) : fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1) = 0 := by
  rw [fderiv_sideCutoff_single, if_neg hj]

/-- Far from the hyperplane (`|xᵢ − c| > 2/(n+1)`) the cutoff is locally constant.
-/
theorem fderiv_sideCutoff_eq_zero_of_far (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    {x : Fin d → ℝ} (hx : 2 / ((n : ℝ) + 1) < |x i - c|) (j : Fin d) :
    fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1) = 0 := by
  rw [fderiv_sideCutoff_single]
  split_ifs with h
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (2 : ℝ) < |x i - c| * ((n : ℝ) + 1) := by
      rwa [div_lt_iff₀ hn] at hx
    have hcases : |σ * (x i - c)| = |x i - c| := by
      rcases hσ with rfl | rfl <;> simp [abs_sub_comm]
    have key : sideArg i c σ n x < 0 ∨ 1 < sideArg i c σ n x := by
      unfold sideArg
      rcases le_or_gt 0 (σ * (x i - c)) with hs | hs
      · left
        have : σ * (x i - c) = |x i - c| := by rw [← hcases, abs_of_nonneg hs]
        rw [this]; nlinarith
      · right
        have : -(σ * (x i - c)) = |x i - c| := by rw [← hcases, abs_of_neg hs]
        rw [this]; nlinarith
    rcases key with hk | hk
    · rw [deriv_smoothTransition_eq_zero_of_neg hk, zero_mul]
    · rw [deriv_smoothTransition_eq_zero_of_one_lt hk, zero_mul]
  · rfl

/-- If `σ = 1 ∨ σ = -1` and `∀ t, |deriv Real.smoothTransition t| ≤ M`, then the absolute value of
`fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)` is bounded above by `M * ((n : ℝ) + 1)`. -/
theorem abs_fderiv_sideCutoff_le (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (x : Fin d → ℝ) (j : Fin d) :
    |fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)| ≤ M * ((n : ℝ) + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [fderiv_sideCutoff_single]
  split_ifs with h
  · rw [abs_mul, abs_neg, abs_mul]
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hσ1, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  · rw [abs_zero]; positivity

/-- The topological support of `sideCutoff i c σ n` is contained in `{x | σ * (x i - c) ≤ -(1 /
((n : ℝ) + 1))}`. -/
theorem tsupport_sideCutoff_subset (i : Fin d) (c σ : ℝ) (n : ℕ) :
    tsupport (sideCutoff i c σ n) ⊆ {x | σ * (x i - c) ≤ -(1 / ((n : ℝ) + 1))} := by
  refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
  intro x hx
  by_contra hcon
  rw [mem_setOf_eq, not_le] at hcon
  exact hx (sideCutoff_eq_zero i c σ n hcon.le)

/-- `(fun n : ℕ => 2 / ((n : ℝ) + 1))` converges to `0` at infinity. -/
theorem tendsto_two_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  rw [mul_one_div]

/-- For `x` strictly on the negative side, `sideCutoff n x = 1` for all large `n`.
-/
theorem eventually_sideCutoff_eq_one (i : Fin d) (c σ : ℝ) (n₀ : ℕ) {x : Fin d → ℝ}
    (hx : σ * (x i - c) < 0) :
    ∀ᶠ n : ℕ in atTop, sideCutoff i c σ n x = 1 := by
  have hlim : Tendsto (fun n : ℕ => -(2 / ((n : ℝ) + 1))) atTop (𝓝 (-0)) :=
    (tendsto_two_div_add_atTop_nhds_zero_nat).neg
  rw [neg_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hx)] with n hn
  exact sideCutoff_eq_one i c σ n hn.le

/-- For `x` off the hyperplane, `∂ⱼ (sideCutoff n) x = 0` for all large `n`.
-/
theorem eventually_fderiv_sideCutoff_eq_zero (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {x : Fin d → ℝ} (hx : x i ≠ c) (j : Fin d) :
    ∀ᶠ n : ℕ in atTop, fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1) = 0 := by
  have hlim : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_two_div_add_atTop_nhds_zero_nat
  have hpos : 0 < |x i - c| := abs_pos.mpr (sub_ne_zero.mpr hx)
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with n hn
  exact fderiv_sideCutoff_eq_zero_of_far i c σ hσ n hn j

/-- [tbnode: ref:ca2b9f09d76a8019692041dd] **Integration by parts on one side of a hyperplane.** Let `A = V ∩ {σ(xᵢ−c) < 0}` and let
`∂ⱼf = g` weakly on `A` (with `f, g ∈ L¹(A)`). If `Ψ` is smooth with compact support, its support
meets the open half-space only inside `V`, and — in the normal direction `j = i` — `Ψ` vanishes
on the hyperplane in the Lipschitz sense `|Ψ x| ≤ L |xᵢ − c|`, then
`∫_A f ∂ⱼΨ = −∫_A g Ψ`, although `Ψ` need not be compactly supported in `A`.
-/
theorem integral_mul_fderiv_eq_neg_of_side {V : Set (Fin d → ℝ)} (hV : IsOpen V) (i : Fin d)
    (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (V ∩ {x | σ * (x i - c) < 0}))
    (hg : IntegrableOn g (V ∩ {x | σ * (x i - c) < 0})) (j : Fin d)
    (hw : ∀ φ ∈ Cc_inftyU d (V ∩ {x | σ * (x i - c) < 0}),
      ∫ x in V ∩ {x | σ * (x i - c) < 0}, f x * fderiv ℝ φ x (Pi.single j 1)
        = -∫ x in V ∩ {x | σ * (x i - c) < 0}, g x * φ x)
    {Ψ : (Fin d → ℝ) → ℝ} (hΨs : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨA : tsupport Ψ ∩ {x | σ * (x i - c) < 0} ⊆ V)
    (hodd : j = i → ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |Ψ x| ≤ L * |x i - c|) :
    ∫ x in V ∩ {x | σ * (x i - c) < 0}, f x * fderiv ℝ Ψ x (Pi.single j 1)
      = -∫ x in V ∩ {x | σ * (x i - c) < 0}, g x * Ψ x := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set A := V ∩ H with hA
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hAo : IsOpen A := hV.inter hHo
  have hAm : MeasurableSet A := hAo.measurableSet
  set ζ : ℕ → (Fin d → ℝ) → ℝ := fun n => sideCutoff i c σ n with hζ
  -- the products `Ψ ζₙ` are test functions on `A`
  have hΦ : ∀ n, (fun x => Ψ x * ζ n x) ∈ Cc_inftyU d A := by
    intro n
    refine ⟨hΨc.mul_right, ?_, hΨs.mul (contDiff_sideCutoff i c σ n)⟩
    intro x hx
    have h1 : x ∈ tsupport Ψ := tsupport_mul_subset_left hx
    have h2 : x ∈ tsupport (ζ n) := tsupport_mul_subset_right hx
    have h3 := tsupport_sideCutoff_subset i c σ n h2
    have hxH : x ∈ H := by
      show σ * (x i - c) < 0
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_le_of_lt h3 (by linarith)
    exact ⟨hΨA ⟨h1, hxH⟩, hxH⟩
  -- Leibniz rule for the products
  have hΨd : Differentiable ℝ Ψ := hΨs.differentiable (by simp)
  have hζd : ∀ n, Differentiable ℝ (ζ n) := fun n =>
    (contDiff_sideCutoff i c σ n).differentiable (by simp)
  have hprod : ∀ n x, fderiv ℝ (fun y => Ψ y * ζ n y) x (Pi.single j 1)
      = fderiv ℝ Ψ x (Pi.single j 1) * ζ n x + Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1) := by
    intro n x
    rw [fderiv_fun_mul (hΨd x) (hζd n x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- bounds
  have hΨ' : Ψ ∈ Cc_inftyU d univ := ⟨hΨc, subset_univ _, hΨs⟩
  have hDΨ := fderiv_single_mem_Cc_inftyU hΨ' j
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hDΨ.2.2.continuous hDΨ.1
  obtain ⟨B', hB'⟩ := exists_abs_le_of_hasCompactSupport hΨs.continuous hΨc
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  have hfm : AEStronglyMeasurable f (volume.restrict A) := hf.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g (volume.restrict A) := hg.aestronglyMeasurable
  have hDΨc : Continuous fun x => fderiv ℝ Ψ x (Pi.single j 1) := hDΨ.2.2.continuous
  have hDζc : ∀ n, Continuous fun x => fderiv ℝ (ζ n) x (Pi.single j 1) := fun n =>
    ((contDiff_sideCutoff i c σ n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hζc : ∀ n, Continuous (ζ n) := fun n => continuous_sideCutoff i c σ n
  -- (a) `∫ f ∂ⱼΨ ζₙ → ∫ f ∂ⱼΨ`
  have hlimA : Tendsto (fun n => ∫ x in A, f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x)) atTop
      (𝓝 (∫ x in A, f x * fderiv ℝ Ψ x (Pi.single j 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * B) ?_ ?_ ?_ ?_
    · intro n; exact hfm.mul (hDΨc.mul (hζc n)).aestronglyMeasurable
    · exact hf.norm.mul_const B
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs (fderiv ℝ Ψ x _), Real.norm_eq_abs (ζ n x)]
      have h1 := hB x
      have h2 := abs_sideCutoff_le_one i c σ n x
      have h3 : 0 ≤ |fderiv ℝ Ψ x (Pi.single j 1)| := abs_nonneg _
      have hB0 : 0 ≤ B := h3.trans h1
      calc ‖f x‖ * (|fderiv ℝ Ψ x (Pi.single j 1)| * |sideCutoff i c σ n x|)
          ≤ ‖f x‖ * (B * 1) := by gcongr
        _ = ‖f x‖ * B := by ring
    · filter_upwards [ae_restrict_mem hAm] with x hx
      have hev := eventually_sideCutoff_eq_one i c σ 0 hx.2
      have hζ1 : Tendsto (fun n => ζ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
      have h1 : Tendsto (fun n => f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x)) atTop
          (𝓝 (f x * (fderiv ℝ Ψ x (Pi.single j 1) * 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hζ1)
      rwa [mul_one] at h1
  -- (b) `∫ f Ψ ∂ⱼζₙ → 0`
  have hlimB : Tendsto (fun n => ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))) atTop
      (𝓝 0) := by
    by_cases hj : j = i
    · obtain ⟨L, hL0, hL⟩ := hodd hj
      have h0 : (0 : ℝ) = ∫ x in A, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * (2 * L * M)) ?_ ?_ ?_ ?_
      · intro n; exact hfm.mul (hΨs.continuous.mul (hDζc n)).aestronglyMeasurable
      · exact hf.norm.mul_const _
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_mul]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rcases lt_or_ge (2 / ((n : ℝ) + 1)) |x i - c| with hfar | hnear
        · rw [fderiv_sideCutoff_eq_zero_of_far i c σ hσ n hfar, abs_zero, mul_zero]
          positivity
        · calc |Ψ x| * |fderiv ℝ (ζ n) x (Pi.single j 1)|
              ≤ (L * (2 / ((n : ℝ) + 1))) * (M * ((n : ℝ) + 1)) := by
                refine mul_le_mul ((hL x).trans ?_) (abs_fderiv_sideCutoff_le i c σ hσ n hM x j)
                  (abs_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_left hnear hL0
            _ = 2 * L * M := by field_simp
      · have hnull : ∀ᵐ x ∂(volume.restrict A), x i ≠ c := by
          refine ae_restrict_of_ae ?_
          have := compl_mem_ae_iff.mpr (volume_hyperplane i c)
          filter_upwards [this] with x hx
          exact hx
        filter_upwards [hnull] with x hx
        have hev := eventually_fderiv_sideCutoff_eq_zero i c σ hσ hx j
        refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
        show (0 : ℝ) = f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))
        rw [hn, mul_zero, mul_zero]
    · have : ∀ n, ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1)) = 0 := by
        intro n
        simp [hζ, fderiv_sideCutoff_single_of_ne i c σ n _ hj]
      simp only [this]
      exact tendsto_const_nhds
  -- (c) `∫ g Ψ ζₙ → ∫ g Ψ`
  have hlimC : Tendsto (fun n => ∫ x in A, g x * (Ψ x * ζ n x)) atTop
      (𝓝 (∫ x in A, g x * Ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * B') ?_ ?_ ?_ ?_
    · intro n; exact hgm.mul (hΨs.continuous.mul (hζc n)).aestronglyMeasurable
    · exact hg.norm.mul_const B'
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Ψ x), Real.norm_eq_abs (ζ n x)]
      have h1 := hB' x
      have h2 := abs_sideCutoff_le_one i c σ n x
      have h3 : 0 ≤ |Ψ x| := abs_nonneg _
      have hB0 : 0 ≤ B' := h3.trans h1
      calc ‖g x‖ * (|Ψ x| * |sideCutoff i c σ n x|) ≤ ‖g x‖ * (B' * 1) := by gcongr
        _ = ‖g x‖ * B' := by ring
    · filter_upwards [ae_restrict_mem hAm] with x hx
      have hev := eventually_sideCutoff_eq_one i c σ 0 hx.2
      have hζ1 : Tendsto (fun n => ζ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
      have h1 : Tendsto (fun n => g x * (Ψ x * ζ n x)) atTop (𝓝 (g x * (Ψ x * 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hζ1)
      rwa [mul_one] at h1
  -- the identity for each `n`, split into the two pieces
  have hidn : ∀ n, (∫ x in A, f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x))
      + ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))
      = -∫ x in A, g x * (Ψ x * ζ n x) := by
    intro n
    have h := hw _ (hΦ n)
    have hint1 : Integrable (fun x => f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x))
        (volume.restrict A) := by
      refine hf.mul_bdd (c := B * 1) (hDΨc.mul (hζc n)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hB x) (abs_sideCutoff_le_one i c σ n x) (abs_nonneg _)
        ((abs_nonneg _).trans (hB x))
    have hint2 : Integrable (fun x => f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1)))
        (volume.restrict A) := by
      refine hf.mul_bdd (c := B' * (M * ((n : ℝ) + 1)))
        (hΨs.continuous.mul (hDζc n)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hB' x) (abs_fderiv_sideCutoff_le i c σ hσ n hM x j) (abs_nonneg _)
        ((abs_nonneg _).trans (hB' x))
    rw [← integral_add hint1 hint2, ← h]
    congr 1
    funext x
    rw [hprod n x]
    ring
  have hlimL : Tendsto (fun n => (∫ x in A, f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x))
      + ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))) atTop
      (𝓝 ((∫ x in A, f x * fderiv ℝ Ψ x (Pi.single j 1)) + 0)) := hlimA.add hlimB
  have hlimR : Tendsto (fun n => -∫ x in A, g x * (Ψ x * ζ n x)) atTop
      (𝓝 (-∫ x in A, g x * Ψ x)) := hlimC.neg
  have hEq := tendsto_nhds_unique hlimL (hlimR.congr fun n => (hidn n).symm)
  rw [add_zero] at hEq
  exact hEq

section ReflectStep
variable {V : Set (Fin d → ℝ)} {i : Fin d} {c σ : ℝ}
/-- `reflect i c` pushes `volume.restrict s` forward to `volume.restrict (reflect i c ⁻¹' s)`. -/
theorem measurePreserving_reflect_restrict (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ)) :
    MeasurePreserving (reflect i c) (volume.restrict s)
      (volume.restrict (reflect i c ⁻¹' s)) := by
  have h := (measurePreserving_reflect i c).restrict_preimage_emb
    (measurableEmbedding_reflect i c) (reflect i c ⁻¹' s)
  rwa [preimage_preimage, show (fun x => reflect i c (reflect i c x)) = id from
    funext (reflect_reflect i c), preimage_id] at h

end ReflectStep
/-- Any first-order multi-index `s : Fin 1 → Fin d` is `fun _ => s 0`.
-/
theorem fin_one_fun_eq (s : Fin 1 → Fin d) : (fun _ : Fin 1 => s 0) = s :=
  funext fun j => by rw [Fin.fin_one_eq_zero j]

section Restrict
variable {U' : Set (Fin d → ℝ)}
end Restrict
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ZeroExtensionW0.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- An a.e. equality on `U` transfers to the indicator functions a.e. on the ambient space.
-/
theorem indicator_ae_eq_of_ae_eq_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f g : α → ℝ} (h : f =ᵐ[μ.restrict s] g) :
    s.indicator f =ᵐ[μ] s.indicator g := by
  have h' := (ae_restrict_iff' hs).mp h
  filter_upwards [h'] with x hx
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs, hx hxs]
  · simp only [indicator_of_notMem hxs]

/-- An a.e. equality for `μU d U` transfers to the zero extensions a.e. for `μU d univ`.
-/
theorem indicator_ae_eq_of_ae_eq_muU (hU : IsOpen U) {f g : (Fin d → ℝ) → ℝ}
    (h : f =ᵐ[μU d U] g) : U.indicator f =ᵐ[μU d univ] U.indicator g := by
  rw [μU_univ]
  exact indicator_ae_eq_of_ae_eq_restrict hU.measurableSet h

section IBP
variable [Fact (1 ≤ p)]
end IBP
section ZeroExt
variable [Fact (1 ≤ p)]
/-- The `L¹_loc(ℝᵈ)` class of the extension by zero `1_U f` of an `Lᵖ(U)` class `f`.
-/
noncomputable def zeroExtClass (hU : IsOpen U) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : MemLp f p (μU d U)) : Lp_locU d 1 univ :=
  Lp_locU.ofLocallyIntegrableOn isOpen_univ
    ((extZ_locallyIntegrable hU hf).locallyIntegrableOn univ)

/-- If `U` is open and `f` belongs to $L^{p}$ with respect to `μU d U`, then `((zeroExtClass hU hf
: (Fin d → ℝ) →ₘ[μU d univ] ℝ) : (Fin d → ℝ) → ℝ)` agrees with `U.indicator f` almost everywhere
with respect to `μU d univ`. -/
theorem zeroExtClass_coe (hU : IsOpen U) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : MemLp f p (μU d U)) :
    ((zeroExtClass hU hf : (Fin d → ℝ) →ₘ[μU d univ] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d univ] U.indicator f :=
  Lp_locU.ofLocallyIntegrableOn_coe isOpen_univ _

end ZeroExt
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/IteratedWeakDerivative.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- [tbnode: ref:0e39ed4a57efd96b9e88670e] **Peeling one weak derivative**: if `g` is the weak `∂_{s 0}`-derivative of `u` and `h` is the
weak `∂^s`-derivative of `u`, then `h` is the weak `∂^{tail s}`-derivative of `g`.
-/
theorem isWeakMultiDerivU_tail {n : ℕ} (s : Fin (n + 1) → Fin d) {u g h : Lp_locU d 1 U}
    (hg : IsWeakMultiDerivU U (fun _ : Fin 1 => s 0) u g)
    (hh : IsWeakMultiDerivU U s u h) :
    IsWeakMultiDerivU U (Fin.tail s) g h := by
  intro ψ hψ
  have hψn : ContDiff ℝ (n + 1) ψ := hψ.2.2.of_le (by exact_mod_cast le_top)
  have hθ : iterDerivAlong ψ (Fin.tail s) ∈ Cc_inftyU d U := iterDerivAlong_mem_Cc_inftyU hψ _
  have e1 := hg (iterDerivAlong ψ (Fin.tail s)) hθ
  have e2 := hh ψ hψ
  -- `∂_{s 0} (∂^{tail s} ψ) = ∂^s ψ`
  have hpt : ∀ x, iteratedFDeriv ℝ 1 (iterDerivAlong ψ (Fin.tail s)) x
      (unitSeq (fun _ : Fin 1 => s 0)) = iteratedFDeriv ℝ (n + 1) ψ x (unitSeq s) := by
    intro x
    change iterDerivAlong (iterDerivAlong ψ (Fin.tail s)) (fun _ : Fin 1 => s 0) x
      = iterDerivAlong ψ s x
    rw [iterDerivAlong_one, iterDerivAlong_succ_left hψn s x]
  simp only [hpt] at e1
  have e3 : ∫ x, iterDerivAlong ψ (Fin.tail s) x • (g : (Fin d → ℝ) → ℝ) x ∂μU d U
      = (-1 : ℝ) ^ n • ∫ x, ψ x • (h : (Fin d → ℝ) → ℝ) x ∂μU d U := by
    have h12 := e1.symm.trans e2
    simp only [smul_eq_mul] at h12 ⊢
    linear_combination (-1 : ℝ) * h12
  change ∫ x, (g : (Fin d → ℝ) → ℝ) x • iterDerivAlong ψ (Fin.tail s) x ∂μU d U = _
  rw [← e3]
  congr 1
  funext x
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean`
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section toLower
variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)
end toLower
section derivElem
variable {k : ℕ} {p : ℝ≥0∞}
/-- `((1 : ℕ+) : ℕ)` is bounded above by `k + 1`. -/
theorem one_le_succ_pnat (k : ℕ) : ((1 : ℕ+) : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)

/-- The weak derivative of `∂ᵢu` along `s` is the weak derivative of `u` along `Fin.cons i s`.
-/
theorem WkpU.isWeakMultiDerivU_weakDerivClass_cons (u : WkpU d (k + 1) p U hU) (i : Fin d)
    {n : ℕ} (hn : n + 1 ≤ k + 1) (s : Fin n → Fin d) :
    IsWeakMultiDerivU U s (WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i))
      (WkpU.weakDerivClass u ⟨n + 1, Nat.succ_pos n⟩ hn (Fin.cons i s)) := by
  have hg : IsWeakMultiDerivU U (fun _ : Fin 1 => (Fin.cons i s : Fin (n + 1) → Fin d) 0) u.val
      (WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i)) := by
    rw [Fin.cons_zero]
    exact WeakmultiderivU_spec U u.val (fun _ : Fin 1 => i)
      (WkpU.hasWeakDeriv u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i))
  have hh : IsWeakMultiDerivU U (Fin.cons i s : Fin (n + 1) → Fin d) u.val
      (WkpU.weakDerivClass u ⟨n + 1, Nat.succ_pos n⟩ hn (Fin.cons i s)) :=
    WeakmultiderivU_spec U u.val (Fin.cons i s)
      (WkpU.hasWeakDeriv u ⟨n + 1, Nat.succ_pos n⟩ hn (Fin.cons i s))
  have h := isWeakMultiDerivU_tail (Fin.cons i s : Fin (n + 1) → Fin d) hg hh
  rw [Fin.tail_cons] at h
  exact h

/-- `∂ᵢu ∈ W^{k,p}(U)` for `u ∈ W^{k+1,p}(U)`.
-/
theorem WkpU.weakDerivClass_one_mem (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i) ∈ WkpU d k p U hU := by
  refine ⟨WkpU.weakDeriv_memLp u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i), ?_⟩
  rintro ⟨n, hpos⟩ hn s
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn' : n + 1 + 1 ≤ k + 1 := by
    have : n + 1 ≤ k := hn
    omega
  have hw := WkpU.isWeakMultiDerivU_weakDerivClass_cons u i hn' (s : Fin (n + 1) → Fin d)
  refine ⟨⟨_, hw⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU (s : Fin (n + 1) → Fin d) _ ⟨_, hw⟩ _ hw
  exact (memLp_congr_ae huniq).mpr
    (WkpU.weakDeriv_memLp u ⟨n + 1 + 1, Nat.succ_pos _⟩ hn' (Fin.cons i s))

/-- The first weak partial `∂ᵢu` of `u ∈ W^{k+1,p}(U)`, as an element of `W^{k,p}(U)`.
-/
noncomputable def WkpU.derivElem (u : WkpU d (k + 1) p U hU) (i : Fin d) : WkpU d k p U hU :=
  ⟨WkpU.weakDerivClass u 1 (one_le_succ_pnat k) (fun _ : Fin 1 => i),
    WkpU.weakDerivClass_one_mem u i⟩

end derivElem
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WkpUSuccInduction.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- `W^{k',p}(U) ⊆ W^{k,p}(U)` for `k ≤ k'`.
-/
theorem WkpU.mem_of_le {hU : IsOpen U} {k k' : ℕ} {p : ℝ≥0∞} (hkk' : k ≤ k') {f : Lp_locU d 1 U}
    (hf : f ∈ WkpU d k' p U hU) : f ∈ WkpU d k p U hU :=
  ⟨hf.1, fun n hn s => hf.2 n (le_trans hn hkk') s⟩

/-- `W^{0,p}(U) = Lᵖ(U)`.
-/
theorem mem_WkpU_zero_iff {hU : IsOpen U} {p : ℝ≥0∞} {f : Lp_locU d 1 U} :
    f ∈ WkpU d 0 p U hU ↔ MemLp (f : (Fin d → ℝ) → ℝ) p (μU d U) :=
  ⟨fun h => h.1, fun hf => ⟨hf, fun n hn _ => absurd (lt_of_lt_of_le n.pos hn) (lt_irrefl 0)⟩⟩

/-- `∂ᵢu` is the weak `∂ᵢ`-derivative of `u`.
-/
theorem WkpU.isWeakMultiDerivU_derivElem {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}
    (u : WkpU d (k + 1) p U hU) (i : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => i) u.val (WkpU.derivElem u i).val :=
  WeakmultiderivU_spec U u.val (fun _ => i) (WkpU.hasWeakDeriv u 1 (one_le_succ_pnat k) _)

/-- **Inductive characterisation of `W^{k+1,p}(U)`**: an `Lᵖ(U)` class whose weak first derivatives
exist and lie in `W^{k,p}(U)` belongs to `W^{k+1,p}(U)`.
-/
theorem mem_WkpU_succ_of_forall {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} {f : Lp_locU d 1 U}
    (hf : MemLp (f : (Fin d → ℝ) → ℝ) p (μU d U))
    (hD : ∀ i : Fin d, ∃ g : Lp_locU d 1 U,
      g ∈ WkpU d k p U hU ∧ IsWeakMultiDerivU U (fun _ : Fin 1 => i) f g) :
    f ∈ WkpU d (k + 1) p U hU := by
  refine ⟨hf, fun n hn s => ?_⟩
  obtain ⟨n, hn0⟩ := n
  change n ≤ k + 1 at hn
  change Fin n → Fin d at s
  cases n with
  | zero => exact absurd hn0 (lt_irrefl 0)
  | succ m =>
    obtain ⟨g, hg, hfg⟩ := hD (s 0)
    cases m with
    | zero =>
      have hs : (fun _ : Fin 1 => s 0) = s := funext fun j => by rw [Subsingleton.elim j 0]
      rw [hs] at hfg
      exact ⟨⟨g, hfg⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s f ⟨g, hfg⟩ g hfg)).mpr hg.1⟩
    | succ m' =>
      set m'' : ℕ+ := ⟨m' + 1, Nat.succ_pos _⟩ with hm''def
      have hm'' : ((m'' : ℕ+) : ℕ) ≤ k := Nat.le_of_succ_le_succ hn
      obtain ⟨hh, hhLp⟩ := hg.2 m'' hm'' (Fin.tail s)
      have hw : IsWeakMultiDerivU U s f (WeakmultiderivU U g (Fin.tail s) hh) :=
        isWeakMultiDerivU_cons s hfg (WeakmultiderivU_spec U g (Fin.tail s) hh)
      exact ⟨⟨_, hw⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s f ⟨_, hw⟩ _ hw)).mpr hhLp⟩

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProductHk.lean`
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- An a.e. statement for `μU d univ = volume.restrict univ` is an a.e. statement for `volume`.
-/
theorem ae_volume_of_ae_muU_univ {f g : (Fin d → ℝ) → ℝ} (h : f =ᵐ[μU d univ] g) :
    f =ᵐ[volume] g := by
  rwa [μU_univ] at h

/-- [tbnode: ref:61cfd38dfc4c565b6fbfd3a7] A continuous multiplier preserves `Lᵖ(U)` on a bounded open
set `U`.
-/
theorem memLp_contMul_of_isBounded (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f p (μU d U)) : MemLp (fun x => φ x * f x) p (μU d U) := by
  obtain ⟨K, hK⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  refine MemLp.mono' (hf.norm.const_mul (max K 0)) (hφ.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  rw [μU, ae_restrict_iff' hU.measurableSet]
  refine ae_of_all _ fun x hx => ?_
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (((hK x (subset_closure hx)).trans (le_max_left _ _)).trans' (le_of_eq (Real.norm_eq_abs _).symm))
    (abs_nonneg _)

/-- The coordinate derivative of a `C^∞` function is `C^∞`.
-/
theorem contDiff_fderiv_single {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
  (hφ.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const

/-- **Smooth multipliers preserve `W^{k,p}(U)` on bounded `U`**: `φ ∈ C^∞(ℝᵈ)` (not necessarily
compactly supported), `f ∈ W^{k,p}(U)` ⇒ `φ f ∈ W^{k,p}(U)`. This is the multiplier lemma needed to
transport higher Sobolev regularity along diffeomorphisms (the Jacobian coefficients are smooth but
not compactly supported).
-/
theorem contMul_mem_WkpU_of_mem {hU : IsOpen U} (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} :
    ∀ (k : ℕ) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : Lp_locU d 1 U},
      f ∈ WkpU d k p U hU → contMul (U := U) hφ.continuous f ∈ WkpU d k p U hU := by
  intro k
  induction k with
  | zero =>
    intro φ hφ f hf
    exact mem_WkpU_zero_iff.mpr ((memLp_congr_ae (contMul_coe _ f)).mpr
      (memLp_contMul_of_isBounded hU hUb hφ.continuous hf.1))
  | succ k ih =>
    intro φ hφ f hf
    refine mem_WkpU_succ_of_forall ((memLp_congr_ae (contMul_coe _ f)).mpr
      (memLp_contMul_of_isBounded hU hUb hφ.continuous hf.1)) fun i => ?_
    set u : WkpU d (k + 1) p U hU := ⟨f, hf⟩ with hu
    have hDφ : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (Pi.single i 1)) := contDiff_fderiv_single hφ i
    refine ⟨contMul (U := U) hφ.continuous (WkpU.derivElem u i).val +
      contMul (U := U) (continuous_partial hφ i) f, ?_, ?_⟩
    · have h1 : contMul (U := U) hφ.continuous (WkpU.derivElem u i).val ∈ WkpU d k p U hU :=
        ih hφ (WkpU.derivElem u i).property
      have h2 : contMul (U := U) hDφ.continuous f ∈ WkpU d k p U hU :=
        ih hDφ (WkpU.mem_of_le (Nat.le_succ k) hf)
      exact (WkpU d k p U hU).add_mem h1 h2
    · exact isWeakMultiDerivU_smooth_mul hU i (WkpU.isWeakMultiDerivU_derivElem u i) hφ

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/HkFourierEmbedding.lean`
open MeasureTheory Set Filter Topology SchwartzMap
open scoped ENNReal Laplacian ContDiff
noncomputable section
namespace Sobolev.HkFourier
variable {d : ℕ+}
/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)
/-- The coordinate map `ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)` as a measurable equivalence.
-/
abbrev toCoord : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

/-- `toCoord (d := d)` pushes `volume` forward to `volume`. -/
theorem measurePreserving_toCoord : MeasurePreserving (toCoord (d := d)) volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)

/-- If `f` belongs to $L^2$ with respect to `volume`, then `(fun x : E => ((f (toCoord x) : ℝ) :
ℂ))` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_toCoord_complex {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : E => ((f (toCoord x) : ℝ) : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' (hf.comp_measurePreserving measurePreserving_toCoord)

/-- The complexification of an `L²(ℝᵈ)` class in Euclidean coordinates.
-/
def toL2C (f : Lp_locU d 1 univ) (hf : MemLp (f : (Fin d → ℝ) → ℝ) 2 volume) :
    Lp ℂ 2 (volume : Measure E) :=
  (memLp_toCoord_complex hf).toLp _

section FiniteOrder
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
open FourierSobolevL2 FourierTransform

end FiniteOrder

end Sobolev.HkFourier
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/InteriorSmoothRepresentative.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingDomainEN.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
noncomputable section
namespace Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean`
open MeasureTheory ENNReal Filter Topology Set
namespace Sobolev.Affine
variable {d : ℕ+}
/-- The diagonal linear map `x ↦ (rᵢ xᵢ)ᵢ`.
-/
noncomputable def affLin (r : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => r i • ContinuousLinearMap.proj i

/-- `affLin r x i` equals `r i * x i`. -/
@[simp] theorem affLin_apply (r x : Fin d → ℝ) (i : Fin d) : affLin r x i = r i * x i := by
  simp [affLin]

/-- `affLin r (Pi.single i 1)` equals `r i • Pi.single i 1`. -/
theorem affLin_single (r : Fin d → ℝ) (i : Fin d) :
    affLin r (Pi.single i 1) = r i • Pi.single i 1 := by
  funext j
  simp only [affLin_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

/-- `((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))` equals
`Matrix.toLin' (Matrix.diagonal r)`. -/
theorem affLin_toLinearMap (r : Fin d → ℝ) :
    ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      = Matrix.toLin' (Matrix.diagonal r) := by
  apply LinearMap.ext
  intro x
  funext i
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- `LinearMap.det ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))`
equals `∏ i, r i`. -/
theorem det_affLin (r : Fin d → ℝ) :
    LinearMap.det ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      = ∏ i, r i := by
  rw [affLin_toLinearMap, LinearMap.det_toLin', Matrix.det_diagonal]

/-- The diagonal affine map `A x = x₀ + (rᵢ xᵢ)ᵢ`.
-/
noncomputable def affMap (x₀ r : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ := x₀ + affLin r x

/-- `affMap x₀ r x i` equals `x₀ i + r i * x i`. -/
theorem affMap_apply (x₀ r x : Fin d → ℝ) (i : Fin d) : affMap x₀ r x i = x₀ i + r i * x i := by
  simp [affMap]

/-- The inverse affine map `A⁻¹ y = ((yᵢ − x₀ᵢ)/rᵢ)ᵢ`.
-/
noncomputable def affInv (x₀ r : Fin d → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  affLin (fun i => (r i)⁻¹) (y - x₀)

/-- `affInv x₀ r y i` equals `(r i)⁻¹ * (y i - x₀ i)`. -/
theorem affInv_apply (x₀ r y : Fin d → ℝ) (i : Fin d) :
    affInv x₀ r y i = (r i)⁻¹ * (y i - x₀ i) := by
  simp [affInv]

/-- If `∀ i, r i ≠ 0`, then `affInv x₀ r (affMap x₀ r x)` equals `x`. -/
theorem affInv_affMap {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (x : Fin d → ℝ) :
    affInv x₀ r (affMap x₀ r x) = x := by
  funext i
  rw [affInv_apply, affMap_apply, add_sub_cancel_left, inv_mul_cancel_left₀ (hr i)]

/-- If `∀ i, r i ≠ 0`, then `affMap x₀ r (affInv x₀ r y)` equals `y`. -/
theorem affMap_affInv {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (y : Fin d → ℝ) :
    affMap x₀ r (affInv x₀ r y) = y := by
  funext i
  rw [affMap_apply, affInv_apply, mul_inv_cancel_left₀ (hr i)]
  ring

/-- `affMap x₀ r` is continuous. -/
theorem continuous_affMap (x₀ r : Fin d → ℝ) : Continuous (affMap x₀ r) :=
  continuous_const.add (affLin r).continuous

/-- `affInv x₀ r` is continuous. -/
theorem continuous_affInv (x₀ r : Fin d → ℝ) : Continuous (affInv x₀ r) :=
  (affLin _).continuous.comp (continuous_id.sub continuous_const)

/-- `affMap x₀ r` is of differentiability order `n`. -/
theorem contDiff_affMap (x₀ r : Fin d → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (affMap x₀ r) :=
  contDiff_const.add (affLin r).contDiff

/-- `affMap x₀ r` is measurable. -/
theorem measurable_affMap (x₀ r : Fin d → ℝ) : Measurable (affMap x₀ r) :=
  (continuous_affMap x₀ r).measurable

/-- If `∀ i, r i ≠ 0`, then `affMap x₀ r` is injective. -/
theorem injective_affMap {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) :
    Function.Injective (affMap x₀ r) :=
  Function.LeftInverse.injective (affInv_affMap hr)

/-- `A` as a homeomorphism of `ℝᵈ`.
-/
noncomputable def affHomeo (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := affMap x₀ r
  invFun := affInv x₀ r
  left_inv := affInv_affMap hr
  right_inv := affMap_affInv hr
  continuous_toFun := continuous_affMap x₀ r
  continuous_invFun := continuous_affInv x₀ r

/-- If `∀ i, 0 < r i`, then `∏ i, r i` is positive. -/
theorem prod_pos_of_pos {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) : 0 < ∏ i, r i :=
  Finset.prod_pos fun i _ => hr i

/-- `A_* vol = (∏ᵢ rᵢ)⁻¹ • vol`.
-/
theorem map_affMap_volume (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    Measure.map (affMap x₀ r) (volume : Measure (Fin d → ℝ))
      = ENNReal.ofReal (∏ i, r i)⁻¹ • volume := by
  haveI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin d)
  have hprod : 0 < ∏ i, r i := prod_pos_of_pos hr
  have hdet : LinearMap.det
      ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [det_affLin]; exact hprod.ne'
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ)) hdet
  have h2 : affMap x₀ r = (fun y : Fin d → ℝ => x₀ + y) ∘
      ⇑((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := rfl
  have hmeas : Measurable
      ⇑((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
    (affLin r).continuous.measurable
  rw [h2, ← Measure.map_map (measurable_const_add x₀) hmeas, h1,
    Measure.map_smul _ (measurable_const_add x₀).aemeasurable, map_add_left_eq_self, det_affLin, abs_of_pos (inv_pos.mpr hprod)]

/-- `A_* (vol|_V) = (∏ᵢ rᵢ)⁻¹ • vol|_U` for `V = A⁻¹(U)`.
-/
theorem map_affMap_muU (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {U V : Set (Fin d → ℝ)} (hU : MeasurableSet U) (hVeq : affMap x₀ r ⁻¹' U = V) :
    Measure.map (affMap x₀ r) (μU d V) = ENNReal.ofReal (∏ i, r i)⁻¹ • μU d U := by
  simp only [μU]
  rw [← hVeq, ← Measure.restrict_map (measurable_affMap x₀ r) hU, map_affMap_volume x₀ hr,
    Measure.restrict_smul]

variable {x₀ r : Fin d → ℝ} {U V : Set (Fin d → ℝ)}
/-- `∂ˢ(φ ∘ A)(x) = (∏ⱼ r_{sⱼ}) ∂ˢφ(Ax)` for the coordinate multi-index `s`.
-/
theorem iteratedFDeriv_comp_affMap {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ n φ)
    (x : Fin d → ℝ) (s : Fin n → Fin d) :
    iteratedFDeriv ℝ n (φ ∘ affMap x₀ r) x (unitSeq s)
      = (∏ j, r (s j)) • iteratedFDeriv ℝ n φ (affMap x₀ r x) (unitSeq s) := by
  have hφ' : ContDiff ℝ n (fun z => φ (x₀ + z)) := hφ.comp (contDiff_const.add contDiff_id)
  have h1 : φ ∘ affMap x₀ r = (fun z => φ (x₀ + z)) ∘ (affLin r) := rfl
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (affLin r) hφ' x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  have h2 : (fun j => affLin r (unitSeq s j)) = fun j => r (s j) • unitSeq s j := by
    funext j; exact affLin_single r (s j)
  rw [h2, ContinuousMultilinearMap.map_smul_univ]
  rfl

variable {k : ℕ} {p : ℝ≥0∞}
end Sobolev.Affine
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LocalSobolevFunctions.lean`
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section cutoff
variable {p : ℝ≥0∞} {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ} {ζ : (Fin d → ℝ) → ℝ}
end cutoff
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/HalfSpaceHigherReflection.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Sobolev.Babich
open Sobolev.Affine
variable {d : ℕ+}
/-- Translation part of the dilation `xᵢ ↦ c + t(xᵢ − c)`.
-/
def dilX0 (i : Fin d) (c t : ℝ) : Fin d → ℝ := Pi.single i (c * (1 - t))

/-- Scaling part of the dilation: `t` in coordinate `i`, `1` elsewhere.
-/
def dilR (i : Fin d) (t : ℝ) : Fin d → ℝ := Function.update (fun _ : Fin d => (1 : ℝ)) i t

/-- `dilR i t i` equals `t`. -/
theorem dilR_apply_self (i : Fin d) (t : ℝ) : dilR i t i = t := Function.update_self _ _ _

/-- If `j ≠ i`, then `dilR i t j` equals one. -/
theorem dilR_apply_of_ne (i : Fin d) (t : ℝ) {j : Fin d} (h : j ≠ i) : dilR i t j = 1 :=
  Function.update_of_ne h _ _

/-- If `0 < t`, then `dilR i t j` is positive. -/
theorem dilR_pos (i : Fin d) {t : ℝ} (ht : 0 < t) (j : Fin d) : 0 < dilR i t j := by
  by_cases h : j = i
  · subst h; rw [dilR_apply_self]; exact ht
  · rw [dilR_apply_of_ne i t h]; exact one_pos

/-- If `t ≠ 0`, then `dilR i t j` is nonzero. -/
theorem dilR_ne_zero (i : Fin d) {t : ℝ} (ht : t ≠ 0) (j : Fin d) : dilR i t j ≠ 0 := by
  by_cases h : j = i
  · subst h; rw [dilR_apply_self]; exact ht
  · rw [dilR_apply_of_ne i t h]; exact one_ne_zero

/-- `∏ j, dilR i t j` equals `t`. -/
theorem prod_dilR (i : Fin d) (t : ℝ) : ∏ j, dilR i t j = t := by
  rw [Fintype.prod_eq_single i fun j hj => dilR_apply_of_ne i t hj, dilR_apply_self]

/-- The dilation `xᵢ ↦ c + t (xᵢ − c)` (other coordinates fixed).
-/
def dil (i : Fin d) (c t : ℝ) : (Fin d → ℝ) → (Fin d → ℝ) := affMap (dilX0 i c t) (dilR i t)

/-- `dil i c t x i` equals `c + t * (x i - c)`. -/
theorem dil_apply_self (i : Fin d) (c t : ℝ) (x : Fin d → ℝ) : dil i c t x i = c + t * (x i - c) := by
  simp only [dil, affMap_apply, dilX0, Pi.single_eq_same, dilR_apply_self]; ring

/-- If `j ≠ i`, then `dil i c t x j` equals `x j`. -/
theorem dil_apply_of_ne (i : Fin d) (c t : ℝ) (x : Fin d → ℝ) {j : Fin d} (h : j ≠ i) :
    dil i c t x j = x j := by
  simp only [dil, affMap_apply, dilX0, Pi.single_eq_of_ne h, dilR_apply_of_ne i t h, zero_add,
    one_mul]

/-- The scaled reflection `S_t = reflect ∘ dil_t`: `(S_t x)ᵢ = c − t (xᵢ − c)`.
-/
def sRefl (i : Fin d) (c t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := reflect i c (dil i c t x)

/-- `sRefl i c t x i` equals `c - t * (x i - c)`. -/
theorem sRefl_apply_self (i : Fin d) (c t : ℝ) (x : Fin d → ℝ) :
    sRefl i c t x i = c - t * (x i - c) := by
  rw [sRefl, reflect_apply_self, dil_apply_self]; ring

/-- If `j ≠ i`, then `sRefl i c t x j` equals `x j`. -/
theorem sRefl_apply_of_ne (i : Fin d) (c t : ℝ) (x : Fin d → ℝ) {j : Fin d} (h : j ≠ i) :
    sRefl i c t x j = x j := by
  rw [sRefl, reflect_apply_of_ne i c _ h, dil_apply_of_ne i c t x h]

/-- The inverse `S_t⁻¹ = dil_{1/t} ∘ reflect`.
-/
def sReflInv (i : Fin d) (c t : ℝ) (y : Fin d → ℝ) : Fin d → ℝ := dil i c t⁻¹ (reflect i c y)

/-- `sReflInv i c t y i` equals `c - t⁻¹ * (y i - c)`. -/
theorem sReflInv_apply_self (i : Fin d) (c t : ℝ) (y : Fin d → ℝ) :
    sReflInv i c t y i = c - t⁻¹ * (y i - c) := by
  rw [sReflInv, dil_apply_self, reflect_apply_self]; ring

/-- If `j ≠ i`, then `sReflInv i c t y j` equals `y j`. -/
theorem sReflInv_apply_of_ne (i : Fin d) (c t : ℝ) (y : Fin d → ℝ) {j : Fin d} (h : j ≠ i) :
    sReflInv i c t y j = y j := by
  rw [sReflInv, dil_apply_of_ne i c _ _ h, reflect_apply_of_ne i c _ h]

/-- If `t ≠ 0`, then `sRefl i c t (sReflInv i c t y)` equals `y`. -/
theorem sRefl_sReflInv (i : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) (y : Fin d → ℝ) :
    sRefl i c t (sReflInv i c t y) = y := by
  funext j
  by_cases h : j = i
  · subst h; rw [sRefl_apply_self, sReflInv_apply_self]; field_simp; ring
  · rw [sRefl_apply_of_ne i c t _ h, sReflInv_apply_of_ne i c t y h]

/-- If `t ≠ 0`, then `sReflInv i c t (sRefl i c t x)` equals `x`. -/
theorem sReflInv_sRefl (i : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) (x : Fin d → ℝ) :
    sReflInv i c t (sRefl i c t x) = x := by
  funext j
  by_cases h : j = i
  · subst h; rw [sReflInv_apply_self, sRefl_apply_self]; field_simp; ring
  · rw [sReflInv_apply_of_ne i c t _ h, sRefl_apply_of_ne i c t x h]

/-- `dil i c t` is smooth. -/
theorem contDiff_dil (i : Fin d) (c t : ℝ) : ContDiff ℝ ∞ (dil i c t) := contDiff_affMap _ _

/-- `sRefl i c t` is smooth. -/
theorem contDiff_sRefl (i : Fin d) (c t : ℝ) : ContDiff ℝ ∞ (sRefl i c t) :=
  (contDiff_reflect i c).comp (contDiff_dil i c t)

/-- `sReflInv i c t` is smooth. -/
theorem contDiff_sReflInv (i : Fin d) (c t : ℝ) : ContDiff ℝ ∞ (sReflInv i c t) :=
  (contDiff_dil i c t⁻¹).comp (contDiff_reflect i c)

/-- `sRefl i c t` is continuous. -/
theorem continuous_sRefl (i : Fin d) (c t : ℝ) : Continuous (sRefl i c t) :=
  (contDiff_sRefl i c t).continuous

/-- `sReflInv i c t` is continuous. -/
theorem continuous_sReflInv (i : Fin d) (c t : ℝ) : Continuous (sReflInv i c t) :=
  (contDiff_sReflInv i c t).continuous

/-- `S_t` as a homeomorphism (`t ≠ 0`).
-/
def sReflHomeo (i : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := sRefl i c t
  invFun := sReflInv i c t
  left_inv := sReflInv_sRefl i c ht
  right_inv := sRefl_sReflInv i c ht
  continuous_toFun := continuous_sRefl i c t
  continuous_invFun := continuous_sReflInv i c t

/-- If `t ≠ 0`, then `sRefl i c t` is a measurable embedding. -/
theorem measurableEmbedding_sRefl (i : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    MeasurableEmbedding (sRefl i c t) :=
  (sReflHomeo i c ht).toMeasurableEquiv.measurableEmbedding

/-- `reflect i c '' s` equals `reflect i c ⁻¹' s`. -/
theorem reflect_image_eq_preimage (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ)) :
    reflect i c '' s = reflect i c ⁻¹' s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, reflect_reflect]; exact hx
  · intro hy
    exact ⟨reflect i c y, hy, reflect_reflect i c y⟩

/-- If `t ≠ 0`, then `affMap (dilX0 i c t) (dilR i t) ⁻¹' (dil i c t '' s)` equals `s`. -/
theorem dil_image_eq (i : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) (s : Set (Fin d → ℝ)) :
    affMap (dilX0 i c t) (dilR i t) ⁻¹' (dil i c t '' s) = s :=
  (injective_affMap (dilR_ne_zero i ht)).preimage_image s

/-- If `t ≠ 0` and `s` is measurable, then `dil i c t '' s` is measurable. -/
theorem measurableSet_image_dil (i : Fin d) (c : ℝ) {t : ℝ} (ht : t ≠ 0) {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) : MeasurableSet (dil i c t '' s) :=
  (affHomeo (dilX0 i c t) (dilR_ne_zero i ht)).toMeasurableEquiv.measurableEmbedding
    |>.measurableSet_image.mpr hs

/-- `(S_t)_* (vol|_s) = t⁻¹ · vol|_{S_t '' s}` for `t > 0`.
-/
theorem map_sRefl_restrict (i : Fin d) (c : ℝ) {t : ℝ} (ht : 0 < t) {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) :
    Measure.map (sRefl i c t) (volume.restrict s)
      = ENNReal.ofReal t⁻¹ • volume.restrict (sRefl i c t '' s) := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : Measure.map (dil i c t) (volume.restrict s)
      = ENNReal.ofReal t⁻¹ • volume.restrict (dil i c t '' s) := by
    have := map_affMap_muU (dilX0 i c t) (dilR_pos i ht) (measurableSet_image_dil i c ht0 hs)
      (dil_image_eq i c ht0 s)
    rw [prod_dilR] at this
    exact this
  have h2 : Measure.map (reflect i c) (volume.restrict (dil i c t '' s))
      = volume.restrict (reflect i c ⁻¹' (dil i c t '' s)) :=
    (measurePreserving_reflect_restrict i c _).map_eq
  have hcomp : sRefl i c t = reflect i c ∘ dil i c t := rfl
  have hmd : Measurable (dil i c t) := measurable_affMap _ _
  rw [hcomp, ← Measure.map_map (measurable_reflect i c) hmd, h1,
    Measure.map_smul _ (measurable_reflect i c).aemeasurable, h2, ← reflect_image_eq_preimage, ← image_comp]

/-- If `0 < t` and `s` is measurable, then the map `fun x => F (sRefl i c t x)` belongs to $L^{p}$
with respect to `volume.restrict s` if and only if `F` belongs to $L^{p}$ with respect to
`volume.restrict (sRefl i c t '' s)`. -/
theorem memLp_comp_sRefl_iff (i : Fin d) (c : ℝ) {t : ℝ} (ht : 0 < t) {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) (F : (Fin d → ℝ) → ℝ) (p : ℝ≥0∞) :
    MemLp (fun x => F (sRefl i c t x)) p (volume.restrict s) ↔
      MemLp F p (volume.restrict (sRefl i c t '' s)) := by
  have h := (measurableEmbedding_sRefl i c ht.ne').memLp_map_measure_iff (g := F) (p := p)
    (μ := volume.restrict s)
  rw [map_sRefl_restrict i c ht hs] at h
  constructor
  · intro hF
    have h1 := h.mpr hF
    have := h1.smul_measure (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
    rwa [smul_smul, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one,
      one_smul] at this
  · intro hF
    exact h.mp (hF.smul_measure ENNReal.ofReal_ne_top)

/-- Sign of the normal coordinate under `S_t`: `σ((S_t x)ᵢ − c) = −t σ(xᵢ − c)`.
-/
theorem sigma_sRefl (i : Fin d) (c σ t : ℝ) (x : Fin d → ℝ) :
    σ * (sRefl i c t x i - c) = -(t * (σ * (x i - c))) := by
  rw [sRefl_apply_self]; ring

/-- The scaling factors `t_j = 1/(j+1) ∈ (0, 1]`.
-/
def tj (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- `tj j` is positive. -/
theorem tj_pos (j : ℕ) : 0 < tj j := by unfold tj; positivity

/-- `tj j` is bounded above by `1`. -/
theorem tj_le_one (j : ℕ) : tj j ≤ 1 := by
  unfold tj
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

section Ext
variable (i : Fin d) (c σ : ℝ)
/-- The negative side `{σ(xᵢ − c) < 0}` of the hyperplane.
-/
abbrev negSide : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0}

/-- The positive side `{σ(xᵢ − c) > 0}` of the hyperplane.
-/
abbrev posSide : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)}

/-- `negSide i c σ` is open. -/
theorem isOpen_negSide : IsOpen (negSide i c σ) := isOpen_lt (by fun_prop) continuous_const

/-- `posSide i c σ` is open. -/
theorem isOpen_posSide : IsOpen (posSide i c σ) := isOpen_lt continuous_const (by fun_prop)

/-- If `0 < t` and `x ∈ posSide i c σ`, then `sRefl i c t x` belongs to `negSide i c σ`. -/
theorem sRefl_mem_negSide {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posSide i c σ) :
    sRefl i c t x ∈ negSide i c σ := by
  show σ * (sRefl i c t x i - c) < 0
  rw [sigma_sRefl]
  have hx' : 0 < σ * (x i - c) := hx
  nlinarith

/-- **The higher-order reflection** `E_λ f`: `f` on the negative side, `Σⱼ λⱼ f ∘ S_{t_j}` on the
positive side.
-/
def ext {K : ℕ} (lam : Fin K → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (negSide i c σ).indicator f x +
    (posSide i c σ).indicator (fun y => ∑ j, lam j * f (sRefl i c (tj j) y)) x

/-- The coefficients of `∂ₖ(E_λ f)`: unchanged tangentially, `−λⱼ t_j` in the normal direction.
-/
def coef (k : Fin d) {K : ℕ} (lam : Fin K → ℝ) : Fin K → ℝ :=
  fun j => if k = i then -(lam j * tj j) else lam j

/-- The geometric hypothesis on `V`: the scaled reflections `S_t`, `0 < t ≤ 1`, map the positive
part of `V` into `V`.
-/
def GoodBox (V : Set (Fin d → ℝ)) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ V ∩ posSide i c σ, sRefl i c t x ∈ V

/-- If `GoodBox i c σ V`, then `sRefl i c (tj j) '' (V ∩ posSide i c σ)` is contained in `V ∩
negSide i c σ`. -/
theorem GoodBox.image_subset {V : Set (Fin d → ℝ)} (hVS : GoodBox i c σ V) (j : ℕ) :
    sRefl i c (tj j) '' (V ∩ posSide i c σ) ⊆ V ∩ negSide i c σ := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨hVS _ (tj_pos j) (tj_le_one j) x hx, sRefl_mem_negSide i c σ (tj_pos j) hx.2⟩

section Classes
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Set (Fin d → ℝ)}
omit [Fact (1 ≤ p)] in
/-- `E_λ f ∈ Lᵖ(V)` for `f ∈ Lᵖ(V ∩ H)`.
-/
theorem memLp_ext (hV : IsOpen V) (hVS : GoodBox i c σ V) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f p (μU d (V ∩ negSide i c σ))) {K : ℕ} (lam : Fin K → ℝ) :
    MemLp (ext i c σ lam f) p (μU d V) := by
  have hHm : MeasurableSet (negSide i c σ) := (isOpen_negSide i c σ).measurableSet
  have hH'm : MeasurableSet (posSide i c σ) := (isOpen_posSide i c σ).measurableSet
  have hV'm : MeasurableSet (V ∩ posSide i c σ) := hV.measurableSet.inter hH'm
  unfold ext
  refine MemLp.add ?_ ?_
  · change MemLp ((negSide i c σ).indicator f) p (μU d V)
    rw [memLp_indicator_iff_restrict hHm.nullMeasurableSet, μU, Measure.restrict_restrict hHm, inter_comm]
    exact hf
  · change MemLp ((posSide i c σ).indicator (fun x => ∑ j, lam j * f (sRefl i c (tj j) x))) p (μU d V)
    rw [memLp_indicator_iff_restrict hH'm.nullMeasurableSet, μU, Measure.restrict_restrict hH'm, inter_comm]
    refine memLp_finsetSum _ fun j _ => MemLp.const_mul ?_ (lam j)
    exact (memLp_comp_sRefl_iff i c (tj_pos j) hV'm f p).mpr
      (hf.mono_measure (Measure.restrict_mono (GoodBox.image_subset i c σ hVS j) le_rfl))

/-- The `L¹_loc(V)` class of `E_λ f`.
-/
def extClass (hV : IsOpen V) (hVS : GoodBox i c σ V) {f : Lp_locU d 1 (V ∩ negSide i c σ)}
    (hf : MemLp (f : (Fin d → ℝ) → ℝ) p (μU d (V ∩ negSide i c σ))) {K : ℕ} (lam : Fin K → ℝ) :
    Lp_locU d 1 V :=
  Lp_locU.ofLocallyIntegrableOn hV
    (locallyIntegrableOn_of_memLp hV Fact.out (memLp_ext i c σ hV hVS hf lam))

/-- The Vandermonde conditions `Σⱼ λⱼ (−t_j)^l = 1` for `l < k`.
-/
def VandCond (K k : ℕ) (lam : Fin K → ℝ) : Prop := ∀ l < k, ∑ j, lam j * (-(tj j)) ^ l = 1

/-- If `VandCond K (k + 1) lam`, then `∑ j, lam j` equals one. -/
theorem VandCond.sum_eq_one {K k : ℕ} {lam : Fin K → ℝ} (h : VandCond K (k + 1) lam) :
    ∑ j, lam j = 1 := by
  have := h 0 (Nat.succ_pos k)
  simpa using this

/-- Differentiating the extension coefficients lowers the order of the Vandermonde moment
conditions by one. -/
theorem VandCond.coef {K k : ℕ} {lam : Fin K → ℝ} (h : VandCond K (k + 1) lam) (kk : Fin d) :
    VandCond K k (coef i kk lam) := by
  intro l hl
  unfold Babich.coef
  by_cases hk : kk = i
  · simp only [if_pos hk]
    have := h (l + 1) (by omega)
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  · simp only [if_neg hk]
    exact h l (by omega)

end Classes

end Ext
end Sobolev.Babich
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
/-- Multiplication by a smooth function preserves `C_c^∞(U)`.
-/
theorem smooth_mul_mem_Cc_inftyU' {U : Set (Fin d → ℝ)} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    (fun x => ζ x * φ x) ∈ Cc_inftyU d U := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  exact ⟨hc.mul_left, tsupport_mul_subset_right.trans hsub, hζ.mul hsm⟩

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
namespace Sobolev
variable {d : ℕ+}
/-- A `C^∞` volume-preserving diffeomorphism `Ψ` of `ℝᵈ` with explicit inverse `Φ`, together with
the Piola identity `Σⱼ ∂ⱼ Mᵢⱼ = 0` for the coefficients `Mᵢⱼ(x) = ∂ᵢΨⱼ(Φ x)`.
-/
structure VolDiffeo (d : ℕ+) where
  /-- The map `Ψ` (from the new coordinates to the old ones). -/
  toFun : (Fin d → ℝ) → (Fin d → ℝ)
  /-- The inverse map `Φ`. -/
  invFun : (Fin d → ℝ) → (Fin d → ℝ)
  /-- For every `z`, `invFun (toFun z)` equals `z`. -/
  left_inv : ∀ z, invFun (toFun z) = z
  /-- For every `x`, `toFun (invFun x)` equals `x`. -/
  right_inv : ∀ x, toFun (invFun x) = x
  /-- `toFun` is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- `invFun` is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ invFun
  /-- `toFun` pushes `volume` forward to `volume`. -/
  measurePreserving : MeasurePreserving toFun volume volume
  /-- The Piola identity for the Jacobian coefficients `x ↦ ∂ᵢΨⱼ(Φ x)`. -/
  piola : ∀ (x : Fin d → ℝ) (i : Fin d),
    ∑ j, fderiv ℝ (fun y => fderiv ℝ toFun (invFun y) (Pi.single i 1) j) x (Pi.single j 1) = 0

namespace VolDiffeo
/-- `(1 : WithTop ℕ∞)` is bounded above by `∞`. -/
theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

/-- `(∞ : WithTop ℕ∞)` is nonzero. -/
theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  exact_mod_cast (WithTop.top_ne_zero : (⊤ : ℕ∞) ≠ 0)

/-- `(∞ : WithTop ℕ∞) + 1` is bounded above by `∞`. -/
theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  have h : ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_add, top_add]
  exact_mod_cast h.le

variable (D : VolDiffeo d)
/-- `D.toFun` is differentiable. -/
theorem differentiable_toFun : Differentiable ℝ D.toFun := D.contDiff.differentiable infty_ne_zero

/-- `D.invFun` is differentiable. -/
theorem differentiable_invFun : Differentiable ℝ D.invFun :=
  D.contDiff_inv.differentiable infty_ne_zero

/-- `D.toFun` is continuous. -/
theorem continuous_toFun : Continuous D.toFun := D.contDiff.continuous

/-- `D.invFun` is continuous. -/
theorem continuous_invFun : Continuous D.invFun := D.contDiff_inv.continuous

/-- The underlying homeomorphism.
-/
def toHomeomorph : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := D.toFun
  invFun := D.invFun
  left_inv := D.left_inv
  right_inv := D.right_inv
  continuous_toFun := D.continuous_toFun
  continuous_invFun := D.continuous_invFun

/-- `D.toFun` is a measurable embedding. -/
theorem measurableEmbedding : MeasurableEmbedding D.toFun :=
  D.toHomeomorph.measurableEmbedding

/-- `D.toFun ⁻¹' s` equals `D.invFun '' s`. -/
theorem preimage_toFun_eq_image (s : Set (Fin d → ℝ)) : D.toFun ⁻¹' s = D.invFun '' s := by
  ext z
  constructor
  · intro hz
    exact ⟨D.toFun z, hz, D.left_inv z⟩
  · rintro ⟨x, hx, rfl⟩
    show D.toFun (D.invFun x) ∈ s
    rw [D.right_inv]
    exact hx

/-- If `U` is bounded, then `D.toFun ⁻¹' U` is bounded. -/
theorem isBounded_preimage {U : Set (Fin d → ℝ)} (hU : IsBounded U) :
    IsBounded (D.toFun ⁻¹' U) := by
  rw [preimage_toFun_eq_image]
  exact (hU.isCompact_closure.image D.continuous_invFun).isBounded.subset
    (image_mono subset_closure)

/-- The Jacobian coefficients `Mᵢⱼ(x) = ∂ᵢΨⱼ(Φ x)`.
-/
def coef (i j : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ D.toFun (D.invFun x) (Pi.single i 1) j

/-- `D.coef i j` is smooth. -/
theorem contDiff_coef (i j : Fin d) : ContDiff ℝ ∞ (D.coef i j) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ D.toFun) := D.contDiff.fderiv_right infty_add_one_le
  have h2 : ContDiff ℝ ∞ fun x => fderiv ℝ D.toFun (D.invFun x) (Pi.single i 1) :=
    (h1.comp D.contDiff_inv).clm_apply contDiff_const
  exact (contDiff_apply ℝ (fun _ => ℝ) j).comp h2

/-- `D.coef i j` is continuous. -/
theorem continuous_coef (i j : Fin d) : Continuous (D.coef i j) :=
  (D.contDiff_coef i j).continuous

/-- `D.coef i j` is differentiable. -/
theorem differentiable_coef (i j : Fin d) : Differentiable ℝ (D.coef i j) :=
  (D.contDiff_coef i j).differentiable infty_ne_zero

/-- The Piola identity in terms of `coef`.
-/
theorem sum_fderiv_coef (x : Fin d → ℝ) (i : Fin d) :
    ∑ j, fderiv ℝ (D.coef i j) x (Pi.single j 1) = 0 :=
  D.piola x i

/-- **Chain rule**: `∂ᵢφ(Φ x) = Σⱼ Mᵢⱼ(x) ∂ⱼ(φ ∘ Φ)(x)` (from `φ = (φ ∘ Φ) ∘ Ψ`).
-/
theorem fderiv_apply_invFun {φ : (Fin d → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (x : Fin d → ℝ)
    (i : Fin d) :
    fderiv ℝ φ (D.invFun x) (Pi.single i 1)
      = ∑ j, D.coef i j x * fderiv ℝ (φ ∘ D.invFun) x (Pi.single j 1) := by
  have hcomp : (φ ∘ D.invFun) ∘ D.toFun = φ := by
    funext z
    simp only [Function.comp_apply, D.left_inv]
  have hψ : DifferentiableAt ℝ (φ ∘ D.invFun) (D.toFun (D.invFun x)) :=
    (hφ.comp D.differentiable_invFun).differentiableAt
  have hΨ : DifferentiableAt ℝ D.toFun (D.invFun x) := D.differentiable_toFun.differentiableAt
  have h1 : fderiv ℝ φ (D.invFun x) (Pi.single i 1)
      = fderiv ℝ (φ ∘ D.invFun) x (fderiv ℝ D.toFun (D.invFun x) (Pi.single i 1)) := by
    conv_lhs => rw [← hcomp]
    rw [fderiv_comp _ hψ hΨ, ContinuousLinearMap.comp_apply, D.right_inv]
  rw [h1]
  set v := fderiv ℝ D.toFun (D.invFun x) (Pi.single i 1) with hv
  have hsum : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

variable {U V : Set (Fin d → ℝ)}
/-- `φ ∘ Φ ∈ C_c^∞(U)` for `φ ∈ C_c^∞(V)`, `V = Ψ⁻¹(U)`.
-/
theorem comp_invFun_mem_Cc_inftyU (hVeq : D.toFun ⁻¹' U = V) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d V) : φ ∘ D.invFun ∈ Cc_inftyU d U := by
  obtain ⟨hc, hs, hsm⟩ := hφ
  refine ⟨hc.comp_homeomorph D.toHomeomorph.symm, ?_, hsm.comp D.contDiff_inv⟩
  have h1 : tsupport (φ ∘ D.invFun) ⊆ D.invFun ⁻¹' tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ hx)
      ((isClosed_tsupport φ).preimage D.continuous_invFun)
  refine h1.trans fun x hx => ?_
  have h2 : D.invFun x ∈ V := hs hx
  rw [← hVeq] at h2
  have h3 : D.toFun (D.invFun x) ∈ U := h2
  rwa [D.right_inv] at h3

/-- If `D.toFun ⁻¹' U = V`, then `D.toFun` pushes `μU d V` forward to `μU d U`. -/
theorem measurePreserving_restrict (hVeq : D.toFun ⁻¹' U = V) :
    MeasurePreserving D.toFun (μU d V) (μU d U) := by
  rw [← hVeq]
  exact D.measurePreserving.restrict_preimage_emb D.measurableEmbedding U

/-- Change of variables: `∫_V F ∘ Ψ = ∫_U F`.
-/
theorem setIntegral_comp (hVeq : D.toFun ⁻¹' U = V) (F : (Fin d → ℝ) → ℝ) :
    ∫ z, F (D.toFun z) ∂(μU d V) = ∫ x, F x ∂(μU d U) := by
  subst hVeq
  exact D.measurePreserving.setIntegral_preimage_emb D.measurableEmbedding F U

/-- Transport of a.e. equalities along `Ψ`.
-/
theorem ae_comp (hVeq : D.toFun ⁻¹' U = V) {F G : (Fin d → ℝ) → ℝ} (h : F =ᵐ[μU d U] G) :
    (fun z => F (D.toFun z)) =ᵐ[μU d V] fun z => G (D.toFun z) :=
  (D.measurePreserving_restrict hVeq).quasiMeasurePreserving.ae_eq_comp h

/-- Integrability of `f · c` for `f ∈ L¹_loc(U)` and a test function `c ∈ C_c^∞(U)`.
-/
theorem integrable_Lploc_mul_Cc (hU : IsOpen U) (f : Lp_locU d 1 U) {c : (Fin d → ℝ) → ℝ}
    (hc : c ∈ Cc_inftyU d U) :
    Integrable (fun x => (f : (Fin d → ℝ) → ℝ) x * c x) (μU d U) := by
  have h := (IntMulLocalintComp U (LplocLocallyIntegU d 1 le_rfl U hU f.2) hc.1 hc.2.1
    hc.2.2.continuous).restrict (s := U)
  exact h.congr (ae_of_all _ fun x => mul_comm _ _)

/-- The directional derivative of a test function is a test function.
-/
theorem fderiv_apply_mem_Cc_inftyU {θ : (Fin d → ℝ) → ℝ} (hθ : θ ∈ Cc_inftyU d U) (j : Fin d) :
    (fun x => fderiv ℝ θ x (Pi.single j 1)) ∈ Cc_inftyU d U := by
  have h := FderivCcinfty (fun _ : Fin 1 => j) hθ
  have e : (fun x => (iteratedFDeriv ℝ 1 θ x) (unitSeq fun _ : Fin 1 => j))
      = fun x => fderiv ℝ θ x (Pi.single j 1) := by
    funext x
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [e] at h
  exact h

/-- `f ∘ Ψ` as an element of `L¹_loc(V)`, `V = Ψ⁻¹(U)`.
-/
def pullLoc (hVeq : D.toFun ⁻¹' U = V) (f : Lp_locU d 1 U) : Lp_locU d 1 V := by
  have hmp : MeasurePreserving D.toFun (μU d V) (μU d U) := D.measurePreserving_restrict hVeq
  refine ⟨AEEqFun.compMeasurePreserving (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) D.toFun hmp, ?_⟩
  · intro C hC hCV
    have hCU : D.toFun '' C ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      have h := hCV hz
      rw [← hVeq] at h
      exact h
    have h1 : MemLp (f : (Fin d → ℝ) → ℝ) 1 (volume.restrict (D.toFun '' C)) :=
      f.2 _ (hC.image D.continuous_toFun) hCU
    have h2 : MeasurePreserving D.toFun (volume.restrict C) (volume.restrict (D.toFun '' C)) :=
      D.measurePreserving.restrict_image_emb D.measurableEmbedding C
    refine (memLp_congr_ae ?_).mpr (h1.comp_measurePreserving h2)
    exact ae_mono (Measure.restrict_mono hCV le_rfl) (AEEqFun.coeFn_compMeasurePreserving _ hmp)

/-- If `D.toFun ⁻¹' U = V`, then `((D.pullLoc hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)` agrees
with `fun z => (f : (Fin d → ℝ) → ℝ) (D.toFun z)` almost everywhere with respect to `μU d V`. -/
theorem pullLoc_coe (hVeq : D.toFun ⁻¹' U = V) (f : Lp_locU d 1 U) :
    ((D.pullLoc hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun z => (f : (Fin d → ℝ) → ℝ) (D.toFun z) :=
  AEEqFun.coeFn_compMeasurePreserving (f : (Fin d → ℝ) →ₘ[μU d U] ℝ)
    (D.measurePreserving_restrict hVeq)

section Pullback
variable {p : ENNReal} [Fact (1 ≤ p)] {hU : IsOpen U}
/-- The function `Σⱼ Mᵢⱼ(Ψ z) ∂ⱼu(Ψ z)`, the `i`-th weak derivative of `u ∘ Ψ`.
-/
def pullDeriv (u : WkpU d 1 p U hU) (i : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, D.coef i j (D.toFun z)
    * (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)

/-- If `D.toFun ⁻¹' U = V`, then `D.pullDeriv u i` is almost everywhere strongly measurable with
respect to `μU d V`. -/
theorem aestronglyMeasurable_pullDeriv (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    (i : Fin d) : AEStronglyMeasurable (D.pullDeriv u i) (μU d V) := by
  unfold pullDeriv
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d))
    (f := fun j z => D.coef i j (D.toFun z)
      * (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) fun j _ => ?_
  refine ((D.continuous_coef i j).comp D.continuous_toFun).aestronglyMeasurable.mul ?_
  exact (WkpU.weakDeriv u 1 le_rfl (fun _ => j)).aestronglyMeasurable.comp_measurePreserving
    (D.measurePreserving_restrict hVeq)

/-- The coefficients `Mᵢⱼ ∘ Ψ` are bounded on `V` when `U` (hence `V`) is bounded.
-/
theorem exists_coef_bound (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ V, ∀ i j, |D.coef i j (D.toFun z)| ≤ K := by
  have hVb : IsBounded V := hVeq ▸ D.isBounded_preimage hUb
  have hcont : Continuous fun z : Fin d → ℝ => ∑ i : Fin d, ∑ j : Fin d, |D.coef i j (D.toFun z)| :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      (((D.continuous_coef i j).comp D.continuous_toFun).abs : Continuous fun z => |D.coef i j (D.toFun z)|)
  obtain ⟨K, hK⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z hz i j => ?_⟩
  have h1 := hK z (subset_closure hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
  have h2 : |D.coef i j (D.toFun z)| ≤ ∑ j, |D.coef i j (D.toFun z)| :=
    Finset.single_le_sum (f := fun j => |D.coef i j (D.toFun z)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
  have h3 : ∑ j, |D.coef i j (D.toFun z)| ≤ ∑ i, ∑ j, |D.coef i j (D.toFun z)| :=
    Finset.single_le_sum (f := fun i => ∑ j, |D.coef i j (D.toFun z)|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact (h2.trans (h3.trans h1)).trans (le_max_left _ _)

/-- `∂ⱼu ∘ Ψ ∈ L^p(V)`.
-/
theorem memLp_weakDeriv_comp (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU) (j : Fin d) :
    MemLp (fun z => (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z))
      p (μU d V) :=
  (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)).comp_measurePreserving
    (D.measurePreserving_restrict hVeq)

/-- Pointwise bound `|Σⱼ Mᵢⱼ ∂ⱼu| ≤ K Σⱼ |∂ⱼu|` on `V`.
-/
theorem norm_pullDeriv_le (u : WkpU d 1 p U hU) (i : Fin d) {K : ℝ} {z : Fin d → ℝ}
    (hK : ∀ j, |D.coef i j (D.toFun z)| ≤ K) :
    ‖D.pullDeriv u i z‖
      ≤ K * ∑ j, ‖(WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)‖ := by
  unfold pullDeriv
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Real.norm_eq_abs (D.coef i j _)]
  exact mul_le_mul_of_nonneg_right (hK j) (norm_nonneg _)

/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then `D.pullDeriv u i` belongs to
$L^{p}$ with respect to `μU d V`. -/
theorem memLp_pullDeriv (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) (i : Fin d) : MemLp (D.pullDeriv u i) p (μU d V) := by
  obtain ⟨K, hK0, hK⟩ := D.exists_coef_bound hVeq hUb
  have hg : MemLp (fun z => K * ∑ j,
      ‖(WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)‖) p (μU d V) :=
    (memLp_finsetSum _ fun j _ => (D.memLp_weakDeriv_comp hVeq u j).norm).const_mul K
  refine MemLp.of_le hg (D.aestronglyMeasurable_pullDeriv hVeq u i) ?_
  have hae : ∀ᵐ z ∂(μU d V), z ∈ V :=
    (ae_restrict_iff' hV.measurableSet).mpr (ae_of_all _ fun z hz => hz)
  filter_upwards [hae] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg hK0 (Finset.sum_nonneg fun j _ => norm_nonneg _))]
  exact D.norm_pullDeriv_le u i fun j => hK z hz i j

/-- The candidate weak derivative as an `L¹_loc(V)` class.
-/
def pullDerivClass (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) (i : Fin d) : Lp_locU d 1 V :=
  ⟨AEEqFun.mk (D.pullDeriv u i) (D.aestronglyMeasurable_pullDeriv hVeq u i), by
    intro C hC hCV
    have hVb : IsBounded V := hVeq ▸ D.isBounded_preimage hUb
    haveI : IsFiniteMeasure (μU d V) := ⟨measure_lt_top_of_isBounded hVb⟩
    have h1 : MemLp (D.pullDeriv u i) 1 (μU d V) :=
      (D.memLp_pullDeriv hV hVeq hUb u i).mono_exponent Fact.out
    refine (memLp_congr_ae ?_).mpr (h1.mono_measure (Measure.restrict_mono hCV le_rfl))
    exact ae_mono (Measure.restrict_mono hCV le_rfl) (AEEqFun.coeFn_mk _ _)⟩

/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then `((D.pullDerivClass hV hVeq
hUb u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)` agrees with `D.pullDeriv u i` almost everywhere with
respect to `μU d V`. -/
theorem pullDerivClass_coe (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ((D.pullDerivClass hV hVeq hUb u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] D.pullDeriv u i :=
  AEEqFun.coeFn_mk _ _

/-- **Weak derivatives of `u ∘ Ψ`**: `∂ᵢ(u ∘ Ψ) = Σⱼ (Mᵢⱼ ∘ Ψ)(∂ⱼu ∘ Ψ)` in the weak sense on
`V = Ψ⁻¹(U)`.
-/
theorem isWeakMultiDerivU_pullLoc (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    IsWeakMultiDerivU V (fun _ : Fin 1 => i) (D.pullLoc hVeq u.1)
      (D.pullDerivClass hV hVeq hUb u i) := by
  intro φ hφ
  set ψ : (Fin d → ℝ) → ℝ := φ ∘ D.invFun with hψ
  have hψmem : ψ ∈ Cc_inftyU d U := D.comp_invFun_mem_Cc_inftyU hVeq hφ
  have hψdiff : Differentiable ℝ ψ := hψmem.2.2.differentiable infty_ne_zero
  have hθ : ∀ j, (fun x => D.coef i j x * ψ x) ∈ Cc_inftyU d U :=
    fun j => smooth_mul_mem_Cc_inftyU' (D.contDiff_coef i j) hψmem
  have hφdiff : Differentiable ℝ φ := hφ.2.2.differentiable infty_ne_zero
  -- notation for the weak derivatives of `u`
  set Du : Fin d → (Fin d → ℝ) → ℝ :=
    fun j => (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) with hDu
  -- Step 1: the left-hand side as `∫_V u(Ψ z) ∂ᵢφ(z)`
  have hL : ∫ z, ((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) z
        • (iteratedFDeriv ℝ 1 φ z) (unitSeq fun _ : Fin 1 => i) ∂(μU d V)
      = ∫ z, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1) ∂(μU d V) := by
    refine integral_congr_ae ?_
    filter_upwards [D.pullLoc_coe hVeq u.1] with z hz
    rw [hz, smul_eq_mul, iteratedFDeriv_one_apply]
    rfl
  -- Step 2: chain rule and change of variables to `U`
  have hchain : ∀ z, fderiv ℝ φ z (Pi.single i 1)
      = ∑ j, D.coef i j (D.toFun z) * fderiv ℝ ψ (D.toFun z) (Pi.single j 1) := by
    intro z
    have h := D.fderiv_apply_invFun hφdiff (D.toFun z) i
    rwa [D.left_inv] at h
  set F : (Fin d → ℝ) → ℝ := fun x =>
    (u : (Fin d → ℝ) → ℝ) x * ∑ j, D.coef i j x * fderiv ℝ ψ x (Pi.single j 1) with hF
  have hL2 : ∫ z, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1) ∂(μU d V)
      = ∫ x, F x ∂(μU d U) := by
    rw [← D.setIntegral_comp hVeq F]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hF, hchain z]
  -- Step 3: product rule and the Piola identity, pointwise on `U`
  have hprod : ∀ j x, fderiv ℝ (fun y => D.coef i j y * ψ y) x (Pi.single j 1)
      = D.coef i j x * fderiv ℝ ψ x (Pi.single j 1)
        + ψ x * fderiv ℝ (D.coef i j) x (Pi.single j 1) := by
    intro j x
    rw [fderiv_fun_mul (D.differentiable_coef i j).differentiableAt hψdiff.differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hpt : ∀ x, F x = ∑ j, (u : (Fin d → ℝ) → ℝ) x
      * fderiv ℝ (fun y => D.coef i j y * ψ y) x (Pi.single j 1) := by
    intro x
    have e1 : ∑ j, (u : (Fin d → ℝ) → ℝ) x
          * fderiv ℝ (fun y => D.coef i j y * ψ y) x (Pi.single j 1)
        = ∑ j, (u : (Fin d → ℝ) → ℝ) x * (D.coef i j x * fderiv ℝ ψ x (Pi.single j 1))
          + (u : (Fin d → ℝ) → ℝ) x * ψ x * ∑ j, fderiv ℝ (D.coef i j) x (Pi.single j 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod j x]
      ring
    rw [e1, D.sum_fderiv_coef, mul_zero, add_zero]
    simp only [hF, Finset.mul_sum]
  -- Step 4: integrate term by term and use the weak derivative identity on `U`
  have hint : ∀ j, Integrable (fun x => (u : (Fin d → ℝ) → ℝ) x
      * fderiv ℝ (fun y => D.coef i j y * ψ y) x (Pi.single j 1)) (μU d U) :=
    fun j => integrable_Lploc_mul_Cc hU u.1 (fderiv_apply_mem_Cc_inftyU (hθ j) j)
  have hint2 : ∀ j, Integrable (fun x => Du j x * (D.coef i j x * ψ x)) (μU d U) :=
    fun j => integrable_Lploc_mul_Cc hU
      (WeakmultiderivU U u.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv u 1 le_rfl _)) (hθ j)
  have hR1 : ∫ x, F x ∂(μU d U) = ∑ j, ∫ x, (u : (Fin d → ℝ) → ℝ) x
      * fderiv ℝ (fun y => D.coef i j y * ψ y) x (Pi.single j 1) ∂(μU d U) := by
    rw [← integral_finsetSum Finset.univ fun j _ => hint j]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hR2 : ∀ j, ∫ x, (u : (Fin d → ℝ) → ℝ) x
        * fderiv ℝ (fun y => D.coef i j y * ψ y) x (Pi.single j 1) ∂(μU d U)
      = -∫ x, Du j x * (D.coef i j x * ψ x) ∂(μU d U) :=
    fun j => (isWeakMultiDerivU_fin_one_iff j u.val _).mp
      (WeakmultiderivU_spec U u.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv u 1 le_rfl _)) _ (hθ j)
  have hR3 : ∑ j, -∫ x, Du j x * (D.coef i j x * ψ x) ∂(μU d U)
      = -∫ x, (∑ j, D.coef i j x * Du j x) * ψ x ∂(μU d U) := by
    rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ => hint2 j]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Step 5: change variables back to `V`
  have hR4 : ∫ x, (∑ j, D.coef i j x * Du j x) * ψ x ∂(μU d U)
      = ∫ z, D.pullDeriv u i z * φ z ∂(μU d V) := by
    rw [← D.setIntegral_comp hVeq fun x => (∑ j, D.coef i j x * Du j x) * ψ x]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [pullDeriv, hψ, hDu, Function.comp_apply, D.left_inv]
  -- assemble
  rw [hL, hL2, hR1, Finset.sum_congr rfl fun j _ => hR2 j, hR3, hR4, pow_one, neg_smul, one_smul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [D.pullDerivClass_coe hV hVeq hUb u i] with z hz
  rw [hz, smul_eq_mul, mul_comm]

/-- If `D.toFun ⁻¹' U = V`, then `((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)`
belongs to $L^{p}$ with respect to `μU d V`. -/
theorem memLp_pullLoc (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU) :
    MemLp ((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) p (μU d V) :=
  (memLp_congr_ae (D.pullLoc_coe hVeq u.1)).mpr
    ((WkpU.memLp u).comp_measurePreserving (D.measurePreserving_restrict hVeq))

/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then `D.pullLoc hVeq u.1` belongs
to `WkpU d 1 p V hV`. -/
theorem pullLoc_mem_WkpU (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) : D.pullLoc hVeq u.1 ∈ WkpU d 1 p V hV :=
  mem_WkpU_one_of_weakDerivs _ (D.memLp_pullLoc hVeq u) (fun i => D.pullDerivClass hV hVeq hUb u i)
    (fun i => D.isWeakMultiDerivU_pullLoc hV hVeq hUb u i)
    (fun i => (memLp_congr_ae (D.pullDerivClass_coe hV hVeq hUb u i)).mpr
      (D.memLp_pullDeriv hV hVeq hUb u i))

/-- **The pullback `u ↦ u ∘ Ψ` on `W^{1,p}(U) → W^{1,p}(V)`**, `V = Ψ⁻¹(U)`, `U` bounded.
-/
def pullback (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) : WkpU d 1 p V hV :=
  ⟨D.pullLoc hVeq u.1, D.pullLoc_mem_WkpU hV hVeq hUb u⟩

/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then `(⇑(D.pullback hV hVeq hUb
u) : (Fin d → ℝ) → ℝ)` agrees with `fun z => (u : (Fin d → ℝ) → ℝ) (D.toFun z)` almost everywhere
with respect to `μU d V`. -/
theorem pullback_coe (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) :
    (⇑(D.pullback hV hVeq hUb u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun z => (u : (Fin d → ℝ) → ℝ) (D.toFun z) :=
  D.pullLoc_coe hVeq u.1

/-- **The weak derivatives of the pullback**: `∂ᵢ(u ∘ Ψ) = Σⱼ Mᵢⱼ(Ψ z) ∂ⱼu(Ψ z)` a.e. on `V`.
-/
theorem weakDeriv_pullback_ae (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] D.pullDeriv u i := by
  have h := WeakmultiderivU_unique hV (fun _ : Fin 1 => i) (D.pullLoc hVeq u.1)
    (WkpU.hasWeakDeriv (D.pullback hV hVeq hUb u) 1 le_rfl _) (D.pullDerivClass hV hVeq hUb u i)
    (D.isWeakMultiDerivU_pullLoc hV hVeq hUb u i)
  exact h.trans (D.pullDerivClass_coe hV hVeq hUb u i)

/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then `D.pullback hV hVeq hUb`
preserves addition. -/
theorem pullback_add (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u v : WkpU d 1 p U hU) :
    D.pullback hV hVeq hUb (u + v) = D.pullback hV hVeq hUb u + D.pullback hV hVeq hUb v := by
  apply WkpU.ext_ae
  filter_upwards [D.pullback_coe hV hVeq hUb (u + v), D.pullback_coe hV hVeq hUb u,
    D.pullback_coe hV hVeq hUb v, WkpU.coeFn_add (D.pullback hV hVeq hUb u) (D.pullback hV hVeq hUb v),
    D.ae_comp hVeq (WkpU.coeFn_add u v)] with z h1 h2 h3 h4 h5
  rw [h1, h4, h2, h3]
  exact h5

/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then `D.pullback hV hVeq hUb`
preserves scalar multiplication. -/
theorem pullback_smul (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) (c : ℝ)
    (u : WkpU d 1 p U hU) :
    D.pullback hV hVeq hUb (c • u) = c • D.pullback hV hVeq hUb u := by
  apply WkpU.ext_ae
  filter_upwards [D.pullback_coe hV hVeq hUb (c • u), D.pullback_coe hV hVeq hUb u,
    WkpU.coeFn_smul c (D.pullback hV hVeq hUb u), D.ae_comp hVeq (WkpU.coeFn_smul c u)]
    with z h1 h2 h3 h4
  rw [h1, h3, h2]
  exact h4

/-- The pullback as a linear map.
-/
def pullbackLinear (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) :
    WkpU d 1 p U hU →ₗ[ℝ] WkpU d 1 p V hV where
  toFun := D.pullback hV hVeq hUb
  map_add' := D.pullback_add hV hVeq hUb
  map_smul' := D.pullback_smul hV hVeq hUb

/-- The `L²`-type pairing is preserved: `∫_V (u ∘ Ψ)(v ∘ Ψ) = ∫_U u v`.
-/
theorem integral_pullback_mul (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u v : WkpU d 1 p U hU) :
    ∫ z, (D.pullback hV hVeq hUb u : (Fin d → ℝ) → ℝ) z
        * (D.pullback hV hVeq hUb v : (Fin d → ℝ) → ℝ) z ∂(μU d V)
      = ∫ x, (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
  rw [← D.setIntegral_comp hVeq fun x => (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x]
  refine integral_congr_ae ?_
  filter_upwards [D.pullback_coe hV hVeq hUb u, D.pullback_coe hV hVeq hUb v] with z h1 h2
  rw [h1, h2]

end Pullback
section Norm
variable {hU : IsOpen U}
/-- Assume `V` is open, `D.toFun ⁻¹' U = V`, and `U` is bounded. Then the norm of `WkpU.toLp
(D.pullback hV hVeq hUb u)` equals the norm of `WkpU.toLp u`. -/
theorem norm_toLp_pullback (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (u : WkpU d 1 2 U hU) :
    ‖WkpU.toLp (D.pullback hV hVeq hUb u)‖ = ‖WkpU.toLp u‖ := by
  have h1 : ‖WkpU.toLp (D.pullback hV hVeq hUb u)‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2 := by
    rw [show WkpU.toLp (D.pullback hV hVeq hUb u)
        = (WkpU.memLp (D.pullback hV hVeq hUb u)).toLp _ from rfl,
      show WkpU.toLp u = (WkpU.memLp u).toLp _ from rfl, norm_toLp_sq_eq_integral,
      norm_toLp_sq_eq_integral]
    exact D.integral_pullback_mul hV hVeq hUb u u
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- `‖∂ᵢ(u ∘ Ψ)‖²_{L²(V)} ≤ d K² Σⱼ ‖∂ⱼu‖²_{L²(U)}` when `|Mᵢⱼ ∘ Ψ| ≤ K` on `V`.
-/
theorem norm_derivtoLp_pullback_sq_le (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    (hUb : IsBounded U) {K : ℝ} (hK : ∀ z ∈ V, ∀ i j, |D.coef i j (D.toFun z)| ≤ K)
    (u : WkpU d 1 2 U hU) (i : Fin d) :
    ‖WkpU.derivtoLp (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i)‖ ^ 2
      ≤ (Fintype.card (Fin d) : ℝ) * K ^ 2
        * ∑ j, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => j)‖ ^ 2 := by
  set Du : Fin d → (Fin d → ℝ) → ℝ :=
    fun j => (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) with hDu
  -- the left-hand side as an integral of the square of `pullDeriv`
  have hL : ‖WkpU.derivtoLp (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i)‖ ^ 2
      = ∫ z, D.pullDeriv u i z * D.pullDeriv u i z ∂(μU d V) := by
    rw [show WkpU.derivtoLp (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i)
        = (WkpU.weakDeriv_memLp (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i)).toLp _ from rfl,
      norm_toLp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [D.weakDeriv_pullback_ae hV hVeq hUb u i] with z hz
    rw [hz]
  -- the right-hand side as an integral over `V`
  have hR : ∀ j, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => j)‖ ^ 2
      = ∫ z, Du j (D.toFun z) * Du j (D.toFun z) ∂(μU d V) := by
    intro j
    rw [show WkpU.derivtoLp u 1 le_rfl (fun _ => j)
        = (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)).toLp _ from rfl,
      norm_toLp_sq_eq_integral, ← D.setIntegral_comp hVeq fun x => Du j x * Du j x]
  -- integrability
  have hmemD : MemLp (D.pullDeriv u i) 2 (μU d V) := D.memLp_pullDeriv hV hVeq hUb u i
  have hintL : Integrable (fun z => D.pullDeriv u i z * D.pullDeriv u i z) (μU d V) := by
    have h := (memLp_two_iff_integrable_sq hmemD.aestronglyMeasurable).mp hmemD
    exact h.congr (ae_of_all _ fun z => by ring)
  have hintR : ∀ j, Integrable (fun z => Du j (D.toFun z) * Du j (D.toFun z)) (μU d V) := by
    intro j
    have hm := D.memLp_weakDeriv_comp hVeq u j
    have h := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
    exact h.congr (ae_of_all _ fun z => by ring)
  -- pointwise Cauchy–Schwarz on `V`
  have hpt : ∀ z ∈ V, D.pullDeriv u i z * D.pullDeriv u i z
      ≤ (Fintype.card (Fin d) : ℝ) * K ^ 2 * ∑ j, Du j (D.toFun z) * Du j (D.toFun z) := by
    intro z hz
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK z hz i i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => D.coef i j (D.toFun z))
      (fun j => Du j (D.toFun z))
    have hcoef : ∑ j, D.coef i j (D.toFun z) ^ 2 ≤ (Fintype.card (Fin d) : ℝ) * K ^ 2 := by
      calc ∑ j, D.coef i j (D.toFun z) ^ 2 ≤ ∑ _j : Fin d, K ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hK z hz i j) 2
        _ = (Fintype.card (Fin d) : ℝ) * K ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsq : ∀ j, Du j (D.toFun z) * Du j (D.toFun z) = Du j (D.toFun z) ^ 2 := fun j => (sq _).symm
    simp only [hsq]
    calc D.pullDeriv u i z * D.pullDeriv u i z
        = (∑ j, D.coef i j (D.toFun z) * Du j (D.toFun z)) ^ 2 := by
          rw [sq]; rfl
      _ ≤ (∑ j, D.coef i j (D.toFun z) ^ 2) * ∑ j, Du j (D.toFun z) ^ 2 := hcs
      _ ≤ (Fintype.card (Fin d) : ℝ) * K ^ 2 * ∑ j, Du j (D.toFun z) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [hL]
  simp only [hR]
  rw [← integral_finsetSum Finset.univ fun j _ => hintR j, ← integral_const_mul]
  refine integral_mono_ae hintL ((integrable_finsetSum Finset.univ fun j _ => hintR j).const_mul _) ?_
  have hae : ∀ᵐ z ∂(μU d V), z ∈ V :=
    (ae_restrict_iff' hV.measurableSet).mpr (ae_of_all _ fun z hz => hz)
  filter_upwards [hae] with z hz
  exact hpt z hz

/-- **Boundedness of the pullback on `H¹`**: `‖u ∘ Ψ‖_{H¹(V)} ≤ C ‖u‖_{H¹(U)}` for a constant `C`
depending only on `D` and `U`.
-/
theorem exists_norm_pullback_le (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 2 U hU, ‖D.pullback hV hVeq hUb u‖ ≤ C * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := D.exists_coef_bound hVeq hUb
  set n : ℝ := (Fintype.card (Fin d) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨max 1 (n * K), le_max_of_le_left zero_le_one, fun u => ?_⟩
  have hC2 : (max 1 (n * K)) ^ 2 = max 1 (n ^ 2 * K ^ 2) := by
    rw [← mul_pow]
    rcases le_total 1 (n * K) with h | h
    · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
    · rw [max_eq_left h, max_eq_left (pow_le_one₀ (mul_nonneg hn0 hK0) h), one_pow]
  -- reindexing of first-order multi-indices
  have hreidx : ∀ (w : WkpU d 1 2 V hV),
      ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp w (1 : ℕ+) le_rfl s‖ ^ 2
        = ∑ i : Fin d, ‖WkpU.derivtoLp w (1 : ℕ+) le_rfl (fun _ => i)‖ ^ 2 := by
    intro w
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun s => ?_
    congr 3
    funext j
    rw [Subsingleton.elim j default]
    rfl
  have hreidxU : ∀ (w : WkpU d 1 2 U hU),
      ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp w (1 : ℕ+) le_rfl s‖ ^ 2
        = ∑ i : Fin d, ‖WkpU.derivtoLp w (1 : ℕ+) le_rfl (fun _ => i)‖ ^ 2 := by
    intro w
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun s => ?_
    congr 3
    funext j
    rw [Subsingleton.elim j default]
    rfl
  have hsq : ‖D.pullback hV hVeq hUb u‖ ^ 2 ≤ (max 1 (n * K)) ^ 2 * ‖u‖ ^ 2 := by
    rw [WkpU_H1_norm_sq_split, WkpU_H1_norm_sq_split, hreidx, hreidxU, D.norm_toLp_pullback, hC2]
    have hder : ∑ i : Fin d, ‖WkpU.derivtoLp (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i)‖ ^ 2
        ≤ n ^ 2 * K ^ 2 * ∑ j, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => j)‖ ^ 2 := by
      calc ∑ i : Fin d, ‖WkpU.derivtoLp (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i)‖ ^ 2
          ≤ ∑ _i : Fin d, n * K ^ 2 * ∑ j, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => j)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => D.norm_derivtoLp_pullback_sq_le hV hVeq hUb hK u i
        _ = n ^ 2 * K ^ 2 * ∑ j, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => j)‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
            ring
    have hA : 0 ≤ ‖WkpU.toLp u‖ ^ 2 := sq_nonneg _
    have hB : 0 ≤ ∑ j, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => j)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 : (1 : ℝ) ≤ max 1 (n ^ 2 * K ^ 2) := le_max_left _ _
    have h2 : n ^ 2 * K ^ 2 ≤ max 1 (n ^ 2 * K ^ 2) := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h2 hB, mul_le_mul_of_nonneg_right h1 hA]
  have hC0 : 0 ≤ max 1 (n * K) := le_max_of_le_left zero_le_one
  rw [← mul_pow] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg u)) two_ne_zero).mp hsq

/-- The pullback as a continuous linear map `H¹(U) → H¹(V)`.
-/
def pullbackCLM (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) :
    WkpU d 1 2 U hU →L[ℝ] WkpU d 1 2 V hV :=
  LinearMap.mkContinuous (D.pullbackLinear hV hVeq hUb)
    (Classical.choose (D.exists_norm_pullback_le hV hVeq hUb))
    (Classical.choose_spec (D.exists_norm_pullback_le hV hVeq hUb)).2

end Norm
end VolDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/BoundaryFlatteningMap.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Flattening
variable {n : ℕ}
/-- `ℝᵈ` with `d = n + 1`, the last coordinate playing the role of `x_d`.
-/
abbrev E (n : ℕ) := Fin (n + 1) → ℝ

/-- The flattening map `Φ(x) = (x' − (x⁰)', x_d − γ(x'))`.
-/
noncomputable def flatten (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) : E n :=
  fun i => if i = Fin.last n then x (Fin.last n) - γ (Fin.init x) else x i - x0 i

/-- The inverse map `Ψ(y) = (y' + (x⁰)', y_d + γ(y' + (x⁰)'))`.
-/
noncomputable def flattenInv (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (y : E n) : E n :=
  fun i => if i = Fin.last n then y (Fin.last n) + γ (fun j => y (Fin.castSucc j) + x0 (Fin.castSucc j))
    else y i + x0 i

/-- `flatten x0 γ x (Fin.last n)` equals `x (Fin.last n) - γ (Fin.init x)`. -/
theorem flatten_last (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) :
    flatten x0 γ x (Fin.last n) = x (Fin.last n) - γ (Fin.init x) := by
  simp [flatten]

/-- `flatten x0 γ x (Fin.castSucc j)` equals `x (Fin.castSucc j) - x0 (Fin.castSucc j)`. -/
theorem flatten_castSucc (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) (j : Fin n) :
    flatten x0 γ x (Fin.castSucc j) = x (Fin.castSucc j) - x0 (Fin.castSucc j) := by
  simp [flatten, (Fin.castSucc_lt_last j).ne]

/-- `Fin.init (flatten x0 γ x)` equals `Fin.init x - Fin.init x0`. -/
theorem init_flatten (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) :
    Fin.init (flatten x0 γ x) = Fin.init x - Fin.init x0 := by
  funext j
  simp [Fin.init, flatten_castSucc]

/-- `flattenInv x0 γ (flatten x0 γ x)` equals `x`. -/
theorem flattenInv_flatten (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) :
    flattenInv x0 γ (flatten x0 γ x) = x := by
  funext i
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [flattenInv, if_true, flatten_last]
    have : (fun j => flatten x0 γ x (Fin.castSucc j) + x0 (Fin.castSucc j)) = Fin.init x := by
      funext j
      rw [flatten_castSucc]
      simp [Fin.init]
    rw [this]
    ring
  · simp only [flattenInv, flatten, hi, if_false]
    ring

/-- `flatten x0 γ (flattenInv x0 γ y)` equals `y`. -/
theorem flatten_flattenInv (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (y : E n) :
    flatten x0 γ (flattenInv x0 γ y) = y := by
  funext i
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [flatten, if_true]
    have h1 : flattenInv x0 γ y (Fin.last n) =
        y (Fin.last n) + γ (fun j => y (Fin.castSucc j) + x0 (Fin.castSucc j)) := by
      simp [flattenInv]
    have h2 : Fin.init (flattenInv x0 γ y) = fun j => y (Fin.castSucc j) + x0 (Fin.castSucc j) := by
      funext j
      simp [Fin.init, flattenInv, (Fin.castSucc_lt_last j).ne]
    rw [h1, h2]
    ring
  · simp only [flatten, flattenInv, hi, if_false]
    ring

/-- `flatten x0 γ` is bijective. -/
theorem flatten_bijective (x0 : E n) (γ : (Fin n → ℝ) → ℝ) : Function.Bijective (flatten x0 γ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨flattenInv x0 γ, flattenInv_flatten x0 γ, flatten_flattenInv x0 γ⟩

/-- `flatten x0 γ` is injective. -/
theorem flatten_injective (x0 : E n) (γ : (Fin n → ℝ) → ℝ) : Function.Injective (flatten x0 γ) :=
  (flatten_bijective x0 γ).1

/-- `flatten x0 γ` is surjective. -/
theorem flatten_surjective (x0 : E n) (γ : (Fin n → ℝ) → ℝ) :
    Function.Surjective (flatten x0 γ) :=
  (flatten_bijective x0 γ).2

/-- The linear projection `x ↦ x'` onto the first `n` coordinates.
-/
noncomputable def initCLM (n : ℕ) : E n →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castSucc j)

/-- `initCLM n x` equals `Fin.init x`. -/
theorem initCLM_apply (x : E n) : initCLM n x = Fin.init x := rfl

/-- If `γ` is of differentiability order `k`, then `flatten x0 γ` is of differentiability order
`k`. -/
theorem contDiff_flatten {k : WithTop ℕ∞} (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ k γ) :
    ContDiff ℝ k (flatten x0 γ) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = Fin.last n
  · have : (fun x : E n => flatten x0 γ x i) = fun x => x (Fin.last n) - γ (initCLM n x) := by
      funext x
      simp [flatten, hi, initCLM_apply]
    rw [this]
    exact (contDiff_apply ℝ (fun _ => ℝ) (Fin.last n)).sub (hγ.comp (initCLM n).contDiff)
  · have : (fun x : E n => flatten x0 γ x i) = fun x => x i - x0 i := by
      funext x
      simp [flatten, hi]
    rw [this]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const

/-- If `γ` is continuous, then `flatten x0 γ` is continuous. -/
theorem continuous_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) :
    Continuous (flatten x0 γ) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = Fin.last n
  · have : (fun x : E n => flatten x0 γ x i) = fun x => x (Fin.last n) - γ (Fin.init x) := by
      funext x
      simp [flatten, hi]
    rw [this]
    exact (continuous_apply _).sub (hγ.comp (initCLM n).continuous)
  · have : (fun x : E n => flatten x0 γ x i) = fun x => x i - x0 i := by
      funext x
      simp [flatten, hi]
    rw [this]
    exact (continuous_apply _).sub continuous_const

/-- If `γ` is continuous, then `flatten x0 γ` is measurable. -/
theorem measurable_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) :
    Measurable (flatten x0 γ) :=
  (continuous_flatten x0 hγ).measurable

/-- The shear `h ↦ (h', h_d − ℓ(h'))`, the derivative of `Φ` when `ℓ = Dγ(x')`.
-/
noncomputable def shearCLM (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.pi fun i =>
    if i = Fin.last n then ContinuousLinearMap.proj (Fin.last n) - ℓ.comp (initCLM n)
    else ContinuousLinearMap.proj i

/-- `shearCLM ℓ h i` equals `if i = Fin.last n then h (Fin.last n) - ℓ (Fin.init h) else h i`. -/
theorem shearCLM_apply (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (h : E n) (i : Fin (n + 1)) :
    shearCLM ℓ h i = if i = Fin.last n then h (Fin.last n) - ℓ (Fin.init h) else h i := by
  simp only [shearCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- [tbnode: ref:162225500ce46f7f0a9e1104] `DΦ(x) = shearCLM (Dγ(x'))`.
-/
theorem hasFDerivAt_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ) (x : E n) :
    HasFDerivAt (flatten x0 γ) (shearCLM (fderiv ℝ γ (Fin.init x))) x := by
  refine hasFDerivAt_pi'' fun i => ?_
  have hproj : (ContinuousLinearMap.proj i).comp (shearCLM (fderiv ℝ γ (Fin.init x))) =
      if i = Fin.last n then ContinuousLinearMap.proj (Fin.last n) -
        (fderiv ℝ γ (Fin.init x)).comp (initCLM n) else ContinuousLinearMap.proj i := by
    simp only [shearCLM]
    rw [ContinuousLinearMap.proj_pi]
  rw [hproj]
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [if_true]
    have h1 : (fun x : E n => flatten x0 γ x (Fin.last n)) =
        fun x => x (Fin.last n) - γ (initCLM n x) := by
      funext x
      rw [flatten_last, initCLM_apply]
    rw [h1]
    have hγ' : HasFDerivAt γ (fderiv ℝ γ (Fin.init x)) (initCLM n x) :=
      ((hγ.differentiable one_ne_zero) _).hasFDerivAt
    exact (hasFDerivAt_apply (Fin.last n) x).sub (hγ'.comp x (initCLM n).hasFDerivAt)
  · simp only [hi, if_false]
    have h1 : (fun x : E n => flatten x0 γ x i) = fun x => x i - x0 i := by
      funext x
      simp [flatten, hi]
    rw [h1]
    exact (hasFDerivAt_apply i x).sub_const _

/-- The Jacobian matrix of `Φ` (rows `∂Φ^k/∂x_i`): identity block, last row `(−∇γ, 1)`.
-/
noncomputable def shearMatrix (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  LinearMap.toMatrix' (shearCLM ℓ : E n →ₗ[ℝ] E n)

/-- The Jacobian matrix is lower triangular with unit diagonal (the source's (4)).
-/
theorem det_shearMatrix (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : (shearMatrix ℓ).det = 1 := by
  have hlt : (shearMatrix ℓ).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hi : i ≠ Fin.last n := (hij'.trans_le (Fin.le_last j)).ne
    have hij'' : i ≠ j := hij'.ne
    simp only [shearMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, shearCLM_apply,
      hi, if_false]
    simp [hij'']
  rw [Matrix.det_of_lowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [shearMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, shearCLM_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    have h0 : Fin.init (Pi.single (Fin.last n) (1 : ℝ) : E n) = 0 := by
      funext j
      simp [Fin.init, Pi.single_apply, (Fin.castSucc_lt_last j).ne]
    simp [h0]
  · simp [hi]

/-- [tbnode: ref:25b31c3f0bbf225bccef3c34]
-/
theorem det_shearCLM (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : (shearCLM ℓ).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact det_shearMatrix ℓ

/-- **Change of variables with `|det DΦ| = 1`**: `∫⁻ y, g y = ∫⁻ x, g (Φ x)`.
-/
theorem lintegral_comp_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ)
    (g : E n → ENNReal) : ∫⁻ x, g (flatten x0 γ x) = ∫⁻ y, g y := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) MeasurableSet.univ
    (fun x _ => (hasFDerivAt_flatten x0 hγ x).hasFDerivWithinAt)
    (flatten_injective x0 γ).injOn g
  rw [image_univ_of_surjective (flatten_surjective x0 γ), Measure.restrict_univ] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [det_shearCLM, abs_one, ENNReal.ofReal_one, one_mul]

/-- [tbnode: ref:b51ca8582846076917906e00] **`Φ` preserves Lebesgue measure** (the source's "in particular").
-/
theorem measurePreserving_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ) :
    MeasurePreserving (flatten x0 γ) volume volume := by
  refine ⟨measurable_flatten x0 hγ.continuous, ?_⟩
  ext s hs
  have hc := lintegral_comp_flatten x0 hγ (s.indicator (1 : E n → ENNReal))
  rw [Measure.map_apply (measurable_flatten x0 hγ.continuous) hs,
    ← lintegral_indicator_one (measurable_flatten x0 hγ.continuous hs), ← lintegral_indicator_one hs,
    ← hc]
  refine lintegral_congr fun x => ?_
  by_cases hx : flatten x0 γ x ∈ s
  · simp [Set.indicator_apply, hx]
  · simp [Set.indicator_apply, hx]

end Flattening
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
open GeneralizedDivergenceStandalone Flattening
namespace Sobolev.ChartFlattening
variable {m : ℕ}
/-- The rigid motion `T` in `toPi` coordinates: `y ↦ toPi (T (toPi⁻¹ y))`.
-/
def rigidFun (T : EN m ≃ᵃⁱ[ℝ] EN m) (y : RN m) : RN m := toPi m (T ((toPi m).symm y))

/-- The linear part of `rigidFun T`.
-/
def rigidLin (T : EN m ≃ᵃⁱ[ℝ] EN m) : RN m →L[ℝ] RN m :=
  ((toPi m : EN m →L[ℝ] RN m).comp
    (T.linearIsometryEquiv.toContinuousLinearEquiv : EN m →L[ℝ] EN m)).comp
    ((toPi m).symm : RN m →L[ℝ] EN m)

/-- `rigidLin T y` equals `toPi m (T.linearIsometryEquiv ((toPi m).symm y))`. -/
theorem rigidLin_apply (T : EN m ≃ᵃⁱ[ℝ] EN m) (y : RN m) :
    rigidLin T y = toPi m (T.linearIsometryEquiv ((toPi m).symm y)) := rfl

/-- `T x = T₀ x + T 0`.
-/
theorem affineIsometryEquiv_apply_eq (T : EN m ≃ᵃⁱ[ℝ] EN m) (x : EN m) :
    T x = T.linearIsometryEquiv x + T 0 := by
  have h := T.map_vadd 0 x
  simpa [vadd_eq_add] using h

/-- `rigidFun T` is given pointwise by `fun y => rigidLin T y + toPi m (T 0)`. -/
theorem rigidFun_eq (T : EN m ≃ᵃⁱ[ℝ] EN m) :
    rigidFun T = fun y => rigidLin T y + toPi m (T 0) := by
  funext y
  rw [rigidFun, affineIsometryEquiv_apply_eq, map_add, rigidLin_apply]

/-- `rigidFun T` is smooth. -/
theorem contDiff_rigidFun (T : EN m ≃ᵃⁱ[ℝ] EN m) : ContDiff ℝ ∞ (rigidFun T) := by
  rw [rigidFun_eq]
  exact (rigidLin T).contDiff.add contDiff_const

/-- The Fréchet derivative of `rigidFun T` at `y` equals `rigidLin T`. -/
theorem fderiv_rigidFun (T : EN m ≃ᵃⁱ[ℝ] EN m) (y : RN m) :
    fderiv ℝ (rigidFun T) y = rigidLin T := by
  rw [rigidFun_eq, fderiv_add_const, (rigidLin T).fderiv]

/-- `rigidFun T.symm (rigidFun T y)` equals `y`. -/
theorem rigidFun_symm_rigidFun (T : EN m ≃ᵃⁱ[ℝ] EN m) (y : RN m) :
    rigidFun T.symm (rigidFun T y) = y := by
  simp [rigidFun]

/-- `rigidFun T (rigidFun T.symm y)` equals `y`. -/
theorem rigidFun_rigidFun_symm (T : EN m ≃ᵃⁱ[ℝ] EN m) (y : RN m) :
    rigidFun T (rigidFun T.symm y) = y := by
  simp [rigidFun]

/-- `rigidFun T` pushes `volume` forward to `volume`. -/
theorem measurePreserving_rigidFun (T : EN m ≃ᵃⁱ[ℝ] EN m) :
    MeasurePreserving (rigidFun T) volume volume :=
  measurePreserving_toPi.comp ((measurePreserving_rigidMotion T).comp measurePreserving_toPi_symm)

/-- **The rigid motion `T` as a volume-preserving diffeomorphism of `ℝⁿ` in coordinates.**
-/
def rigidVolDiffeo (T : EN m ≃ᵃⁱ[ℝ] EN m) : VolDiffeo (dN m) where
  toFun := rigidFun T
  invFun := rigidFun T.symm
  left_inv := rigidFun_symm_rigidFun T
  right_inv := rigidFun_rigidFun_symm T
  contDiff := contDiff_rigidFun T
  contDiff_inv := contDiff_rigidFun T.symm
  measurePreserving := measurePreserving_rigidFun T
  piola := by
    intro x i
    have h : ∀ y : RN m, fderiv ℝ (rigidFun T) (rigidFun T.symm y) = rigidLin T :=
      fun y => fderiv_rigidFun T _
    simp only [h, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply,
      Finset.sum_const_zero]

/-- `(rigidVolDiffeo T).invFun` equals `rigidFun T.symm`. -/
@[simp] theorem rigidVolDiffeo_invFun (T : EN m ≃ᵃⁱ[ℝ] EN m) :
    (rigidVolDiffeo T).invFun = rigidFun T.symm := rfl

/-- The preimage of `toPi '' Ω` under the rigid motion in coordinates is `toPi '' (T⁻¹ Ω)`.
-/
theorem rigidFun_preimage_image (T : EN m ≃ᵃⁱ[ℝ] EN m) (Ω : Set (EN m)) :
    rigidFun T ⁻¹' (toPi m '' Ω) = toPi m '' (T ⁻¹' Ω) := by
  ext y
  rw [mem_preimage, mem_image_toPi_iff, mem_image_toPi_iff, mem_preimage, rigidFun,
    ContinuousLinearEquiv.symm_apply_apply]

/-- `Fin.init (0 : Flattening.E m)` vanishes. -/
theorem init_zero_fun (m : ℕ) : Fin.init (0 : Flattening.E m) = 0 := rfl

/-- `Fin.init (Pi.single (Fin.last m) (1 : ℝ) : Flattening.E m)` vanishes. -/
theorem init_single_last (m : ℕ) :
    Fin.init (Pi.single (Fin.last m) (1 : ℝ) : Flattening.E m) = 0 := by
  funext j
  simp [Fin.init, (Fin.castSucc_lt_last j).ne]

/-- `Φ_γ⁻¹ = Φ_{−γ}` (both are `(y', yₙ + γ y')`).
-/
theorem flattenInv_zero_eq (γ : (Fin m → ℝ) → ℝ) :
    Flattening.flattenInv (0 : Flattening.E m) γ = Flattening.flatten (0 : Flattening.E m) (-γ) := by
  funext y i
  simp only [Flattening.flattenInv, Flattening.flatten, Pi.zero_apply, add_zero, sub_zero,
    Pi.neg_apply, sub_neg_eq_add]
  rfl

/-- `Flattening.flatten 0 (-γ) (Flattening.flatten 0 γ z)` equals `z`. -/
theorem flatten_neg_flatten (γ : (Fin m → ℝ) → ℝ) (z : Flattening.E m) :
    Flattening.flatten 0 (-γ) (Flattening.flatten 0 γ z) = z := by
  rw [← flattenInv_zero_eq]
  exact Flattening.flattenInv_flatten 0 γ z

/-- `Flattening.flatten 0 γ (Flattening.flatten 0 (-γ) y)` equals `y`. -/
theorem flatten_flatten_neg (γ : (Fin m → ℝ) → ℝ) (y : Flattening.E m) :
    Flattening.flatten 0 γ (Flattening.flatten 0 (-γ) y) = y := by
  rw [← flattenInv_zero_eq]
  exact Flattening.flatten_flattenInv 0 γ y

/-- `D(Φ_γ)(Φ_{−γ} y) = shearCLM (Dγ(y'))`.
-/
theorem fderiv_flatten_flatten_neg {γ : (Fin m → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ)
    (y : Flattening.E m) :
    fderiv ℝ (Flattening.flatten 0 γ) (Flattening.flatten 0 (-γ) y)
      = shearCLM (fderiv ℝ γ (Fin.init y)) := by
  rw [(hasFDerivAt_flatten 0 hγ _).fderiv, init_flatten, init_zero_fun, sub_zero]

/-- **Piola identity for the shear**: the coefficients `∂ᵢ(Φ_γ)ⱼ ∘ Φ_{−γ}` are constant for
`j ≠ n` and depend only on `y'` for `j = n`.
-/
theorem shear_piola {γ : (Fin m → ℝ) → ℝ} (hγ : ContDiff ℝ ∞ γ) (x : Flattening.E m)
    (i : Fin (m + 1)) :
    ∑ j, fderiv ℝ (fun y => fderiv ℝ (Flattening.flatten 0 γ) (Flattening.flatten 0 (-γ) y)
      (Pi.single i 1) j) x (Pi.single j 1) = 0 := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le VolDiffeo.one_le_infty
  simp_rw [fderiv_flatten_flatten_neg hγ1]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = Fin.last m
  · subst hj
    have e : (fun y : Flattening.E m => shearCLM (fderiv ℝ γ (Fin.init y)) (Pi.single i 1) (Fin.last m))
        = fun y => (Pi.single i (1 : ℝ) : Flattening.E m) (Fin.last m)
          - fderiv ℝ γ (initCLM m y) (Fin.init (Pi.single i (1 : ℝ) : Flattening.E m)) := by
      funext y
      rw [shearCLM_apply, if_pos rfl, initCLM_apply]
    rw [e, fderiv_const_sub, ContinuousLinearMap.neg_apply]
    -- the function `y ↦ Dγ(y') v` is `H ∘ initCLM`; its derivative along `eₙ` vanishes
    set H : (Fin m → ℝ) → ℝ :=
      fun w => fderiv ℝ γ w (Fin.init (Pi.single i (1 : ℝ) : Flattening.E m)) with hH
    have hHd : Differentiable ℝ H :=
      ((hγ.fderiv_right VolDiffeo.infty_add_one_le).clm_apply contDiff_const).differentiable
        VolDiffeo.infty_ne_zero
    have hcomp : (fun y : Flattening.E m =>
        fderiv ℝ γ (initCLM m y) (Fin.init (Pi.single i (1 : ℝ) : Flattening.E m)))
        = H ∘ initCLM m := rfl
    rw [hcomp, fderiv_comp _ hHd.differentiableAt (initCLM m).differentiableAt,
      ContinuousLinearMap.comp_apply, (initCLM m).fderiv]
    simp only [initCLM_apply]
    rw [init_single_last, map_zero, neg_zero]
  · have e : (fun y : Flattening.E m => shearCLM (fderiv ℝ γ (Fin.init y)) (Pi.single i 1) j)
        = fun _ => (Pi.single i (1 : ℝ) : Flattening.E m) j := by
      funext y
      rw [shearCLM_apply, if_neg hj]
    rw [e, fderiv_fun_const]
    rfl

/-- **The graph shear `Φ_γ (y', yₙ) = (y', yₙ − γ y')` as a volume-preserving diffeomorphism**,
with inverse `Φ_{−γ}`.
-/
def shearVolDiffeo {γ : (Fin m → ℝ) → ℝ} (hγ : ContDiff ℝ ∞ γ) : VolDiffeo (dN m) where
  toFun := Flattening.flatten 0 γ
  invFun := Flattening.flatten 0 (-γ)
  left_inv := flatten_neg_flatten γ
  right_inv := flatten_flatten_neg γ
  contDiff := contDiff_flatten 0 hγ
  contDiff_inv := contDiff_flatten 0 hγ.neg
  measurePreserving := measurePreserving_flatten 0 (hγ.of_le VolDiffeo.one_le_infty)
  piola := shear_piola hγ

section SmoothBar
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
end SmoothBar
section PullbackBar
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)
end PullbackBar
section Chart
variable {Ω : Set (EN m)} (c : CylinderChart Ω)
/-- The graph function of the chart in coordinates `Fin m → ℝ`.
-/
def chartGraph (c : CylinderChart Ω) (z' : Fin m → ℝ) : ℝ :=
  c.g ((EuclideanSpace.equiv (Fin m) ℝ).symm z')

/-- If `c.g` is of differentiability order `k`, then `chartGraph c` is of differentiability order
`k`. -/
theorem contDiff_chartGraph {k : WithTop ℕ∞} (hg : ContDiff ℝ k c.g) :
    ContDiff ℝ k (chartGraph c) :=
  hg.comp (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff

/-- The flattening map of the chart, `Φ_c = Φ_{γ_c}`, from the moved coordinates to the flat ones.
-/
abbrev flattenMap (c : CylinderChart Ω) : RN m → RN m := Flattening.flatten 0 (chartGraph c)

/-- Its inverse `Ψ_c = Φ_{−γ_c}`, from the flat coordinates to the moved ones.
-/
abbrev unflattenMap (c : CylinderChart Ω) : RN m → RN m := Flattening.flatten 0 (-chartGraph c)

/-- The moved domain `T⁻¹(Ω)` in coordinates.
-/
def movedSet (c : CylinderChart Ω) : Set (RN m) := rigidFun c.T ⁻¹' (toPi m '' Ω)

/-- The flattened domain `Φ_c(T⁻¹ Ω)`.
-/
def flatSet (c : CylinderChart Ω) : Set (RN m) := unflattenMap c ⁻¹' movedSet c

/-- The flattened chart cylinder `Φ_c(cylinder) = {‖z'‖ < r, |zₙ| < ht}`.
-/
def flatCyl (c : CylinderChart Ω) : Set (RN m) :=
  unflattenMap c ⁻¹' (toPi m '' cylinder c.g c.r c.ht)

/-- The lower half-space `{zₙ < 0}` of `ℝⁿ`.
-/
def lowerHalf (m : ℕ) : Set (RN m) := {z | z (Fin.last m) < 0}

/-- `flatCyl c` is open. -/
theorem isOpen_flatCyl : IsOpen (flatCyl c) :=
  (isOpen_image_toPi (isOpen_cylinder c.hg.continuous _ _)).preimage
    (contDiff_flatten 0 (contDiff_chartGraph c c.hg).neg).continuous

/-- `unflattenMap c z (Fin.castSucc j)` equals `z (Fin.castSucc j)`. -/
theorem unflattenMap_castSucc (z : RN m) (j : Fin m) :
    unflattenMap c z (Fin.castSucc j) = z (Fin.castSucc j) :=
  (Flattening.flatten_castSucc (0 : Flattening.E m) (-chartGraph c) z j).trans
    (by rw [Pi.zero_apply, sub_zero])

/-- `unflattenMap c z (Fin.last m)` equals `z (Fin.last m) + chartGraph c (Fin.init z)`. -/
theorem unflattenMap_last (z : RN m) :
    unflattenMap c z (Fin.last m) = z (Fin.last m) + chartGraph c (Fin.init z) := by
  have h := Flattening.flatten_last (0 : Flattening.E m) (-chartGraph c) z
  rw [Pi.neg_apply, sub_neg_eq_add] at h
  exact h

/-- The point of `EN m` corresponding to a flat coordinate point `z`.
-/
theorem horiz_unflatten (z : RN m) :
    horiz ((toPi m).symm (unflattenMap c z)) = (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.init z) := by
  apply (EuclideanSpace.equiv (Fin m) ℝ).injective
  funext j
  rw [ContinuousLinearEquiv.apply_symm_apply]
  show (horiz ((toPi m).symm (unflattenMap c z))).ofLp j = Fin.init z j
  rw [horiz_toPi_symm]
  exact unflattenMap_castSucc c z j

/-- `vert ((toPi m).symm (unflattenMap c z))` equals `z (Fin.last m) + c.g (horiz ((toPi m).symm
(unflattenMap c z)))`. -/
theorem vert_unflatten (z : RN m) :
    vert ((toPi m).symm (unflattenMap c z))
      = z (Fin.last m) + c.g (horiz ((toPi m).symm (unflattenMap c z))) := by
  rw [vert_toPi_symm, horiz_unflatten]
  exact unflattenMap_last c z

/-- **In the flattened chart, the domain is the lower half-space**:
`Φ_c(T⁻¹Ω) ∩ Φ_c(cylinder) = {zₙ < 0} ∩ Φ_c(cylinder)`.
-/
theorem flatSet_inter_flatCyl (hΩ : IsOpen Ω) :
    flatSet c ∩ flatCyl c = lowerHalf m ∩ flatCyl c := by
  ext z
  set y : EN m := (toPi m).symm (unflattenMap c z) with hy
  have hmem : z ∈ flatCyl c ↔ y ∈ cylinder c.g c.r c.ht := by
    rw [flatCyl, mem_preimage, mem_image_toPi_iff]
  have hflat : z ∈ flatSet c ↔ c.T y ∈ Ω := by
    rw [flatSet, mem_preimage, movedSet, mem_preimage, mem_image_toPi_iff, rigidFun,
      ContinuousLinearEquiv.symm_apply_apply]
  have hlow : z ∈ lowerHalf m ↔ vert y < c.g (horiz y) := by
    rw [lowerHalf, mem_setOf_eq, hy, vert_unflatten]
    constructor <;> intro h <;> linarith
  -- inside the cylinder, `T y ∈ Ω ↔ y` lies strictly below the graph
  have hkey : y ∈ cylinder c.g c.r c.ht → (c.T y ∈ Ω ↔ vert y < c.g (horiz y)) := by
    intro hyc
    constructor
    · intro hTy
      have h1 : c.T y ∈ Ω ∩ c.U := ⟨hTy, mem_image_of_mem _ hyc⟩
      rw [c.inter_U hΩ] at h1
      obtain ⟨y', ⟨hy'sub, -⟩, hy'eq⟩ := h1
      rw [c.T.injective hy'eq] at hy'sub
      exact hy'sub
    · intro hlt
      exact c.mem_inside y hyc hlt
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hlow.mpr ((hkey (hmem.mp h2)).mp (hflat.mp h1)), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hflat.mpr ((hkey (hmem.mp h2)).mpr (hlow.mp h1)), h2⟩

/-- The `VolDiffeo` from the flat coordinates of the chart to the moved coordinates
(`toFun = Ψ_c = Φ_{−γ_c}`), for a chart with smooth graph function.
-/
def chartShear (hg : ContDiff ℝ ∞ c.g) : VolDiffeo (dN m) :=
  shearVolDiffeo (contDiff_chartGraph c hg).neg

end Chart
end Sobolev.ChartFlattening
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
/-- A `C¹` bijection `Ψ` of `ℝᵈ` with `C¹` inverse `Φ`, preserving Lebesgue measure.
-/
structure C1MeasDiffeo (d : ℕ+) where
  /-- The map `Ψ` (from the new coordinates to the old ones). -/
  toFun : (Fin d → ℝ) → (Fin d → ℝ)
  /-- The inverse map `Φ`. -/
  invFun : (Fin d → ℝ) → (Fin d → ℝ)
  /-- For every `z`, `invFun (toFun z)` equals `z`. -/
  left_inv : ∀ z, invFun (toFun z) = z
  /-- For every `x`, `toFun (invFun x)` equals `x`. -/
  right_inv : ∀ x, toFun (invFun x) = x
  /-- `toFun` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- `invFun` is continuously differentiable. -/
  contDiff_inv : ContDiff ℝ 1 invFun
  /-- `toFun` pushes `volume` forward to `volume`. -/
  measurePreserving : MeasurePreserving toFun volume volume

namespace C1MeasDiffeo
variable (D : C1MeasDiffeo d) {U V : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- `D.toFun` is continuous. -/
theorem continuous_toFun : Continuous D.toFun := D.contDiff.continuous

/-- `D.invFun` is continuous. -/
theorem continuous_invFun : Continuous D.invFun := D.contDiff_inv.continuous

/-- `Ψ` as a homeomorphism of `ℝᵈ`.
-/
def toHomeomorph : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := D.toFun
  invFun := D.invFun
  left_inv := D.left_inv
  right_inv := D.right_inv
  continuous_toFun := D.continuous_toFun
  continuous_invFun := D.continuous_invFun

/-- `D.toFun` is a measurable embedding. -/
theorem measurableEmbedding : MeasurableEmbedding D.toFun :=
  D.toHomeomorph.measurableEmbedding

/-- If `D.toFun ⁻¹' U = V`, then `D.toFun` pushes `μU d V` forward to `μU d U`. -/
theorem measurePreserving_restrict (hVeq : D.toFun ⁻¹' U = V) :
    MeasurePreserving D.toFun (μU d V) (μU d U) := by
  rw [← hVeq]
  exact D.measurePreserving.restrict_preimage_emb D.measurableEmbedding U

/-- Transport of a.e. equalities along `Ψ`.
-/
theorem ae_comp (hVeq : D.toFun ⁻¹' U = V) {F G : (Fin d → ℝ) → ℝ} (h : F =ᵐ[μU d U] G) :
    (fun z => F (D.toFun z)) =ᵐ[μU d V] fun z => G (D.toFun z) :=
  (D.measurePreserving_restrict hVeq).quasiMeasurePreserving.ae_eq_comp h

/-- If `D.toFun ⁻¹' U = V` and `K ⊆ V`, then `D.toFun '' K` is contained in `U`. -/
theorem image_subset_of_preimage_eq (hVeq : D.toFun ⁻¹' U = V) {K : Set (Fin d → ℝ)}
    (hK : K ⊆ V) : D.toFun '' K ⊆ U := by
  rintro _ ⟨z, hz, rfl⟩
  have h := hK hz
  rw [← hVeq] at h
  exact h

/-- `f ∘ Ψ` as an element of `L¹_loc(V)`, `V = Ψ⁻¹(U)`.
-/
def pullLoc (hVeq : D.toFun ⁻¹' U = V) (f : Lp_locU d 1 U) : Lp_locU d 1 V := by
  have hmp : MeasurePreserving D.toFun (μU d V) (μU d U) := D.measurePreserving_restrict hVeq
  refine ⟨AEEqFun.compMeasurePreserving (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) D.toFun hmp, ?_⟩
  intro C hC hCV
  have hCU : D.toFun '' C ⊆ U := D.image_subset_of_preimage_eq hVeq hCV
  have h1 : MemLp (f : (Fin d → ℝ) → ℝ) 1 (volume.restrict (D.toFun '' C)) :=
    f.2 _ (hC.image D.continuous_toFun) hCU
  have h2 : MeasurePreserving D.toFun (volume.restrict C) (volume.restrict (D.toFun '' C)) :=
    D.measurePreserving.restrict_image_emb D.measurableEmbedding C
  refine (memLp_congr_ae ?_).mpr (h1.comp_measurePreserving h2)
  exact ae_mono (Measure.restrict_mono hCV le_rfl) (AEEqFun.coeFn_compMeasurePreserving _ hmp)

/-- If `D.toFun ⁻¹' U = V`, then `((D.pullLoc hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)` agrees
with `fun z => (f : (Fin d → ℝ) → ℝ) (D.toFun z)` almost everywhere with respect to `μU d V`. -/
theorem pullLoc_coe (hVeq : D.toFun ⁻¹' U = V) (f : Lp_locU d 1 U) :
    ((D.pullLoc hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun z => (f : (Fin d → ℝ) → ℝ) (D.toFun z) :=
  AEEqFun.coeFn_compMeasurePreserving (f : (Fin d → ℝ) →ₘ[μU d U] ℝ)
    (D.measurePreserving_restrict hVeq)

variable [Fact (1 ≤ p)]
end C1MeasDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
open GeneralizedDivergenceStandalone Flattening
namespace Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω)
/-- `Θ_c`: flat chart coordinates → original coordinates (`toPi`-image of `Ω`).
-/
noncomputable def chartMap (c : CylinderChart Ω) : RN m → RN m :=
  fun z => rigidFun c.T (unflattenMap c z)

/-- `Θ_c⁻¹`: original coordinates → flat chart coordinates.
-/
noncomputable def chartMapInv (c : CylinderChart Ω) : RN m → RN m :=
  fun x => flattenMap c (rigidFun c.T.symm x)

/-- `chartMapInv c (chartMap c z)` equals `z`. -/
theorem chartMapInv_chartMap (z : RN m) : chartMapInv c (chartMap c z) = z := by
  simp only [chartMapInv, chartMap, rigidFun_symm_rigidFun]
  exact flatten_flatten_neg (chartGraph c) z

/-- `chartMap c (chartMapInv c x)` equals `x`. -/
theorem chartMap_chartMapInv (x : RN m) : chartMap c (chartMapInv c x) = x := by
  exact (congrArg (rigidFun c.T) (flatten_neg_flatten (chartGraph c) (rigidFun c.T.symm x))).trans
    (rigidFun_rigidFun_symm c.T x)

/-- `chartMap c` is continuously differentiable. -/
theorem contDiff_chartMap : ContDiff ℝ 1 (chartMap c) :=
  ((contDiff_rigidFun c.T).of_le (by exact_mod_cast le_top)).comp
    (contDiff_flatten 0 (contDiff_chartGraph c c.hg).neg)

/-- `chartMapInv c` is continuously differentiable. -/
theorem contDiff_chartMapInv : ContDiff ℝ 1 (chartMapInv c) :=
  (contDiff_flatten 0 (contDiff_chartGraph c c.hg)).comp
    ((contDiff_rigidFun c.T.symm).of_le (by exact_mod_cast le_top))

/-- `chartMap c` pushes `(volume : Measure (RN m))` forward to `volume`. -/
theorem measurePreserving_chartMap :
    MeasurePreserving (chartMap c) (volume : Measure (RN m)) volume :=
  (measurePreserving_rigidFun c.T).comp
    (measurePreserving_flatten 0 (contDiff_chartGraph c c.hg).neg)

/-- `chartMapInv c` pushes `(volume : Measure (RN m))` forward to `volume`. -/
theorem measurePreserving_chartMapInv :
    MeasurePreserving (chartMapInv c) (volume : Measure (RN m)) volume :=
  (measurePreserving_flatten 0 (contDiff_chartGraph c c.hg)).comp
    (measurePreserving_rigidFun c.T.symm)

/-- `chartMap c ⁻¹' (toPi m '' Ω)` equals `flatSet c`. -/
theorem chartMap_preimage_image_domain : chartMap c ⁻¹' (toPi m '' Ω) = flatSet c := rfl

/-- The preimage under the rigid motion (in coordinates) of `toPi '' (T '' S)` is `toPi '' S`.
-/
theorem rigidFun_preimage_image_image (S : Set (EN m)) :
    rigidFun c.T ⁻¹' (toPi m '' (c.T '' S)) = toPi m '' S := by
  rw [rigidFun_preimage_image, c.T.injective.preimage_image]

/-- `chartMap c ⁻¹' (toPi m '' c.U)` equals `flatCyl c`. -/
theorem chartMap_preimage_image_chartU : chartMap c ⁻¹' (toPi m '' c.U) = flatCyl c := by
  show unflattenMap c ⁻¹' (rigidFun c.T ⁻¹' (toPi m '' (c.T '' cylinder c.g c.r c.ht))) = _
  rw [rigidFun_preimage_image_image]
  rfl

/-- `lowerHalf m` equals `{x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0}`. -/
theorem lowerHalf_eq_setOf :
    lowerHalf m = {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0} := by
  ext x; simp [lowerHalf]

/-- `chartMap c` is surjective. -/
theorem surjective_chartMap : Function.Surjective (chartMap c) :=
  Function.LeftInverse.surjective (chartMap_chartMapInv c)

/-- `chartMapInv c ⁻¹' S` equals `chartMap c '' S`. -/
theorem preimage_chartMapInv_eq_image (S : Set (RN m)) :
    chartMapInv c ⁻¹' S = chartMap c '' S := by
  ext x
  constructor
  · intro h
    exact ⟨chartMapInv c x, h, chartMap_chartMapInv c x⟩
  · rintro ⟨z, hz, rfl⟩
    show chartMapInv c (chartMap c z) ∈ S
    rw [chartMapInv_chartMap]
    exact hz

/-- `chartMap c '' flatCyl c` equals `toPi m '' c.U`. -/
theorem image_chartMap_flatCyl : chartMap c '' flatCyl c = toPi m '' c.U := by
  rw [← chartMap_preimage_image_chartU]
  exact Set.image_preimage_eq _ (surjective_chartMap c)

/-- `chartMapInv c ⁻¹' flatCyl c` equals `toPi m '' c.U`. -/
theorem chartMapInv_preimage_flatCyl : chartMapInv c ⁻¹' flatCyl c = toPi m '' c.U := by
  rw [preimage_chartMapInv_eq_image, image_chartMap_flatCyl]

/-- [tbnode: ref:a3202565e060d0a1bdd6d1c2] **The chart window is the lower half of the flat
cylinder**: for open `Ω ⊆ EN m` with cylinder chart `c`, `Θ_c⁻¹(Ω ∩ U_c)` is
`flatCyl c ∩ {x : xₙ < 0}`.
Reference: `Sobolev.ChartFlattening.chartMap_preimage_inter`
(`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`, lines 199–203). -/
theorem chartMap_preimage_inter (hΩ : IsOpen Ω) :
    chartMap c ⁻¹' (toPi m '' Ω ∩ toPi m '' c.U)
      = flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0} := by
  rw [Set.preimage_inter, chartMap_preimage_image_domain, chartMap_preimage_image_chartU,
    flatSet_inter_flatCyl c hΩ, lowerHalf_eq_setOf, Set.inter_comm]

/-- If `Ω` is open, then `chartMapInv c ⁻¹' (flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) -
0) < 0})` equals `toPi m '' Ω ∩ toPi m '' c.U`. -/
theorem chartMapInv_preimage_lowerFlatCyl (hΩ : IsOpen Ω) :
    chartMapInv c ⁻¹' (flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0})
      = toPi m '' Ω ∩ toPi m '' c.U := by
  rw [preimage_chartMapInv_eq_image, ← chartMap_preimage_inter c hΩ]
  exact Set.image_preimage_eq _ (surjective_chartMap c)

/-- `Fin.init (toPi y)`, read back in `EuclideanSpace`, is `horiz y`.
-/
theorem equiv_symm_init_toPi (y : EN m) :
    (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.init (toPi m y)) = horiz y := by
  apply (EuclideanSpace.equiv (Fin m) ℝ).injective
  funext j
  rw [ContinuousLinearEquiv.apply_symm_apply]
  show Fin.init (toPi m y) j = (horiz y).ofLp j
  exact toPi_apply_castSucc y j

/-- `rigidFun c.T.symm (toPi m (c.T y))` equals `toPi m y`. -/
theorem rigidFun_symm_toPi_apply (y : EN m) :
    rigidFun c.T.symm (toPi m (c.T y)) = toPi m y := by
  simp [rigidFun]

/-- **Boundary points of `Ω` in the chart go to the flat face `{zₙ = 0}`.**
-/
theorem chartMapInv_toPi_last_eq_zero_of_frontier (hΩ : IsOpen Ω) {x : EN m}
    (hx : x ∈ frontier Ω) (hxU : x ∈ c.U) : chartMapInv c (toPi m x) (Fin.last m) = 0 := by
  have hmem : x ∈ c.T '' graph c.g (Metric.ball (0 : EM m) c.r) := by
    rw [← c.frontier_inter_U hΩ]
    exact ⟨hx, hxU⟩
  obtain ⟨y, ⟨z, -, rfl⟩, rfl⟩ := hmem
  show Flattening.flatten 0 (chartGraph c) (rigidFun c.T.symm (toPi m (c.T (graphMap c.g z))))
    (Fin.last m) = 0
  rw [rigidFun_symm_toPi_apply]
  have h := Flattening.flatten_last (0 : Flattening.E m) (chartGraph c) (toPi m (graphMap c.g z))
  rw [h, toPi_apply_last, chartGraph, equiv_symm_init_toPi]
  show c.g z - c.g z = 0
  exact sub_self _

/-- [tbnode: ref:8910b9586fffe35134a46202] `Θ_c` as a `C¹` measure-preserving diffeomorphism of `ℝⁿ` (flat → original coordinates).
-/
noncomputable def chartDiffeo (c : CylinderChart Ω) : Sobolev.C1MeasDiffeo (dN m) where
  toFun := chartMap c
  invFun := chartMapInv c
  left_inv := chartMapInv_chartMap c
  right_inv := chartMap_chartMapInv c
  contDiff := contDiff_chartMap c
  contDiff_inv := contDiff_chartMapInv c
  measurePreserving := measurePreserving_chartMap c

/-- `Θ_c⁻¹` as a `C¹` measure-preserving diffeomorphism of `ℝⁿ` (original → flat coordinates).
-/
noncomputable def chartDiffeoInv (c : CylinderChart Ω) : Sobolev.C1MeasDiffeo (dN m) where
  toFun := chartMapInv c
  invFun := chartMap c
  left_inv := chartMap_chartMapInv c
  right_inv := chartMapInv_chartMap c
  contDiff := contDiff_chartMapInv c
  contDiff_inv := contDiff_chartMap c
  measurePreserving := measurePreserving_chartMapInv c

end Sobolev.ChartFlattening
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
section Restrict
variable {U U' : Set (Fin d → ℝ)}
/-- An integral over `U' ⊆ U` of `G · ψ` with `tsupport ψ ⊆ U'` equals the integral over `U`
(no measurability of `U` needed).
-/
theorem setIntegral_subset_eq_of_tsupport_subset (hU' : MeasurableSet U') (hsub : U' ⊆ U)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : tsupport ψ ⊆ U') (G : (Fin d → ℝ) → ℝ) :
    ∫ x in U', G x * ψ x = ∫ x in U, G x * ψ x := by
  have h1 : volume.restrict U' = (volume.restrict U).restrict U' := by
    rw [Measure.restrict_restrict hU', inter_eq_self_of_subset_left hsub]
  rw [h1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ h), mul_zero]

/-- Restriction of an `L¹_loc(U)` class to an open subset `U' ⊆ U`.
-/
noncomputable def restrictClassTo (_hU' : IsOpen U') (hsub : U' ⊆ U) (f : Lp_locU d 1 U) :
    Lp_locU d 1 U' :=
  ⟨AEEqFun.mk (⇑(f : (Fin d → ℝ) →ₘ[μU d U] ℝ))
      ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl)),
    fun C hC hCU' =>
      (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU' le_rfl) (AEEqFun.coeFn_mk _ _))).mpr
        (f.2 C hC (hCU'.trans hsub))⟩

/-- If `U'` is open and `U' ⊆ U`, then `((restrictClassTo hU' hsub f : (Fin d → ℝ) →ₘ[μU d U'] ℝ)
: (Fin d → ℝ) → ℝ)` agrees with `(f : (Fin d → ℝ) → ℝ)` almost everywhere with respect to `μU d
U'`. -/
theorem restrictClassTo_coe (hU' : IsOpen U') (hsub : U' ⊆ U) (f : Lp_locU d 1 U) :
    ((restrictClassTo hU' hsub f : (Fin d → ℝ) →ₘ[μU d U'] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U'] (f : (Fin d → ℝ) → ℝ) :=
  AEEqFun.coeFn_mk _ _

/-- [tbnode: ref:81dd7c548deb0d090b1c82ce] Weak derivatives restrict to open subsets: for open
`U' ⊆ U`, if `g = ∂ⱼf` weakly on `U` then `g|_{U'} = ∂ⱼ(f|_{U'})` weakly on `U'`; applied to the
weak-derivative class of `u ∈ W^{1,p}(U)` (`WeakmultiderivU_spec`), restriction commutes with
weak differentiation.
Reference: `Sobolev.restrictClassTo_weakDerivClass_locCk`
(`PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHkCk.lean`).
-/
theorem isWeakMultiDerivU_restrictClassTo (hU' : IsOpen U') (hsub : U' ⊆ U)
    {f g : Lp_locU d 1 U} (s : Fin 1 → Fin d) (h : IsWeakMultiDerivU U s f g) :
    IsWeakMultiDerivU U' s (restrictClassTo hU' hsub f) (restrictClassTo hU' hsub g) := by
  rw [← fin_one_fun_eq s] at h ⊢
  set j := s 0 with hj
  rw [isWeakMultiDerivU_fin_one_iff] at h ⊢
  intro φ hφ
  have hφU : φ ∈ Cc_inftyU d U := ⟨hφ.1, hφ.2.1.trans hsub, hφ.2.2⟩
  have hDφ := fderiv_single_mem_Cc_inftyU hφ j
  have e1 : ∫ x in U', (restrictClassTo hU' hsub f : (Fin d → ℝ) → ℝ) x
        * fderiv ℝ φ x (Pi.single j 1)
      = ∫ x in U, (f : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1) := by
    have h1 : ∫ x in U', (restrictClassTo hU' hsub f : (Fin d → ℝ) → ℝ) x
          * fderiv ℝ φ x (Pi.single j 1)
        = ∫ x in U', (f : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1) := by
      refine integral_congr_ae ?_
      filter_upwards [restrictClassTo_coe hU' hsub f] with x hx
      rw [hx]
    rw [h1]
    exact setIntegral_subset_eq_of_tsupport_subset hU'.measurableSet hsub hDφ.2.1 _
  have e2 : ∫ x in U', (restrictClassTo hU' hsub g : (Fin d → ℝ) → ℝ) x * φ x
      = ∫ x in U, (g : (Fin d → ℝ) → ℝ) x * φ x := by
    have h1 : ∫ x in U', (restrictClassTo hU' hsub g : (Fin d → ℝ) → ℝ) x * φ x
        = ∫ x in U', (g : (Fin d → ℝ) → ℝ) x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [restrictClassTo_coe hU' hsub g] with x hx
      rw [hx]
    rw [h1]
    exact setIntegral_subset_eq_of_tsupport_subset hU'.measurableSet hsub hφ.2.1 _
  rw [e1, e2]
  exact h φ hφU

end Restrict
section GlobalMul
variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
end GlobalMul
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackHigher.lean`
noncomputable section
open MeasureTheory Set Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
section Restrict
variable {U U' : Set (Fin d → ℝ)}

end Restrict
namespace VolDiffeo
variable (D : VolDiffeo d) {U V : Set (Fin d → ℝ)}

end VolDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundaryC2Representative.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
open Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)}
section ChartGeometry
variable (c : CylinderChart Ω)

end ChartGeometry
end Sobolev.DomainEN
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingC0Quantitative.lean`
open MeasureTheory Set Bornology Filter Topology
open GeneralizedDivergenceStandalone
open scoped ENNReal
namespace Sobolev.C1Domain
variable {m : ℕ} {Ω : Set (EN m)}
/-- [tbnode: ref:6e618a91909751746a6161f4] **Uniqueness of the continuous representative on the closure**: two functions continuous on
`closure Ω` whose coordinate expressions agree a.e. on `Ω` agree on `closure Ω`.
-/
theorem eqOn_closure_of_ae_eq (hΩ : IsOpen Ω) {g₁ g₂ : EN m → ℝ}
    (h₁ : ContinuousOn g₁ (closure Ω)) (h₂ : ContinuousOn g₂ (closure Ω))
    (hae : (fun y => g₁ ((toPi m).symm y)) =ᵐ[μU (dN m) (toPi m '' Ω)]
      fun y => g₂ ((toPi m).symm y)) :
    EqOn g₁ g₂ (closure Ω) := by
  have hc : ∀ g : EN m → ℝ, ContinuousOn g (closure Ω) →
      ContinuousOn (fun y => g ((toPi m).symm y)) (toPi m '' Ω) := by
    intro g hg
    refine (hg.mono subset_closure).comp (toPi m).symm.continuous.continuousOn ?_
    intro y hy
    exact mem_image_toPi_iff.mp hy
  have hae' : (fun y => g₁ ((toPi m).symm y)) =ᵐ[(volume : Measure (RN m)).restrict (toPi m '' Ω)]
      fun y => g₂ ((toPi m).symm y) := hae
  have hEq : EqOn (fun y => g₁ ((toPi m).symm y)) (fun y => g₂ ((toPi m).symm y)) (toPi m '' Ω) :=
    Measure.eqOn_open_of_ae_eq hae' (isOpen_image_toPi hΩ) (hc g₁ h₁) (hc g₂ h₂)
  have hΩeq : EqOn g₁ g₂ Ω := fun x hx => by
    have := hEq (mem_image_of_mem (toPi m) hx)
    simpa using this
  intro x hx
  haveI : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have t₁ : Tendsto g₁ (𝓝[Ω] x) (𝓝 (g₁ x)) :=
    (h₁ x hx).mono_left (nhdsWithin_mono _ subset_closure)
  have t₂ : Tendsto g₂ (𝓝[Ω] x) (𝓝 (g₂ x)) :=
    (h₂ x hx).mono_left (nhdsWithin_mono _ subset_closure)
  have t₁' : Tendsto g₂ (𝓝[Ω] x) (𝓝 (g₁ x)) :=
    t₁.congr' (eventually_nhdsWithin_of_forall fun y hy => hΩeq hy)
  exact tendsto_nhds_unique t₁' t₂

section
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {r : ℕ}
  (hr : ((m + 1 : ℕ) : ℝ) < 2 * (r : ℝ))
variable [CompactSpace (closure Ω)]
end
end Sobolev.C1Domain
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundaryCkRepresentative.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
open Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN
end
end

section

end

section
open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Elliptic

variable {d : ℕ+}

end Elliptic
end

section
open Set

end

section
open MeasureTheory Set
open scoped ENNReal Pointwise

end

section

namespace GeneralizedDivergenceStandalone

end GeneralizedDivergenceStandalone
end

section
/-! ## L14: Layers below a graph and the zero trace of `H¹₀`

Auxiliary facts for `Sobolev.DomainEN.eq_zero_on_frontier_of_ae_eq_H1U0`: Fubini over a layer
`{x' ∈ B, g x' − h < xₙ < g x'}` below a graph, the Friedrichs inequality
`∫_layer ψ² ≤ h² ∫_layer (∂ₙψ)²` for `C¹` functions vanishing on the graph, and the passage of
`L²` inequalities on a subset from test functions to `H¹₀`. -/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace GeneralizedDivergenceStandalone

/-- **Fubini over a layer below a graph**: for a measurable base set `B ⊆ ℝᵐ`, continuous `g` and
`h ∈ ℝ`, the integral over `{x : x' ∈ B, g x' − h < xₙ < g x'}` of a measurable `G ≥ 0` is the
iterated integral `∫_B ∫_{g x' − h}^{g x'} G(x', t) dt dx'`.
-/
theorem lintegral_graphLayer_eq {m : ℕ} {g : EM m → ℝ} (hg : Continuous g) {B : Set (EM m)}
    (hB : MeasurableSet B) (h : ℝ) {G : EN m → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in {y : EN m | horiz y ∈ B ∧ g (horiz y) - h < vert y ∧ vert y < g (horiz y)}, G y =
      ∫⁻ x' in B, ∫⁻ t in Ioo (g x' - h) (g x'), G (WithLp.toLp 2 (x', t)) := by
  set L := {y : EN m | horiz y ∈ B ∧ g (horiz y) - h < vert y ∧ vert y < g (horiz y)} with hL
  have hhc : Continuous (horiz : EN m → EM m) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)
  have hvc : Continuous (vert : EN m → ℝ) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)
  have hLm : MeasurableSet L := by
    have e' : L = horiz ⁻¹' B ∩ ({y | g (horiz y) - h < vert y} ∩ {y | vert y < g (horiz y)}) :=
      rfl
    rw [e']
    exact (hB.preimage hhc.measurable).inter ((measurableSet_lt
      ((hg.comp hhc).sub continuous_const).measurable hvc.measurable).inter
      (measurableSet_lt hvc.measurable (hg.comp hhc).measurable))
  have hmeas : Measurable fun y => L.indicator G y := hG.indicator hLm
  rw [← lintegral_indicator hLm,
    ← (WithLp.volume_preserving_toLp (EM m) ℝ).lintegral_comp hmeas, Measure.volume_eq_prod]
  rw [lintegral_prod (fun a => L.indicator G (WithLp.toLp 2 a))
    (hmeas.comp (WithLp.measurable_toLp 2 (EM m × ℝ))).aemeasurable, ← lintegral_indicator hB]
  refine lintegral_congr fun x' => ?_
  by_cases hx : x' ∈ B
  · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    simp only [indicator, mem_Ioo]
    have hmem : (WithLp.toLp 2 (x', t) : EN m) ∈ L ↔ g x' - h < t ∧ t < g x' := by
      show (x' ∈ B ∧ g x' - h < t ∧ t < g x') ↔ _
      exact and_iff_right hx
    simp only [hmem]
  · rw [indicator_of_notMem hx]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t => ?_) |>.trans rfl
    simp only [indicator]
    exact if_neg fun h' => hx h'.1

/-- **Friedrichs inequality in a layer below a graph**: if `ψ ∈ C¹(ℝⁿ)` vanishes on the graph
`{xₙ = g x'}` over `B`, then over the layer `{x' ∈ B, g x' − h < xₙ < g x'}`,
`∫ ψ² ≤ h² ∫ (∂ₙψ)²` (one-dimensional FTC from the graph plus Cauchy–Schwarz, then Fubini).
-/
theorem lintegral_sq_graphLayer_le {m : ℕ} {ψ : EN m → ℝ} (hψ : ContDiff ℝ 1 ψ) {g : EM m → ℝ}
    (hg : Continuous g) {B : Set (EM m)} (hB : MeasurableSet B) {h : ℝ} (hh : 0 < h)
    (h0 : ∀ x' ∈ B, ψ (WithLp.toLp 2 (x', g x')) = 0) :
    ∫⁻ y in {y : EN m | horiz y ∈ B ∧ g (horiz y) - h < vert y ∧ vert y < g (horiz y)},
        ENNReal.ofReal (ψ y ^ 2)
      ≤ ENNReal.ofReal (h ^ 2) *
        ∫⁻ y in {y : EN m | horiz y ∈ B ∧ g (horiz y) - h < vert y ∧ vert y < g (horiz y)},
          ENNReal.ofReal (fderiv ℝ ψ y (WithLp.toLp 2 ((0 : EM m), (1 : ℝ))) ^ 2) := by
  -- the one-dimensional inequality below a zero
  have layer_sq_le : ∀ {F F' : ℝ → ℝ}, (∀ t, HasDerivAt F (F' t) t) → Continuous F' →
      ∀ {b : ℝ}, F b = 0 →
      ∫ t in Ioc (b - h) b, F t ^ 2 ≤ h ^ 2 * ∫ t in Ioc (b - h) b, F' t ^ 2 := by
    intro F F' hF hF' b hb
    have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
    set I := ∫ t in (b - h)..b, F' t ^ 2 with hI
    have hI' : ∫ t in Ioc (b - h) b, F' t ^ 2 = I := by
      rw [hI, intervalIntegral.integral_of_le (by linarith)]
    have hpt : ∀ t ∈ Ioc (b - h) b, F t ^ 2 ≤ h * I := by
      intro t ht
      have hftc : ∫ s in t..b, F' s = F b - F t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
          (hF'.intervalIntegrable _ _)
      have h1 : F t ^ 2 = (∫ s in t..b, F' s) ^ 2 := by rw [hftc, hb]; ring
      have h2 := Sobolev.sq_intervalIntegral_le' ht.2 (hF'.intervalIntegrable t b)
        ((hF'.pow 2).intervalIntegrable t b)
      have h3 : ∫ s in t..b, F' s ^ 2 ≤ I := by
        rw [hI]
        apply intervalIntegral.integral_mono_interval (le_of_lt ht.1) ht.2 le_rfl
        · exact Eventually.of_forall fun s => sq_nonneg _
        · exact (hF'.pow 2).intervalIntegrable _ _
      have hI0 : 0 ≤ ∫ s in t..b, F' s ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun s _ => sq_nonneg _
      calc F t ^ 2 = (∫ s in t..b, F' s) ^ 2 := h1
        _ ≤ (b - t) * ∫ s in t..b, F' s ^ 2 := h2
        _ ≤ h * I := by
          apply mul_le_mul (by linarith [ht.1]) h3 hI0 hh.le
    have hint : IntegrableOn (fun t => F t ^ 2) (Ioc (b - h) b) :=
      ((hFc.pow 2).integrableOn_Icc (a := b - h) (b := b)).mono_set Ioc_subset_Icc_self
    calc ∫ t in Ioc (b - h) b, F t ^ 2 ≤ ∫ t in Ioc (b - h) b, h * I :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc hpt
      _ = h ^ 2 * ∫ t in Ioc (b - h) b, F' t ^ 2 := by
          rw [setIntegral_const, hI', Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  set e : EN m := WithLp.toLp 2 ((0 : EM m), (1 : ℝ))
  have hline : ∀ (x' : EM m) (t : ℝ),
      HasDerivAt (fun s : ℝ => (WithLp.toLp 2 (x', s) : EN m)) e t := by
    intro x' t
    have h : (fun s : ℝ => (WithLp.toLp 2 (x', s) : EN m)) =
        fun s => (WithLp.toLp 2 (x', (0:ℝ)) : EN m) + s • e := by
      funext s
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
      simp
    rw [h]
    simpa using ((hasDerivAt_id t).smul_const e).const_add (WithLp.toLp 2 (x', (0:ℝ)) : EN m)
  have hψc : Continuous ψ := hψ.continuous
  have hDψc : Continuous fun y => fderiv ℝ ψ y e :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [lintegral_graphLayer_eq hg hB h (G := fun y => ENNReal.ofReal (ψ y ^ 2))
      (hψc.pow 2).measurable.ennreal_ofReal,
    lintegral_graphLayer_eq hg hB h (G := fun y => ENNReal.ofReal (fderiv ℝ ψ y e ^ 2))
      (hDψc.pow 2).measurable.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' hB).mpr (ae_of_all _ fun x' hx => ?_))
  set F : ℝ → ℝ := fun t => ψ (WithLp.toLp 2 (x', t))
  set F' : ℝ → ℝ := fun t => fderiv ℝ ψ (WithLp.toLp 2 (x', t)) e
  have hFd : ∀ t, HasDerivAt F (F' t) t := fun t =>
    ((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hline x' t)
  have hlc : Continuous fun t : ℝ => (WithLp.toLp 2 (x', t) : EN m) :=
    continuous_iff_continuousAt.mpr fun t => (hline x' t).continuousAt
  have hF'c : Continuous F' := hDψc.comp hlc
  have hFc : Continuous F := hψc.comp hlc
  have key := layer_sq_le hFd hF'c (b := g x') (h0 x' hx)
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at key
  have i1 : IntegrableOn (fun t => F t ^ 2) (Ioo (g x' - h) (g x')) :=
    ((hFc.pow 2).integrableOn_Icc (a := g x' - h) (b := g x')).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun t => F' t ^ 2) (Ioo (g x' - h) (g x')) :=
    ((hF'c.pow 2).integrableOn_Icc (a := g x' - h) (b := g x')).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun t => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun t => sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal key

end GeneralizedDivergenceStandalone

namespace Sobolev

/-- **`L²` inequalities on a subset pass from test functions to `H¹₀`**: if
`∫_A φ² ≤ K Σᵢ ∫_A (∂ᵢφ)²` for every `φ ∈ C_c^∞(U)`, then `∫_A w² ≤ K Σᵢ ∫_A (∂ᵢw)²` for every
`w ∈ H¹₀(U)` (both sides are continuous on `W^{1,2}(U)`, and `H¹₀(U)` is the closure of the
test-function classes).
-/
theorem H1U0.setIntegral_sq_le_of_forall_test {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {A : Set (Fin d → ℝ)} {K : ℝ}
    (htest : ∀ φ ∈ Cc_inftyU d U, ∫ p in A, φ p ^ 2 ∂(μU d U) ≤
      K * ∑ i : Fin d, ∫ p in A, (fderiv ℝ φ p (Pi.single i 1)) ^ 2 ∂(μU d U))
    (w : H1U0 d U hU) :
    ∫ p in A, (WkpU.toLp w.val : (Fin d → ℝ) → ℝ) p ^ 2 ∂(μU d U) ≤
      K * ∑ i : Fin d, ∫ p in A,
        (WkpU.derivtoLp w.val 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p ^ 2 ∂(μU d U) := by
  set R := LpToLpRestrictCLM (Fin d → ℝ) ℝ ℝ (μU d U) 2 A
  have hR : ∀ f : Lp ℝ 2 (μU d U), ‖R f‖ ^ 2 = ∫ p in A, f p ^ 2 ∂(μU d U) := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ A f] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  -- continuity of the two sides on `W^{1,2}(U)`
  have h_cont_toLp : Continuous (fun v : WkpU d 1 2 U hU => WkpU.toLp v) := by
    rw [Metric.continuous_iff]; intro v ε hε
    exact ⟨ε, hε, fun w hw => by
      calc dist (WkpU.toLp w) (WkpU.toLp v)
          = ‖WkpU.toLp w - WkpU.toLp v‖ := dist_eq_norm _ _
        _ = ‖WkpU.toLp (w - v)‖ := by rw [← WkpU.toLp_sub]
        _ ≤ ‖w - v‖ := WkpU.norm_toLp_le _
        _ = dist w v := (dist_eq_norm _ _).symm
        _ < ε := hw⟩
  have h_cont_deriv : ∀ i : Fin d,
      Continuous (fun v : WkpU d 1 2 U hU => WkpU.derivtoLp v 1 le_rfl (fun _ => i)) := by
    intro i
    have huc : UniformContinuous (fun f : WkpU d 1 2 U hU =>
        WkpU.derivtoLp f 1 le_rfl (fun _ => i)) :=
      LipschitzWith.uniformContinuous (K := 1) fun f g => by
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
            dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub f g 1 le_rfl (fun _ => i)]
        exact ENNReal.ofReal_le_ofReal (WkpU.norm_derivtoLp_le (f - g) 1 le_rfl _)
    exact huc.continuous
  have hclosed : IsClosed {v : WkpU d 1 2 U hU | ‖R (WkpU.toLp v)‖ ^ 2 ≤
      K * ∑ i : Fin d, ‖R (WkpU.derivtoLp v 1 le_rfl (fun _ => i))‖ ^ 2} := by
    refine isClosed_le ((R.continuous.comp h_cont_toLp).norm.pow 2) ?_
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      ((R.continuous.comp (h_cont_deriv i)).norm.pow 2))
  have hbase : WkpU0.baseSet d 1 2 U hU ⊆ {v : WkpU d 1 2 U hU | ‖R (WkpU.toLp v)‖ ^ 2 ≤
      K * ∑ i : Fin d, ‖R (WkpU.derivtoLp v 1 le_rfl (fun _ => i))‖ ^ 2} := by
    rintro v ⟨φ, hφ, hrepr⟩
    simp only [mem_setOf_eq, hR]
    have h1 : ∫ p in A, (WkpU.toLp v : (Fin d → ℝ) → ℝ) p ^ 2 ∂(μU d U) =
        ∫ p in A, φ p ^ 2 ∂(μU d U) := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [(WkpU.memLp v).coeFn_toLp.trans hrepr] with x hx
      exact congrArg (fun r => r ^ 2) hx
    have h2 : ∀ i : Fin d, ∫ p in A, (WkpU.derivtoLp v 1 le_rfl (fun _ => i) :
        (Fin d → ℝ) → ℝ) p ^ 2 ∂(μU d U) =
        ∫ p in A, (fderiv ℝ φ p (Pi.single i 1)) ^ 2 ∂(μU d U) := by
      intro i
      set s : Fin 1 → Fin d := fun _ => i
      have hd1 : ((WkpU.derivtoLp v 1 le_rfl s : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ)
          =ᵐ[μU d U] (WkpU.weakDeriv v 1 le_rfl s : (Fin d → ℝ) → ℝ) :=
        (WkpU.weakDeriv_memLp v 1 le_rfl s).coeFn_toLp
      have hDφ := FderivCcinfty s hφ
      set Dφ_class : Lp_locU d 1 U := ccClass (U := U) hDφ.2.2.continuous hDφ.1
      have hIs : IsWeakMultiDerivU U s v.val Dφ_class :=
        isWeakMultiDerivU_one_of_Cc hU hφ s hrepr (ccClass_coe hDφ.2.2.continuous hDφ.1)
      have hd2 : (WkpU.weakDeriv v 1 le_rfl s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
          (Dφ_class : (Fin d → ℝ) → ℝ) :=
        WeakmultiderivU_unique hU s v.val (WkpU.hasWeakDeriv v 1 le_rfl s) Dφ_class hIs
      have hd3 : (Dφ_class : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
          (fun x => fderiv ℝ φ x (Pi.single i 1)) := by
        have := ccClass_coe (U := U) hDφ.2.2.continuous hDφ.1
        refine this.trans (ae_of_all _ fun y => ?_)
        show (iteratedFDeriv ℝ 1 φ y) (unitSeq s) = fderiv ℝ φ y (Pi.single i 1)
        rw [iteratedFDeriv_one_apply]
        simp [unitSeq, s]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hd1.trans (hd2.trans hd3)] with x hx
      exact congrArg (fun r => r ^ 2) hx
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i]
    exact htest φ hφ
  have hw := closure_minimal hbase hclosed w.property
  simp only [mem_setOf_eq, hR] at hw
  exact hw

end Sobolev

end

section
/-! ## L5: Sobolev functions on domains with smooth boundary -/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

/-- **Zero trace of continuous `H¹₀` representatives on smooth domains** (n-dimensional; the
ungrounded step G0001 s1.10.9): if `Ω ⊆ ℝⁿ = EN m` is bounded open with smooth boundary,
`ũ` is continuous on `Ω̄` and agrees a.e. on `Ω` with an element of `H¹₀(Ω)`, then `ũ = 0` on
`∂Ω`.  
-/
theorem eq_zero_on_frontier_of_ae_eq_H1U0 (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hsm : HasSmoothBoundary Ω) {ũ : EN m → ℝ} (hc : ContinuousOn ũ (closure Ω))
    (w : H1U0 (dN m) (toPi m '' Ω) (isOpen_image_toPi hΩ))
    (hw : (w : RN m → ℝ) =ᵐ[μU (dN m) (toPi m '' Ω)] fun y => ũ ((toPi m).symm y)) :
    ∀ x ∈ frontier Ω, ũ x = 0 := by
  intro x₀ hx₀
  by_contra hne
  set V := toPi m '' Ω with hVdef
  obtain ⟨c, -, hx₀c⟩ := hsm x₀ hx₀
  have hgc : Continuous c.g := c.hg.continuous
  have hhc : Continuous (horiz : EN m → EM m) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)
  have hvc : Continuous (vert : EN m → ℝ) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)
  -- `x₀` lies on the moved graph
  have hx₀' : x₀ ∈ c.T '' graph c.g (Metric.ball 0 c.r) := by
    rw [← CylinderChart.frontier_inter_U hΩ c]; exact ⟨hx₀, hx₀c⟩
  obtain ⟨_, ⟨z', hz', rfl⟩, hTz⟩ := hx₀'
  rw [mem_ball_zero_iff] at hz'
  set a := ũ x₀ with ha
  have ha0 : 0 < |a| := abs_pos.mpr hne
  -- continuity of `ũ` at `x₀`
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.mp
    (hc x₀ (frontier_subset_closure hx₀)) (|a| / 2) (by positivity)
  have hlow : ∀ x ∈ closure Ω, dist x x₀ < δ → a ^ 2 / 4 ≤ ũ x ^ 2 := by
    intro x hx hxd
    have h1 := hδu hx hxd
    rw [Real.dist_eq] at h1
    have h2 : |a| / 2 ≤ |ũ x| := by
      have := abs_sub_abs_le_abs_sub a (ũ x)
      rw [abs_sub_comm] at this
      linarith
    have h3 : (|a| / 2) ^ 2 ≤ |ũ x| ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [sq_abs, div_pow, sq_abs] at h3
    linarith
  -- continuity of `g` at `z'`
  obtain ⟨ρ₁, hρ₁, hρ₁g⟩ := Metric.continuous_iff.mp hgc z' (δ / 3) (by positivity)
  set ρ := min (min ρ₁ (δ / 3)) (c.r - ‖z'‖) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min hρ₁ (by positivity)) (by linarith)
  set B := Metric.ball z' ρ with hBdef
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < volume B := Metric.measure_ball_pos _ _ hρpos
  have hBfin : volume B < ⊤ := measure_ball_lt_top
  -- the layers
  let L : ℝ → Set (EN m) := fun h =>
    {y : EN m | horiz y ∈ B ∧ c.g (horiz y) - h < vert y ∧ vert y < c.g (horiz y)}
  have hcyl : ∀ y : EN m, horiz y ∈ B → |vert y - c.g (horiz y)| < c.ht →
      y ∈ cylinder c.g c.r c.ht := by
    intro y hy hyv
    refine ⟨?_, hyv⟩
    have h1 : dist (horiz y) z' < ρ := hy
    have h2 : ‖horiz y‖ ≤ ‖horiz y - z'‖ + ‖z'‖ := norm_le_norm_sub_add _ _
    rw [dist_eq_norm] at h1
    have : ρ ≤ c.r - ‖z'‖ := min_le_right _ _
    linarith
  have hLΩ : ∀ h, h ≤ c.ht → ∀ y ∈ L h, c.T y ∈ Ω := by
    intro h hh y hy
    refine c.mem_inside y (hcyl y hy.1 ?_) hy.2.2
    rw [abs_lt]; constructor <;> linarith [hy.2.1, hy.2.2]
  have hLdist : ∀ h, h ≤ δ / 3 → ∀ y ∈ L h, dist (c.T y) (c.T (graphMap c.g z')) < δ := by
    intro h hh y hy
    rw [c.T.dist_map, dist_eq_norm]
    have hy1 : ‖horiz y - z'‖ < δ / 3 := by
      have h1 : dist (horiz y) z' < ρ := hy.1
      rw [dist_eq_norm] at h1
      have : ρ ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hy2 : |c.g (horiz y) - c.g z'| < δ / 3 := by
      have h1 : dist (horiz y) z' < ρ := hy.1
      have : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
      have := hρ₁g (horiz y) (by linarith)
      rwa [Real.dist_eq] at this
    have hy3 : |vert y - c.g z'| < 2 * δ / 3 := by
      have : |vert y - c.g (horiz y)| < h := by
        rw [abs_lt]; constructor <;> linarith [hy.2.1, hy.2.2]
      calc |vert y - c.g z'| ≤ |vert y - c.g (horiz y)| + |c.g (horiz y) - c.g z'| :=
            abs_sub_le _ _ _
        _ < 2 * δ / 3 := by linarith
    have hsq : ‖y - graphMap c.g z'‖ ^ 2 = ‖horiz y - z'‖ ^ 2 + (vert y - c.g z') ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [horiz, vert, graphMap, sq_abs]
    have hle : ‖y - graphMap c.g z'‖ ≤ ‖horiz y - z'‖ + |vert y - c.g z'| := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [hsq, add_sq, sq_abs]
      linarith [mul_nonneg (mul_nonneg zero_le_two (norm_nonneg (horiz y - z')))
        (abs_nonneg (vert y - c.g z'))]
    linarith
  -- the chart map `Φ = toPi ∘ T` and the coordinate layers `A h = Φ '' L h`
  let Φh : EN m ≃ₜ RN m := c.T.toHomeomorph.trans (toPi m).toHomeomorph
  have hΦapp : ∀ y, Φh y = toPi m (c.T y) := fun y => rfl
  have hΦemb : MeasurableEmbedding Φh := Φh.measurableEmbedding
  have hΦrig : ∀ y, Φh y = Sobolev.ChartFlattening.rigidFun c.T (toPi m y) := by
    intro y; simp [hΦapp, Sobolev.ChartFlattening.rigidFun]
  have hΦmp : MeasurePreserving Φh volume volume := by
    have : (Φh : EN m → RN m) = Sobolev.ChartFlattening.rigidFun c.T ∘ toPi m := funext hΦrig
    rw [this]
    exact (Sobolev.ChartFlattening.measurePreserving_rigidFun c.T).comp measurePreserving_toPi
  have hΦsmooth : ContDiff ℝ ∞ (Φh : EN m → RN m) := by
    have : (Φh : EN m → RN m) = Sobolev.ChartFlattening.rigidFun c.T ∘ toPi m := funext hΦrig
    rw [this]
    exact (Sobolev.ChartFlattening.contDiff_rigidFun c.T).comp (toPi m).contDiff
  have hLm : ∀ h, MeasurableSet (L h) := by
    intro h
    have e' : L h = horiz ⁻¹' B ∩
        ({y | c.g (horiz y) - h < vert y} ∩ {y | vert y < c.g (horiz y)}) := rfl
    rw [e']
    exact (hBm.preimage hhc.measurable).inter ((measurableSet_lt
      ((hgc.comp hhc).sub continuous_const).measurable hvc.measurable).inter
      (measurableSet_lt hvc.measurable (hgc.comp hhc).measurable))
  let A : ℝ → Set (RN m) := fun h => Φh '' L h
  have hAm : ∀ h, MeasurableSet (A h) := fun h => hΦemb.measurableSet_image.mpr (hLm h)
  have hpre : ∀ h, Φh ⁻¹' A h = L h := fun h => Φh.injective.preimage_image _
  have hAV : ∀ h, h ≤ c.ht → A h ⊆ V := by
    rintro h hh _ ⟨y, hy, rfl⟩
    exact ⟨c.T y, hLΩ h hh y hy, rfl⟩
  have hvolL : ∀ h, 0 ≤ h → volume (L h) = ENNReal.ofReal h * volume B := by
    intro h hh
    have := lintegral_graphLayer_eq hgc hBm h (G := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul,
      Real.volume_Ioo] at this
    rw [this]
    simp only [sub_sub_cancel]
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hvolA : ∀ h, 0 ≤ h → volume (A h) = ENNReal.ofReal h * volume B := by
    intro h hh
    rw [← hvolL h hh, ← hpre h, hΦmp.measure_preimage (hAm h).nullMeasurableSet]
  have hμA : ∀ h, h ≤ c.ht → (μU (dN m) V).restrict (A h) = volume.restrict (A h) := by
    intro h hh
    show (volume.restrict V).restrict (A h) = _
    rw [Measure.restrict_restrict (hAm h), inter_eq_left.mpr (hAV h hh)]
  -- the unit vertical vector and its image under the chart
  let e : EN m := WithLp.toLp 2 ((0 : EM m), (1 : ℝ))
  have he : e = WithLp.toLp 2 ((0 : EM m), (1 : ℝ)) := rfl
  set v : RN m := Sobolev.ChartFlattening.rigidLin c.T (toPi m e) with hv
  have hv1 : ∑ i, v i ^ 2 = 1 := by
    have h1 : v = toPi m (c.T.linearIsometryEquiv e) := by
      rw [hv, Sobolev.ChartFlattening.rigidLin_apply, ContinuousLinearEquiv.symm_apply_apply]
    have h2 := norm_sq_eq_sum_toPi (c.T.linearIsometryEquiv e)
    rw [LinearIsometryEquiv.norm_map] at h2
    have h3 : ‖e‖ ^ 2 = 1 := by
      rw [he, WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [h1, ← h2, h3]
  have hFd : ∀ y, fderiv ℝ (Sobolev.ChartFlattening.rigidFun c.T ∘ toPi m) y =
      (Sobolev.ChartFlattening.rigidLin c.T).comp (toPi m : EN m →L[ℝ] RN m) := by
    intro y
    rw [fderiv_comp y ((Sobolev.ChartFlattening.contDiff_rigidFun c.T).differentiable
        (by simp) _) (toPi m).differentiableAt, Sobolev.ChartFlattening.fderiv_rigidFun,
      (toPi m).fderiv]
  -- the inequality for test functions
  have htest : ∀ h, 0 < h → h ≤ c.ht → ∀ φ ∈ Cc_inftyU (dN m) V,
      ∫ p in A h, φ p ^ 2 ∂(μU (dN m) V) ≤
        h ^ 2 * ∑ i : Fin (dN m), ∫ p in A h, (fderiv ℝ φ p (Pi.single i 1)) ^ 2 ∂(μU (dN m) V) := by
    intro h hh hht φ hφ
    have hφc : Continuous φ := hφ.2.2.continuous
    have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
    have hDc : ∀ i : Fin (dN m), Continuous fun p => fderiv ℝ φ p (Pi.single i 1) := fun i =>
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDs : ∀ i : Fin (dN m), HasCompactSupport fun p => fderiv ℝ φ p (Pi.single i 1) :=
      fun i => hφ.1.fderiv_apply ℝ _
    have hfin : ∀ f : RN m → ℝ, Continuous f → HasCompactSupport f →
        ∫⁻ p in A h, ENNReal.ofReal (f p ^ 2) ≠ ⊤ := by
      intro f hf hfs
      have hs2 : HasCompactSupport (fun p => f p ^ 2) := by
        simpa [Function.comp_def] using hfs.comp_left (g := fun x : ℝ => x ^ 2) (zero_pow two_ne_zero)
      have hi : Integrable (fun p => f p ^ 2) (volume : Measure (RN m)) :=
        (hf.pow 2).integrable_of_hasCompactSupport hs2
      have hi' : Integrable (fun p => f p ^ 2) ((volume : Measure (RN m)).restrict (A h)) :=
        hi.restrict
      exact hi'.lintegral_lt_top.ne
    have hreal : ∀ f : RN m → ℝ, Continuous f →
        ∫ p in A h, f p ^ 2 ∂(μU (dN m) V) = (∫⁻ p in A h, ENNReal.ofReal (f p ^ 2)).toReal := by
      intro f hf
      rw [hμA h hht, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
        (hf.pow 2).aestronglyMeasurable]
    let ψ : EN m → ℝ := fun y => φ (Φh y)
    have hψeq : ψ = φ ∘ (Sobolev.ChartFlattening.rigidFun c.T ∘ toPi m) := by
      funext y; simp only [ψ, hΦrig, Function.comp_apply]
    have hψ1 : ContDiff ℝ 1 ψ := by
      rw [hψeq]
      exact hφ1.comp (((Sobolev.ChartFlattening.contDiff_rigidFun c.T).comp
        (toPi m).contDiff).of_le (by exact_mod_cast le_top))
    have h0 : ∀ x' ∈ B, ψ (WithLp.toLp 2 (x', c.g x')) = 0 := by
      intro x' hx'
      set y : EN m := WithLp.toLp 2 (x', c.g x')
      have hyc : y ∈ cylinder c.g c.r c.ht := hcyl y hx' (by simp [y, horiz, vert, c.hht])
      have hfr := c.mem_frontier y hyc rfl
      have hnot : c.T y ∉ Ω := (hΩ.frontier_eq ▸ hfr).2
      have hnotV : Φh y ∉ V := by
        rintro ⟨q, hq, hqe⟩
        rw [hΦapp] at hqe
        exact hnot ((toPi m).injective hqe ▸ hq)
      show φ (Φh y) = 0
      exact image_eq_zero_of_notMem_tsupport (f := φ) fun hmem => hnotV (hφ.2.1 hmem)
    have hlay := lintegral_sq_graphLayer_le hψ1 hgc hBm hh h0
    -- derivative of `ψ` along `e`
    have hDψ : ∀ y, fderiv ℝ ψ y e = fderiv ℝ φ (Φh y) v := by
      intro y
      rw [hψeq, fderiv_comp y (hφ1.differentiable one_ne_zero _)
        (((Sobolev.ChartFlattening.contDiff_rigidFun c.T).comp (toPi m).contDiff).differentiable
          (by simp) _), hFd]
      rw [hΦrig]
      rfl
    have hpt : ∀ p : RN m, (fderiv ℝ φ p v) ^ 2 ≤
        ∑ i : Fin (dN m), (fderiv ℝ φ p (Pi.single i 1)) ^ 2 := by
      intro p
      have hexp : fderiv ℝ φ p v = ∑ i, v i * fderiv ℝ φ p (Pi.single i 1) := by
        have := (fderiv ℝ φ p).toLinearMap.pi_apply_eq_sum_univ v
        simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
        rw [this]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        funext j
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, Pi.single_eq_same]
        · rw [if_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]
      rw [hexp]
      calc (∑ i, v i * fderiv ℝ φ p (Pi.single i 1)) ^ 2
          ≤ (∑ i, v i ^ 2) * ∑ i, (fderiv ℝ φ p (Pi.single i 1)) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = _ := by rw [hv1, one_mul]
    have htr : ∀ G : RN m → ℝ≥0∞, ∫⁻ y in L h, G (Φh y) = ∫⁻ p in A h, G p := by
      intro G
      rw [← hpre h]; exact hΦmp.setLIntegral_comp_preimage_emb hΦemb G (A h)
    have hL1 : ∫⁻ y in L h, ENNReal.ofReal (ψ y ^ 2) = ∫⁻ p in A h, ENNReal.ofReal (φ p ^ 2) :=
      htr (fun p => ENNReal.ofReal (φ p ^ 2))
    have hL2 : ∫⁻ y in L h, ENNReal.ofReal (fderiv ℝ ψ y e ^ 2) ≤
        ∑ i : Fin (dN m), ∫⁻ p in A h, ENNReal.ofReal (fderiv ℝ φ p (Pi.single i 1) ^ 2) := by
      calc ∫⁻ y in L h, ENNReal.ofReal (fderiv ℝ ψ y e ^ 2)
          ≤ ∫⁻ y in L h, ∑ i : Fin (dN m),
              ENNReal.ofReal (fderiv ℝ φ (Φh y) (Pi.single i 1) ^ 2) := by
            refine lintegral_mono fun y => ?_
            rw [hDψ, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hpt _)
        _ = ∑ i : Fin (dN m), ∫⁻ y in L h,
              ENNReal.ofReal (fderiv ℝ φ (Φh y) (Pi.single i 1) ^ 2) :=
            lintegral_finsetSum _ fun i _ => by
              have hci : Continuous fun y => fderiv ℝ φ (Φh y) (Pi.single i 1) ^ 2 :=
                ((hDc i).comp Φh.continuous).pow 2
              exact hci.measurable.ennreal_ofReal
        _ = _ := Finset.sum_congr rfl fun i _ =>
              htr (fun p => ENNReal.ofReal (fderiv ℝ φ p (Pi.single i 1) ^ 2))
    have hE : ∫⁻ p in A h, ENNReal.ofReal (φ p ^ 2) ≤ ENNReal.ofReal (h ^ 2) *
        ∑ i : Fin (dN m), ∫⁻ p in A h, ENNReal.ofReal (fderiv ℝ φ p (Pi.single i 1) ^ 2) := by
      rw [← hL1]; exact hlay.trans (mul_le_mul_right hL2 _)
    have hfin' : ∀ i : Fin (dN m),
        ∫⁻ p in A h, ENNReal.ofReal (fderiv ℝ φ p (Pi.single i 1) ^ 2) ≠ ⊤ :=
      fun i => hfin _ (hDc i) (hDs i)
    have hne : ENNReal.ofReal (h ^ 2) *
        ∑ i : Fin (dN m), ∫⁻ p in A h, ENNReal.ofReal (fderiv ℝ φ p (Pi.single i 1) ^ 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun i _ => hfin' i)
    rw [hreal φ hφc, Finset.sum_congr rfl fun i _ => hreal _ (hDc i)]
    calc _ ≤ _ := ENNReal.toReal_mono hne hE
      _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
          ENNReal.toReal_sum fun i _ => hfin' i]
  -- passing to `w`
  set n : ℝ := ((dN m : ℕ) : ℝ) with hn
  set W : Lp ℝ 2 (μU (dN m) V) := WkpU.toLp w.val with hW
  have hsqnorm : ∀ f : Lp ℝ 2 (μU (dN m) V), ∫ p, f p ^ 2 ∂(μU (dN m) V) = ‖f‖ ^ 2 := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hupper : ∀ h, 0 < h → h ≤ c.ht →
      ∫ p in A h, W p ^ 2 ∂(μU (dN m) V) ≤ h ^ 2 * (n * ‖w‖ ^ 2) := by
    intro h hh hht
    have h1 := Sobolev.H1U0.setIntegral_sq_le_of_forall_test (htest h hh hht) w
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have h2 : ∀ i : Fin (dN m), ∫ p in A h, (WkpU.derivtoLp w.val 1 le_rfl (fun _ => i) :
        RN m → ℝ) p ^ 2 ∂(μU (dN m) V) ≤ ‖w‖ ^ 2 := by
      intro i
      let f := WkpU.derivtoLp w.val 1 le_rfl (fun _ => i)
      calc ∫ p in A h, f p ^ 2 ∂(μU (dN m) V) ≤ ∫ p, f p ^ 2 ∂(μU (dN m) V) :=
            setIntegral_le_integral (Lp.memLp f).integrable_sq
              (ae_of_all _ fun p => sq_nonneg _)
        _ = ‖f‖ ^ 2 := hsqnorm f
        _ ≤ ‖w‖ ^ 2 := by
          have hfw : ‖f‖ ≤ ‖w‖ := WkpU.norm_derivtoLp_le w.val 1 le_rfl (fun _ => i)
          exact pow_le_pow_left₀ (norm_nonneg f) hfw 2
    have h4 : ∑ _i : Fin (dN m), ‖w‖ ^ 2 = n * ‖w‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, n]
    exact (Finset.sum_le_sum fun i _ => h2 i).trans h4.le
  have hlower : ∀ h, 0 < h → h ≤ c.ht → h ≤ δ / 3 →
      a ^ 2 / 4 * (h * (volume B).toReal) ≤ ∫ p in A h, W p ^ 2 ∂(μU (dN m) V) := by
    intro h hh hht hhδ
    rw [hμA h hht]
    have hfinA : volume (A h) < ⊤ := by
      rw [hvolA h hh.le]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
    have hWae : ∀ᵐ p ∂(volume.restrict (A h)), W p = ũ ((toPi m).symm p) := by
      have h1 : ∀ᵐ p ∂(μU (dN m) V), W p = ũ ((toPi m).symm p) :=
        (WkpU.memLp w.val).coeFn_toLp.trans hw
      exact ae_restrict_of_ae_restrict_of_subset (hAV h hht) h1
    have hpt : ∀ᵐ p ∂(volume.restrict (A h)), a ^ 2 / 4 ≤ W p ^ 2 := by
      filter_upwards [hWae, ae_restrict_mem (hAm h)] with p hp hpA
      obtain ⟨y, hy, rfl⟩ := hpA
      rw [hp, hΦapp, ContinuousLinearEquiv.symm_apply_apply]
      refine hlow _ (subset_closure (hLΩ h hht y hy)) ?_
      rw [← hTz]; exact hLdist h hhδ y hy
    have hWi : Integrable (fun p => W p ^ 2) (volume.restrict (A h)) := by
      rw [← hμA h hht]; exact (Lp.memLp W).integrable_sq.restrict
    have hci : Integrable (fun _ : RN m => a ^ 2 / 4) (volume.restrict (A h)) := by
      haveI : IsFiniteMeasure (volume.restrict (A h)) := isFiniteMeasure_restrict.mpr hfinA.ne
      exact integrable_const _
    calc a ^ 2 / 4 * (h * (volume B).toReal)
        = ∫ _p in A h, a ^ 2 / 4 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, hvolA h hh.le,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]
      _ ≤ ∫ p in A h, W p ^ 2 := integral_mono_ae hci hWi hpt
  -- the contradiction
  have hVB : 0 < (volume B).toReal := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have ha2 : 0 < a ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = n * ‖w‖ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ,
      h = min (min c.ht (δ / 3)) (a ^ 2 * (volume B).toReal / (8 * (K + 1))) := ⟨_, rfl⟩
  have hpos : 0 < h := by
    rw [hhdef]; exact lt_min (lt_min c.hht (by positivity)) (by positivity)
  have hht : h ≤ c.ht := by rw [hhdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hhδ : h ≤ δ / 3 := by rw [hhdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hhs : h ≤ a ^ 2 * (volume B).toReal / (8 * (K + 1)) := by
    rw [hhdef]; exact min_le_right _ _
  have key : a ^ 2 / 4 * (h * (volume B).toReal) ≤ h ^ 2 * K := by
    rw [hK]; exact (hlower h hpos hht hhδ).trans (hupper h hpos hht)
  -- `a²/4 · h · |B| ≤ h² K` forces `a²|B|/4 ≤ h K`
  have key' : a ^ 2 / 4 * (volume B).toReal ≤ h * K := by
    have : h * (a ^ 2 / 4 * (volume B).toReal) ≤ h * (h * K) := by
      calc h * (a ^ 2 / 4 * (volume B).toReal) = a ^ 2 / 4 * (h * (volume B).toReal) := by ring
        _ ≤ h ^ 2 * K := key
        _ = h * (h * K) := by ring
    exact le_of_mul_le_mul_left this hpos
  have hhK : h * K ≤ a ^ 2 * (volume B).toReal / 8 := by
    calc h * K ≤ a ^ 2 * (volume B).toReal / (8 * (K + 1)) * K :=
          mul_le_mul_of_nonneg_right hhs hK0
      _ ≤ a ^ 2 * (volume B).toReal / (8 * (K + 1)) * (K + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = a ^ 2 * (volume B).toReal / 8 := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith : (0 : ℝ) < K + 1).ne']
  have hprod : 0 < a ^ 2 * (volume B).toReal := mul_pos ha2 hVB
  linarith

end Sobolev.DomainEN

end

section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

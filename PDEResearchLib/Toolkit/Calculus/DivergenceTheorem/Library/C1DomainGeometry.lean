import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Sequences
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SteinExtension

/-! ## L97: Bounded `C¹` domains: outward unit normals, transversal fields, chart partitions of unity, positive boundary area -/

/-!
# Geometry of bounded `C¹` domains `Ω ⊆ EN m = ℝ^{m+1}`

Built on the cylinder charts of `Library/Calculus/DivergenceTheoremApparatus.lean` (L51):

* `exists_isOutwardNormal` — every open set with `C¹` boundary has an outward unit normal field
  (`isOutwardNormalAt_chart`: the graph normal of a chart is outward; `tangent_flat`,
  `eventually_ray_inside`, `norm_unitNormal`, `inner_unitNormal_graphDir`);
  `continuousOn_of_isOutwardNormal_ref` — such a field is continuous on `∂Ω`;
* `exists_transversal_field` — a `C¹` vector field `α` with `α·ν ≥ 1` on `∂Ω` (the key input
  of the trace inequality); `exists_smooth_partition_of_unity_cover` — a smooth partition of
  unity on `Ω̄` subordinate to `Ω` and a finite open bounded cover of `∂Ω`;
* `measure_frontier_pos_of_hasC1Boundary` — a nonempty bounded `C¹` domain has boundary of
  positive surface measure (`measure_graph_ge_volume`, `frontier_nonempty_of_bounded`);
* transport of test functions along the coordinates `toPi` (`continuous_comp_toPi_symm`,
  `comp_toPi_symm_mem_Cc_inftyU`).

Section L98: open annuli `{r < |x − x₀| < R}` (preconnected, bounded, smooth boundary).

Reference: the `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/` and
`.../C1BoundaryAreaPositive.lean` modules of the PDE project.
-/

namespace Library

noncomputable section

namespace GeneralizedDivergenceStandalone

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

/-! ### Coordinates -/

variable {Ω : Set (EN m)}

namespace CylinderChart

/-- Reference: `GeneralizedDivergenceStandalone.CylinderChart.map_sub` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma map_sub (c : CylinderChart Ω) (p w : (EN m)) :
    c.T (p - w) = c.T p - c.T.linearIsometryEquiv w := by
  rw [sub_eq_add_neg, sub_eq_add_neg, c.map_add p (-w), map_neg]

end CylinderChart

/-! ### The outward unit normal (paper §2.2) -/

/-- The graph normal is a unit vector (paper §2.2, "divide by its
length"; no differentiability hypothesis is needed since `jac` and
`gradient` are built from the same junk-valued `fderiv`).
Reference: `GeneralizedDivergenceStandalone.norm_unitNormal` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma norm_unitNormal (g : (EM m) → ℝ) (z : (EM m)) : ‖unitNormal g z‖ = 1 := by
  have hpos : 0 < jac g z := jac_pos z
  have hsq : ‖(WithLp.toLp 2 (-gradient g z, 1) : (EN m))‖ ^ 2 = jac g z ^ 2 := by
    rw [norm_toLp_sq, norm_neg, jac_sq]
    ring
  have hnorm : ‖(WithLp.toLp 2 (-gradient g z, 1) : (EN m))‖ = jac g z := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpos.le] at h
  rw [unitNormal, norm_smul, hnorm, norm_inv, Real.norm_eq_abs,
    abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- The inner product of the graph normal with a graph-tangent direction
`(w, Dg·w)` vanishes — the algebraic heart of "perpendicular to the
surface" (paper §2.2).
Reference: `GeneralizedDivergenceStandalone.inner_unitNormal_graphDir` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma inner_unitNormal_graphDir (g : (EM m) → ℝ) (z : (EM m)) (w : (EM m)) :
    ⟪unitNormal g z, (WithLp.toLp 2 (w, fderiv ℝ g z w) : (EN m))⟫ = 0 := by
  rw [inner_eq, horiz_unitNormal, vert_unitNormal]
  simp only [horiz_toLp, vert_toLp, inner_neg_left, real_inner_smul_left,
    inner_gradient_eq]
  ring

section NormalTheory

variable (c : CylinderChart Ω) {z : (EM m)}

/-- Backward normal ray enters `Ω`.
Reference: `GeneralizedDivergenceStandalone.eventually_ray_inside` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma eventually_ray_inside (hz : z ∈ Metric.ball (0 : (EM m)) c.r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c.T (graphMap c.g z - t • unitNormal c.g z) ∈ Ω := by
  filter_upwards [eventually_ray_side c hz (-1) (Or.inr rfl)] with t ht
  obtain ⟨hcyl, hup⟩ := ht
  have heq : graphMap c.g z + t • ((-1 : ℝ) • unitNormal c.g z)
      = graphMap c.g z - t • unitNormal c.g z := by
    simp [sub_eq_add_neg]
  rw [heq] at hcyl hup
  refine c.mem_inside _ hcyl ?_
  nlinarith [hup]

/-- Tangent vectors of `∂Ω` at a chart point are (moved) graph-tangent:
transported back through the rigid motion, their vertical component is
`Dg` of their horizontal component.
Reference: `GeneralizedDivergenceStandalone.tangent_flat` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma tangent_flat (hΩ : IsOpen Ω) (hz : z ∈ Metric.ball (0 : (EM m)) c.r)
    {y : (EN m)} (hy : y ∈ tangentConeAt ℝ (frontier Ω) (c.T (graphMap c.g z))) :
    vert (c.T.linearIsometryEquiv.symm y)
      = fderiv ℝ c.g z (horiz (c.T.linearIsometryEquiv.symm y)) := by
  have hdiff : DifferentiableAt ℝ c.g z := (c.hg.differentiable one_ne_zero) z
  obtain ⟨α, l, hl, cs, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  set T₀ := c.T.linearIsometryEquiv with hT₀
  set d' : α → (EN m) := fun n => T₀.symm (d n) with hd'
  have hd'0 : Tendsto d' l (𝓝 0) := by
    have h := (T₀.symm.continuous.tendsto 0).comp hd0
    simp only [map_zero] at h
    convert h
    ext n
    rw [hd']
    rfl
  have hcd' : Tendsto (fun n => cs n • d' n) l (𝓝 (T₀.symm y)) := by
    have h := (T₀.symm.continuous.tendsto y).comp hcd
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, hd', map_smul]
  -- eventually the perturbed point sits on the graph piece of the chart
  have hgraph : ∀ᶠ n in l, vert (d' n) = c.g (z + horiz (d' n)) - c.g z := by
    have hcyl : ∀ᶠ n in l, graphMap c.g z + d' n ∈ cylinder c.g c.r c.ht := by
      have h0 : graphMap c.g z ∈ cylinder c.g c.r c.ht :=
        graphMap_mem_cylinder c.hht hz
      have htend : Tendsto (fun n => graphMap c.g z + d' n) l (𝓝 (graphMap c.g z)) := by
        simpa using (tendsto_const_nhds (x := graphMap c.g z)).add hd'0
      exact htend.eventually_mem
        ((isOpen_cylinder c.hg.continuous _ _).mem_nhds h0)
    filter_upwards [hds, hcyl] with n hn hcn
    have hTd : c.T (graphMap c.g z) + d n = c.T (graphMap c.g z + d' n) := by
      rw [c.map_add]
      simp only [hd', hT₀, LinearIsometryEquiv.apply_symm_apply]
    rw [hTd] at hn
    have hmem : c.T (graphMap c.g z + d' n) ∈ frontier Ω ∩ c.U :=
      ⟨hn, Set.mem_image_of_mem _ hcn⟩
    rw [c.frontier_inter_U hΩ] at hmem
    obtain ⟨p, hp, hEq⟩ := hmem
    have hpe : graphMap c.g z + d' n = p := (c.T.injective hEq).symm
    obtain ⟨ζ, -, rfl⟩ := hp
    have hh : z + horiz (d' n) = ζ := by
      have := congrArg horiz hpe
      simpa using this
    have hv : c.g z + vert (d' n) = c.g ζ := by
      have := congrArg vert hpe
      simpa using this
    rw [← hh] at hv
    linarith
  -- pass to the limit using differentiability of g at z
  have hw : Tendsto (fun n => cs n • horiz (d' n)) l (𝓝 (horiz (T₀.symm y))) := by
    have h := (continuous_horiz.tendsto _).comp hcd'
    refine h.congr fun n => ?_
    simp
  have hlittle : (fun w : (EM m) => c.g (z + w) - c.g z - fderiv ℝ c.g z w)
      =o[𝓝 0] fun w => w := by
    simpa using hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt
  have hw0 : Tendsto (fun n => horiz (d' n)) l (𝓝 0) := by
    have h := (continuous_horiz.tendsto _).comp hd'0
    exact h
  have hro : Tendsto (fun n => cs n •
      (c.g (z + horiz (d' n)) - c.g z - fderiv ℝ c.g z (horiz (d' n)))) l (𝓝 0) := by
    have h1 : (fun n => c.g (z + horiz (d' n)) - c.g z - fderiv ℝ c.g z (horiz (d' n)))
        =o[l] fun n => horiz (d' n) := hlittle.comp_tendsto hw0
    have h2 := (Asymptotics.isBigO_refl cs l).smul_isLittleO h1
    have h3 : (fun n => cs n • horiz (d' n)) =O[l] fun _ => (1 : ℝ) :=
      hw.isBigO_one ℝ
    have h4 := h2.trans_isBigO h3
    rw [Asymptotics.isLittleO_one_iff] at h4
    exact h4
  have hDgw : Tendsto (fun n => fderiv ℝ c.g z (cs n • horiz (d' n))) l
      (𝓝 (fderiv ℝ c.g z (horiz (T₀.symm y)))) :=
    ((fderiv ℝ c.g z).continuous.tendsto _).comp hw
  have hv : Tendsto (fun n => cs n • vert (d' n)) l (𝓝 (vert (T₀.symm y))) := by
    have h := (continuous_vert.tendsto _).comp hcd'
    refine h.congr fun n => ?_
    simp
  have hv' : Tendsto (fun n => cs n • vert (d' n)) l
      (𝓝 (fderiv ℝ c.g z (horiz (T₀.symm y)))) := by
    have hsplit : (fun n => cs n • vert (d' n))
        =ᶠ[l] fun n => fderiv ℝ c.g z (cs n • horiz (d' n))
          + cs n • (c.g (z + horiz (d' n)) - c.g z - fderiv ℝ c.g z (horiz (d' n))) := by
      filter_upwards [hgraph] with n hn
      rw [hn]
      simp only [map_smul, smul_eq_mul]
      ring
    have h := hDgw.add hro
    rw [add_zero] at h
    exact Tendsto.congr' hsplit.symm h
  exact tendsto_nhds_unique hv hv'

/-- **The chart normal is an outward normal** (paper §2.2 in full): the
moved graph normal at any chart point satisfies the geometric
characterization.
Reference: `GeneralizedDivergenceStandalone.isOutwardNormalAt_chart` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
theorem isOutwardNormalAt_chart (hΩ : IsOpen Ω) (c : CylinderChart Ω)
    {z : (EM m)} (hz : z ∈ Metric.ball (0 : (EM m)) c.r) :
    IsOutwardNormalAt_ref Ω (c.T (graphMap c.g z))
      (c.T.linearIsometryEquiv (unitNormal c.g z)) := by
  refine ⟨by rw [c.T.linearIsometryEquiv.norm_map]; exact norm_unitNormal _ _,
    ?_, ?_, ?_⟩
  · -- orthogonal to the tangent cone
    intro y hy
    set T₀ := c.T.linearIsometryEquiv with hT₀
    have hflat := tangent_flat c hΩ hz hy
    have hy' : y = T₀ (WithLp.toLp 2 (horiz (T₀.symm y), vert (T₀.symm y))) := by
      rw [toLp_horiz_vert]
      simp
    rw [hy', T₀.inner_map_map, hflat]
    exact inner_unitNormal_graphDir c.g z _
  · -- forward ray exits Ω̄
    filter_upwards [eventually_ray_outside c hz] with t h
    rw [show c.T (graphMap c.g z) + t • c.T.linearIsometryEquiv (unitNormal c.g z)
        = c.T (graphMap c.g z + t • unitNormal c.g z) by rw [c.map_add, map_smul]]
    exact h
  · -- backward ray enters Ω
    filter_upwards [eventually_ray_inside c hz] with t h
    rw [show c.T (graphMap c.g z) - t • c.T.linearIsometryEquiv (unitNormal c.g z)
        = c.T (graphMap c.g z - t • unitNormal c.g z) by rw [c.map_sub, map_smul]]
    exact h

/-- A C¹ boundary admits an outward normal field (choose a chart at each
boundary point and take its graph normal).
Reference: `GeneralizedDivergenceStandalone.exists_isOutwardNormal` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma exists_isOutwardNormal (hΩ : IsOpen Ω) (hC1 : HasC1Boundary Ω) :
    ∃ ν : (EN m) → (EN m), IsOutwardNormal_ref Ω ν := by
  have key : ∀ x ∈ frontier Ω, ∃ v, IsOutwardNormalAt_ref Ω x v := by
    intro x hx
    obtain ⟨c, hc⟩ := hC1 x hx
    have hxg : x ∈ c.T '' graph c.g (Metric.ball (0 : (EM m)) c.r) := by
      rw [← c.frontier_inter_U hΩ]
      exact ⟨hx, hc⟩
    obtain ⟨p, hp, rfl⟩ := hxg
    obtain ⟨w, hw, rfl⟩ := hp
    exact ⟨_, isOutwardNormalAt_chart hΩ c hw⟩
  choose! ν hν using key
  exact ⟨ν, hν⟩

end NormalTheory

end

section
open Set Filter Topology
variable {m : ℕ} {Ω : Set (EN m)}

/-- Every outward normal field on a C¹ boundary is continuous on the frontier.
Reference: `GeneralizedDivergenceStandalone.continuousOn_of_isOutwardNormal` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`). -/
lemma continuousOn_of_isOutwardNormal_ref (hΩ : IsOpen Ω) (hC1 : HasC1Boundary Ω)
    {ν : (EN m) → (EN m)} (hν : IsOutwardNormal_ref Ω ν) :
    ContinuousOn ν (frontier Ω) := by
  intro x hx
  obtain ⟨c, hc⟩ := hC1 x hx
  have h_eq_on : ∀ y ∈ frontier Ω ∩ c.U, ν y = chartNormalField c y := by
    rintro y ⟨hy_front, hyU⟩
    have hmem : y ∈ frontier Ω ∩ c.U := ⟨hy_front, hyU⟩
    rw [c.frontier_inter_U hΩ] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    obtain ⟨z, hz, rfl⟩ := hp
    have hcf : chartNormalField c (c.T (graphMap c.g z)) =
        c.T.linearIsometryEquiv (unitNormal c.g z) := by
      rw [chartNormalField, c.T.symm_apply_apply]
      simp
    rw [hcf, ← (hν _ hy_front).eq_chart_normal c hz]
  have h_eq : ν =ᶠ[𝓝[frontier Ω] x] chartNormalField c := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [c.isOpen_U.mem_nhds hc] with y hyU hy_front
    exact h_eq_on y ⟨hy_front, hyU⟩
  exact (continuous_chartNormalField c).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    h_eq (h_eq_on x ⟨hx, hc⟩)

end

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- Reference: `GeneralizedDivergenceStandalone.continuous_comp_toPi_symm` (`PDE/Background/CalculusMeasureTheory/ENCoordinates.lean`). -/
theorem continuous_comp_toPi_symm {u : EN m → ℝ} (hu : Continuous u) :
    Continuous (u ∘ (toPi m).symm) :=
  hu.comp (toPi m).symm.continuous

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

open Set Filter Topology
open scoped ContDiff Manifold

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

/-- [tbnode: ref:d2a2d43ccaa0cc3681071a45] **Smooth partition of unity subordinate to a finite
open cover of `∂Ω`** (chart-free form): for bounded open sets `S i` covering `frontier Ω`, there
are `ψ₀, …, ψ_N ∈ C_c^∞`, `0 ≤ ψ_k ≤ 1`, `tsupport ψ₀ ⊆ Ω`, `tsupport ψ_{i+1} ⊆ S i`,
`Σ ψ_k = 1` on `closure Ω`.
Reference: `GeneralizedDivergenceStandalone.exists_smooth_partition_of_unity_cover` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothChartPartition.lean`). -/
theorem exists_smooth_partition_of_unity_cover (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {N : ℕ} (S : Fin N → Set (EN m)) (hSo : ∀ i, IsOpen (S i)) (hSb : ∀ i, Bornology.IsBounded (S i))
    (hcover : frontier Ω ⊆ ⋃ i, S i) :
    ∃ ψ : Fin (N + 1) → EN m → ℝ,
      (∀ k, ContDiff ℝ ∞ (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1) ∧
      tsupport (ψ 0) ⊆ Ω ∧ (∀ i : Fin N, tsupport (ψ i.succ) ⊆ S i) ∧
      Set.EqOn (fun x => ∑ k, ψ k x) 1 (closure Ω) := by
  set U : Fin (N + 1) → Set (EN m) := Fin.cons Ω S with hUdef
  have hUopen : ∀ k, IsOpen (U k) := by
    refine Fin.cases ?_ ?_
    · simpa [hUdef] using hΩ
    · intro i
      simpa [hUdef] using hSo i
  have hUbounded : ∀ k, Bornology.IsBounded (U k) := by
    refine Fin.cases ?_ ?_
    · simpa [hUdef] using hb
    · intro i
      simpa [hUdef] using hSb i
  have hUcover : closure Ω ⊆ ⋃ k, U k := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [hUdef] using hxΩ⟩
    · have hxf : x ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxf)
      exact Set.mem_iUnion.mpr ⟨i.succ, by simpa [hUdef] using hi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, (EN m))
    isClosed_closure U hUopen hUcover
  refine ⟨fun k => f k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact contMDiff_iff_contDiff.mp (f k).contMDiff
  · intro k
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((hUbounded k).subset (hf k))
  · exact fun k x => ⟨f.nonneg k x, f.le_one k x⟩
  · simpa [hUdef] using hf 0
  · intro i
    simpa [hUdef] using hf i.succ
  · intro x hx
    have h := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h
    simpa using h

end GeneralizedDivergenceStandalone

end Library

namespace Library

noncomputable section

open Set Bornology Topology
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- The vertical unit vector `eₙ = (0, 1)` of `ℝⁿ = ℝⁿ⁻¹ × ℝ`.
Reference: `GeneralizedDivergenceStandalone.vertUnit` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/TransversalField.lean`). -/
def vertUnit (m : ℕ) : EN m := WithLp.toLp 2 ((0 : EM m), 1)

/-- `⟪eₙ, ν_g(z)⟫ = 1/J_g(z)`: the vertical component of the upward graph normal.
Reference: `GeneralizedDivergenceStandalone.inner_vertUnit_unitNormal` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/TransversalField.lean`). -/
theorem inner_vertUnit_unitNormal (g : EM m → ℝ) (z : EM m) :
    ⟪vertUnit m, unitNormal g z⟫ = (jac g z)⁻¹ := by
  rw [inner_eq, vert_unitNormal]
  simp [vertUnit]

/-- The Jacobian factor of a chart is bounded on the chart's disk by a positive constant.
Reference: `GeneralizedDivergenceStandalone.CylinderChart.exists_jac_bound` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/TransversalField.lean`). -/
theorem CylinderChart.exists_jac_bound (c : CylinderChart Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Metric.ball (0 : EM m) c.r, jac c.g z ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EM m) c.r).exists_bound_of_continuousOn
    (continuous_jac c.hg).continuousOn
  refine ⟨B, ?_, fun z hz => (le_abs_self _).trans (hB z (Metric.ball_subset_closedBall hz))⟩
  have h0 := hB 0 (Metric.mem_closedBall_self c.hr.le)
  exact lt_of_lt_of_le one_pos ((one_le_jac (f := c.g) 0).trans ((le_abs_self _).trans h0))

/-- The graph point of a chart over a point of its disk lies on `∂Ω`.
Reference: `GeneralizedDivergenceStandalone.CylinderChart.graphMap_mem_frontier` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/TransversalField.lean`). -/
theorem CylinderChart.graphMap_mem_frontier (c : CylinderChart Ω) {z : EM m}
    (hz : z ∈ Metric.ball (0 : EM m) c.r) : c.T (graphMap c.g z) ∈ frontier Ω :=
  c.mem_frontier _ (graphMap_mem_cylinder c.hht hz) (by simp [graphMap])

/-- **Transversality of the moved vertical direction**: at the boundary point `x = T(z, g z)` of a
chart, `⟪T₀ eₙ, ν x⟫ = 1/J_g(z)` for every outward unit normal field `ν`.
Reference: `GeneralizedDivergenceStandalone.CylinderChart.inner_vert_normal` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/TransversalField.lean`). -/
theorem CylinderChart.inner_vert_normal (c : CylinderChart Ω) {z : EM m}
    (hz : z ∈ Metric.ball (0 : EM m) c.r) (hν : IsOutwardNormal_ref Ω ν) :
    ⟪c.T.linearIsometryEquiv (vertUnit m), ν (c.T (graphMap c.g z))⟫ = (jac c.g z)⁻¹ := by
  rw [IsOutwardNormalAt_ref.eq_chart_normal c hz (hν _ (c.graphMap_mem_frontier hz)),
    LinearIsometryEquiv.inner_map_map, inner_vertUnit_unitNormal]

/-- **Existence of a transversal `C¹` field**: for a bounded open `C¹` domain `Ω` with outward unit
normal field `ν`, there is a globally `C¹` vector field `α` with `⟪α x, ν x⟫ ≥ 1` for all
`x ∈ ∂Ω`.
Reference: `GeneralizedDivergenceStandalone.exists_transversal_field` (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/TransversalField.lean`). -/
theorem exists_transversal_field (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω)
    (hν : IsOutwardNormal_ref Ω ν) :
    ∃ α : EN m → EN m, ContDiff ℝ 1 α ∧ ∀ x ∈ frontier Ω, 1 ≤ ⟪α x, ν x⟫ := by
  obtain ⟨N, c, hcover⟩ := exists_finite_chart_cover hb hC1
  obtain ⟨ψ, hψC, -, hψ01, hψ0, hψsupp, hψsum⟩ := exists_partition_of_unity hΩ hb c hcover
  choose B hBpos hBle using fun i : Fin N => (c i).exists_jac_bound
  refine ⟨fun x => ∑ i : Fin N, (B i * ψ i.succ x) • (c i).T.linearIsometryEquiv (vertUnit m),
    ?_, ?_⟩
  · exact ContDiff.sum fun i _ => (contDiff_const.mul (hψC i.succ)).smul contDiff_const
  · intro x hx
    -- each summand dominates `ψᵢ x`
    have hterm : ∀ i : Fin N,
        ψ i.succ x ≤ ⟪(B i * ψ i.succ x) • (c i).T.linearIsometryEquiv (vertUnit m), ν x⟫ := by
      intro i
      rw [real_inner_smul_left]
      by_cases hψx : ψ i.succ x = 0
      · rw [hψx]; simp
      · have hxU : x ∈ (c i).U := hψsupp i (subset_tsupport _ hψx)
        have hxg : x ∈ (c i).T '' graph (c i).g (Metric.ball (0 : EM m) (c i).r) := by
          rw [← CylinderChart.frontier_inter_U hΩ (c i)]
          exact ⟨hx, hxU⟩
        obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hxg
        rw [(c i).inner_vert_normal hz hν]
        have hJ : 0 < jac (c i).g z := jac_pos z
        have hψnn : 0 ≤ ψ i.succ ((c i).T (graphMap (c i).g z)) := (hψ01 _ _).1
        calc ψ i.succ ((c i).T (graphMap (c i).g z))
            = ψ i.succ ((c i).T (graphMap (c i).g z)) * (jac (c i).g z * (jac (c i).g z)⁻¹) := by
              rw [mul_inv_cancel₀ hJ.ne', mul_one]
          _ ≤ ψ i.succ ((c i).T (graphMap (c i).g z)) * (B i * (jac (c i).g z)⁻¹) := by
              gcongr
              exact hBle i z hz
          _ = B i * ψ i.succ ((c i).T (graphMap (c i).g z)) * (jac (c i).g z)⁻¹ := by ring
    -- on `∂Ω`, `ψ₀ = 0`, so `Σᵢ ψᵢ = 1`
    have hsum : ∑ i : Fin N, ψ i.succ x = 1 := by
      have h : ∑ k, ψ k x = 1 := hψsum (frontier_subset_closure hx)
      rw [Fin.sum_univ_succ] at h
      have h0 : ψ 0 x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => (hΩ.frontier_eq ▸ hx).2 (hψ0 h')
      linarith
    calc (1 : ℝ) = ∑ i : Fin N, ψ i.succ x := hsum.symm
      _ ≤ ∑ i : Fin N, ⟪(B i * ψ i.succ x) • (c i).T.linearIsometryEquiv (vertUnit m), ν x⟫ :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = _ := (sum_inner _ _ _).symm

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-! ### The Laplacian along the orthonormal basis `enBasis` -/

/-- Reference: `GeneralizedDivergenceStandalone.tsupport_comp_toPi_symm` (`PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean`). -/
theorem tsupport_comp_toPi_symm (φ : EN m → ℝ) :
    tsupport (φ ∘ (toPi m).symm) = (toPi m).symm ⁻¹' tsupport φ := by
  have := (toPi m).symm.toHomeomorph.preimage_closure (Function.support φ)
  rw [tsupport, tsupport, Function.support_comp_eq_preimage]
  exact this.symm

/-- Reference: `GeneralizedDivergenceStandalone.hasCompactSupport_comp_toPi_symm` (`PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean`). -/
theorem hasCompactSupport_comp_toPi_symm {φ : EN m → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ (toPi m).symm) :=
  hφ.comp_homeomorph (toPi m).symm.toHomeomorph

/-- A test function `φ ∈ C_c^∞(Ω)` on `EN m` is, in coordinates, a test function in
`C_c^∞(toPi '' Ω)`.
Reference: `GeneralizedDivergenceStandalone.comp_toPi_symm_mem_Cc_inftyU` (`PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean`). -/
theorem comp_toPi_symm_mem_Cc_inftyU {Ω : Set (EN m)} {φ : EN m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (φ ∘ (toPi m).symm) ∈ Cc_inftyU (dN m) (toPi m '' Ω) := by
  refine ⟨hasCompactSupport_comp_toPi_symm hφc, ?_, contDiff_comp_toPi_symm hφ⟩
  rw [tsupport_comp_toPi_symm, image_toPi_eq_preimage]
  exact preimage_mono hφΩ

end GeneralizedDivergenceStandalone

/-! ### Interior regularity for the weak Poisson equation (Weyl's lemma with a source) -/

/-! ### Interior regularity of the weak Robin solution -/

end

end Library

namespace Library

section
open Set Metric Bornology

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

end

end Library

-- [B37] the boundary of a bounded `C¹` domain is Lebesgue-null
namespace Library

section

open MeasureTheory Set

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

open MeasureTheory Set Bornology
open scoped ENNReal

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

namespace Library

section
open Set
open scoped ContDiff

namespace GeneralizedDivergenceStandalone

end GeneralizedDivergenceStandalone

end

end Library

/-! ## L98: Open annuli `{r < |x − x₀| < R}`: connectedness, boundedness, smooth boundary -/

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

namespace BallND

end BallND

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

section
open Set Metric

namespace GeneralizedDivergenceStandalone

variable {X : Type*} [PseudoMetricSpace X]

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

section
open Set Metric

namespace GeneralizedDivergenceStandalone

end GeneralizedDivergenceStandalone

end

end Library

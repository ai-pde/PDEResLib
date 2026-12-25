/-
# THE DIVERGENCE THEOREM IN ℝⁿ

The hypersurface area formula (`area_formula` and its vocabulary `EM`, `EN`, `graphMap`,
`graph`, `jac`, …) is imported from `GraphHausdorffMeasure/RnGraphHausdorffMeasure`
(namespace `GeneralizedGraphFull`) and re-exported under `GeneralizedDivergenceStandalone`.
The divergence theorem development (GeneralizedDivergence: Setup, Cutoff, LocalComputation,
PartitionOfUnity, SurfaceIntegral, Main, Applications) is split over three files:

* `DivergenceTheorem/GeneralizedDivergenceCharts.lean` — Setup: coordinates, cylinder
  charts, `HasC1Boundary`, outward normals (and the `export` of the area formula);
* `DivergenceTheorem/GeneralizedDivergenceLocal.lean` — Cutoff, LocalComputation,
  PartitionOfUnity, SurfaceIntegral;
* `DivergenceTheorem/GeneralizedDivergence.lean` (this file) — Main (chart case,
  `divergence_theorem`, vector-field form) and Applications (integration by parts, Green
  identities).

Importing this module provides every name of the development.

EVERY THEOREM IS FULLY PROVEN — no sorries, no axioms beyond Mathlib's
`propext`, `Classical.choice`, `Quot.sound`.

Conventions: `m` is the boundary dimension, `n = m + 1` the ambient
dimension; `EM m = ℝᵐ`, `EN m = ℝᵐ⁺¹` (as the ℓ²-product `ℝᵐ ×₂ ℝ`);
the main theorems require `0 < m` (that is, `n ≥ 2`).  Each module
sits in its own `section` with its own `open`s; everything lives
in the single namespace `GeneralizedDivergenceStandalone`.

Headline results:
* `area_formula`      : `μHE[m] (graph f U) = ∫⁻ z in U, √(1+‖∇f‖²)`;
* `divergence_theorem`: for `Ω ⊆ ℝⁿ` open bounded with C¹ boundary,
    `u ∈ C¹(O)`, `O ⊇ Ω̄` open, `ν` any outward unit normal field:
      `∫ x in Ω, fderiv ℝ u x w = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m]`;
* `divergence_theorem_vector_field` : `∫ div F = ∫_{∂Ω} ⟪F, ν⟫`;
* `integration_by_parts`, `green_first_identity`,
  `green_second_identity`, `integral_laplacian_eq_flux`.
-/
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergenceLocal

noncomputable section

namespace GeneralizedDivergenceStandalone

/-
=== GeneralizedDivergence.Main ===

# The divergence theorem (paper Theorem + §3.3 Step 9, "Propagate back")

Assembly, following the paper's three reductions in reverse:

* `divergence_chart_case` — `u` compactly supported in one chart
  (Reduction A, second case): transport `flat_divergence` through the
  rigid motion and identify the right side by `surface_integral_chart`;
  the normal field agrees with the chart normal by the uniqueness
  theorem `IsOutwardNormalAt.eq_chart_normal`.
* `divergence_compact_support` — arbitrary `u ∈ C¹_c(ℝⁿ)`
  (Reduction B): split `u = Σ ψₖ u` by the partition of unity;
  the interior piece contributes zero to both sides.
* `divergence_theorem` — the paper's Theorem, `u ∈ C¹(O)`,
  `O ⊇ Ω̄` open (Reduction C): cut off by `φ`.
* `divergence_theorem_vector_field` — the classical `div`/flux form,
  by summing the scalar theorem over an orthonormal basis.

Statement conventions: `Ω ⊆ ℝⁿ` open, bounded, with C¹ boundary; the
volume integral is Lebesgue (`volume` on `(EN m)`), the surface integral is
against `μHE[m]` restricted to `frontier Ω`; `ν` is any outward unit
normal field in the geometric sense (`IsOutwardNormal`); the scalar
theorem is stated directionally (`w ∈ ℝⁿ` arbitrary), which is the
paper's "equivalently, ∫ ∇u = ∫ u ν" form all at once.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {m : ℕ}

variable {Ω : Set (EN m)}

/-! ### Infrastructure: the finite surface measure and integrability of
normal-field integrands on the boundary -/

/-- A bounded C¹ boundary has finite area: finitely many chart patches,
each an isometric image of a graph over a disk. -/
theorem measure_frontier_lt_top (hm : 0 < m) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hC1 : HasC1Boundary Ω) : μHE[m] (frontier Ω) < ∞ := by
  obtain ⟨N, c, hcover⟩ := exists_finite_chart_cover hb hC1
  calc μHE[m] (frontier Ω)
      ≤ μHE[m] (⋃ i, frontier Ω ∩ (c i).U) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
        exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
    _ ≤ ∑ i, μHE[m] (frontier Ω ∩ (c i).U) := measure_iUnion_fintype_le _ _
    _ < ∞ := by
        refine ENNReal.sum_lt_top.mpr fun i _ => ?_
        rw [(c i).frontier_inter_U hΩ,
          (c i).T.isometry.euclideanHausdorffMeasure_image]
        exact graph_measure_lt_top hm Metric.isOpen_ball Metric.isBounded_ball (c i).hg

/-- The graph normal, read back through the chart — a globally defined
*continuous* stand-in for the outward normal field on the chart patch. -/
private def chartNormalField (c : CylinderChart Ω) : (EN m) → (EN m) :=
  fun x => c.T.linearIsometryEquiv (unitNormal c.g (horiz (c.T.symm x)))

private lemma continuous_unitNormal {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous fun z => unitNormal g z := by
  have hgrad : Continuous fun z => gradient g z := by
    have h1 : Continuous fun z => fderiv ℝ g z := hg.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (EM m)).symm.continuous.comp h1
  have hjac : Continuous fun z => (jac g z)⁻¹ :=
    (continuous_jac hg).inv₀ fun z => (jac_pos z).ne'
  exact hjac.smul ((WithLp.prod_continuous_toLp 2 (EM m) ℝ).comp
    (hgrad.neg.prodMk continuous_const))

private lemma continuous_chartNormalField (c : CylinderChart Ω) :
    Continuous (chartNormalField c) :=
  c.T.linearIsometryEquiv.continuous.comp
    ((continuous_unitNormal c.hg).comp
      (continuous_horiz.comp c.T.symm.isometry.continuous))

/-- An outward normal field obtained from a C¹ boundary is continuous on the frontier. -/
lemma exists_continuous_isOutwardNormal (hΩ : IsOpen Ω) (hC1 : HasC1Boundary Ω) :
    ∃ ν : (EN m) → (EN m), IsOutwardNormal Ω ν ∧ ContinuousOn ν (frontier Ω) := by
  obtain ⟨ν, hν⟩ := exists_isOutwardNormal hΩ hC1
  use ν, hν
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

/-- Every outward normal field on a C¹ boundary is continuous on the frontier. -/
lemma continuousOn_of_isOutwardNormal (hΩ : IsOpen Ω) (hC1 : HasC1Boundary Ω)
    {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν) :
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

/-- For `f` supported inside a chart, the true normal integrand agrees
with the continuous chart surrogate on the *whole* frontier: on the
patch by uniqueness of the outward normal, off the patch both vanish. -/
private lemma frontier_integrand_eq (hΩ : IsOpen Ω) (c : CylinderChart Ω)
    {f : (EN m) → ℝ} (hsupp : tsupport f ⊆ c.U) {ν : (EN m) → (EN m)}
    (hν : IsOutwardNormal Ω ν) (w : (EN m)) :
    ∀ x ∈ frontier Ω, f x * ⟪ν x, w⟫ = f x * ⟪chartNormalField c x, w⟫ := by
  intro x hx
  by_cases hxU : x ∈ c.U
  · have hmem : x ∈ frontier Ω ∩ c.U := ⟨hx, hxU⟩
    rw [c.frontier_inter_U hΩ] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    obtain ⟨z, hz, rfl⟩ := hp
    rw [(hν _ hx).eq_chart_normal c hz]
    have hcf : chartNormalField c (c.T (graphMap c.g z))
        = c.T.linearIsometryEquiv (unitNormal c.g z) := by
      rw [chartNormalField, c.T.symm_apply_apply]
      simp
    rw [hcf]
  · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxU (hsupp h)
    rw [hf0, zero_mul, zero_mul]

/-- Chart-supported normal-field integrands are integrable on the
boundary (they agree with a continuous function there, and the surface
measure is finite). -/
private lemma integrableOn_frontier_piece (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω)
    (c : CylinderChart Ω) {f : (EN m) → ℝ} (hf : Continuous f)
    (hsupp : tsupport f ⊆ c.U) {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν)
    (w : (EN m)) :
    IntegrableOn (fun x => f x * ⟪ν x, w⟫) (frontier Ω) μHE[m] := by
  have hcont : Continuous fun x => f x * ⟪chartNormalField c x, w⟫ :=
    hf.mul ((continuous_chartNormalField c).inner continuous_const)
  haveI : IsFiniteMeasure (μHE[m].restrict (frontier Ω)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_frontier_lt_top hm hΩ hb hC1
  obtain ⟨C, hC⟩ := (isCompact_frontier hb).exists_bound_of_continuousOn
    hcont.continuousOn
  have hint : IntegrableOn (fun x => f x * ⟪chartNormalField c x, w⟫)
      (frontier Ω) μHE[m] := by
    refine (integrable_const C).mono' hcont.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx => by
      simpa using hC x hx
  exact hint.congr_fun (fun x hx => (frontier_integrand_eq hΩ c hsupp hν w x hx).symm)
    isClosed_frontier.measurableSet

/-- Any continuous coefficient times a normal-field inner product is
integrable on the boundary: split by a partition of unity so each piece
is chart-supported. -/
private lemma integrableOn_frontier_inner (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {f : (EN m) → ℝ}
    (hf : Continuous f) {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν) (w : (EN m)) :
    IntegrableOn (fun x => f x * ⟪ν x, w⟫) (frontier Ω) μHE[m] := by
  obtain ⟨N, c, hcover⟩ := exists_finite_chart_cover hb hC1
  obtain ⟨ψ, hψC, -, -, hψ0, hψsucc, hψsum⟩ :=
    exists_partition_of_unity hΩ hb c hcover
  have hpieces : ∀ k : Fin (N + 1),
      IntegrableOn (fun x => ψ k x * f x * ⟪ν x, w⟫) (frontier Ω) μHE[m] := by
    refine Fin.cases ?_ ?_
    · refine (integrableOn_zero.congr_fun (fun x hx => ?_)
        isClosed_frontier.measurableSet)
      have hψ00 : ψ 0 x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        (hΩ.frontier_eq ▸ hx).2 (hψ0 h)
      simp [hψ00]
    · intro i
      have h := integrableOn_frontier_piece hm hΩ hb hC1 (c i)
        ((hψC i.succ).continuous.mul hf)
        (subset_trans tsupport_mul_subset_left (hψsucc i)) hν w
      exact h.congr_fun (fun x _ => by simp only [Pi.mul_apply])
        isClosed_frontier.measurableSet
  have hsum : IntegrableOn (fun x => ∑ k, ψ k x * f x * ⟪ν x, w⟫)
      (frontier Ω) μHE[m] :=
    integrable_finset_sum (Finset.univ : Finset (Fin (N + 1))) fun k _ => hpieces k
  refine IntegrableOn.congr_fun hsum (fun x hx => ?_) isClosed_frontier.measurableSet
  have h1 : (∑ k, ψ k x) = 1 := hψsum (frontier_subset_closure hx)
  calc (∑ k, ψ k x * f x * ⟪ν x, w⟫)
      = (∑ k, ψ k x) * (f x * ⟪ν x, w⟫) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = f x * ⟪ν x, w⟫ := by rw [h1, one_mul]

/-- The set integral over `A` localizes to `A ∩ O` when the integrand is
supported in `O`. -/
private lemma setIntegral_inter_of_tsupport {A O : Set (EN m)} {μ : Measure (EN m)}
    (hO : MeasurableSet O) {f : (EN m) → ℝ} (hsupp : tsupport f ⊆ O) :
    ∫ x in A, f x ∂μ = ∫ x in A ∩ O, f x ∂μ := by
  have hfeq : ∀ x, f x = O.indicator f x := by
    intro x
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)]
  calc ∫ x in A, f x ∂μ
      = ∫ x in A, O.indicator f x ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => hfeq x)
    _ = ∫ x in A ∩ O, f x ∂μ := setIntegral_indicator hO

/-! ### The three reductions, in reverse -/

/-- **Chart case** (paper Reduction A, chart half; §3.3 Steps 1–8):
the divergence identity for `u` compactly supported inside one cylinder
chart. -/
theorem divergence_chart_case (hm : 0 < m) (hΩ : IsOpen Ω) (c : CylinderChart Ω)
    {u : (EN m) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ c.U)
    {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν) (w : (EN m)) :
    ∫ x in Ω, fderiv ℝ u x w
      = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] := by
  set T₀ := c.T.linearIsometryEquiv with hT₀
  set w₀ : (EN m) := T₀.symm w with hw₀
  set u' : (EN m) → ℝ := fun y => u (c.T y) with hu'def
  -- regularity of the pulled-back function
  have hTC : ContDiff ℝ 1 (c.T : (EN m) → (EN m)) := by
    have hdec : (c.T : (EN m) → (EN m)) = fun x => T₀ x + c.T 0 := funext fun x => by
      simpa [add_comm] using c.T.map_vadd 0 x
    rw [hdec]
    have h1 : ContDiff ℝ 1 fun x : (EN m) => T₀ x :=
      T₀.toContinuousLinearEquiv.contDiff
    exact h1.add contDiff_const
  have hu'C : ContDiff ℝ 1 u' := hu.comp hTC
  have hu'cs : HasCompactSupport u' := by
    have h := hcs.comp_homeomorph c.T.toHomeomorph
    exact h
  have hu'supp : tsupport u' ⊆ cylinder c.g c.r c.ht := by
    have hsub : tsupport u' ⊆ (c.T : (EN m) → (EN m)) ⁻¹' tsupport u := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport u).preimage
        c.T.isometry.continuous)
      exact subset_closure hx
    refine hsub.trans ?_
    rw [show cylinder c.g c.r c.ht = (c.T : (EN m) → (EN m)) ⁻¹' c.U from
      (Set.preimage_image_eq _ c.T.injective).symm]
    exact Set.preimage_mono hsupp
  -- the derivative direction, pulled back
  have hDpull : ∀ y, fderiv ℝ u (c.T y) w = fderiv ℝ u' y w₀ := by
    intro y
    rw [fderiv_comp_rigidMotion c.T hu y w₀, hw₀, ← hT₀,
      T₀.apply_symm_apply]
  -- the derivative's support
  have hDsupp : tsupport (fun y => fderiv ℝ u' y w₀) ⊆ cylinder c.g c.r c.ht := by
    refine subset_trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport u'))
      hu'supp
    by_contra hxs
    refine hx ?_
    show fderiv ℝ u' x w₀ = 0
    rw [fderiv_eq_zero_of_notMem_tsupport hxs]
    rfl
  -- LHS: transport to the flat picture
  have hLHS : ∫ x in Ω, fderiv ℝ u x w
      = ∫ z : (EM m), u' (graphMap c.g z) * (⟪unitNormal c.g z, w₀⟫ * jac c.g z) := by
    have hDusupp : tsupport (fun x => fderiv ℝ u x w) ⊆ c.U := by
      refine subset_trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport u))
        hsupp
      by_contra hxs
      refine hx ?_
      show fderiv ℝ u x w = 0
      rw [fderiv_eq_zero_of_notMem_tsupport hxs]
      rfl
    calc ∫ x in Ω, fderiv ℝ u x w
        = ∫ x in Ω ∩ c.U, fderiv ℝ u x w :=
          setIntegral_inter_of_tsupport c.isOpen_U.measurableSet hDusupp
      _ = ∫ x in c.T '' (subgraphSet c.g ∩ cylinder c.g c.r c.ht),
            fderiv ℝ u x w := by rw [c.inter_U hΩ]
      _ = ∫ y in subgraphSet c.g ∩ cylinder c.g c.r c.ht,
            fderiv ℝ u (c.T y) w := setIntegral_image_rigidMotion _ _ _
      _ = ∫ y in subgraphSet c.g ∩ cylinder c.g c.r c.ht,
            fderiv ℝ u' y w₀ :=
          setIntegral_congr_fun
            (((isOpen_subgraphSet c.hg.continuous).inter
              (isOpen_cylinder c.hg.continuous _ _)).measurableSet)
            fun y _ => hDpull y
      _ = ∫ y in subgraphSet c.g, fderiv ℝ u' y w₀ :=
          setIntegral_subgraph_of_support c.hg.continuous hDsupp
      _ = ∫ z : (EM m), u' (graphMap c.g z) * (⟪unitNormal c.g z, w₀⟫ * jac c.g z) :=
          flat_divergence c.hg hu'C hu'cs w₀
  -- RHS: replace ν by the chart surrogate, localize, parameterize
  set Fc : (EN m) → ℝ := fun x => u x * ⟪chartNormalField c x, w⟫ with hFc
  have hFccont : Continuous Fc :=
    hu.continuous.mul ((continuous_chartNormalField c).inner continuous_const)
  have hFcsupp : tsupport Fc ⊆ c.U := by
    refine subset_trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport u))
      hsupp
    by_contra hxs
    refine hx ?_
    show u x * ⟪chartNormalField c x, w⟫ = 0
    rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul]
  have hRHS : ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m]
      = ∫ z : (EM m), u' (graphMap c.g z) * (⟪unitNormal c.g z, w₀⟫ * jac c.g z) := by
    calc ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m]
        = ∫ x in frontier Ω, Fc x ∂μHE[m] :=
          setIntegral_congr_fun isClosed_frontier.measurableSet
            (frontier_integrand_eq hΩ c hsupp hν w)
      _ = ∫ z in Metric.ball (0 : (EM m)) c.r, Fc (c.T (graphMap c.g z)) * jac c.g z :=
          surface_integral_chart hm hΩ c hFccont hFcsupp
      _ = ∫ z in Metric.ball (0 : (EM m)) c.r,
            u' (graphMap c.g z) * (⟪unitNormal c.g z, w₀⟫ * jac c.g z) := by
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet
            fun z _ => ?_
          have hcf : chartNormalField c (c.T (graphMap c.g z))
              = T₀ (unitNormal c.g z) := by
            rw [chartNormalField, c.T.symm_apply_apply]
            simp [hT₀]
          have hinner : ⟪T₀ (unitNormal c.g z), w⟫ = ⟪unitNormal c.g z, w₀⟫ := by
            conv_lhs => rw [show w = T₀ w₀ by rw [hw₀]; exact (T₀.apply_symm_apply w).symm]
            exact T₀.inner_map_map _ _
          rw [hFc]
          simp only
          rw [hcf, hinner]
          ring
      _ = ∫ z : (EM m), u' (graphMap c.g z) * (⟪unitNormal c.g z, w₀⟫ * jac c.g z) := by
          -- the integrand is supported in the disk
          have hzero : ∀ z ∉ Metric.ball (0 : (EM m)) c.r,
              u' (graphMap c.g z) * (⟪unitNormal c.g z, w₀⟫ * jac c.g z) = 0 := by
            intro z hz
            have hu'0 : u' (graphMap c.g z) = 0 := by
              refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
              have := hu'supp h
              simpa [mem_ball_zero_iff] using this.1
            rw [hu'0, zero_mul]
          rw [← integral_indicator Metric.isOpen_ball.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hz : z ∈ Metric.ball (0 : (EM m)) c.r
          · simp [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]
            exact (hzero z hz).symm
  rw [hLHS, hRHS]

/-- **Globally C¹ case** (paper Reduction B, slightly stronger: the
partition pieces provide their own compact supports, so `u ∈ C¹(ℝⁿ)`
suffices — no global compact support needed): the divergence identity
for globally `C¹` functions. -/
theorem divergence_compact_support (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω)
    {u : (EN m) → ℝ} (hu : ContDiff ℝ 1 u)
    {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν) (w : (EN m)) :
    ∫ x in Ω, fderiv ℝ u x w
      = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] := by
  obtain ⟨N, c, hcover⟩ := exists_finite_chart_cover hb hC1
  obtain ⟨ψ, hψC, hψcs, -, hψ0, hψsucc, hψsum⟩ :=
    exists_partition_of_unity hΩ hb c hcover
  set v : Fin (N + 1) → (EN m) → ℝ := fun k x => ψ k x * u x with hv
  have hvC : ∀ k, ContDiff ℝ 1 (v k) := fun k => (hψC k).mul hu
  have hvcs : ∀ k, HasCompactSupport (v k) := fun k => (hψcs k).mul_right
  have hvsupp0 : tsupport (v 0) ⊆ Ω :=
    subset_trans tsupport_mul_subset_left hψ0
  have hvsuppS : ∀ i : Fin N, tsupport (v i.succ) ⊆ (c i).U := fun i =>
    subset_trans tsupport_mul_subset_left (hψsucc i)
  -- each piece satisfies the identity
  have hpiece : ∀ k, ∫ x in Ω, fderiv ℝ (v k) x w
      = ∫ x in frontier Ω, v k x * ⟪ν x, w⟫ ∂μHE[m] := by
    refine Fin.cases ?_ ?_
    · rw [divergence_interior_case hΩ (hvC 0) (hvcs 0) hvsupp0 w,
        boundary_integral_interior_case hΩ hvsupp0 ν w]
    · intro i
      exact divergence_chart_case hm hΩ (c i) (hvC i.succ) (hvcs i.succ)
        (hvsuppS i) hν w
  -- u agrees with Σ v k on a neighborhood of Ω̄
  have husum : ∀ x ∈ closure Ω, u x = ∑ k, v k x := by
    intro x hx
    have h1 : (∑ k, ψ k x) = 1 := hψsum hx
    rw [hv]
    simp only
    rw [← Finset.sum_mul, h1, one_mul]
  -- LHS splits
  have hL : ∫ x in Ω, fderiv ℝ u x w = ∑ k, ∫ x in Ω, fderiv ℝ (v k) x w := by
    rw [← integral_finset_sum]
    · refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
      have hloc : u =ᶠ[𝓝 x] fun y => ∑ k, v k y := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact husum y (subset_closure hy)
      have hdiff : ∀ k ∈ Finset.univ, DifferentiableAt ℝ (v k) x := fun k _ =>
        ((hvC k).differentiable one_ne_zero) x
      rw [hloc.fderiv_eq, fderiv_fun_sum hdiff]
      rw [ContinuousLinearMap.sum_apply]
    · intro k _
      have hcont : Continuous fun x => fderiv ℝ (v k) x w :=
        ((hvC k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hcont.integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply (hvcs k) w)).integrableOn
  -- RHS splits
  have hR : ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m]
      = ∑ k, ∫ x in frontier Ω, v k x * ⟪ν x, w⟫ ∂μHE[m] := by
    rw [← integral_finset_sum]
    · refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
      rw [husum x (frontier_subset_closure hx), Finset.sum_mul]
    · intro k _
      have h := integrableOn_frontier_inner hm hΩ hb hC1
        ((hψC k).continuous.mul hu.continuous) hν w
      exact h.congr_fun (fun x _ => by simp only [hv, Pi.mul_apply])
        isClosed_frontier.measurableSet
  rw [hL, hR]
  exact Finset.sum_congr rfl fun k _ => hpiece k

/-- **The Divergence Theorem** (the paper's Theorem, directional form):
`Ω ⊆ ℝⁿ` open, bounded, with C¹ boundary, `u ∈ C¹(O)` for an open
`O ⊇ Ω̄`, `ν` an outward unit normal field.  Then for every `w ∈ ℝⁿ`

    ∫_Ω Du·w dV = ∫_{∂Ω} u ⟨ν, w⟩ dS .

Taking `w = eᵢ` recovers the component form
`∫_Ω u_{x_i} = ∫_{∂Ω} u νᵢ`. -/
theorem divergence_theorem (hm : 0 < m) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : (EN m) → ℝ} (hu : ContDiffOn ℝ 1 u O)
    {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν) (w : (EN m)) :
    ∫ x in Ω, fderiv ℝ u x w
      = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨φ, hφC, hφcs, hφO, hφ1, -⟩ := exists_cutoff hcl hO hΩO
  obtain ⟨hφuC, -⟩ := contDiff_cutoff_mul hO hφC hφcs hφO hu
  calc ∫ x in Ω, fderiv ℝ u x w
      = ∫ x in Ω, fderiv ℝ (fun y => φ y * u y) x w := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
        rw [fderiv_cutoff_mul hΩ hφ1 hx]
    _ = ∫ x in frontier Ω, (fun y => φ y * u y) x * ⟪ν x, w⟫ ∂μHE[m] :=
        divergence_compact_support hm hΩ hb hC1 hφuC hν w
    _ = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] := by
        refine setIntegral_congr_fun isClosed_frontier.measurableSet
          fun x hx => ?_
        rw [eqOn_cutoff_mul_frontier hφ1 hx]

/-! ### The classical vector-field form -/

/-- The divergence `div F = Σᵢ ⟨DF(eᵢ), eᵢ⟩` of a vector field, via the
standard orthonormal basis (basis-independent: it is the trace of
`DF`). -/
def div (F : (EN m) → (EN m)) (x : (EN m)) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ (EN m) i), stdOrthonormalBasis ℝ (EN m) i⟫

/-- The vector cutoff product is `C¹` with compact support (`smul`
version of `contDiff_cutoff_mul`). -/
private lemma contDiff_cutoff_smul {φ : (EN m) → ℝ} {F : (EN m) → (EN m)} {O : Set (EN m)}
    (hO : IsOpen O) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (hF : ContDiffOn ℝ 1 F O) :
    ContDiff ℝ 1 (fun y => φ y • F y) ∧
      HasCompactSupport (fun y => φ y • F y) := by
  constructor
  · rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    by_cases hx : x ∈ O
    · exact ⟨O, hO, hx, (hφ.contDiffOn.smul hF).mono Set.inter_subset_right⟩
    · refine ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl,
        fun h => hx (hφO h), ?_⟩
      refine (contDiffOn_const (c := (0 : (EN m)))).congr fun y hy => ?_
      rw [image_eq_zero_of_notMem_tsupport hy.2, zero_smul]
  · exact hφc.smul_right

/-- **Divergence theorem, flux form**: `∫_Ω div F dV = ∫_{∂Ω} F·ν dS`. -/
theorem divergence_theorem_vector_field (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {F : (EN m) → (EN m)}
    (hF : ContDiffOn ℝ 1 F O) {ν : (EN m) → (EN m)} (hν : IsOutwardNormal Ω ν) :
    ∫ x in Ω, div F x
      = ∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m] := by
  set b := stdOrthonormalBasis ℝ (EN m) with hb'
  -- cut off to a global C¹ field agreeing with F near Ω̄
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨φ, hφC, hφcs, hφO, hφ1, -⟩ := exists_cutoff hcl hO hΩO
  obtain ⟨hGC, hGcs⟩ := contDiff_cutoff_smul hO hφC hφcs hφO hF
  set G : (EN m) → (EN m) := fun y => φ y • F y with hGdef
  have hGF_val : ∀ x ∈ closure Ω, G x = F x := by
    intro x hx
    rw [hGdef]
    simp only
    rw [hφ1 hx, Pi.one_apply, one_smul]
  have hGF_der : ∀ x ∈ Ω, fderiv ℝ G x = fderiv ℝ F x := by
    intro x hx
    have hev : G =ᶠ[𝓝 x] F := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hGF_val y (subset_closure hy)
    exact hev.fderiv_eq
  -- scalar components of G
  have hcompC : ∀ i, ContDiff ℝ 1 fun x => ⟪G x, b i⟫ := fun i =>
    hGC.inner ℝ contDiff_const
  have hcompcs : ∀ i, HasCompactSupport fun x => ⟪G x, b i⟫ := by
    intro i
    refine HasCompactSupport.intro hGcs fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  -- component derivative identity
  have hDcomp : ∀ i x, fderiv ℝ (fun y => ⟪G y, b i⟫) x (b i)
      = ⟪fderiv ℝ G x (b i), b i⟫ := by
    intro i x
    have hGd : DifferentiableAt ℝ G x := (hGC.differentiable one_ne_zero) x
    rw [fderiv_inner_apply ℝ hGd (differentiableAt_const (b i)) (b i)]
    simp
  -- scalar theorem, one basis direction at a time
  have hscalar : ∀ i, ∫ x in Ω, fderiv ℝ (fun y => ⟪G y, b i⟫) x (b i)
      = ∫ x in frontier Ω, ⟪G x, b i⟫ * ⟪ν x, b i⟫ ∂μHE[m] := fun i =>
    divergence_theorem hm hΩ hb hC1 isOpen_univ (subset_univ _)
      (hcompC i).contDiffOn hν (b i)
  -- integrability of the pieces on both sides
  have hintΩ : ∀ i, IntegrableOn
      (fun x => fderiv ℝ (fun y => ⟪G y, b i⟫) x (b i)) Ω volume := by
    intro i
    have hcont : Continuous fun x => fderiv ℝ (fun y => ⟪G y, b i⟫) x (b i) :=
      ((hcompC i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hcompcs i) (b i))).integrableOn
  have hintFr : ∀ i, IntegrableOn
      (fun x => ⟪G x, b i⟫ * ⟪ν x, b i⟫) (frontier Ω) μHE[m] := fun i =>
    integrableOn_frontier_inner hm hΩ hb hC1 (hGC.continuous.inner continuous_const)
      hν (b i)
  -- assemble
  calc ∫ x in Ω, div F x
      = ∫ x in Ω, ∑ i, ⟪fderiv ℝ G x (b i), b i⟫ := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
        rw [div]
        exact Finset.sum_congr rfl fun i _ => by rw [hGF_der x hx]
    _ = ∫ x in Ω, ∑ i, fderiv ℝ (fun y => ⟪G y, b i⟫) x (b i) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
        exact Finset.sum_congr rfl fun i _ => (hDcomp i x).symm
    _ = ∑ i, ∫ x in Ω, fderiv ℝ (fun y => ⟪G y, b i⟫) x (b i) :=
        integral_finset_sum _ fun i _ => hintΩ i
    _ = ∑ i, ∫ x in frontier Ω, ⟪G x, b i⟫ * ⟪ν x, b i⟫ ∂μHE[m] :=
        Finset.sum_congr rfl fun i _ => hscalar i
    _ = ∫ x in frontier Ω, (∑ i, ⟪G x, b i⟫ * ⟪ν x, b i⟫) ∂μHE[m] :=
        (integral_finset_sum _ fun i _ => hintFr i).symm
    _ = ∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m] := by
        refine setIntegral_congr_fun isClosed_frontier.measurableSet
          fun x hx => ?_
        have hParseval : (∑ i, ⟪G x, b i⟫ * ⟪b i, ν x⟫) = ⟪G x, ν x⟫ :=
          b.sum_inner_mul_inner (G x) (ν x)
        calc (∑ i, ⟪G x, b i⟫ * ⟪ν x, b i⟫)
            = ∑ i, ⟪G x, b i⟫ * ⟪b i, ν x⟫ :=
              Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (ν x) (b i)]
          _ = ⟪G x, ν x⟫ := hParseval
          _ = ⟪F x, ν x⟫ := by
              rw [hGF_val x (frontier_subset_closure hx)]

end


/-
=== GeneralizedDivergence.Applications ===

# Applying the divergence theorem — the PDE-facing API

This file is the part you actually reach for when you *use* the
divergence theorem: integration by parts, Green's identities, and the
flux form, packaged with the exact hypotheses you will have on hand in
a PDE argument (`Ω` open bounded with C¹ boundary, functions `C¹`/`C²`
on an open neighborhood `O ⊇ Ω̄`).

Contents:
* `integrableOn_of_continuousOn` — the integrability workhorse: anything
  continuous on `O` is integrable on the bounded `Ω`;
* `inner_gradient_apply`, `continuousOn_div`, `div_smul_eq` — pointwise
  calculus toolkit (`⟪∇u, w⟫ = Du·w`, continuity of `div`, and the
  product rule `div(u·F) = ⟪∇u, F⟫ + u·div F`);
* `integral_gradient_inner` — the scalar theorem in gradient form,
  `∫_Ω ⟪∇u, w⟫ = ∫_{∂Ω} u ⟪ν, w⟫`;
* `integration_by_parts` — `∫_Ω (Du·w) v = ∫_{∂Ω} u v ⟪ν, w⟫ − ∫_Ω u (Dv·w)`,
  THE identity behind every weak formulation and energy estimate;
* `laplacian` and `integral_laplacian_eq_flux` — `∫_Ω Δu = ∫_{∂Ω} ⟪∇u, ν⟫`;
* `green_first_identity` — `∫_Ω (u Δv + ⟪∇u, ∇v⟫) = ∫_{∂Ω} u ⟪∇v, ν⟫`;
* `green_second_identity` — `∫_Ω (u Δv − v Δu) = ∫_{∂Ω} u ⟪∇v,ν⟫ − ∫_{∂Ω} v ⟪∇u,ν⟫`.

See the `HOW TO USE` note at the bottom for the standard recipe.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ} {Ω : Set (EN m)}

/-! ### Pointwise calculus toolkit -/

/-- `⟪∇u(x), w⟫ = Du(x)·w` — the gradient is the Riesz representative of
the Fréchet derivative (ambient-space version of `inner_gradient_eq`). -/
lemma inner_gradient_apply (u : EN m → ℝ) (x w : EN m) :
    ⟪gradient u x, w⟫ = fderiv ℝ u x w := by
  rw [gradient]
  exact InnerProductSpace.toDual_symm_apply

/-- A `C¹` function on an open set is differentiable at each of its
points (the form of differentiability every pointwise identity below
consumes). -/
lemma differentiableAt_of_contDiffOn {O : Set (EN m)} (hO : IsOpen O)
    {f : EN m → ℝ} (hf : ContDiffOn ℝ 1 f O) {x : EN m} (hx : x ∈ O) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero

/-- Vector-field version of `differentiableAt_of_contDiffOn`. -/
lemma differentiableAt_of_contDiffOn' {O : Set (EN m)} (hO : IsOpen O)
    {F : EN m → EN m} (hF : ContDiffOn ℝ 1 F O) {x : EN m} (hx : x ∈ O) :
    DifferentiableAt ℝ F x :=
  (hF.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero

/-- The divergence of a `C¹` vector field is continuous on the open set
where the field is `C¹` (each summand `⟪DF·eᵢ, eᵢ⟫` is continuous
because `DF` is). -/
lemma continuousOn_div {O : Set (EN m)} (hO : IsOpen O) {F : EN m → EN m}
    (hF : ContDiffOn ℝ 1 F O) : ContinuousOn (div F) O := by
  have hDF : ContinuousOn (fderiv ℝ F) O :=
    hF.continuousOn_fderiv_of_isOpen hO le_rfl
  refine continuousOn_finset_sum _ fun i _ => ?_
  exact (hDF.clm_apply continuousOn_const).inner continuousOn_const

/-- **Product rule for the divergence**: at a point where `u` and `F`
are differentiable, `div (u • F) = ⟪∇u, F⟫ + u · div F`.  The gradient
term appears via Parseval: `Σᵢ (Du·eᵢ)⟪F, eᵢ⟫ = ⟪∇u, F⟫`. -/
theorem div_smul_eq {u : EN m → ℝ} {F : EN m → EN m} {x : EN m}
    (hu : DifferentiableAt ℝ u x) (hF : DifferentiableAt ℝ F x) :
    div (fun y => u y • F y) x = ⟪gradient u x, F x⟫ + u x * div F x := by
  set b := stdOrthonormalBasis ℝ (EN m) with hb
  have hfd : ∀ w : EN m, fderiv ℝ (fun y => u y • F y) x w
      = fderiv ℝ u x w • F x + u x • fderiv ℝ F x w := by
    intro w
    rw [fderiv_fun_smul hu hF]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [add_comm]
  calc div (fun y => u y • F y) x
      = ∑ i, ⟪fderiv ℝ (fun y => u y • F y) x (b i), b i⟫ := rfl
    _ = ∑ i, (fderiv ℝ u x (b i) * ⟪F x, b i⟫
          + u x * ⟪fderiv ℝ F x (b i), b i⟫) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hfd (b i), inner_add_left, real_inner_smul_left, real_inner_smul_left]
    _ = (∑ i, fderiv ℝ u x (b i) * ⟪F x, b i⟫)
          + u x * ∑ i, ⟪fderiv ℝ F x (b i), b i⟫ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ⟪gradient u x, F x⟫ + u x * div F x := by
        congr 1
        calc (∑ i, fderiv ℝ u x (b i) * ⟪F x, b i⟫)
            = ∑ i, ⟪gradient u x, b i⟫ * ⟪b i, F x⟫ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [inner_gradient_apply, real_inner_comm (F x) (b i)]
          _ = ⟪gradient u x, F x⟫ := b.sum_inner_mul_inner _ _

/-! ### Integrability on a bounded region -/

/-- **The integrability workhorse**: on a bounded `Ω` with `Ω̄ ⊆ O`,
every function continuous on `O` is integrable on `Ω` (it is bounded on
the compact closure and `Ω` has finite volume).  This is what lets the
identities below split their integrals term by term. -/
lemma integrableOn_of_continuousOn (hb : Bornology.IsBounded Ω)
    {O : Set (EN m)} (hΩO : closure Ω ⊆ O) {f : EN m → ℝ}
    (hf : ContinuousOn f O) : IntegrableOn f Ω volume := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hint : IntegrableOn f (closure Ω) volume :=
    (hf.mono hΩO).integrableOn_compact hcl
  exact hint.mono_set subset_closure

/-! ### The gradient form of the theorem -/

variable {ν : EN m → EN m}

/-- **Divergence theorem, gradient form**: `∫_Ω ⟪∇u, w⟫ = ∫_{∂Ω} u ⟪ν, w⟫`.
The scalar theorem with the directional derivative rewritten through the
gradient — the form used when `∇u` is the object of interest (taking
`w = eᵢ` gives `∫_Ω ∂ᵢu = ∫_{∂Ω} u νᵢ`). -/
theorem integral_gradient_inner (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hν : IsOutwardNormal Ω ν) (w : EN m) :
    ∫ x in Ω, ⟪gradient u x, w⟫
      = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] := by
  rw [← divergence_theorem hm hΩ hb hC1 hO hΩO hu hν w]
  exact setIntegral_congr_fun hΩ.measurableSet fun x _ => inner_gradient_apply u x w

/-! ### Integration by parts -/

/-- **Integration by parts** — the identity behind every weak
formulation and energy estimate in PDE theory:

    ∫_Ω (Du·w) v  =  ∫_{∂Ω} u v ⟪ν, w⟫  −  ∫_Ω u (Dv·w) .

Taking `w = eᵢ` gives the component form
`∫_Ω (∂ᵢu) v = ∫_{∂Ω} u v νᵢ − ∫_Ω u (∂ᵢv)`.  Proof: the divergence
theorem applied to the product `u·v`, split by the pointwise product
rule; both pieces are integrable because they are continuous on `O` and
`Ω` is bounded. -/
theorem integration_by_parts (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : EN m → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 1 v O)
    (hν : IsOutwardNormal Ω ν) (w : EN m) :
    ∫ x in Ω, fderiv ℝ u x w * v x
      = (∫ x in frontier Ω, u x * v x * ⟪ν x, w⟫ ∂μHE[m])
        - ∫ x in Ω, u x * fderiv ℝ v x w := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- the divergence theorem for the product u·v
  have hDT : ∫ x in Ω, fderiv ℝ (fun y => u y * v y) x w
      = ∫ x in frontier Ω, u x * v x * ⟪ν x, w⟫ ∂μHE[m] :=
    divergence_theorem hm hΩ hb hC1 hO hΩO (hu.mul hv) hν w
  -- pointwise product rule on Ω
  have hpt : ∀ x ∈ Ω, fderiv ℝ (fun y => u y * v y) x w
      = fderiv ℝ u x w * v x + u x * fderiv ℝ v x w := by
    intro x hx
    rw [fderiv_fun_mul (differentiableAt_of_contDiffOn hO hu (hΩsub hx))
      (differentiableAt_of_contDiffOn hO hv (hΩsub hx))]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  -- integrability of the two pieces
  have hDucont : ContinuousOn (fun x => fderiv ℝ u x w) O :=
    (hu.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hDvcont : ContinuousOn (fun x => fderiv ℝ v x w) O :=
    (hv.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hint1 : IntegrableOn (fun x => fderiv ℝ u x w * v x) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (hDucont.mul hv.continuousOn)
  have hint2 : IntegrableOn (fun x => u x * fderiv ℝ v x w) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (hu.continuousOn.mul hDvcont)
  -- split and rearrange
  have hsplit : ∫ x in Ω, fderiv ℝ (fun y => u y * v y) x w
      = (∫ x in Ω, fderiv ℝ u x w * v x) + ∫ x in Ω, u x * fderiv ℝ v x w := by
    rw [← integral_add hint1 hint2]
    exact setIntegral_congr_fun hΩ.measurableSet hpt
  linarith [hDT, hsplit]

/-! ### The Laplacian and Green's identities -/

/-- The Laplacian `Δu = div (∇u)` — for `C²` functions this is the trace
of the Hessian, i.e. the classical `Σᵢ ∂²u/∂xᵢ²`. -/
def laplacian (u : EN m → ℝ) (x : EN m) : ℝ :=
  div (fun y => gradient u y) x

/-- The gradient field of a `C²` function is a `C¹` vector field (the
gradient is the Riesz transport of the — `C¹` — Fréchet derivative). -/
lemma contDiffOn_gradient {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) :
    ContDiffOn ℝ 1 (fun y => gradient u y) O := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) O :=
    hu.fderiv_of_isOpen hO (by norm_num)
  exact ((InnerProductSpace.toDual ℝ (EN m)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    hfd :)

/-- **Gauss' theorem for the Laplacian**: `∫_Ω Δu = ∫_{∂Ω} ⟪∇u, ν⟫` —
the total Laplacian equals the outward flux of the gradient.  (So a
harmonic function has zero net gradient flux through the boundary.) -/
theorem integral_laplacian_eq_flux (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hν : IsOutwardNormal Ω ν) :
    ∫ x in Ω, laplacian u x
      = ∫ x in frontier Ω, ⟪gradient u x, ν x⟫ ∂μHE[m] :=
  divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO
    (contDiffOn_gradient hO hu) hν

/-- **Green's first identity** — the energy-estimate identity:

    ∫_Ω (u Δv + ⟪∇u, ∇v⟫)  =  ∫_{∂Ω} u ⟪∇v, ν⟫ .

Proof: the flux form applied to the field `u·∇v`, whose divergence is
`⟪∇u, ∇v⟫ + u Δv` by the product rule `div_smul_eq`. -/
theorem green_first_identity (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : EN m → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 2 v O)
    (hν : IsOutwardNormal Ω ν) :
    ∫ x in Ω, (u x * laplacian v x + ⟪gradient u x, gradient v x⟫)
      = ∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m] := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hgrad : ContDiffOn ℝ 1 (fun y => gradient v y) O :=
    contDiffOn_gradient hO hv
  -- the flux form for F = u • ∇v
  have hflux : ∫ x in Ω, div (fun y => u y • gradient v y) x
      = ∫ x in frontier Ω, ⟪u x • gradient v x, ν x⟫ ∂μHE[m] :=
    divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO (hu.smul hgrad) hν
  -- LHS: the pointwise product rule
  have hL : ∫ x in Ω, div (fun y => u y • gradient v y) x
      = ∫ x in Ω, (u x * laplacian v x + ⟪gradient u x, gradient v x⟫) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [div_smul_eq (differentiableAt_of_contDiffOn hO hu (hΩsub hx))
      (differentiableAt_of_contDiffOn' hO hgrad (hΩsub hx))]
    rw [laplacian]
    ring
  -- RHS: pull the scalar out of the inner product
  have hR : ∫ x in frontier Ω, ⟪u x • gradient v x, ν x⟫ ∂μHE[m]
      = ∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ =>
      real_inner_smul_left _ _ _
  rw [← hL, hflux, hR]

/-- **Green's second identity** — the symmetry identity behind
representation formulas and adjointness of the Laplacian:

    ∫_Ω (u Δv − v Δu)  =  ∫_{∂Ω} u ⟪∇v, ν⟫  −  ∫_{∂Ω} v ⟪∇u, ν⟫ .

Proof: subtract the two first identities; the Dirichlet terms
`⟪∇u, ∇v⟫` cancel by symmetry of the inner product. -/
theorem green_second_identity (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O)
    (hν : IsOutwardNormal Ω ν) :
    ∫ x in Ω, (u x * laplacian v x - v x * laplacian u x)
      = (∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m])
        - ∫ x in frontier Ω, v x * ⟪gradient u x, ν x⟫ ∂μHE[m] := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v O := hv.of_le (by norm_num)
  have hG1 := green_first_identity hm hΩ hb hC1 hO hΩO hu1 hv hν
  have hG2 := green_first_identity hm hΩ hb hC1 hO hΩO hv1 hu hν
  -- integrability of both Green-I integrands, to split the difference
  have hlap_u : ContinuousOn (laplacian u) O :=
    continuousOn_div hO (contDiffOn_gradient hO hu)
  have hlap_v : ContinuousOn (laplacian v) O :=
    continuousOn_div hO (contDiffOn_gradient hO hv)
  have hgradu : ContinuousOn (fun y => gradient u y) O :=
    (contDiffOn_gradient hO hu).continuousOn
  have hgradv : ContinuousOn (fun y => gradient v y) O :=
    (contDiffOn_gradient hO hv).continuousOn
  have hint1 : IntegrableOn
      (fun x => u x * laplacian v x + ⟪gradient u x, gradient v x⟫) Ω volume :=
    integrableOn_of_continuousOn hb hΩO
      ((hu1.continuousOn.mul hlap_v).add (hgradu.inner hgradv))
  have hint2 : IntegrableOn
      (fun x => v x * laplacian u x + ⟪gradient v x, gradient u x⟫) Ω volume :=
    integrableOn_of_continuousOn hb hΩO
      ((hv1.continuousOn.mul hlap_u).add (hgradv.inner hgradu))
  calc ∫ x in Ω, (u x * laplacian v x - v x * laplacian u x)
      = ∫ x in Ω, ((u x * laplacian v x + ⟪gradient u x, gradient v x⟫)
          - (v x * laplacian u x + ⟪gradient v x, gradient u x⟫)) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
        rw [real_inner_comm (gradient v x) (gradient u x)]
        ring
    _ = (∫ x in Ω, (u x * laplacian v x + ⟪gradient u x, gradient v x⟫))
          - ∫ x in Ω, (v x * laplacian u x + ⟪gradient v x, gradient u x⟫) :=
        integral_sub hint1 hint2
    _ = (∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m])
          - ∫ x in frontier Ω, v x * ⟪gradient u x, ν x⟫ ∂μHE[m] := by
        rw [hG1, hG2]

/-!
## HOW TO USE — recipe

To apply the divergence theorem to a concrete region `Ω ⊆ ℝⁿ`
(`n = m + 1 ≥ 2`, so `hm : 0 < m`):

1. **Set up the region.**  Present `Ω : Set (EN m)` with
   * `hΩ : IsOpen Ω`, `hb : Bornology.IsBounded Ω`;
   * `hC1 : HasC1Boundary Ω` — for each boundary point, exhibit a
     `CylinderChart`: a rigid motion `T`, a `C¹` function
     `g : EM m → ℝ`, and a cylinder in which `Ω` is exactly the strict
     subgraph of `g` (fields `mem_frontier`, `mem_inside`,
     `mem_outside`).
   * A normal field `ν` with `hν : IsOutwardNormal Ω ν` — either your
     favorite explicit formula (verify it with
     `IsOutwardNormalAt.eq_chart_normal`, or directly from the
     characterization), or the abstract one from
     `exists_isOutwardNormal hΩ hC1`.

2. **Set up the data.**  Functions live on an open neighborhood
   `O ⊇ Ω̄` (take `O = univ` for globally defined ones):
   `hu : ContDiffOn ℝ 1 u O` (or `ℝ 2` for the Laplacian identities).

3. **Pick the identity.**
   * directional:  `divergence_theorem hm hΩ hb hC1 hO hΩO hu hν w`
     gives `∫_Ω Du·w = ∫_{∂Ω} u ⟪ν, w⟫`;
   * gradient:     `integral_gradient_inner` gives `∫_Ω ⟪∇u, w⟫ = …`;
   * flux:         `divergence_theorem_vector_field` gives
     `∫_Ω div F = ∫_{∂Ω} ⟪F, ν⟫`;
   * by parts:     `integration_by_parts` gives
     `∫_Ω (Du·w) v = ∫_{∂Ω} u v ⟪ν, w⟫ − ∫_Ω u (Dv·w)`;
   * Laplacian:    `integral_laplacian_eq_flux`, `green_first_identity`,
     `green_second_identity`.

4. **Evaluate the boundary integral.**  `surface_integral_chart` (for
   chart-supported integrands) or `integral_graph` (for a graph patch)
   turn `∫_{∂Ω} … dμHE[m]` into an ordinary Lebesgue integral
   `∫_V F(z, g z) · √(1+‖∇g‖²) dz` over the base — from there it is
   classical 1-lower-dimensional calculus.

Coordinates: `EN m = WithLp 2 (EM m × ℝ)` is ℝⁿ with the last
coordinate split off; `horiz`/`vert` project, `WithLp.toLp 2 (z, t)`
assembles.  Directional derivatives `fderiv ℝ u x w` with
`w = WithLp.toLp 2 (eᵢ, 0)` or `w = WithLp.toLp 2 (0, 1)` are the
partial derivatives `∂ᵢu` and `∂ₙu`.
-/

end

end GeneralizedDivergenceStandalone

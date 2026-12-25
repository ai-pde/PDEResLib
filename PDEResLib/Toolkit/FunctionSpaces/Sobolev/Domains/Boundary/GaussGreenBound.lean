import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Measure
import Mathlib.LinearAlgebra.Trace

/-!
# The Gauss–Green inequality on bounded Lipschitz domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, and `Ω ⊆ E` a bounded set with Lipschitz boundary, with boundary measure
`σ = boundaryMeasure Ω`. This file proves the **Gauss–Green inequality**: there is `C` such that

  `‖∫_Ω Dψ(x) w dμ‖ ≤ C ‖w‖ ∫_{∂Ω} ‖ψ‖ dσ`

for every `C¹` function `ψ : E → F` and every `w : E`. It is the inequality
form of the divergence theorem and needs **no normal, no area formula and no Rademacher theorem**.
Consequences: the operator-norm form `‖∫_Ω Dψ‖ ≤ C ∫_{∂Ω} ‖ψ‖ dσ`, the divergence form
`|∫_Ω div V| ≤ C ∫_{∂Ω} ‖V‖ dσ` (basis-free `div V = tr (DV)`), and `∫_Ω Dψ = 0`, `∫_Ω div V = 0`
for fields vanishing on `∂Ω`.

## Main results

* `exists_mem_frontier_dist_le`: if exactly one of `y - t • w`, `y` lies in `s`, the segment
  between them meets `frontier s`.
* `GraphChart.lintegral_comp_graphAlong_le`,
  `LipschitzChart.lintegral_le_lintegral_comp_graphAlong`: integrals over the boundary in a
  chart against integrals over the hyperplane of the restriction `G ∘ Φ` of `G` to the graph (the
  flat restriction), with the constants of the chart comparison.
* `LipschitzAtlas.exists_mem_band`: points near `∂Ω` lie in a band around the graph of a chart.
* `GraphChart.lintegral_band_le_boundaryMeasure`: **band estimate**: the integral of a Lipschitz
  `ψ` over the band `|ℓ x - g (π x)| ≤ η` of a chart is at most
  `2 c η (‖π‖^{n-1} ∫_{cylinder} ‖ψ‖ dσ + O(η))`.
* `HasLipschitzBoundary.exists_limsup_enorm_setIntegral_sub_le`: the inequality for difference
  quotients of Lipschitz `ψ` with compact support,
  `limsup_{t → 0+} t⁻¹ ‖∫_Ω ψ(x + t w) - ∫_Ω ψ‖ ≤ C ‖w‖ ∫_{∂Ω} ‖ψ‖ dσ`.
* `HasLipschitzBoundary.exists_enorm_setIntegral_fderiv_apply_le`,
  `HasLipschitzBoundary.exists_norm_setIntegral_fderiv_apply_le`: the **Gauss–Green inequality**.
* `HasLipschitzBoundary.exists_norm_setIntegral_fderiv_le`: the operator-norm form.
* `HasLipschitzBoundary.exists_abs_setIntegral_divergence_le`: the divergence form.
* `HasLipschitzBoundary.setIntegral_fderiv_eq_zero`, `setIntegral_divergence_eq_zero`: zero
  boundary values.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D4 and wave T1b.
* Proof: with the difference quotient in the direction `w`,
  `∫_Ω Dψ w = lim_{t → 0+} t⁻¹ ∫_Ω (ψ(x + t w) - ψ x) dx`, and
  `|∫_Ω ψ(x + t w) - ∫_Ω ψ| ≤ ∫_{Ω Δ (Ω + t w)} ‖ψ‖` by translation invariance. A point of
  `Ω Δ (Ω + t w)` is within `t ‖w‖` of `∂Ω`, hence lies, in some chart of an atlas, in the band
  `|ℓ x - g (π x)| ≤ a t ‖w‖`, `a = ‖ℓ‖ + L ‖π‖`. The band integral is computed by Tonelli in graph
  coordinates (`setLIntegral_graphRegion_eq`) and compared with `σ` by the lower chart
  comparison; the Lipschitz bound on `ψ` controls the error, which is `O(t²)`. This is done first
  for compactly supported `ψ`; a cutoff equal to `1` near `closure Ω` removes that assumption.
* `Ω` need not be open or measurable: its frontier is null (`GraphAtlas.addHaar_frontier_eq_zero`,
  `Domains/Boundary/Measure.lean`), so `Ω` and `interior Ω` have the same integrals
  (`GraphAtlas.restrict_eq_restrict_interior`).
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology
open scoped NNReal ENNReal symmDiff

noncomputable section

namespace PDEResLib

/-! ### Segments crossing the frontier -/

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If exactly one of `y - t • w` and `y` (`0 ≤ t`) lies in `s`, the segment between them meets
`frontier s`: there is `z ∈ frontier s` with `‖y - z‖ ≤ t ‖w‖`. -/
theorem exists_mem_frontier_dist_le {s : Set E} {y w : E} {t : ℝ} (ht : 0 ≤ t)
    (h : (y - t • w ∈ s) ≠ (y ∈ s)) : ∃ z ∈ frontier s, ‖y - z‖ ≤ t * ‖w‖ := by
  haveI : Fact (0 ≤ t) := ⟨ht⟩
  let γ : Icc (0 : ℝ) t → E := fun r => y - (r : ℝ) • w
  have hγ : Continuous γ := continuous_const.sub (continuous_subtype_val.smul continuous_const)
  have hfr : (frontier (γ ⁻¹' s)).Nonempty := by
    rw [nonempty_frontier_iff]
    have h0 : γ ⟨0, left_mem_Icc.2 ht⟩ = y := by simp [γ]
    have h1 : γ ⟨t, right_mem_Icc.2 ht⟩ = y - t • w := rfl
    by_cases hy : y ∈ s
    · have hy' : y - t • w ∉ s := fun h' => h (by simp [h', hy])
      refine ⟨⟨_, show γ _ ∈ s by rw [h0]; exact hy⟩, fun he => hy' ?_⟩
      have := Set.eq_univ_iff_forall.1 he ⟨t, right_mem_Icc.2 ht⟩
      rwa [mem_preimage, h1] at this
    · have hy' : y - t • w ∈ s := by_contra fun h' => h (by simp [h', hy])
      refine ⟨⟨_, show γ ⟨t, right_mem_Icc.2 ht⟩ ∈ s from hy'⟩, fun he => hy ?_⟩
      have := Set.eq_univ_iff_forall.1 he ⟨0, left_mem_Icc.2 ht⟩
      rwa [mem_preimage, h0] at this
  obtain ⟨r, hr⟩ := hfr
  refine ⟨γ r, hγ.frontier_preimage_subset s hr, ?_⟩
  have hr1 := r.2
  calc ‖y - γ r‖ = |(r : ℝ)| * ‖w‖ := by simp [γ, norm_smul]
    _ ≤ t * ‖w‖ := by
        gcongr
        rw [abs_of_nonneg hr1.1]
        exact hr1.2

end Segment

/-! ### Integrals over a chart and over its hyperplane -/

section ChartIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

/-- **Flat restriction, lower bound**: on a subcylinder of a chart, the integral over the ball of
`ker ℓ` of the restriction `G ∘ Φ` of `G` to the graph is at most `‖π‖^{n-1}` times the integral
of `G` over the boundary in the cylinder. -/
theorem GraphChart.lintegral_comp_graphAlong_le (c : GraphChart R Ω) {ρ η : ℝ} (hρ : ρ ≤ c.r)
    (hη0 : 0 < η) (hη : η ≤ c.h) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in ball (kerProjAlong c.ℓ c.hv c.center) ρ, G (graphAlong c.ℓ c.v c.g y)
        ∂(μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))) ≤
      (‖kerProjAlong c.ℓ c.hv‖₊ : ℝ≥0∞) ^ (finrank ℝ E - 1) *
        ∫⁻ x in c.cylinder ρ η, G x ∂boundaryMeasure Ω := by
  rw [← lintegral_map hG (continuous_graphAlong c.continuous_g).measurable, ← smul_eq_mul,
    ← lintegral_smul_measure]
  exact lintegral_mono' (c.map_le_boundaryMeasure_restrict_cylinder hρ hη0 hη) le_rfl

/-- **Flat restriction, upper bound**: on a subcylinder of a Lipschitz chart, the integral of `G`
over the boundary in the cylinder is at most `(1 + L ‖v‖)^{n-1}` times the integral over the ball
of `ker ℓ` of the restriction `G ∘ Φ` of `G` to the graph. -/
theorem LipschitzChart.lintegral_le_lintegral_comp_graphAlong (c : LipschitzChart Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in c.cylinder ρ η, G x ∂boundaryMeasure Ω ≤
      ((1 + c.L * ‖c.v‖₊ : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1) *
        ∫⁻ y in ball (kerProjAlong c.ℓ c.hv c.center) ρ, G (graphAlong c.ℓ c.v c.g y)
          ∂(μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))) := by
  rw [← lintegral_map hG (continuous_graphAlong c.continuous_g).measurable, ← smul_eq_mul,
    ← lintegral_smul_measure]
  exact lintegral_mono' (c.boundaryMeasure_restrict_cylinder_le hρ hη0 hη) le_rfl

end ChartIntegrals

/-! ### The band estimate -/

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

omit [NormedSpace ℝ F] in
/-- **Band estimate in a chart**: let the graph coordinates push `μ` forward to
`c₀ • ν.prod volume`, `ν = μHE[n-1]` on `ker ℓ`. For a `K`-Lipschitz `ψ` and `η : ℝ`, the integral
of `‖ψ‖` over the band `{π x ∈ B, |ℓ x - g (π x)| ≤ η}` (`B` the ball of radius `r` around
`π center`) is at most `c₀ 2η (‖π‖^{n-1} ∫_{cylinder} ‖ψ‖ dσ + K η ‖v‖ ν(B))`. -/
theorem GraphChart.lintegral_band_le_boundaryMeasure (c : GraphChart R Ω) {μ : Measure E} {c₀ : ℝ≥0}
    (hμ : μ.map (kerProdEquivAlong c.ℓ c.hv) =
      c₀ • (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))).prod volume)
    {ψ : E → F} {K : ℝ≥0} (hψ : LipschitzWith K ψ) (η : ℝ) :
    ∫⁻ x in {x | kerProjAlong c.ℓ c.hv x ∈ ball (kerProjAlong c.ℓ c.hv c.center) c.r ∧
        c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x) ∈ Icc (-η) η}, ‖ψ x‖ₑ ∂μ ≤
      c₀ * ENNReal.ofReal (2 * η) * ((‖kerProjAlong c.ℓ c.hv‖₊ : ℝ≥0∞) ^ (finrank ℝ E - 1) *
        ∫⁻ x in c.cylinder c.r c.h, ‖ψ x‖ₑ ∂boundaryMeasure Ω +
          K * ENNReal.ofReal η * ‖c.v‖ₑ * (μHE[finrank ℝ E - 1] :
            Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)))
              (ball (kerProjAlong c.ℓ c.hv c.center) c.r)) := by
  set ν := (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)))
  haveI := isAddHaarMeasure_euclideanHausdorffMeasure_ker c.hv
  set B := ball (kerProjAlong c.ℓ c.hv c.center) c.r
  set Φ := graphAlong c.ℓ c.v c.g
  set Q : ℝ≥0∞ := K * ENNReal.ofReal η * ‖c.v‖ₑ
  have hψm : Measurable fun x => ‖ψ x‖ₑ := hψ.continuous.enorm.measurable
  rw [setLIntegral_graphRegion_eq c.hv c.continuous_g.measurable hμ measurableSet_ball
    measurableSet_Icc hψm]
  -- the inner integral along the transversal segment
  have hin : ∀ y : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ),
      ∫⁻ s in Icc (-η) η, ‖ψ ((y : E) + (c.g y + s) • c.v)‖ₑ ≤
      ENNReal.ofReal (2 * η) * (‖ψ (Φ y)‖ₑ + Q) := fun y => by
    have hpt : ∀ s ∈ Icc (-η) η, ‖ψ ((y : E) + (c.g y + s) • c.v)‖ₑ ≤ ‖ψ (Φ y)‖ₑ + Q := by
      intro s hs
      have he : (y : E) + (c.g y + s) • c.v = Φ y + s • c.v := by
        rw [show Φ y = (y : E) + c.g y • c.v from rfl, add_smul, add_assoc]
      rw [he]
      calc ‖ψ (Φ y + s • c.v)‖ₑ ≤ ‖ψ (Φ y)‖ₑ + ‖ψ (Φ y + s • c.v) - ψ (Φ y)‖ₑ := by
            simpa using enorm_add_le (ψ (Φ y)) (ψ (Φ y + s • c.v) - ψ (Φ y))
        _ ≤ ‖ψ (Φ y)‖ₑ + K * ‖s • c.v‖ₑ := by
            gcongr
            simpa [edist_eq_enorm_sub] using hψ.edist_le_mul (Φ y + s • c.v) (Φ y)
        _ ≤ ‖ψ (Φ y)‖ₑ + Q := by
            gcongr
            rw [enorm_smul, ← mul_assoc]
            change _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal η * ‖c.v‖ₑ
            gcongr
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (abs_le.2 hs)
    calc ∫⁻ s in Icc (-η) η, ‖ψ ((y : E) + (c.g y + s) • c.v)‖ₑ
        ≤ ∫⁻ _ in Icc (-η) η, (‖ψ (Φ y)‖ₑ + Q) := setLIntegral_mono' measurableSet_Icc hpt
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]
          congr 2
          ring
  have hcyl := c.lintegral_comp_graphAlong_le le_rfl c.h_pos le_rfl hψm
  calc c₀ * ∫⁻ y in B, (∫⁻ s in Icc (-η) η, ‖ψ ((y : E) + (c.g y + s) • c.v)‖ₑ) ∂ν
      ≤ c₀ * ∫⁻ y in B, ENNReal.ofReal (2 * η) * (‖ψ (Φ y)‖ₑ + Q) ∂ν :=
        mul_le_mul_right (lintegral_mono hin) _
    _ = c₀ * ENNReal.ofReal (2 * η) * (∫⁻ y in B, ‖ψ (Φ y)‖ₑ ∂ν + Q * ν B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, setLIntegral_const]
        ring
    _ ≤ _ := by gcongr

end Band

/-! ### The Gauss–Green inequality -/

section GaussGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A point within `δ` of `∂Ω` lies in the band `|ℓ x - g (π x)| ≤ δ (‖ℓ‖ + L ‖π‖)` over the ball
of radius `r` of some chart of a Lipschitz atlas, provided `δ ‖π‖ ≤ r / 2` for all charts. -/
theorem LipschitzAtlas.exists_mem_band (A : LipschitzAtlas Ω) {x z : E} (hz : z ∈ frontier Ω)
    {δ : ℝ} (hxz : ‖x - z‖ ≤ δ)
    (hδ : ∀ i, δ * ‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖ ≤ A.r / 2) :
    ∃ i, kerProjAlong (A.chart i).ℓ (A.chart i).hv x ∈
        ball (kerProjAlong (A.chart i).ℓ (A.chart i).hv (A.chart i).center) (A.chart i).r ∧
      (A.chart i).ℓ x - (A.chart i).g (kerProjAlong (A.chart i).ℓ (A.chart i).hv x) ∈
        Icc (-(δ * (‖(A.chart i).ℓ‖ + A.L * ‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖)))
          (δ * (‖(A.chart i).ℓ‖ + A.L * ‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖)) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A.frontier_subset hz)
  refine ⟨i, ?_⟩
  set c := A.chart i
  set π := kerProjAlong c.ℓ c.hv
  have hr : A.r / 2 ≤ c.r := by rw [A.chart_r]; linarith [A.r_pos]
  have hh : A.h / 2 ≤ c.h := by rw [A.chart_h]; linarith [A.h_pos]
  have hgz : c.g (π z) = c.ℓ z := ((c.frontier_inter_cylinder hr hh).subset ⟨hz, hi⟩).2
  have hπ : ‖π x - π z‖ ≤ δ * ‖π‖ := by
    rw [← map_sub, mul_comm]
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxz (norm_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [mem_ball_iff_norm]
    have hzc : ‖π z - π c.center‖ < A.r / 2 := by
      rw [← map_sub]
      exact hi.1
    calc ‖π x - π c.center‖ ≤ ‖π x - π z‖ + ‖π z - π c.center‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < A.r / 2 + A.r / 2 := add_lt_add_of_le_of_lt (hπ.trans (hδ i)) hzc
      _ = c.r := by rw [A.chart_r]; ring
  · have hℓ : |c.ℓ x - c.ℓ z| ≤ ‖c.ℓ‖ * δ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (c.ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxz (norm_nonneg _))
    have hg : |c.g (π z) - c.g (π x)| ≤ A.L * (δ * ‖π‖) := by
      rw [← Real.dist_eq, dist_comm]
      refine ((A.lipschitzWith i).dist_le_mul _ _).trans ?_
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hπ A.L.2
    have heq : c.ℓ x - c.g (π x) = (c.ℓ x - c.ℓ z) + (c.g (π z) - c.g (π x)) := by
      rw [hgz]; ring
    rw [mem_Icc, ← abs_le, heq]
    calc |(c.ℓ x - c.ℓ z) + (c.g (π z) - c.g (π x))|
        ≤ |c.ℓ x - c.ℓ z| + |c.g (π z) - c.g (π x)| := abs_add_le _ _
      _ ≤ ‖c.ℓ‖ * δ + A.L * (δ * ‖π‖) := add_le_add hℓ hg
      _ = _ := by ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation and the frontier: `‖∫_U ψ(x + a) - ∫_U ψ‖ ≤ ∫_{(U + a) Δ U} ‖ψ‖` for a measurable
`U` and an integrable `ψ`. -/
private theorem enorm_setIntegral_add_sub_le {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E}
    (hU : MeasurableSet U) {ψ : E → F} (hψ : Integrable ψ μ) (a : E) :
    ‖∫ x in U, ψ (x + a) ∂μ - ∫ x in U, ψ x ∂μ‖ₑ ≤
      ∫⁻ x in ((fun y => y - a) ⁻¹' U) ∆ U, ‖ψ x‖ₑ ∂μ := by
  have hUa : MeasurableSet ((fun y => y - a) ⁻¹' U) := (measurable_id.sub_const a) hU
  have h1 : ∫ x in U, ψ (x + a) ∂μ = ∫ y, ((fun y => y - a) ⁻¹' U).indicator ψ y ∂μ := by
    rw [← integral_indicator hU, ← integral_add_right_eq_self (μ := μ)
      (fun y => ((fun y => y - a) ⁻¹' U).indicator ψ y) a]
    congr 1
    ext x
    by_cases hx : x ∈ U <;> simp [indicator, hx]
  rw [h1, ← integral_indicator hU, ← integral_sub (hψ.indicator hUa) (hψ.indicator hU),
    ← lintegral_indicator (hUa.symmDiff hU)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  by_cases h1 : y - a ∈ U <;> by_cases h2 : y ∈ U <;>
    simp [indicator, h1, h2, mem_symmDiff]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Gauss–Green inequality for difference quotients** on a bounded Lipschitz domain: there is
`C` such that for every Lipschitz `ψ : E → F` with compact support and every `w : E`,
`limsup_{t → 0+} t⁻¹ ‖∫_Ω ψ(x + t w) dμ - ∫_Ω ψ dμ‖ ≤ C ‖w‖ ∫_{∂Ω} ‖ψ‖ dσ`. No differentiability
of `ψ` is needed. -/
theorem HasLipschitzBoundary.exists_limsup_enorm_setIntegral_sub_le
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ (ψ : E → F) (K : ℝ≥0), LipschitzWith K ψ → HasCompactSupport ψ → ∀ w : E,
      limsup (fun t : ℝ => ‖t⁻¹ • (∫ x in Ω, ψ (x + t • w) ∂μ - ∫ x in Ω, ψ x ∂μ)‖ₑ) (𝓝[>] 0) ≤
        C * ‖w‖ₑ * ∫⁻ x, ‖ψ x‖ₑ ∂boundaryMeasure Ω := by
  obtain ⟨A⟩ := h.nonempty_atlas hb
  haveI := A.fintype
  -- the data of the charts
  let π := fun i => kerProjAlong (A.chart i).ℓ (A.chart i).hv
  let ν := fun i => (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker ((A.chart i).ℓ : E →ₗ[ℝ] ℝ)))
  have hν : ∀ i, (ν i).IsAddHaarMeasure := fun i =>
    isAddHaarMeasure_euclideanHausdorffMeasure_ker (A.chart i).hv
  have hc₀ : ∀ i, ∃ c₀ : ℝ≥0, μ.map (kerProdEquivAlong (A.chart i).ℓ (A.chart i).hv) =
      c₀ • (ν i).prod volume := fun i => by
    haveI := hν i
    obtain ⟨c₀, -, hc⟩ := exists_map_kerProdEquivAlong_eq_smul (A.chart i).hv μ (ν i)
    exact ⟨c₀, hc⟩
  choose c₀ hc₀ using hc₀
  let a : A.ι → ℝ≥0 := fun i => ‖(A.chart i).ℓ‖₊ + A.L * ‖π i‖₊
  let P : A.ι → ℝ≥0 := fun i => ‖π i‖₊ ^ (finrank ℝ E - 1)
  refine ⟨∑ i, c₀ i * 2 * a i * P i, fun ψ K hlip hψc w => ?_⟩
  set I := ∫⁻ x, ‖ψ x‖ₑ ∂boundaryMeasure Ω
  set U := interior Ω
  have hUm : MeasurableSet U := isOpen_interior.measurableSet
  rw [A.toGraphAtlas.restrict_eq_restrict_interior μ]
  have hψint : Integrable ψ μ := hlip.continuous.integrable_of_hasCompactSupport hψc
  set Q : ℝ → F := fun t => t⁻¹ • (∫ x in U, ψ (x + t • w) ∂μ - ∫ x in U, ψ x ∂μ)
  -- the band estimates
  let η : A.ι → ℝ → ℝ := fun i t => t * ‖w‖ * (‖(A.chart i).ℓ‖ + A.L * ‖π i‖)
  have hη : ∀ i, ∀ t, 0 ≤ t → ENNReal.ofReal (η i t) = ENNReal.ofReal t * (‖w‖ₑ * a i) := by
    intro i t ht
    have ha : ‖(A.chart i).ℓ‖ + A.L * ‖π i‖ = (a i : ℝ) := by simp [a]
    simp only [η]
    rw [ha, ENNReal.ofReal_mul (mul_nonneg ht (norm_nonneg _)), ENNReal.ofReal_mul ht,
      ofReal_norm, ENNReal.ofReal_coe_nnreal, mul_assoc]
  let Rr : A.ι → ℝ≥0∞ := fun i => c₀ i * (2 * (‖w‖ₑ * a i)) * (K * (‖w‖ₑ * a i) *
    ‖(A.chart i).v‖ₑ * ν i (ball (π i (A.chart i).center) (A.chart i).r))
  have hRr : ∀ i, Rr i ≠ ⊤ := fun i => by
    haveI := hν i
    have hB : ν i (ball (π i (A.chart i).center) (A.chart i).r) ≠ ⊤ := measure_ball_lt_top.ne
    simp only [Rr]
    finiteness
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, t * ‖w‖ * ‖π i‖ ≤ A.r / 2 := by
    refine eventually_all.2 fun i => ?_
    have hc : Tendsto (fun t : ℝ => t * ‖w‖ * ‖π i‖) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ => t * ‖w‖ * ‖π i‖ := by fun_prop
      simpa using hcont.tendsto 0
    exact hc.eventually (Iic_mem_nhds (half_pos A.r_pos))
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖Q t‖ₑ ≤
      ∑ i, (c₀ i * 2 * a i * P i * ‖w‖ₑ * I + ENNReal.ofReal t * Rr i) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall] with t (ht : 0 < t) hts
    have hD : ((fun y => y - t • w) ⁻¹' U) ∆ U ⊆ ⋃ i, {x | kerProjAlong (A.chart i).ℓ
        (A.chart i).hv x ∈ ball (kerProjAlong (A.chart i).ℓ (A.chart i).hv (A.chart i).center)
          (A.chart i).r ∧ (A.chart i).ℓ x - (A.chart i).g (kerProjAlong (A.chart i).ℓ
            (A.chart i).hv x) ∈ Icc (-η i t) (η i t)} := by
      intro y hy
      have hne : (y - t • w ∈ U) ≠ (y ∈ U) := by
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun he => h2 (he ▸ h1)
        · exact fun he => h2 (he ▸ h1)
      obtain ⟨z, hz, hyz⟩ := exists_mem_frontier_dist_le ht.le hne
      exact mem_iUnion.2 (A.exists_mem_band (frontier_interior_subset hz) hyz hts)
    have hX : ‖∫ x in U, ψ (x + t • w) ∂μ - ∫ x in U, ψ x ∂μ‖ₑ ≤
        ENNReal.ofReal t * ∑ i, (c₀ i * 2 * a i * P i * ‖w‖ₑ * I + ENNReal.ofReal t * Rr i) := by
      refine (enorm_setIntegral_add_sub_le hUm hψint (t • w)).trans ((lintegral_mono_set hD).trans
        ((lintegral_iUnion_le _ _).trans ?_))
      rw [tsum_fintype, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ =>
        ((A.chart i).lintegral_band_le_boundaryMeasure (hc₀ i) hlip (η i t)).trans ?_
      have hJ : ∫⁻ x in (A.chart i).cylinder (A.chart i).r (A.chart i).h, ‖ψ x‖ₑ
          ∂boundaryMeasure Ω ≤ I := setLIntegral_le_lintegral _ _
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hη i t ht.le]
      calc c₀ i * (2 * (ENNReal.ofReal t * (‖w‖ₑ * a i))) *
            ((‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖₊ : ℝ≥0∞) ^ (finrank ℝ E - 1) *
              ∫⁻ x in (A.chart i).cylinder (A.chart i).r (A.chart i).h, ‖ψ x‖ₑ
                ∂boundaryMeasure Ω + K * (ENNReal.ofReal t * (‖w‖ₑ * a i)) *
              ‖(A.chart i).v‖ₑ * ν i (ball (π i (A.chart i).center) (A.chart i).r))
          ≤ c₀ i * (2 * (ENNReal.ofReal t * (‖w‖ₑ * a i))) * (P i * I +
              K * (ENNReal.ofReal t * (‖w‖ₑ * a i)) * ‖(A.chart i).v‖ₑ *
                ν i (ball (π i (A.chart i).center) (A.chart i).r)) := by
            gcongr
            exact le_rfl
        _ = _ := by simp only [Rr]; ring
    have hinv : ‖t⁻¹‖ₑ = (ENNReal.ofReal t)⁻¹ := by
      rw [Real.enorm_eq_ofReal (inv_nonneg.2 ht.le), ENNReal.ofReal_inv_of_pos ht]
    calc ‖Q t‖ₑ = (ENNReal.ofReal t)⁻¹ *
          ‖∫ x in U, ψ (x + t • w) ∂μ - ∫ x in U, ψ x ∂μ‖ₑ := by rw [enorm_smul, hinv]
      _ ≤ (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t *
          ∑ i, (c₀ i * 2 * a i * P i * ‖w‖ₑ * I + ENNReal.ofReal t * Rr i)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne'
            ENNReal.ofReal_ne_top, one_mul]
  -- passing to the limit
  have hlimR : Tendsto (fun t => ∑ i, (c₀ i * 2 * a i * P i * ‖w‖ₑ * I +
      ENNReal.ofReal t * Rr i)) (𝓝[>] 0) (𝓝 (∑ i, (c₀ i * 2 * a i * P i * ‖w‖ₑ * I + 0))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.add ?_
    have h0 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (x := 𝓝 (0 : ℝ))))
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (hRr i))
  refine (limsup_le_limsup hbound).trans_eq ?_
  rw [hlimR.limsup_eq]
  simp only [add_zero]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  push_cast
  rfl

/-- The Gauss–Green inequality for compactly supported `ψ`. -/
private theorem exists_enorm_setIntegral_fderiv_apply_le_aux
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ ψ : E → F, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ w : E,
      ‖∫ x in Ω, fderiv ℝ ψ x w ∂μ‖ₑ ≤ C * ‖w‖ₑ * ∫⁻ x, ‖ψ x‖ₑ ∂boundaryMeasure Ω := by
  obtain ⟨C, hC⟩ := h.exists_limsup_enorm_setIntegral_sub_le (F := F) μ hb
  refine ⟨C, fun ψ hψ hψc w => ?_⟩
  obtain ⟨A⟩ := h.nonempty_atlas hb
  set U := interior Ω
  obtain ⟨M, hM⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  set K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hlip : LipschitzWith K ψ := lipschitzWith_of_nnnorm_fderiv_le
    (hψ.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hM x).trans (le_max_left _ _)
  have hψint : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  haveI : IsFiniteMeasure (μ.restrict U) :=
    isFiniteMeasure_restrict.2 ((hb.subset interior_subset).measure_lt_top (μ := μ)).ne
  have hCψ := hC ψ K hlip hψc w
  rw [A.toGraphAtlas.restrict_eq_restrict_interior μ] at hCψ ⊢
  -- the difference quotients converge to the integral of the derivative
  set Q : ℝ → F := fun t => t⁻¹ • (∫ x in U, ψ (x + t • w) ∂μ - ∫ x in U, ψ x ∂μ)
  have hQ : Q = fun t => ∫ x in U, t⁻¹ • (ψ (x + t • w) - ψ x) ∂μ := funext fun t => by
    rw [integral_smul, integral_sub ((hψint.comp_add_right (t • w)).integrableOn)
      hψint.integrableOn]
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 (∫ x in U, fderiv ℝ ψ x w ∂μ)) := by
    rw [hQ]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ) * ‖w‖) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun t => (((hψ.continuous.comp
        (continuous_id.add continuous_const)).sub hψ.continuous).const_smul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine Eventually.of_forall fun x => ?_
      have h1 := hlip.dist_le_mul (x + t • w) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le] at h1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
      calc t⁻¹ * ‖ψ (x + t • w) - ψ x‖ ≤ t⁻¹ * (K * (t * ‖w‖)) := by gcongr
        _ = K * ‖w‖ := by field_simp
    · refine Eventually.of_forall fun x => ?_
      have h1 : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hd : HasDerivAt (fun s : ℝ => ψ (x + s • w)) (fderiv ℝ ψ x w) 0 := by
        have h2 := (hψ.differentiable one_ne_zero (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) h1
        simpa [Function.comp_def] using h2
      simpa using hd.tendsto_slope_zero_right
  exact ((continuous_enorm.tendsto _ |>.comp hlim).limsup_eq).symm.le.trans hCψ

/-- **Gauss–Green inequality** on a bounded Lipschitz domain (lower-integral form): there is `C`
with `‖∫_Ω Dψ(x) w dμ‖ ≤ C ‖w‖ ∫_{∂Ω} ‖ψ‖ dσ` for every `C¹` function `ψ : E → F` and every
`w : E`. Here `σ = boundaryMeasure Ω`; `Ω` need not be open. -/
theorem HasLipschitzBoundary.exists_enorm_setIntegral_fderiv_apply_le
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ ψ : E → F, ContDiff ℝ 1 ψ → ∀ w : E,
      ‖∫ x in Ω, fderiv ℝ ψ x w ∂μ‖ₑ ≤ C * ‖w‖ₑ * ∫⁻ x, ‖ψ x‖ₑ ∂boundaryMeasure Ω := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_fderiv_apply_le_aux (F := F) μ h hb
  refine ⟨C, fun ψ hψ w => ?_⟩
  -- cut `ψ` off outside a ball containing `closure Ω`
  obtain ⟨R, hR⟩ := hb.closure.subset_ball 0
  set R' := max R 1
  let χ : ContDiffBump (0 : E) := ⟨R', R' + 1, by positivity, by linarith⟩
  set ψ' : E → F := fun x => (χ : E → ℝ) x • ψ x
  have hψ' : ContDiff ℝ 1 ψ' := (χ.contDiff (n := 1)).smul hψ
  have hψ'c : HasCompactSupport ψ' := χ.hasCompactSupport.smul_right
  have hB : closure Ω ⊆ ball (0 : E) R' := hR.trans (ball_subset_ball (le_max_left _ _))
  have heq : ∀ x ∈ ball (0 : E) R', ψ' x = ψ x := fun x hx => by
    simp [ψ', χ.one_of_mem_closedBall (ball_subset_closedBall hx)]
  have hD : ∀ᵐ x ∂μ.restrict Ω, fderiv ℝ ψ' x w = fderiv ℝ ψ x w := by
    refine ae_mono (Measure.restrict_mono (subset_closure.trans hB) le_rfl)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_))
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) heq)]
  have hσ : ∫⁻ x, ‖ψ' x‖ₑ ∂boundaryMeasure Ω = ∫⁻ x, ‖ψ x‖ₑ ∂boundaryMeasure Ω :=
    lintegral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx => by
      simp only [heq x (hB (frontier_subset_closure hx))])
  rw [← integral_congr_ae hD, ← hσ]
  exact hC ψ' hψ' hψ'c w

/-- **Gauss–Green inequality** on a bounded Lipschitz domain: there is `C` with
`‖∫_Ω Dψ(x) w dμ‖ ≤ C ‖w‖ ∫_{∂Ω} ‖ψ‖ dσ` for every `C¹` function `ψ : E → F` and every `w : E`. -/
theorem HasLipschitzBoundary.exists_norm_setIntegral_fderiv_apply_le
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ ψ : E → F, ContDiff ℝ 1 ψ → ∀ w : E,
      ‖∫ x in Ω, fderiv ℝ ψ x w ∂μ‖ ≤ C * ‖w‖ * ∫ x, ‖ψ x‖ ∂boundaryMeasure Ω := by
  obtain ⟨C, hC⟩ := h.exists_enorm_setIntegral_fderiv_apply_le (F := F) μ hb
  refine ⟨C, fun ψ hψ w => ?_⟩
  have hint : Integrable ψ (boundaryMeasure Ω) :=
    memLp_one_iff_integrable.1 (h.memLp_boundaryMeasure hb hψ.continuous.continuousOn 1)
  have h1 := hC ψ hψ w
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **Gauss–Green inequality**, operator-norm form: on a bounded Lipschitz domain there is `C`
with `‖∫_Ω Dψ dμ‖ ≤ C ∫_{∂Ω} ‖ψ‖ dσ` for every `C¹` function `ψ : E → F`. -/
theorem HasLipschitzBoundary.exists_norm_setIntegral_fderiv_le [CompleteSpace F]
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ ψ : E → F, ContDiff ℝ 1 ψ →
      ‖∫ x in Ω, fderiv ℝ ψ x ∂μ‖ ≤ C * ∫ x, ‖ψ x‖ ∂boundaryMeasure Ω := by
  obtain ⟨C, hC⟩ := h.exists_norm_setIntegral_fderiv_apply_le (F := F) μ hb
  refine ⟨C, fun ψ hψ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  have hint : Integrable (fderiv ℝ ψ) (μ.restrict Ω) := by
    haveI : IsFiniteMeasure (μ.restrict Ω) :=
      isFiniteMeasure_restrict.2 (hb.measure_lt_top (μ := μ)).ne
    obtain ⟨M, hM⟩ := (hb.isCompact_closure).exists_bound_of_continuousOn
      (hψ.continuous_fderiv one_ne_zero).continuousOn
    refine Integrable.of_bound (hψ.continuous_fderiv one_ne_zero).aestronglyMeasurable M ?_
    exact ae_mono (Measure.restrict_mono subset_closure le_rfl)
      ((ae_restrict_iff' isClosed_closure.measurableSet).2 (Eventually.of_forall hM))
  rw [ContinuousLinearMap.integral_apply hint]
  exact (hC ψ hψ w).trans_eq (by ring)

/-- **Gauss–Green inequality**, divergence form: on a bounded Lipschitz domain there is `C` with
`|∫_Ω div V dμ| ≤ C ∫_{∂Ω} ‖V‖ dσ` for every `C¹` vector field `V : E → E`, where
`div V = tr (DV)` is the (basis-free) divergence. -/
theorem HasLipschitzBoundary.exists_abs_setIntegral_divergence_le (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ V : E → E, ContDiff ℝ 1 V →
      |∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ| ≤
        C * ∫ x, ‖V x‖ ∂boundaryMeasure Ω := by
  obtain ⟨C, hC⟩ := h.exists_norm_setIntegral_fderiv_le (F := E) μ hb
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  refine ⟨‖tr‖₊ * C, fun V hV => ?_⟩
  have hint : Integrable (fderiv ℝ V) (μ.restrict Ω) := by
    haveI : IsFiniteMeasure (μ.restrict Ω) :=
      isFiniteMeasure_restrict.2 (hb.measure_lt_top (μ := μ)).ne
    obtain ⟨M, hM⟩ := (hb.isCompact_closure).exists_bound_of_continuousOn
      (hV.continuous_fderiv one_ne_zero).continuousOn
    refine Integrable.of_bound (hV.continuous_fderiv one_ne_zero).aestronglyMeasurable M ?_
    exact ae_mono (Measure.restrict_mono subset_closure le_rfl)
      ((ae_restrict_iff' isClosed_closure.measurableSet).2 (Eventually.of_forall hM))
  have htr : ∀ A : E →L[ℝ] E, tr A = LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := fun _ => rfl
  simp_rw [← htr]
  rw [tr.integral_comp_comm hint, ← Real.norm_eq_abs]
  calc ‖tr (∫ x in Ω, fderiv ℝ V x ∂μ)‖ ≤ ‖tr‖ * ‖∫ x in Ω, fderiv ℝ V x ∂μ‖ := tr.le_opNorm _
    _ ≤ ‖tr‖ * (C * ∫ x, ‖V x‖ ∂boundaryMeasure Ω) := by gcongr; exact hC V hV
    _ = _ := by push_cast; ring

/-- **Zero boundary values**: on a bounded Lipschitz domain, `∫_Ω Dψ dμ = 0` for every `C¹`
function `ψ : E → F` vanishing on `∂Ω`. -/
theorem HasLipschitzBoundary.setIntegral_fderiv_eq_zero [CompleteSpace F]
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) {ψ : E → F} (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ∈ frontier Ω, ψ x = 0) : ∫ x in Ω, fderiv ℝ ψ x ∂μ = 0 := by
  obtain ⟨C, hC⟩ := h.exists_norm_setIntegral_fderiv_le (F := F) μ hb
  have h0 : ∫ x, ‖ψ x‖ ∂boundaryMeasure Ω = 0 := integral_eq_zero_of_ae
    (ae_mem_frontier_boundaryMeasure.mono fun x hx => by simp [hψ0 x hx])
  exact norm_le_zero_iff.1 ((hC ψ hψ).trans_eq (by rw [h0, mul_zero]))

/-- **Zero boundary values**, divergence form: on a bounded Lipschitz domain, `∫_Ω div V dμ = 0`
for every `C¹` vector field `V` vanishing on `∂Ω`. -/
theorem HasLipschitzBoundary.setIntegral_divergence_eq_zero (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) {V : E → E} (hV : ContDiff ℝ 1 V) (hV0 : ∀ x ∈ frontier Ω, V x = 0) :
    ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ = 0 := by
  obtain ⟨C, hC⟩ := h.exists_abs_setIntegral_divergence_le μ hb
  have h0 : ∫ x, ‖V x‖ ∂boundaryMeasure Ω = 0 := integral_eq_zero_of_ae
    (ae_mem_frontier_boundaryMeasure.mono fun x hx => by simp [hV0 x hx])
  exact abs_nonpos_iff.1 ((hC V hV).trans_eq (by rw [h0, mul_zero]))

end GaussGreen

end PDEResLib

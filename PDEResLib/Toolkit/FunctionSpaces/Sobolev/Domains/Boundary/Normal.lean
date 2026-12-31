import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Measure
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The outward unit normal

The outward unit normal of a set `Ω` in a real inner product space `E`, defined without charts:
`IsOutwardNormal Ω x n` says that `n` is a unit vector, every direction `w` with `⟪w, n⟫ < 0`
enters the interior of `Ω` and every direction with `⟪w, n⟫ > 0` leaves the closure of `Ω`
(locally uniformly in the direction). Such an `n` is unique, and `outwardNormal Ω x` is it when
it exists (and `0` otherwise).

On a set with `C^k` boundary (`k ≥ 1`) the outward normal exists at every frontier point, is
continuous on the frontier and measurable, and in a chart over `ker ℓ` along `v` with graph
function `g` it is `ψ♯ / ‖ψ‖`, where `ψ = Dg(π x) ∘ π - ℓ` is the derivative of the defining
function `g ∘ π - ℓ` (negative in `Ω`) and `ψ♯` its Riesz vector. Basis-free throughout.

## Main definitions

* `PDEResLib.IsOutwardNormal Ω x n`: `n` is the outward unit normal of `Ω` at `x`.
* `PDEResLib.outwardNormal Ω x`: the outward unit normal field (`0` where there is none).

## Main results

* `IsOutwardNormal.unique`, `IsOutwardNormal.outwardNormal_eq`: uniqueness.
* `IsOutwardNormal.mem_frontier`, `outwardNormal_eq_zero_of_notMem_frontier`: normals live on the
  frontier.
* `isOutwardNormal_compl_iff`: the normal of `Ωᶜ` is `-n`.
* `GraphChart.isOutwardNormal`, `GraphChart.outwardNormal_eq`, `GraphChart.inner_outwardNormal`:
  the chart formula, wherever `g` is differentiable; `GraphChart.inner_v_outwardNormal_neg`: the
  transversal `v` points inward.
* `GraphChart.inner_outwardNormal_graphAlong_mul`: `⟪w, ν (Φ y)⟫ J(y) = (Dg(y) (π w) - ℓ w) / ‖ℓ‖`
  with the Jacobian `J` of the area formula (`Domains/Boundary/AreaFormula.lean`): the boundary
  integrand of the divergence identity in graph coordinates.
* `HasCkBoundary.isOutwardNormal_outwardNormal`, `HasCkBoundary.norm_outwardNormal`,
  `HasCkBoundary.continuousOn_outwardNormal`, `HasCkBoundary.measurable_outwardNormal`: `C^k`
  domains, `k ≥ 1`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3b; same pattern as the trace
  (a characterising predicate plus a total definition by choice).
* The predicate is stronger than the old layer's pointwise ray conditions (it is uniform in the
  direction), which gives uniqueness by testing `w = n' - n`; it is symmetric under complement
  since `interior Ωᶜ = (closure Ω)ᶜ`.
* `CompleteSpace E` is assumed only where the Riesz vector of `ψ` is needed (charts, `C^k`
  domains); it holds in finite dimension.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The defining property -/

section Def

/-- `n` is the **outward unit normal** of `Ω` at `x`: `n` is a unit vector, every direction `w`
with `⟪w, n⟫ < 0` points into the interior of `Ω` and every direction with `⟪w, n⟫ > 0` points
out of the closure of `Ω`, both locally uniformly in the direction: `x + t w' ∈ interior Ω`
(resp. `∉ closure Ω`) for all small `t > 0` and all `w'` near `w`. -/
def IsOutwardNormal (Ω : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∀ w : E,
    (⟪w, n⟫ < 0 → ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, x + p.1 • p.2 ∈ interior Ω) ∧
    (0 < ⟪w, n⟫ → ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, x + p.1 • p.2 ∉ closure Ω)

variable {Ω : Set E} {x n n' : E}

/-- If `IsOutwardNormal Ω x n`, then the norm of `n` equals one. -/
theorem IsOutwardNormal.norm_eq_one (h : IsOutwardNormal Ω x n) : ‖n‖ = 1 := h.1

/-- Along a fixed direction `w` with `⟪w, n⟫ < 0`, `x + t w` lies in the interior of `Ω` for
small `t > 0`. -/
theorem IsOutwardNormal.eventually_mem_interior (h : IsOutwardNormal Ω x n) {w : E}
    (hw : ⟪w, n⟫ < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ interior Ω :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually ((h.2 w).1 hw)

/-- Along a fixed direction `w` with `⟪w, n⟫ > 0`, `x + t w` lies outside the closure of `Ω`
for small `t > 0`. -/
theorem IsOutwardNormal.eventually_notMem_closure (h : IsOutwardNormal Ω x n) {w : E}
    (hw : 0 < ⟪w, n⟫) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∉ closure Ω :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually ((h.2 w).2 hw)

/-- **Uniqueness of the outward unit normal.** -/
theorem IsOutwardNormal.unique (h : IsOutwardNormal Ω x n) (h' : IsOutwardNormal Ω x n') :
    n = n' := by
  by_contra hne
  have hn := h.norm_eq_one
  have hn' := h'.norm_eq_one
  have hlt : ⟪n, n'⟫ < 1 := by
    refine lt_of_le_of_ne ((real_inner_le_norm n n').trans (by rw [hn, hn', one_mul])) ?_
    intro h1
    exact hne ((inner_eq_one_iff_of_norm_eq_one hn hn').1 h1)
  have h1 : ⟪n' - n, n⟫ < 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hn, real_inner_comm]
    linarith
  have h2 : 0 < ⟪n' - n, n'⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hn']
    linarith
  obtain ⟨t, ht1, ht2⟩ := ((h.eventually_mem_interior h1).and
    (h'.eventually_notMem_closure h2)).exists
  exact ht2 (interior_subset_closure ht1)

/-- A point with an outward unit normal is a frontier point. -/
theorem IsOutwardNormal.mem_frontier (h : IsOutwardNormal Ω x n) : x ∈ frontier Ω := by
  have hn := h.norm_eq_one
  have h1 : ⟪-n, n⟫ < 0 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hn]
    norm_num
  have h2 : 0 < ⟪n, n⟫ := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hlim : ∀ w : E, Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
    intro w
    have : Continuous fun t : ℝ ↦ x + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, fun hx ↦ ?_⟩
  · exact mem_closure_of_tendsto (hlim (-n))
      ((h.eventually_mem_interior h1).mono fun _ ht ↦ interior_subset ht)
  · obtain ⟨t, ht1, ht2⟩ := (((hlim n).eventually (isOpen_interior.mem_nhds hx)).and
      (h.eventually_notMem_closure h2)).exists
    exact ht2 (interior_subset_closure ht1)

/-- The outward normal of the complement is the opposite of the outward normal. -/
theorem isOutwardNormal_compl_iff : IsOutwardNormal Ωᶜ x (-n) ↔ IsOutwardNormal Ω x n := by
  simp only [IsOutwardNormal, norm_neg, inner_neg_right, neg_lt_zero, Left.neg_pos_iff,
    interior_compl, closure_compl, mem_compl_iff, not_not]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_comm

end Def

/-! ### The outward normal field -/

section Field

variable {Ω : Set E} {x n : E}

open Classical in
/-- The **outward unit normal field** of `Ω`: the outward unit normal at `x` if it exists
(`IsOutwardNormal`, unique by `IsOutwardNormal.unique`), and `0` otherwise. It vanishes off the
frontier (`outwardNormal_eq_zero_of_notMem_frontier`); on a `C¹` domain it is the outward unit
normal at every frontier point and is continuous on the frontier
(`HasCkBoundary.isOutwardNormal_outwardNormal`, `HasCkBoundary.continuousOn_outwardNormal`). -/
noncomputable def outwardNormal (Ω : Set E) (x : E) : E :=
  if h : ∃ n, IsOutwardNormal Ω x n then h.choose else 0

/-- If `IsOutwardNormal Ω x n`, then `outwardNormal Ω x` equals `n`. -/
theorem IsOutwardNormal.outwardNormal_eq (h : IsOutwardNormal Ω x n) : outwardNormal Ω x = n := by
  have he : ∃ n, IsOutwardNormal Ω x n := ⟨n, h⟩
  rw [outwardNormal, dite_eq_left he]
  exact he.choose_spec.unique h

/-- `IsOutwardNormal Ω x (outwardNormal Ω x)` if and only if there exists `n` such that
`IsOutwardNormal Ω x n`. -/
theorem isOutwardNormal_outwardNormal_iff :
    IsOutwardNormal Ω x (outwardNormal Ω x) ↔ ∃ n, IsOutwardNormal Ω x n :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.outwardNormal_eq.symm ▸ h⟩

/-- The outward normal field vanishes off the frontier. -/
theorem outwardNormal_eq_zero_of_notMem_frontier (hx : x ∉ frontier Ω) :
    outwardNormal Ω x = 0 := by
  rw [outwardNormal, dite_eq_right]
  exact fun ⟨_, h⟩ ↦ hx h.mem_frontier

end Field

/-! ### The normal in a chart -/

section Chart

variable [CompleteSpace E] {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- `𝓝[>] 0 ×ˢ 𝓝 w ≤ 𝓝 (0, w)`. -/
private theorem nhdsGT_prod_le {X : Type*} [TopologicalSpace X] (w : X) :
    𝓝[>] (0 : ℝ) ×ˢ 𝓝 w ≤ 𝓝 ((0 : ℝ), w) :=
  (Filter.prod_mono nhdsWithin_le_nhds le_rfl).trans nhds_prod_eq.ge

omit [CompleteSpace E] in
/-- `(k : WithTop ℕ∞) ≠ 0` for `1 ≤ k`. -/
private theorem withTop_ne_zero_of_one_le {k : ℕ∞} (hk : 1 ≤ k) : (k : WithTop ℕ∞) ≠ 0 := by
  have : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  exact (lt_of_lt_of_le zero_lt_one this).ne'

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
/-- A real function vanishing at `x` whose derivative is negative on `w` is negative at
`x + t w'` for all small `t > 0` and all `w'` near `w`. -/
private theorem eventually_neg_of_hasFDerivAt [NormedSpace ℝ E]
    {F : E → ℝ} {ψ : E →L[ℝ] ℝ} {x w : E}
    (hF : HasFDerivAt F ψ x) (hx : F x = 0) (hw : ψ w < 0) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, F (x + p.1 • p.2) < 0 := by
  set ε := -ψ w / (4 * (‖w‖ + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hε' : ε * (‖w‖ + 1) = -ψ w / 4 := by
    simp only [ε]
    field_simp
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF).def hε
  have hT : Tendsto (fun p : ℝ × E ↦ p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × E ↦ p.1 • p.2 := by fun_prop
    simpa using (hc.tendsto (0, w)).mono_left (nhdsGT_prod_le w)
  have hw1 : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, ψ p.2 < ψ w / 2 := tendsto_snd.eventually
    ((ψ.continuous.tendsto w).eventually (gt_mem_nhds (by linarith)))
  have hw2 : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, ‖p.2‖ < ‖w‖ + 1 := tendsto_snd.eventually
    ((continuous_norm.tendsto w).eventually (gt_mem_nhds (by linarith)))
  have hpos : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hT.eventually ho, hw1, hw2, hpos] with p hp h1 h2 ht
  rw [hx, sub_zero, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
    Real.norm_eq_abs, abs_le] at hp
  have h3 := hp.2
  have h4 : p.1 * ψ p.2 < p.1 * (ψ w / 2) := mul_lt_mul_of_pos_left h1 ht
  have h5 : ε * (p.1 * ‖p.2‖) ≤ ε * (p.1 * (‖w‖ + 1)) := by gcongr
  nlinarith

omit [CompleteSpace E] in
/-- `L ∘ π - ℓ` takes the value `-1` on the transversal direction `v` of a chart. -/
theorem GraphChart.apply_v_eq (c : GraphChart R Ω) (L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) :
    (L ∘L kerProjAlong c.ℓ c.hv - c.ℓ) c.v = -1 := by
  simp [c.hv]

omit [CompleteSpace E] in
/-- `L ∘ π - ℓ` does not vanish. -/
theorem GraphChart.sub_ne_zero (c : GraphChart R Ω)
    (L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) : L ∘L kerProjAlong c.ℓ c.hv - c.ℓ ≠ 0 := by
  intro h
  have := c.apply_v_eq L
  rw [h, zero_apply] at this
  norm_num at this

/-- **The outward normal in a chart.** At a frontier point `x` in the cylinder of a chart whose
graph function `g` has derivative `L` at `π x`, the outward unit normal is
`ψ♯ / ‖ψ‖` with `ψ = L ∘ π - ℓ` (the derivative of the defining function `g ∘ π - ℓ`, negative
in `Ω`) and `ψ♯` its Riesz vector. -/
theorem GraphChart.isOutwardNormal (c : GraphChart R Ω) {x : E} (hx : x ∈ frontier Ω)
    (hxc : x ∈ c.cylinder c.r c.h) {L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ}
    (hg : HasFDerivAt c.g L (kerProjAlong c.ℓ c.hv x)) :
    IsOutwardNormal Ω x (‖L ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖⁻¹ •
      (InnerProductSpace.toDual ℝ E).symm (L ∘L kerProjAlong c.ℓ c.hv - c.ℓ)) := by
  set ψ := L ∘L kerProjAlong c.ℓ c.hv - c.ℓ with hψ_def
  have hψ0 : ψ ≠ 0 := c.sub_ne_zero L
  have hψn : 0 < ‖ψ‖ := norm_pos_iff.2 hψ0
  set F : E → ℝ := fun z ↦ c.g (kerProjAlong c.ℓ c.hv z) - c.ℓ z
  have hF : HasFDerivAt F ψ x :=
    (hg.comp x (kerProjAlong c.ℓ c.hv).hasFDerivAt).sub c.ℓ.hasFDerivAt
  have hFx : F x = 0 := sub_eq_zero.2 (c.apply_eq_of_mem_frontier hx hxc)
  have hinner : ∀ w, ⟪w, ‖ψ‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm ψ⟫ = ‖ψ‖⁻¹ * ψ w := by
    intro w
    rw [inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hcyl : ∀ w : E, ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, x + p.1 • p.2 ∈ c.cylinder c.r c.h := by
    intro w
    have hc : Continuous fun p : ℝ × E ↦ x + p.1 • p.2 := by fun_prop
    have ht : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 x) := by
      simpa using (hc.tendsto (0, w)).mono_left (nhdsGT_prod_le w)
    exact ht.eventually ((c.isOpen_cylinder _ _).mem_nhds hxc)
  refine ⟨?_, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hψn.ne']
  · rw [hinner] at hw
    have hψw : ψ w < 0 := by
      by_contra h
      have := mul_nonneg (inv_nonneg.2 hψn.le) (not_lt.1 h)
      linarith
    filter_upwards [hcyl w, eventually_neg_of_hasFDerivAt hF hFx hψw] with p hp1 hp2
    exact ((c.interior_inter_cylinder le_rfl le_rfl).superset ⟨hp1, sub_neg.1 hp2⟩).1
  · rw [hinner] at hw
    have hψw : (-ψ) w < 0 := by
      rw [neg_apply, neg_lt_zero]
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hψn.le) (not_lt.1 h)
      linarith
    have hF' : HasFDerivAt (-F) (-ψ) x := hF.neg
    filter_upwards [hcyl w, eventually_neg_of_hasFDerivAt hF' (by simp [hFx]) hψw]
      with p hp1 hp2 hcl
    have := ((c.closure_inter_cylinder le_rfl le_rfl).subset ⟨hcl, hp1⟩).2
    simp only [Pi.neg_apply, neg_lt_zero, F] at hp2
    linarith

/-- **Chart formula for the outward normal field**: `outwardNormal Ω x = ψ♯ / ‖ψ‖`, with
`ψ = Dg(π x) ∘ π - ℓ`. -/
theorem GraphChart.outwardNormal_eq (c : GraphChart R Ω) {x : E} (hx : x ∈ frontier Ω)
    (hxc : x ∈ c.cylinder c.r c.h) {L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ}
    (hg : HasFDerivAt c.g L (kerProjAlong c.ℓ c.hv x)) :
    outwardNormal Ω x = ‖L ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖⁻¹ •
      (InnerProductSpace.toDual ℝ E).symm (L ∘L kerProjAlong c.ℓ c.hv - c.ℓ) :=
  (c.isOutwardNormal hx hxc hg).outwardNormal_eq

/-- **Chart formula for the outward normal field**, inner product form:
`⟪w, ν x⟫ = ψ w / ‖ψ‖`, with `ψ = Dg(π x) ∘ π - ℓ`. -/
theorem GraphChart.inner_outwardNormal (c : GraphChart R Ω) {x : E} (hx : x ∈ frontier Ω)
    (hxc : x ∈ c.cylinder c.r c.h) {L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ}
    (hg : HasFDerivAt c.g L (kerProjAlong c.ℓ c.hv x)) (w : E) :
    ⟪w, outwardNormal Ω x⟫ =
      (L ∘L kerProjAlong c.ℓ c.hv - c.ℓ) w / ‖L ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ := by
  rw [c.outwardNormal_eq hx hxc hg, inner_smul_right, real_inner_comm,
    InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]

/-- The transversal direction `v` of a chart points into `Ω`: `⟪v, ν x⟫ < 0`. -/
theorem GraphChart.inner_v_outwardNormal_neg (c : GraphChart R Ω) {x : E}
    (hx : x ∈ frontier Ω) (hxc : x ∈ c.cylinder c.r c.h)
    {L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ}
    (hg : HasFDerivAt c.g L (kerProjAlong c.ℓ c.hv x)) : ⟪c.v, outwardNormal Ω x⟫ < 0 := by
  rw [c.inner_outwardNormal hx hxc hg, c.apply_v_eq]
  exact div_neg_of_neg_of_pos (by norm_num)
    (norm_pos_iff.2 (c.sub_ne_zero L))

/-- **The normal times the Jacobian.** At the graph point `Φ y = y + g y • v` over a point `y` of
the ball of a chart, where `g` has derivative `L`, the normal component of `w` times the
Jacobian `J = ‖L ∘ π - ℓ‖ / ‖ℓ‖` of the area formula is `(L (π w) - ℓ w) / ‖ℓ‖`; this is the
boundary integrand of the divergence identity in graph coordinates. -/
theorem GraphChart.inner_outwardNormal_graphAlong_mul (c : GraphChart R Ω)
    {y : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)} (hy : y ∈ ball (kerProjAlong c.ℓ c.hv c.center) c.r)
    {L : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt c.g L y) (w : E) :
    ⟪w, outwardNormal Ω (graphAlong c.ℓ c.v c.g y)⟫ *
        (‖L ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ / ‖c.ℓ‖) =
      (L (kerProjAlong c.ℓ c.hv w) - c.ℓ w) / ‖c.ℓ‖ := by
  have hmem := (c.inter_frontier_inter_cylinder_eq_image univ le_rfl c.h_pos le_rfl).superset
    ⟨y, ⟨mem_univ _, hy⟩, rfl⟩
  have hg' : HasFDerivAt c.g L (kerProjAlong c.ℓ c.hv (graphAlong c.ℓ c.v c.g y)) := by
    rwa [kerProjAlong_graphAlong c.hv]
  have hψ : 0 < ‖L ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ :=
    norm_pos_iff.2 (c.sub_ne_zero L)
  rw [c.inner_outwardNormal hmem.1.2 hmem.2 hg', div_mul_div_comm, mul_comm,
    mul_div_mul_left _ _ hψ.ne']
  rfl

end Chart

/-! ### `C¹` domains -/

section Ck

variable [CompleteSpace E] {Ω : Set E} {k : ℕ∞}

/-- **Existence of the outward unit normal** on a `C^k` domain, `k ≥ 1`: at every frontier point
`x`, `outwardNormal Ω x` is the outward unit normal. -/
theorem HasCkBoundary.isOutwardNormal_outwardNormal (hk : 1 ≤ k) (h : HasCkBoundary k Ω)
    {x : E} (hx : x ∈ frontier Ω) : IsOutwardNormal Ω x (outwardNormal Ω x) := by
  obtain ⟨c, rfl, -⟩ := HasGraphBoundary.exists_chart h hx univ_mem
  have hgk : ContDiff ℝ k c.g := c.mem_class
  have hd : Differentiable ℝ c.g := hgk.differentiable (withTop_ne_zero_of_one_le hk)
  exact isOutwardNormal_outwardNormal_iff.2 ⟨_, c.isOutwardNormal c.center_mem_frontier
    (c.center_mem_cylinder c.r_pos c.h_pos) (hd _).hasFDerivAt⟩

/-- On a `C^k` domain, `k ≥ 1`, the outward normal field has unit length on the frontier. -/
theorem HasCkBoundary.norm_outwardNormal (hk : 1 ≤ k) (h : HasCkBoundary k Ω) {x : E}
    (hx : x ∈ frontier Ω) : ‖outwardNormal Ω x‖ = 1 :=
  (h.isOutwardNormal_outwardNormal hk hx).norm_eq_one

/-- **Continuity of the outward normal field** on the frontier of a `C^k` domain, `k ≥ 1`. -/
theorem HasCkBoundary.continuousOn_outwardNormal (hk : 1 ≤ k) (h : HasCkBoundary k Ω) :
    ContinuousOn (outwardNormal Ω) (frontier Ω) := by
  intro x₀ hx₀
  obtain ⟨c, rfl, -⟩ := HasGraphBoundary.exists_chart h hx₀ univ_mem
  have hgk : ContDiff ℝ k c.g := c.mem_class
  have hk0 := withTop_ne_zero_of_one_le hk
  have hd : Differentiable ℝ c.g := hgk.differentiable hk0
  set ψ : E → E →L[ℝ] ℝ := fun x ↦
    fderiv ℝ c.g (kerProjAlong c.ℓ c.hv x) ∘L kerProjAlong c.ℓ c.hv - c.ℓ
  have hψc : Continuous ψ :=
    (((hgk.continuous_fderiv hk0).comp (kerProjAlong c.ℓ c.hv).continuous).clm_comp
      continuous_const).sub continuous_const
  have hψ0 : ∀ x, ‖ψ x‖ ≠ 0 := fun x ↦
    (norm_pos_iff.2 (c.sub_ne_zero _)).ne'
  have hN : Continuous fun x ↦ ‖ψ x‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm (ψ x) :=
    (hψc.norm.inv₀ hψ0).smul ((InnerProductSpace.toDual ℝ E).symm.continuous.comp hψc)
  have hEq : ∀ x ∈ frontier Ω, x ∈ c.cylinder c.r c.h →
      outwardNormal Ω x = ‖ψ x‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm (ψ x) :=
    fun x hx hxc ↦ c.outwardNormal_eq hx hxc (hd _).hasFDerivAt
  have hc := c.center_mem_cylinder c.r_pos c.h_pos
  refine hN.continuousWithinAt.congr_of_eventuallyEq ?_ (hEq _ hx₀ hc)
  exact eventually_nhdsWithin_iff.2 (eventually_of_mem ((c.isOpen_cylinder _ _).mem_nhds hc)
    fun x hxc hx ↦ hEq x hx hxc)

/-- **Measurability of the outward normal field** of a `C^k` domain, `k ≥ 1`: it is continuous
on the closed frontier and vanishes off it. -/
theorem HasCkBoundary.measurable_outwardNormal [MeasurableSpace E] [BorelSpace E] (hk : 1 ≤ k)
    (h : HasCkBoundary k Ω) : Measurable (outwardNormal Ω) := by
  classical
  have he : outwardNormal Ω = (frontier Ω).piecewise (outwardNormal Ω) 0 := by
    ext1 x
    by_cases hx : x ∈ frontier Ω
    · rw [piecewise_eq_of_mem _ _ _ hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx, outwardNormal_eq_zero_of_notMem_frontier hx,
        Pi.zero_apply]
  rw [he]
  exact (h.continuousOn_outwardNormal hk).measurable_piecewise continuousOn_const
    isClosed_frontier.measurableSet

end Ck

end PDEResLib

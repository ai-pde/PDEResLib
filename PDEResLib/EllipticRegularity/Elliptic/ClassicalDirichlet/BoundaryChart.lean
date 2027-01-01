import PDEResLib.EllipticRegularity.Elliptic.Boundary.HalfSpace
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderTwoBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Flatten

/-!
# Domains with a boundary of class `C^{2,α}`

A domain has a boundary of class `C^{k,α}` if it is locally the region above the graph of a function
in `C^{k,α}_loc`. For `k = 2` a neighborhood of each boundary point is mapped to a ball by a
diffeomorphism in `C^{2,α}_loc` which maps the domain to a half-space.

## Main definitions

* `HasHolderBoundary k α Ω`: boundaries of class `C^{k,α}`.
* `BoundaryChart α Ω x₀`: a diffeomorphism which flattens the boundary near `x₀`.

## Main results

* `contDiffHolderOn_two_comp`: compositions of maps in `C^{2,α}_loc`.
* `HasHolderBoundary.nonempty_boundaryChart`: existence of charts.
* `BoundaryChart.exists_bounds`: the bounds of the maps of a chart.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 6.2.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `Ω` has a boundary of class `C^{k,α}`: locally it is the region above the graph of a
function in `C^{k,α}_loc`. -/
def HasHolderBoundary (k : ℕ) (α : ℝ) (Ω : Set E) : Prop :=
  HasGraphBoundary (fun _ g ↦ ContDiffHolderOn k α g univ) Ω

/-- Compositions of maps in `C^{2,α}_loc`. -/
theorem contDiffHolderOn_two_comp {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E] [ProperSpace E'] {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) {f : E' → F} {Φ : E → E'} (hf : ContDiffHolderOn 2 α f univ)
    (hΦ : ContDiffHolderOn 2 α Φ univ) : ContDiffHolderOn 2 α (f ∘ Φ) univ := by
  have hf1 : ContDiff ℝ 2 f := contDiffOn_univ.1 hf.1
  have hΦ1 : ContDiff ℝ 2 Φ := contDiffOn_univ.1 hΦ.1
  refine (contDiffHolderOn_two_iff isOpen_univ hα).2 ⟨(hf1.comp hΦ1).contDiffOn, fun x _ ↦ ?_⟩
  have hb : IsBounded (Φ '' ball x 1) :=
    ((isCompact_closedBall x 1).image hΦ1.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  obtain ⟨M, hM⟩ := hΦ.exists_holderTwoBound hα hα1 (isBounded_ball (x := x) (r := 1))
  obtain ⟨N, hN⟩ := hf.exists_holderTwoBound hα hα1 (isBounded_ball (x := (0 : E')) (r := r))
  obtain ⟨L, hL, hΦL⟩ := exists_lipschitz_of_isBounded (hΦ1.of_le one_le_two)
    (isBounded_ball (x := x) (r := 1))
  obtain ⟨C, -, hC⟩ := exists_holderTwoBound_comp (F := F) hα.le isOpen_ball isOpen_ball
    (mapsTo_iff_image_subset.2 hr) hΦ1.contDiffOn hM hL hΦL
  exact (hC f N hf1.contDiffOn hN).two.locHolderOn isOpen_ball x (mem_ball_self one_pos)

end PDEResLib

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **chart** at a boundary point `x₀` of `Ω`: a diffeomorphism of the space, in `C^{2,α}_loc`
together with its inverse, which maps `Ω` near `x₀` to a half-space. -/
structure BoundaryChart (α : ℝ) (Ω : Set E) (x₀ : E) where
  /-- The map to the flat side. -/
  toFun : E → E
  /-- The inverse map. -/
  invFun : E → E
  /-- The linear form which defines the half-space. -/
  form : E →L[ℝ] ℝ
  /-- The radius of the ball on the flat side. -/
  radius : ℝ
  /-- The inverse map is a left inverse. -/
  left_inv : ∀ x, invFun (toFun x) = x
  /-- The inverse map is a right inverse. -/
  right_inv : ∀ y, toFun (invFun y) = y
  /-- The map is of class `C^{2,α}_loc`. -/
  contDiffHolderOn_toFun : ContDiffHolderOn 2 α toFun univ
  /-- The inverse map is of class `C^{2,α}_loc`. -/
  contDiffHolderOn_invFun : ContDiffHolderOn 2 α invFun univ
  /-- The linear form is not zero. -/
  form_ne_zero : form ≠ 0
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The radius is at most one. -/
  radius_le_one : radius ≤ 1
  /-- Near `x₀` the domain corresponds to the half-space. -/
  invFun_mem_iff : ∀ y ∈ ball (toFun x₀) radius, invFun y ∈ Ω ↔ form (toFun x₀) < form y

namespace BoundaryChart

variable {α : ℝ} {Ω : Set E} {x₀ : E} (Φ : BoundaryChart α Ω x₀)

/-- The half-space on the flat side. -/
def halfSpace : Opens E := EllipticRegularity.halfSpace Φ.form (Φ.form (Φ.toFun x₀))

/-- The ball `B_r` around the image of `x₀` on the flat side. -/
def flatBall (r : ℝ) : Set E := ball (Φ.toFun x₀) r

/-- The neighborhood of `x₀` which is mapped to `B_r`. -/
def nbhd (r : ℝ) : Set E := Φ.toFun ⁻¹' ball (Φ.toFun x₀) r

/-- The map to the flat side is of class `C²`. -/
theorem contDiff_toFun : ContDiff ℝ 2 Φ.toFun := contDiffOn_univ.1 Φ.contDiffHolderOn_toFun.1

/-- The inverse map is of class `C²`. -/
theorem contDiff_invFun : ContDiff ℝ 2 Φ.invFun := contDiffOn_univ.1 Φ.contDiffHolderOn_invFun.1

/-- The neighborhoods are open. -/
theorem isOpen_nbhd (r : ℝ) : IsOpen (Φ.nbhd r) := isOpen_ball.preimage Φ.contDiff_toFun.continuous

/-- The neighborhoods contain `x₀`. -/
theorem nbhd_mem_nhds {r : ℝ} (hr : 0 < r) : Φ.nbhd r ∈ 𝓝 x₀ :=
  (Φ.isOpen_nbhd r).mem_nhds (mem_ball_self hr)

/-- The flat set `B_r ∩ H` is open. -/
theorem isOpen_flat (r : ℝ) : IsOpen (Φ.flatBall r ∩ Φ.halfSpace) :=
  isOpen_ball.inter Φ.halfSpace.isOpen

/-- The inverse map sends `B_r ∩ H` to the domain. -/
theorem mapsTo_invFun {r : ℝ} (hr : r ≤ Φ.radius) :
    MapsTo Φ.invFun (Φ.flatBall r ∩ Φ.halfSpace) (Φ.nbhd r ∩ Ω) := fun y hy ↦
  ⟨by rw [nbhd, mem_preimage, Φ.right_inv]; exact hy.1,
    (Φ.invFun_mem_iff y (ball_subset_ball hr hy.1)).2 hy.2⟩

/-- The map to the flat side sends the domain to `B_r ∩ H`. -/
theorem mapsTo_toFun {r : ℝ} (hr : r ≤ Φ.radius) :
    MapsTo Φ.toFun (Φ.nbhd r ∩ Ω) (Φ.flatBall r ∩ Φ.halfSpace) := fun x hx ↦
  ⟨hx.1, (Φ.invFun_mem_iff _ (ball_subset_ball hr hx.1)).1 (by rw [Φ.left_inv]; exact hx.2)⟩

/-- Points of the hyperplane are mapped to boundary points of the domain. -/
theorem invFun_mem_frontier (hΩ : IsOpen Ω) {y : E} (hy : y ∈ Φ.flatBall Φ.radius)
    (hyc : Φ.form y = Φ.form (Φ.toFun x₀)) : Φ.invFun y ∈ frontier Ω := by
  obtain ⟨v, hv⟩ : ∃ v, Φ.form v = 1 := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 Φ.form_ne_zero
    exact ⟨(Φ.form x)⁻¹ • x, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hx⟩
  rw [hΩ.frontier_eq]
  refine ⟨?_, fun h ↦ ((Φ.invFun_mem_iff y hy).1 h).ne' hyc⟩
  have h1 : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝[>] 0) (𝓝 y) := by
    have h2 : Continuous fun t : ℝ ↦ y + t • v := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ((Φ.contDiff_invFun.continuous.tendsto y).comp h1) ?_
  filter_upwards [h1.eventually (isOpen_ball.mem_nhds hy), self_mem_nhdsWithin] with t ht ht0
  refine (Φ.invFun_mem_iff _ ht).2 ?_
  rw [map_add, map_smul, hv, hyc, smul_eq_mul, mul_one]
  exact lt_add_of_pos_right _ ht0

variable [FiniteDimensional ℝ E]

/-- The neighborhoods are bounded. -/
theorem isBounded_nbhd (r : ℝ) : IsBounded (Φ.nbhd r) := by
  refine ((isCompact_closedBall (Φ.toFun x₀) r).image
    Φ.contDiff_invFun.continuous).isBounded.subset fun x hx ↦ ?_
  exact ⟨Φ.toFun x, ball_subset_closedBall hx, Φ.left_inv x⟩

/-- **The bounds of the maps of a chart** on `B_r` and on the corresponding neighborhood. -/
theorem exists_bounds (hα : 0 < α) (hα1 : α ≤ 1) (r : ℝ) :
    ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧ HolderTwoBound α M Φ.toFun (Φ.nbhd r) ∧
      HolderTwoBound α M Φ.invFun (Φ.flatBall r) ∧
      (∀ x ∈ Φ.nbhd r, ∀ y ∈ Φ.nbhd r, dist (Φ.toFun x) (Φ.toFun y) ≤ L * dist x y) ∧
      ∀ x ∈ Φ.flatBall r, ∀ y ∈ Φ.flatBall r,
        dist (Φ.invFun x) (Φ.invFun y) ≤ L * dist x y := by
  have hb : IsBounded (Φ.flatBall r) := isBounded_ball
  obtain ⟨M₁, h1⟩ := Φ.contDiffHolderOn_toFun.exists_holderTwoBound hα hα1 (Φ.isBounded_nbhd r)
  obtain ⟨M₂, h2⟩ := Φ.contDiffHolderOn_invFun.exists_holderTwoBound hα hα1 hb
  obtain ⟨L₁, hL₁, h3⟩ := exists_lipschitz_of_isBounded (Φ.contDiff_toFun.of_le one_le_two)
    (Φ.isBounded_nbhd r)
  obtain ⟨L₂, hL₂, h4⟩ := exists_lipschitz_of_isBounded (Φ.contDiff_invFun.of_le one_le_two) hb
  refine ⟨max M₁ M₂, max L₁ L₂, h1.zero.nonneg.trans (le_max_left _ _), hL₁.trans (le_max_left _ _),
    h1.mono Subset.rfl (le_max_left _ _), h2.mono Subset.rfl (le_max_right _ _),
    fun x hx y hy ↦ (h3 x hx y hy).trans ?_, fun x hx y hy ↦ (h4 x hx y hy).trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

end BoundaryChart

/-- The shears along graphs in `C^{2,α}_loc` are in `C^{2,α}_loc`. -/
theorem contDiffHolderOn_graph_smul [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
    (hg : ContDiffHolderOn 2 α g univ) :
    ContDiffHolderOn 2 α (fun x ↦ (g (kerProjAlong ℓ hv x) - 0) • v) univ := by
  simp only [sub_zero]
  have h1 : ContDiffHolderOn 2 α (kerProjAlong ℓ hv) univ :=
    (kerProjAlong ℓ hv).contDiff.contDiffOn.contDiffHolderOn isOpen_univ hα1
  exact (contDiffHolderOn_two_comp hα hα1 hg h1).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ v) isOpen_univ

/-- **Existence of charts** for domains with a boundary of class `C^{2,α}`. -/
theorem _root_.PDEResLib.HasHolderBoundary.nonempty_boundaryChart [FiniteDimensional ℝ E]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {Ω : Set E} (h : HasHolderBoundary 2 α Ω) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) : Nonempty (BoundaryChart α Ω x₀) := by
  obtain ⟨ℓ, v, hv, g, U, hgc, hg, hU, hxU, h1, h2⟩ := h x₀ hx₀
  have hπv : ∀ (x : E) (t : ℝ), kerProjAlong ℓ hv (x - t • v) = kerProjAlong ℓ hv x := fun x t ↦ by
    have h3 : kerProjAlong ℓ hv v = 0 := by
      ext
      simp [kerProjAlong, hv]
    rw [map_sub, map_smul, h3, smul_zero, sub_zero]
  -- the domain is the strict supergraph near the point
  have hiff : ∀ x ∈ U, x ∈ Ω ↔ g (kerProjAlong ℓ hv x) < ℓ x := by
    refine fun x hx ↦ ⟨fun hxΩ ↦ (h2 ⟨hxΩ, hx⟩).lt_of_ne fun heq ↦ ?_, fun h ↦ h1 ⟨hx, h⟩⟩
    have h3 : Tendsto (fun t : ℝ ↦ x - t • v) (𝓝[>] 0) (𝓝 x) := by
      have h4 : Continuous fun t : ℝ ↦ x - t • v := by fun_prop
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h3.eventually ((hΩ.inter hU).mem_nhds ⟨hxΩ, hx⟩)).and
      self_mem_nhdsWithin).exists
    have h5 : g (kerProjAlong ℓ hv (x - t • v)) ≤ ℓ (x - t • v) := h2 ht
    rw [hπv, map_sub, map_smul, hv, smul_eq_mul, mul_one] at h5
    have h6 : 0 < t := ht0
    linarith
  have hx₀0 : ℓ x₀ = g (kerProjAlong ℓ hv x₀) := by
    refine le_antisymm (not_lt.1 fun h3 ↦ ?_) (not_lt.1 fun h3 ↦ ?_)
    · rw [hΩ.frontier_eq] at hx₀
      exact hx₀.2 ((hiff x₀ hxU).2 h3)
    · have hW : IsOpen (U ∩ {x | ℓ x < g (kerProjAlong ℓ hv x)}) :=
        hU.inter (isOpen_lt ℓ.continuous (hgc.comp (kerProjAlong ℓ hv).continuous))
      obtain ⟨x, hx, hxΩ⟩ := mem_closure_iff.1 (frontier_subset_closure hx₀) _ hW ⟨hxU, h3⟩
      exact lt_asymm hx.2 ((hiff x hx.1).1 hxΩ)
  set y₀ := shearAlong ℓ hv g 0 x₀ with hy₀
  have hcont : Continuous (shearAlong ℓ hv g 0).symm := continuous_shearAlong_symm ℓ hv hgc
  have hy₀U : (shearAlong ℓ hv g 0).symm y₀ ∈ U := by rwa [hy₀, Equiv.symm_apply_apply]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) y₀ hy₀U
  have hℓy : ℓ y₀ = 0 := by rw [hy₀, apply_shearAlong, hx₀0]; ring
  have hsm := contDiffHolderOn_graph_smul hα hα1 hv hg
  have hid : ContDiffHolderOn 2 α (fun x : E ↦ x) univ :=
    contDiff_id.contDiffOn.contDiffHolderOn isOpen_univ hα1
  refine ⟨⟨shearAlong ℓ hv g 0, (shearAlong ℓ hv g 0).symm, ℓ, min r 1,
    Equiv.symm_apply_apply _, Equiv.apply_symm_apply _, hid.sub hsm isOpen_univ,
    hid.add hsm isOpen_univ, fun h ↦ ?_, lt_min hr one_pos, min_le_right _ _, fun y hy ↦ ?_⟩⟩
  · simp [h] at hv
  · have hyU := hrU (ball_subset_ball (min_le_left _ _) hy)
    rw [hiff _ hyU, kerProjAlong_shearAlong_symm, apply_shearAlong_symm, ← hy₀, hℓy]
    constructor <;> intro h <;> linarith

end EllipticRegularity

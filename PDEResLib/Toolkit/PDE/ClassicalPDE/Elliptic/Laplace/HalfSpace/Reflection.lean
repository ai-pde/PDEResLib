import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.BallPoisson
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.GaussGreenBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Convex
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Liouville

/-!
# The half-space and the reflection principle for harmonic functions

Let `E` be a finite-dimensional real inner product space and `Δ` Mathlib's Laplacian. Points of
the Euclidean space `E ⊕ ℝ = WithLp 2 (E × ℝ)` are written `p = (x, z)`, `z = p.snd`; the
**upper half-space** is `{z > 0}`, with boundary the hyperplane `H = {z = 0}`, and
`reflectSnd : (x, z) ↦ (x, −z)` is the reflection across `H`. For `u` defined on the upper part
`Ω⁺ = Ω ∩ {z > 0}` of a `reflectSnd`-symmetric open set `Ω`, the **odd extension** is
`oddExtSnd u p = u p` for `z ≥ 0` and `oddExtSnd u p = −u (reflectSnd p)` for `z < 0`.

## Main definitions

* `PDEResLib.Laplace.upperHalfSpace E`: the open half-space `{(x, z) : z > 0}`.
* `PDEResLib.Laplace.halfSpaceNormal E`: the unit normal `(0, 1)` of `H`.
* `PDEResLib.Laplace.reflectSnd`, `PDEResLib.Laplace.oddExtSnd`: the reflection across `H` and
  the odd extension.

## Main results

* `closure_upperHalfSpace`, `inter_nonneg_subset_closure`, `inter_eq_zero_subset_frontier`: the
  closure and the boundary of the upper part of an open set.
* `continuousOn_oddExtSnd`, `laplacian_oddExtSnd_of_snd_ne_zero`: the odd extension of a function
  continuous up to `H` and vanishing on `H` is continuous; away from `H` it is harmonic.
* `setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero`: `∫_{B ∩ {z > 0}} u Δφ = 0` for `u`
  harmonic in `Ω⁺`, continuous up to `H` and vanishing on `H`, and `φ ∈ C²` supported in a ball
  `B` and vanishing on `H`.
* `exists_harmonic_eqOn_sphere`: the Dirichlet problem on a ball, in every dimension `≥ 1`.
* `harmonic_oddExtSnd` — **the reflection principle** (Schwarz; Evans, Problem 2.10): if
  `u ∈ C²(Ω⁺) ∩ C(Ω ∩ {z ≥ 0})` is harmonic in `Ω⁺` and vanishes on `Ω ∩ H`, then `oddExtSnd u` is
  `C^∞` and harmonic on all of `Ω`.
* `eq_zero_of_bounded_harmonic_upperHalfSpace` — **half-space Liouville theorem**: a bounded
  function harmonic in the half-space, continuous up to `H` and vanishing there, vanishes.

## Implementation notes

The reflection principle needs only continuity up to `H` (Evans, part (b)). On a ball `B` centred
on `H` let `w` solve the Dirichlet problem with boundary values `oddExtSnd u`
(`exists_harmonic_eqOn_sphere`). By uniqueness `w` is odd, hence zero on `H`, and then
`w = oddExtSnd u` by uniqueness on `B \ H`. For
`setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero`, `u` has by reflection a smooth extension `V`
across `H`, and the divergence theorem on the half ball is applied to `V ∇φ − φ ∇V`, which vanishes
on the boundary.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal Laplacian ContDiff

noncomputable section

namespace PDEResLib.Laplace

/-! ### The upper half-space -/

/-- The open upper half-space `{(x, z) : z > 0}` in `WithLp 2 (E × ℝ)`. -/
def upperHalfSpace (E : Type*) : Set (WithLp 2 (E × ℝ)) :=
  {p | 0 < (WithLp.ofLp p).2}

/-- `p` belongs to `upperHalfSpace E` if and only if `p.snd` is positive. -/
theorem mem_upperHalfSpace {E : Type*} {p : WithLp 2 (E × ℝ)} :
    p ∈ upperHalfSpace E ↔ 0 < p.snd :=
  Iff.rfl

section Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The last coordinate `p ↦ p.snd` is continuous. -/
private theorem continuous_snd' : Continuous fun p : WithLp 2 (E × ℝ) ↦ p.snd :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E ℝ)

/-- `{(x, z) : z > a}` is open. -/
theorem isOpen_lt_snd (a : ℝ) : IsOpen {p : WithLp 2 (E × ℝ) | a < (WithLp.ofLp p).2} :=
  isOpen_lt continuous_const continuous_snd'

/-- The upper half-space is open. -/
theorem isOpen_upperHalfSpace : IsOpen (upperHalfSpace E) :=
  isOpen_lt_snd 0

/-- `{(x, z) : z < a}` is open. -/
theorem isOpen_snd_lt (a : ℝ) : IsOpen {p : WithLp 2 (E × ℝ) | p.snd < a} :=
  isOpen_lt continuous_snd' continuous_const

/-- The closed half-space `{(x, z) : z ≥ 0}` is closed. -/
theorem isClosed_nonneg_snd : IsClosed {p : WithLp 2 (E × ℝ) | 0 ≤ p.snd} :=
  isClosed_le continuous_const continuous_snd'

end Topology

/-! ### The normal vector and the reflection across the hyperplane -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- `dim (E ⊕ ℝ) = dim E + 1`. -/
theorem finrank_withLp_prod [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    finrank ℝ (WithLp 2 (E × ℝ)) = finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The upward unit normal `(0, 1)` of the hyperplane `{z = 0}`. -/
def halfSpaceNormal (E : Type*) [NormedAddCommGroup E] : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 ((0 : E), (1 : ℝ))

omit [InnerProductSpace ℝ E] in
/-- `(halfSpaceNormal E).fst` vanishes. -/
@[simp] theorem halfSpaceNormal_fst : (halfSpaceNormal E).fst = 0 := rfl

omit [InnerProductSpace ℝ E] in
/-- `(halfSpaceNormal E).snd` equals one. -/
@[simp] theorem halfSpaceNormal_snd : (halfSpaceNormal E).snd = 1 := rfl

/-- `⟪(0, 1), w⟫ = w.snd`. -/
theorem inner_halfSpaceNormal (w : WithLp 2 (E × ℝ)) : ⟪halfSpaceNormal E, w⟫ = w.snd := by simp

omit [InnerProductSpace ℝ E] in
/-- The norm of `halfSpaceNormal E` equals one. -/
theorem norm_halfSpaceNormal : ‖halfSpaceNormal E‖ = 1 := by
  have h : ‖halfSpaceNormal E‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (halfSpaceNormal E)]

/-- The reflection `(x, z) ↦ (x, −z)` across the hyperplane `{z = 0}`, a linear isometry. -/
def reflectSnd : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ) :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ E) (LinearIsometryEquiv.neg ℝ)

/-- `reflectSnd p` equals `WithLp.toLp 2 (p.fst, -p.snd)`. -/
theorem reflectSnd_apply (p : WithLp 2 (E × ℝ)) : reflectSnd p = WithLp.toLp 2 (p.fst, -p.snd) :=
  rfl

/-- `(reflectSnd p).fst` equals `p.fst`. -/
@[simp] theorem reflectSnd_fst (p : WithLp 2 (E × ℝ)) : (reflectSnd p).fst = p.fst := rfl

/-- `(reflectSnd p).snd` equals `-p.snd`. -/
@[simp] theorem reflectSnd_snd (p : WithLp 2 (E × ℝ)) : (reflectSnd p).snd = -p.snd := rfl

/-- `reflectSnd` is an involution. -/
@[simp] theorem reflectSnd_reflectSnd (p : WithLp 2 (E × ℝ)) : reflectSnd (reflectSnd p) = p := by
  rw [reflectSnd_apply, reflectSnd_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_neg]
  rfl

/-- `reflectSnd (E := E)` is an involution. -/
theorem reflectSnd_involutive : Function.Involutive (reflectSnd (E := E)) :=
  reflectSnd_reflectSnd

/-- If `p.snd = 0`, then `reflectSnd p` equals `p`. -/
theorem reflectSnd_eq_self {p : WithLp 2 (E × ℝ)} (hp : p.snd = 0) : reflectSnd p = p := by
  rw [reflectSnd_apply, hp, neg_zero, ← hp]
  rfl

/-- `reflectSnd '' s` equals `reflectSnd ⁻¹' s`. -/
theorem reflectSnd_image_eq_preimage (s : Set (WithLp 2 (E × ℝ))) :
    reflectSnd '' s = reflectSnd ⁻¹' s :=
  congrFun (Set.image_eq_preimage_of_inverse reflectSnd_reflectSnd reflectSnd_reflectSnd) s

/-- The norm of `reflectSnd p - q` equals the norm of `p - reflectSnd q`. -/
theorem norm_reflectSnd_sub (p q : WithLp 2 (E × ℝ)) :
    ‖reflectSnd p - q‖ = ‖p - reflectSnd q‖ := by
  calc ‖reflectSnd p - q‖ = ‖reflectSnd p - reflectSnd (reflectSnd q)‖ := by
        rw [reflectSnd_reflectSnd]
    _ = ‖reflectSnd (p - reflectSnd q)‖ := by rw [map_sub]
    _ = ‖p - reflectSnd q‖ := LinearIsometryEquiv.norm_map _ _

/-- `‖reflectSnd p − q‖ = ‖p − q‖` when `q` lies on the hyperplane. -/
theorem norm_reflectSnd_sub_of_snd_eq_zero (p : WithLp 2 (E × ℝ)) {q : WithLp 2 (E × ℝ)}
    (hq : q.snd = 0) : ‖reflectSnd p - q‖ = ‖p - q‖ := by
  rw [norm_reflectSnd_sub, reflectSnd_eq_self hq]

/-- `dist (reflectSnd p) q = dist p q` when `q` lies on the hyperplane. -/
theorem dist_reflectSnd_of_snd_eq_zero (p : WithLp 2 (E × ℝ)) {q : WithLp 2 (E × ℝ)}
    (hq : q.snd = 0) : dist (reflectSnd p) q = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, norm_reflectSnd_sub_of_snd_eq_zero p hq]

/-! ### Closure and frontier of the upper part of an open set -/

omit [InnerProductSpace ℝ E] in
/-- Points of `Ω ∩ {z ≥ 0}` are limits of points of `Ω⁺ = Ω ∩ {z > 0}` (`Ω` open). -/
theorem inter_nonneg_subset_closure [NormedSpace ℝ E] {Ω : Set (WithLp 2 (E × ℝ))} (hΩ : IsOpen Ω) :
    Ω ∩ {p | 0 ≤ p.snd} ⊆ closure (Ω ∩ upperHalfSpace E) := by
  rintro x ⟨hxΩ, hx0⟩
  have hx0' : (0 : ℝ) ≤ x.snd := hx0
  rcases lt_or_eq_of_le hx0' with h | h
  · exact subset_closure ⟨hxΩ, h⟩
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hΩ.mem_nhds hxΩ))
    have hmem : x + (δ / 2) • halfSpaceNormal E ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_halfSpaceNormal, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    refine ⟨x + (δ / 2) • halfSpaceNormal E, (hδU hmem).1, (hδU hmem).2, ?_⟩
    change 0 < (x + (δ / 2) • halfSpaceNormal E).snd
    rw [WithLp.add_snd, WithLp.smul_snd, halfSpaceNormal_snd, smul_eq_mul, mul_one, ← h,
      zero_add]
    positivity

omit [InnerProductSpace ℝ E] in
/-- Points of `Ω ∩ {z = 0}` lie on the boundary of `Ω⁺ = Ω ∩ {z > 0}` (`Ω` open). -/
theorem inter_eq_zero_subset_frontier [NormedSpace ℝ E]
    {Ω : Set (WithLp 2 (E × ℝ))} (hΩ : IsOpen Ω) :
    Ω ∩ {p | p.snd = 0} ⊆ frontier (Ω ∩ upperHalfSpace E) := by
  rintro x ⟨hxΩ, hx0⟩
  have hx0' : x.snd = 0 := hx0
  refine ⟨inter_nonneg_subset_closure hΩ ⟨hxΩ, le_of_eq hx0'.symm⟩, fun hint ↦ ?_⟩
  have h2 : 0 < x.snd := (interior_subset hint : x ∈ Ω ∩ upperHalfSpace E).2
  linarith

omit [InnerProductSpace ℝ E] in
/-- The closure of the open upper half-space is the closed half-space `{z ≥ 0}`. -/
theorem closure_upperHalfSpace [NormedSpace ℝ E] :
    closure (upperHalfSpace E) = {p | 0 ≤ p.snd} := by
  apply le_antisymm
  · exact closure_minimal (fun x hx ↦ show (0 : ℝ) ≤ x.snd from le_of_lt hx) isClosed_nonneg_snd
  · have h := inter_nonneg_subset_closure (E := E) isOpen_univ
    rwa [univ_inter, univ_inter] at h

/-! ### The odd extension -/

/-- The **odd extension** of `u` across the hyperplane `{z = 0}`:
`oddExtSnd u p = u p` for `z ≥ 0`, `oddExtSnd u p = −u (x, −z)` for `z < 0`. -/
def oddExtSnd (u : WithLp 2 (E × ℝ) → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ :=
  if 0 ≤ p.snd then u p else -u (reflectSnd p)

/-- If `0 ≤ p.snd`, then `oddExtSnd u p` equals `u p`. -/
theorem oddExtSnd_of_nonneg (u : WithLp 2 (E × ℝ) → ℝ) {p : WithLp 2 (E × ℝ)} (hp : 0 ≤ p.snd) :
    oddExtSnd u p = u p :=
  ite_eq_left hp

/-- If `p.snd < 0`, then `oddExtSnd u p` equals `-u (reflectSnd p)`. -/
theorem oddExtSnd_of_neg (u : WithLp 2 (E × ℝ) → ℝ) {p : WithLp 2 (E × ℝ)} (hp : p.snd < 0) :
    oddExtSnd u p = -u (reflectSnd p) :=
  ite_eq_right (not_le.mpr hp)

/-- Oddness: `oddExtSnd u (reflectSnd p) = −oddExtSnd u p` (using `u = 0` on the hyperplane). -/
theorem oddExtSnd_reflectSnd (u : WithLp 2 (E × ℝ) → ℝ) {p : WithLp 2 (E × ℝ)}
    (h0 : p.snd = 0 → u p = 0) : oddExtSnd u (reflectSnd p) = -oddExtSnd u p := by
  rcases lt_trichotomy p.snd 0 with hp | hp | hp
  · rw [oddExtSnd_of_neg u hp, oddExtSnd_of_nonneg u (by rw [reflectSnd_snd]; linarith),
      neg_neg]
  · rw [reflectSnd_eq_self hp, oddExtSnd_of_nonneg u hp.ge, h0 hp, neg_zero]
  · rw [oddExtSnd_of_nonneg u hp.le, oddExtSnd_of_neg u (by rw [reflectSnd_snd]; linarith),
      reflectSnd_reflectSnd]

/-- If `∀ p : WithLp 2 (E × ℝ), 0 ≤ p.snd → |u p| ≤ M`, then the absolute value of `oddExtSnd u p`
is bounded above by `M`. -/
theorem abs_oddExtSnd_le {u : WithLp 2 (E × ℝ) → ℝ} {M : ℝ}
    (hM : ∀ p : WithLp 2 (E × ℝ), 0 ≤ p.snd → |u p| ≤ M) (p : WithLp 2 (E × ℝ)) :
    |oddExtSnd u p| ≤ M := by
  by_cases hp : 0 ≤ p.snd
  · rw [oddExtSnd_of_nonneg u hp]; exact hM p hp
  · rw [oddExtSnd_of_neg u (not_le.mp hp), abs_neg]
    exact hM _ (by rw [reflectSnd_snd]; linarith [not_le.mp hp])

/-- **Continuity of the odd extension**: if `u` is continuous on `Ω ∩ {z ≥ 0}` and vanishes on
`Ω ∩ {z = 0}` (`Ω` symmetric under the reflection), then `oddExtSnd u` is continuous on `Ω`. -/
theorem continuousOn_oddExtSnd {Ω : Set (WithLp 2 (E × ℝ))}
    (hsymm : ∀ p ∈ Ω, reflectSnd p ∈ Ω) {u : WithLp 2 (E × ℝ) → ℝ}
    (hcont : ContinuousOn u (Ω ∩ {p | 0 ≤ p.snd})) (hzero : ∀ p ∈ Ω, p.snd = 0 → u p = 0) :
    ContinuousOn (oddExtSnd u) Ω := by
  unfold oddExtSnd
  refine ContinuousOn.if (p := fun p : WithLp 2 (E × ℝ) ↦ 0 ≤ p.snd) ?_ ?_ ?_
  · rintro a ⟨haΩ, hafr⟩
    have ha0 : (0 : ℝ) = a.snd := frontier_le_subset_eq continuous_const continuous_snd' hafr
    simp only [hzero a haΩ ha0.symm, reflectSnd_eq_self ha0.symm, neg_zero]
  · rw [isClosed_nonneg_snd.closure_eq]
    exact hcont
  · have h3 : closure {p : WithLp 2 (E × ℝ) | ¬ 0 ≤ p.snd} ⊆ {p | p.snd ≤ 0} :=
      closure_minimal (fun p hp ↦ (not_le.mp hp).le) (isClosed_le continuous_snd' continuous_const)
    refine (hcont.comp reflectSnd.continuous.continuousOn ?_).neg
    rintro a ⟨haΩ, hacl⟩
    refine ⟨hsymm a haΩ, ?_⟩
    have h4 : a.snd ≤ 0 := h3 hacl
    change 0 ≤ (reflectSnd a).snd
    rw [reflectSnd_snd]
    linarith

/-- If `0 < p.snd`, then `oddExtSnd u` agrees with `u` eventually along `𝓝 p`. -/
theorem oddExtSnd_eventuallyEq_of_pos (u : WithLp 2 (E × ℝ) → ℝ) {p : WithLp 2 (E × ℝ)}
    (hp : 0 < p.snd) : oddExtSnd u =ᶠ[𝓝 p] u := by
  filter_upwards [isOpen_upperHalfSpace.mem_nhds hp] with q hq
  exact oddExtSnd_of_nonneg u (le_of_lt hq)

/-- If `p.snd < 0`, then `oddExtSnd u` agrees with the map `fun q ↦ -u (reflectSnd q)` eventually
along `𝓝 p`. -/
theorem oddExtSnd_eventuallyEq_of_neg (u : WithLp 2 (E × ℝ) → ℝ) {p : WithLp 2 (E × ℝ)}
    (hp : p.snd < 0) : oddExtSnd u =ᶠ[𝓝 p] fun q ↦ -u (reflectSnd q) := by
  filter_upwards [(isOpen_snd_lt 0).mem_nhds hp] with q hq
  exact oddExtSnd_of_neg u hq

/-- `C^k` regularity of the odd extension at points off the hyperplane. -/
theorem contDiffAt_oddExtSnd_of_snd_ne_zero {Ω : Set (WithLp 2 (E × ℝ))} (hΩ : IsOpen Ω)
    (hsymm : ∀ p ∈ Ω, reflectSnd p ∈ Ω) {u : WithLp 2 (E × ℝ) → ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffOn ℝ k u (Ω ∩ upperHalfSpace E)) {p : WithLp 2 (E × ℝ)} (hp : p ∈ Ω)
    (hp0 : p.snd ≠ 0) : ContDiffAt ℝ k (oddExtSnd u) p := by
  have hO : IsOpen (Ω ∩ upperHalfSpace E) := hΩ.inter isOpen_upperHalfSpace
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · have hrp : reflectSnd p ∈ Ω ∩ upperHalfSpace E :=
      ⟨hsymm p hp, by change 0 < (reflectSnd p).snd; rw [reflectSnd_snd]; linarith⟩
    have h1 : ContDiffAt ℝ k u (reflectSnd p) := hu.contDiffAt (hO.mem_nhds hrp)
    have hR : ContDiffAt ℝ k (reflectSnd (E := E)) p := (reflectSnd (E := E)).contDiff.contDiffAt
    exact ((h1.comp p hR).neg).congr_of_eventuallyEq (oddExtSnd_eventuallyEq_of_neg u hneg)
  · exact (hu.contDiffAt (hO.mem_nhds ⟨hp, hpos⟩)).congr_of_eventuallyEq
      (oddExtSnd_eventuallyEq_of_pos u hpos)

variable [FiniteDimensional ℝ E]

/-- Off the hyperplane, `Δ(oddExtSnd u) = 0`, by orthogonal invariance of the Laplacian under the
reflection. -/
theorem laplacian_oddExtSnd_of_snd_ne_zero {Ω : Set (WithLp 2 (E × ℝ))}
    (hsymm : ∀ p ∈ Ω, reflectSnd p ∈ Ω) {u : WithLp 2 (E × ℝ) → ℝ}
    (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0) {p : WithLp 2 (E × ℝ)} (hp : p ∈ Ω)
    (hp0 : p.snd ≠ 0) : Δ (oddExtSnd u) p = 0 := by
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · rw [(laplacian_congr_nhds (oddExtSnd_eventuallyEq_of_neg u hneg)).eq_of_nhds]
    have hfun : (fun q ↦ -u (reflectSnd q)) = -(u ∘ reflectSnd) := rfl
    rw [hfun, laplacian_neg, Pi.neg_apply, laplacian_comp_linearIsometryEquiv,
      hharm (reflectSnd p)
        ⟨hsymm p hp, by change 0 < (reflectSnd p).snd; rw [reflectSnd_snd]; linarith⟩, neg_zero]
  · rw [(laplacian_congr_nhds (oddExtSnd_eventuallyEq_of_pos u hpos)).eq_of_nhds]
    exact hharm p ⟨hp, hpos⟩

end Reflection

/-! ### Measure-theoretic facts -/

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The hyperplane `{z = 0}` is Lebesgue-null. -/
theorem volume_setOf_snd_eq_zero : volume {p : WithLp 2 (E × ℝ) | p.snd = 0} = 0 := by
  set K : Submodule ℝ (WithLp 2 (E × ℝ)) :=
    LinearMap.ker ((WithLp.sndL 2 ℝ E ℝ : WithLp 2 (E × ℝ) →L[ℝ] ℝ) :
      WithLp 2 (E × ℝ) →ₗ[ℝ] ℝ) with hK
  have hset : {p : WithLp 2 (E × ℝ) | p.snd = 0} = (K : Set (WithLp 2 (E × ℝ))) := by
    ext p
    simp only [mem_ofPred_eq, SetLike.mem_coe, hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      WithLp.sndL_apply]
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  have hv : halfSpaceNormal E ∈ K := by rw [htop]; exact Submodule.mem_top
  simp only [hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, WithLp.sndL_apply,
    halfSpaceNormal_snd] at hv
  exact one_ne_zero hv

/-- Integrals over the open and the closed ball agree. -/
theorem setIntegral_ball_eq_closedBall {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] [Nontrivial G] (c : G) (r : ℝ)
    (f : G → ℝ) :
    ∫ t in ball c r, f t = ∫ t in closedBall c r, f t := by
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  constructor
  · rw [Set.sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · refine measure_mono_null ?_ (Measure.addHaar_sphere volume c r)
    rw [closedBall_sdiff_ball]

end Measure

/-! ### The Dirichlet problem on a ball -/

section Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Dirichlet problem on a ball**, in every dimension `≥ 1`: for `φ` continuous on the sphere
`∂B(c, R)` there is `w ∈ C²(B(c, R)) ∩ C(B̄(c, R))`, harmonic in `B(c, R)`, with `w = φ` on
`∂B(c, R)`. -/
theorem exists_harmonic_eqOn_sphere [Nontrivial E] {c : E} {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere c R)) :
    ∃ w : E → ℝ, ContinuousOn w (closedBall c R) ∧ ContDiffOn ℝ 2 w (ball c R) ∧
      (∀ x ∈ ball c R, Δ w x = 0) ∧ EqOn w φ (sphere c R) := by
  classical
  rcases (Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := E))).eq_or_lt with h1 | hn
  · -- dimension one: an affine function
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have hsp := (finrank_eq_one_iff_of_ne_zero' e (by simp [← norm_pos_iff, he])).1 h1.symm
    set b := (φ (c + R • e) - φ (c - R • e)) / (2 * R) with hb
    refine ⟨fun x ↦ (φ (c + R • e) + φ (c - R • e)) / 2 + b * ⟪e, x - c⟫, by fun_prop,
      (contDiff_const.add (contDiff_const.mul
        (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)))).contDiffOn,
      fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · have h : fderiv ℝ (fun x ↦ (φ (c + R • e) + φ (c - R • e)) / 2 + b * ⟪e, x - c⟫) =
          fun _ ↦ b • innerSL ℝ e := funext fun y ↦ by
        refine HasFDerivAt.fderiv ((((innerSL ℝ e).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const c)).const_mul b).const_add _)
      simp [laplacian_eq_sum_fderiv2 (stdOrthonormalBasis ℝ E), h]
    · obtain ⟨t, ht⟩ := hsp (x - c)
      obtain rfl : x = c + t • e := by rw [ht]; abel
      have h : |t| = R := by simpa [norm_smul, he] using hx
      have hi : ⟪e, t • e⟫ = t := by rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      simp only [add_sub_cancel_left, hi, hb]
      rcases (abs_eq hR.le).1 h with rfl | rfl
      · field_simp
        ring
      · rw [neg_smul, ← sub_eq_add_neg]
        field_simp
        ring
  · have hT : MapsTo (· - c) (closedBall c R) (closedBall 0 R) := fun x hx ↦ by
      simpa [dist_eq_norm] using hx
    have hφ' : ContinuousOn (fun y ↦ φ (y + c)) (sphere 0 R) :=
      hφ.comp (by fun_prop) fun y hy ↦ by simpa using hy
    have hmem {x : E} : x - c ∈ ball 0 R ↔ x ∈ ball c R := by simp [dist_eq_norm]
    set w := poissonIntegral R fun y ↦ φ (y + c)
    have hw : EqOn (fun x ↦ if x - c ∈ ball 0 R then w (x - c) else φ (x - c + c))
        (fun x ↦ w (x - c)) (ball c R) := fun x hx ↦ ite_eq_left (hmem.2 hx)
    refine ⟨fun x ↦ if x - c ∈ ball 0 R then w (x - c) else φ (x - c + c),
      (continuousOn_poissonIntegral_extension hn hR hφ').comp (by fun_prop) hT,
      ((contDiffOn_poissonIntegral hR hφ').comp (by fun_prop) fun x hx ↦ hmem.2 hx).congr hw,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [(laplacian_congr_nhds (hw.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).eq_of_nhds]
      simpa [sub_eq_add_neg] using (laplacian_comp_add_right w (-c) x).trans
        (laplacian_poissonIntegral hR hφ' (by simpa [sub_eq_add_neg] using hmem.2 hx))
    · simp [mem_sphere_iff_norm.1 hx]

end Dirichlet

/-! ### The reflection principle -/

section ReflectionPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "𝔼" => WithLp 2 (E × ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `E ⊕ ℝ` is not trivial. -/
private theorem nontrivial_withLp_prod : Nontrivial 𝔼 :=
  ⟨halfSpaceNormal E, 0, fun h ↦ by simpa using congrArg WithLp.snd h⟩

/-- The solution of the Dirichlet problem on a ball `B(p, r)` centred on the hyperplane, with
boundary values `oddExtSnd u`, is equal to `oddExtSnd u`, if `u` is harmonic in the upper part of
the ball and vanishes on the hyperplane. -/
private theorem contDiffOn_oddExtSnd_ball {Ω : Set 𝔼} (hsymm : ∀ p ∈ Ω, reflectSnd p ∈ Ω)
    (hΩ : IsOpen Ω) {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u (Ω ∩ upperHalfSpace E))
    (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0)
    (hcont : ContinuousOn u (Ω ∩ {p | 0 ≤ p.snd})) (hzero : ∀ p ∈ Ω, p.snd = 0 → u p = 0)
    {p : 𝔼} (hp : p.snd = 0) {r : ℝ} (hr : 0 < r) (hB : closedBall p r ⊆ Ω) :
    ContDiffOn ℝ 2 (oddExtSnd u) (ball p r) ∧ ∀ x ∈ ball p r, Δ (oddExtSnd u) x = 0 := by
  have := nontrivial_withLp_prod (E := E)
  have hvc := (continuousOn_oddExtSnd hsymm hcont hzero).mono hB
  have hv0 {q : 𝔼} (hq : q ∈ Ω) (h0 : q.snd = 0) : oddExtSnd u q = 0 := by
    rw [oddExtSnd_of_nonneg u h0.ge, hzero q hq h0]
  obtain ⟨w, hwc, hw, hwh, hwv⟩ :=
    exists_harmonic_eqOn_sphere hr (hvc.mono sphere_subset_closedBall)
  have hwa {x} (hx : x ∈ ball p r) := hw.contDiffAt (isOpen_ball.mem_nhds hx)
  have hRm {x : 𝔼} {ρ : ℝ} : reflectSnd x ∈ closedBall p ρ ↔ x ∈ closedBall p ρ := by
    rw [mem_closedBall, mem_closedBall, dist_reflectSnd_of_snd_eq_zero x hp]
  have hRb {x : 𝔼} : reflectSnd x ∈ ball p r ↔ x ∈ ball p r := by
    rw [mem_ball, mem_ball, dist_reflectSnd_of_snd_eq_zero x hp]
  have hcl := closure_ball p hr.ne'
  -- `w` is odd, hence zero on the hyperplane
  have hodd := eq_of_laplacian_eq_of_boundary_eq isOpen_ball isBounded_ball (u := w ∘ reflectSnd)
    (v := -w) (hcl ▸ hwc.comp reflectSnd.continuous.continuousOn fun x hx ↦ hRm.2 hx)
    (fun x hx ↦ (hwa (hRb.2 hx)).comp x (reflectSnd (E := E)).contDiff.contDiffAt) (hcl ▸ hwc.neg)
    (fun x hx ↦ (hwa hx).neg) (fun x hx ↦ by
      rw [laplacian_comp_linearIsometryEquiv, hwh _ (hRb.2 hx), laplacian_neg, Pi.neg_apply,
        hwh x hx, neg_zero]) fun x hx ↦ by
    rw [hcl, closedBall_sdiff_ball] at hx
    have hRs : reflectSnd x ∈ sphere p r := by
      rw [mem_sphere, dist_reflectSnd_of_snd_eq_zero x hp, hx]
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [hwv hRs, hwv hx, oddExtSnd_reflectSnd u (hzero x (hB (sphere_subset_closedBall hx)))]
  have hw0 {x : 𝔼} (hx : x ∈ closedBall p r) (h0 : x.snd = 0) : w x = 0 := by
    have := hodd x (hcl ▸ hx)
    simp only [Function.comp_apply, reflectSnd_eq_self h0, Pi.neg_apply] at this
    linarith
  -- uniqueness off the hyperplane
  set D : Set 𝔼 := ball p r \ {q | q.snd = 0}
  have hD : closure D ⊆ closedBall p r := (closure_mono sdiff_subset).trans hcl.subset
  have hDo : IsOpen D := isOpen_ball.sdiff (isClosed_eq continuous_snd' continuous_const)
  have hDΩ {x : 𝔼} (hx : x ∈ D) : x ∈ Ω := hB (ball_subset_closedBall hx.1)
  have heq : EqOn (oddExtSnd u) w (ball p r) := fun x hx ↦ by
    by_cases h0 : x.snd = 0
    · rw [hv0 (hB (ball_subset_closedBall hx)) h0, hw0 (ball_subset_closedBall hx) h0]
    refine eq_of_laplacian_eq_of_boundary_eq hDo (isBounded_ball.subset sdiff_subset)
      (hvc.mono hD) (fun y hy ↦ contDiffAt_oddExtSnd_of_snd_ne_zero hΩ hsymm hu (hDΩ hy) hy.2)
      (hwc.mono hD) (fun y hy ↦ hwa hy.1) (fun y hy ↦ by
        rw [laplacian_oddExtSnd_of_snd_ne_zero hsymm hharm (hDΩ hy) hy.2, hwh y hy.1])
      (fun y hy ↦ ?_) x (subset_closure ⟨hx, h0⟩)
    by_cases hy0 : y.snd = 0
    · rw [hv0 (hB (hD hy.1)) hy0, hw0 (hD hy.1) hy0]
    · exact (hwv ((closedBall_sdiff_ball (x := p)).subset
        ⟨hD hy.1, fun h ↦ hy.2 ⟨h, hy0⟩⟩)).symm
  refine ⟨hw.congr heq, fun x hx ↦ ?_⟩
  rw [(laplacian_congr_nhds (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).eq_of_nhds,
    hwh x hx]

/-- **The reflection principle** (Schwarz; Evans, Problem 2.10): let `Ω ⊆ E ⊕ ℝ` be open and
symmetric under the reflection `(x, z) ↦ (x, −z)`, and let `u ∈ C²(Ω⁺) ∩ C(Ω ∩ {z ≥ 0})` be
harmonic in `Ω⁺ = Ω ∩ {z > 0}` with `u = 0` on `Ω ∩ {z = 0}`. Then the odd extension
`oddExtSnd u` is `C^∞` and harmonic on all of `Ω`. -/
theorem harmonic_oddExtSnd {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsymm : ∀ p ∈ Ω, reflectSnd p ∈ Ω)
    {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u (Ω ∩ upperHalfSpace E))
    (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0)
    (hcont : ContinuousOn u (Ω ∩ {p | 0 ≤ p.snd})) (hzero : ∀ p ∈ Ω, p.snd = 0 → u p = 0) :
    ContDiffOn ℝ ∞ (oddExtSnd u) Ω ∧ ∀ p ∈ Ω, Δ (oddExtSnd u) p = 0 := by
  have h (p) (hp : p ∈ Ω) : ContDiffAt ℝ 2 (oddExtSnd u) p ∧ Δ (oddExtSnd u) p = 0 := by
    by_cases hp0 : p.snd = 0
    · obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hp)
      have h := contDiffOn_oddExtSnd_ball hsymm hΩ hu hharm hcont hzero hp0 hr hB
      exact ⟨h.1.contDiffAt (ball_mem_nhds p hr), h.2 p (mem_ball_self hr)⟩
    · exact ⟨contDiffAt_oddExtSnd_of_snd_ne_zero hΩ hsymm hu hp hp0,
        laplacian_oddExtSnd_of_snd_ne_zero hsymm hharm hp hp0⟩
  exact ⟨contDiffOn_of_harmonic hΩ (fun p hp ↦ (h p hp).1.contDiffWithinAt) fun p hp ↦ (h p hp).2,
    fun p hp ↦ (h p hp).2⟩

/-- The gradient of a `C²` function is `C¹`. -/
private theorem contDiff_gradient {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) :=
  (toDual ℝ F).symm.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))

/-- `tr D(u ∇ψ − ψ ∇u) = u Δψ − ψ Δu` for `u`, `ψ` of class `C²`. -/
private theorem trace_fderiv_smul_gradient_sub {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {u ψ : F → ℝ} (hu : ContDiff ℝ 2 u)
    (hψ : ContDiff ℝ 2 ψ) (y : F) :
    LinearMap.trace ℝ F (fderiv ℝ (fun z ↦ u z • gradient ψ z - ψ z • gradient u z) y :
      F →ₗ[ℝ] F) = u y * Δ ψ y - ψ y * Δ u y := by
  have hd {f : F → ℝ} (hf : ContDiff ℝ 2 f) := (hf.differentiable two_ne_zero y).hasFDerivAt
  have hg {f : F → ℝ} (hf : ContDiff ℝ 2 f) := ((contDiff_gradient hf).differentiable one_ne_zero
    y).hasFDerivAt
  rw [(((hd hu).fun_smul (hg hψ)).fun_sub ((hd hψ).fun_smul (hg hu))).fderiv]
  have h (f : F → ℝ) (v : F) : fderiv ℝ f y v = ⟪gradient f y, v⟫ :=
    (toDual_symm_apply (𝕜 := ℝ)).symm
  have h' : fderiv ℝ u y (gradient ψ y) = fderiv ℝ ψ y (gradient u y) := by
    rw [h, h, real_inner_comm]
  simp [laplacian_eq_trace_fderiv_gradient, LinearMap.trace_smulRight, h']

/-- **Integration by parts on the half ball**: if `u ∈ C²(Ω⁺) ∩ C(Ω ∩ {z ≥ 0})` is harmonic in
`Ω⁺ = Ω ∩ {z > 0}` and vanishes on `Ω ∩ {z = 0}`, then `∫_{B ∩ {z > 0}} u Δφ = 0` for every
`C²` function `φ` supported in the ball `B = B(x₀, ρ)` (with `B̄ ⊆ Ω`) and vanishing on the
hyperplane. -/
theorem setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u (Ω ∩ upperHalfSpace E))
    (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0)
    (hcont : ContinuousOn u (Ω ∩ {p | 0 ≤ p.snd})) (hzero : ∀ p ∈ Ω, p.snd = 0 → u p = 0)
    {x₀ : 𝔼} {ρ : ℝ} (hρ : 0 < ρ) (hB : closedBall x₀ ρ ⊆ Ω) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφs : tsupport φ ⊆ ball x₀ ρ) (hφ0 : ∀ y : 𝔼, y.snd = 0 → φ y = 0) :
    ∫ y in ball x₀ ρ ∩ upperHalfSpace E, u y * Δ φ y = 0 := by
  -- a symmetric open set with the same upper part as `Ω`
  set O : Set 𝔼 := (Ω ∪ {p | p.snd < 0}) ∩ reflectSnd ⁻¹' (Ω ∪ {p | p.snd < 0})
  have hOo : IsOpen (Ω ∪ {p : 𝔼 | p.snd < 0}) := hΩ.union (isOpen_snd_lt 0)
  have hO : IsOpen O := hOo.inter (hOo.preimage reflectSnd.continuous)
  have hOΩ {p : 𝔼} (hp : p ∈ O) (h0 : 0 ≤ p.snd) : p ∈ Ω := hp.1.resolve_right (not_lt.2 h0)
  have hΩO {p : 𝔼} (hp : p ∈ Ω) (h0 : 0 ≤ p.snd) : p ∈ O := by
    refine ⟨.inl hp, ?_⟩
    rcases h0.eq_or_lt with h | h
    · exact .inl (by rwa [reflectSnd_eq_self h.symm])
    · exact .inr (by simpa using h)
  obtain ⟨hv, hvh⟩ := harmonic_oddExtSnd hO (fun p hp ↦ ⟨hp.2, by simpa using hp.1⟩)
    (hu.mono fun p hp ↦ ⟨hOΩ hp.1 (le_of_lt hp.2), hp.2⟩)
    (fun p hp ↦ hharm p ⟨hOΩ hp.1 (le_of_lt hp.2), hp.2⟩)
    (hcont.mono fun p hp ↦ ⟨hOΩ hp.1 hp.2, hp.2⟩) fun p hp h ↦ hzero p (hOΩ hp h.ge) h
  have hK : IsCompact (tsupport φ ∩ {p | 0 ≤ p.snd}) :=
    ((isCompact_closedBall x₀ ρ).of_isClosed_subset (isClosed_tsupport φ)
      (hφs.trans (subset_closure.trans (closure_ball x₀ hρ.ne').subset))).inter_right
        isClosed_nonneg_snd
  obtain ⟨V, W, hV, hW, hKW, hWO, hVW⟩ := exists_contDiff_eqOn_nhds_of_contDiffOn (n := 2) hK hO
    (fun p hp ↦ hΩO (hB (ball_subset_closedBall (hφs hp.1))) hp.2) (hv.of_le (by simp))
  have hVu {p : 𝔼} (hp : p ∈ tsupport φ) (h0 : 0 ≤ p.snd) : V p = u p := by
    rw [hVW (hKW ⟨hp, h0⟩), oddExtSnd_of_nonneg u h0]
  -- the divergence theorem on the half ball for the field `V ∇φ − φ ∇V`
  have hD : IsOpen (ball x₀ ρ ∩ upperHalfSpace E) := isOpen_ball.inter isOpen_upperHalfSpace
  have hconv : Convex ℝ (upperHalfSpace E) := convex_halfSpace_gt (WithLp.sndL 2 ℝ E ℝ).isLinear 0
  rw [← HasLipschitzBoundary.setIntegral_divergence_eq_zero volume
    (((convex_ball x₀ ρ).inter hconv).hasLipschitzBoundary_of_isOpen hD)
    (isBounded_ball.subset inter_subset_left)
    (V := fun y ↦ V y • gradient φ y - φ y • gradient V y)
    (((hV.of_le one_le_two).smul (contDiff_gradient hφ)).sub
      ((hφ.of_le one_le_two).smul (contDiff_gradient hV))) fun y hy ↦ ?_]
  · refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
    simp only [trace_fderiv_smul_gradient_sub hV hφ]
    by_cases hyφ : y ∈ tsupport φ
    · have hyK : y ∈ tsupport φ ∩ {p | 0 ≤ p.snd} := ⟨hyφ, show 0 ≤ y.snd from le_of_lt hy.2⟩
      rw [hVu hyφ hyK.2, (laplacian_congr_nhds (hVW.eventuallyEq_of_mem
        (hW.mem_nhds (hKW hyK)))).eq_of_nhds, hvh y (hWO (hKW hyK)), mul_zero, sub_zero]
    · simp [laplacian_eq_zero_of_notMem_tsupport hyφ, image_eq_zero_of_notMem_tsupport hyφ]
  · by_cases hyφ : y ∈ tsupport φ
    · have h0 : 0 ≤ y.snd := 
        (closure_mono inter_subset_right).trans closure_upperHalfSpace.subset hy.1
      have h0' : y.snd = 0 := h0.antisymm' (not_lt.1 fun h ↦ hy.2 (by
        rw [hD.interior_eq]; exact ⟨hφs hyφ, h⟩))
      simp [hVu hyφ h0, hzero y (hB (ball_subset_closedBall (hφs hyφ))) h0', hφ0 y h0']
    · simp [gradient_eq_zero_of_notMem_tsupport hyφ, image_eq_zero_of_notMem_tsupport hyφ]

/-- **Half-space Liouville theorem**: a bounded function `u ∈ C²({z > 0}) ∩ C({z ≥ 0})`,
harmonic in the half-space `{z > 0}` and vanishing on `{z = 0}`, vanishes identically on
`{z ≥ 0}` (odd reflection and Liouville's theorem). -/
theorem eq_zero_of_bounded_harmonic_upperHalfSpace {u : 𝔼 → ℝ}
    (hu : ContDiffOn ℝ 2 u (upperHalfSpace E)) (hharm : ∀ p ∈ upperHalfSpace E, Δ u p = 0)
    (hcont : ContinuousOn u {p | 0 ≤ p.snd}) (hzero : ∀ p : 𝔼, p.snd = 0 → u p = 0)
    {M : ℝ} (hM : ∀ p : 𝔼, 0 ≤ p.snd → |u p| ≤ M) :
    ∀ p : 𝔼, 0 ≤ p.snd → u p = 0 := by
  have h := harmonic_oddExtSnd (Ω := univ) isOpen_univ (fun _ _ ↦ mem_univ _)
    (by rw [univ_inter]; exact hu) (fun p hp ↦ hharm p hp.2) (by rw [univ_inter]; exact hcont)
    (fun p _ hp ↦ hzero p hp)
  have hsmooth : ContDiff ℝ 2 (oddExtSnd u) :=
    contDiffOn_univ.mp (h.1.of_le (WithTop.coe_le_coe.mpr le_top))
  have hconst :=
    apply_eq_apply_of_bounded hsmooth (fun p ↦ h.2 p (mem_univ p)) (abs_oddExtSnd_le hM)
  intro p hp
  have h1 : oddExtSnd u p = oddExtSnd u (reflectSnd p) := hconst p (reflectSnd p)
  rw [oddExtSnd_reflectSnd u (fun h0 ↦ hzero p h0)] at h1
  have h2 : oddExtSnd u p = 0 := by linarith
  rwa [oddExtSnd_of_nonneg u hp] at h2

end ReflectionPrinciple

end PDEResLib.Laplace

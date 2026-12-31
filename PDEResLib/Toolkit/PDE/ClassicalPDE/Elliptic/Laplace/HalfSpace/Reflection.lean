import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Weyl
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
* `harmonic_oddExtSnd` — **the reflection principle** (Schwarz; Evans, Problem 2.10): if
  `u ∈ C²(Ω⁺) ∩ C(Ω ∩ {z ≥ 0})` is harmonic in `Ω⁺` and vanishes on `Ω ∩ H`, then `oddExtSnd u` is
  `C^∞` and harmonic on all of `Ω`.
* `eq_zero_of_bounded_harmonic_upperHalfSpace` — **half-space Liouville theorem**: a bounded
  function harmonic in the half-space, continuous up to `H` and vanishing there, vanishes.

## Implementation notes

The reflection principle needs only continuity up to `H` (Evans, part (b)). Near a point of `H`
the odd extension is shown to be *weakly* harmonic, and Weyl's lemma
(`PDEResLib.Laplace.harmonic_of_weakly_harmonic_continuousOn`) concludes. Weak harmonicity reduces,
after reflecting the lower half ball, to `∫_{B⁺} u Δψ = 0` for `ψ = φ − φ ∘ reflectSnd`, which
vanishes on `H`. That identity is proved with the divergence theorem on the ball
(`HasCkBoundary.setIntegral_divergence_eq`) for the field `χ_δ(z) (u ∇ψ − ψ ∇u)`, `χ_δ` a smooth
one-sided cutoff, letting `δ ↓ 0`: the boundary layer `{δ ≤ z ≤ 2δ}` is controlled by the uniform
smallness of `u` near `H`, `|ψ| ≤ C z`, the interior gradient estimate `‖∇u‖ ≤ C ε / z` and
`∫_B χ_δ'(z) ≤ |∂B|`.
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
theorem inner_halfSpaceNormal (w : WithLp 2 (E × ℝ)) : ⟪halfSpaceNormal E, w⟫ = w.snd := by
  rw [WithLp.prod_inner_apply]
  simp [halfSpaceNormal]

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
  rw [hx0'] at h2
  exact lt_irrefl 0 h2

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

/-! ### Auxiliary calculus: a one-sided cutoff and the divergence of `u ∇ψ − ψ ∇u` -/

section Calculus

/-- The one-sided cutoff `χ_δ(t) = smoothTransition (t/δ − 1)`: smooth, nondecreasing, `0` for
`t ≤ δ`, `1` for `t ≥ 2δ`, with values in `[0, 1]`. -/
private def cutoff (δ t : ℝ) : ℝ := Real.smoothTransition (t / δ - 1)

/-- `cutoff δ` is of differentiability order `n`. -/
private theorem cutoff_contDiff (δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (cutoff δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)

/-- `cutoff δ t` is nonnegative. -/
private theorem cutoff_nonneg (δ t : ℝ) : 0 ≤ cutoff δ t := Real.smoothTransition.nonneg _

/-- `cutoff δ t` is bounded above by `1`. -/
private theorem cutoff_le_one (δ t : ℝ) : cutoff δ t ≤ 1 := Real.smoothTransition.le_one _

/-- If `0 < δ` and `t ≤ δ`, then `cutoff δ t` vanishes. -/
private theorem cutoff_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : cutoff δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_one hδ]
  exact ht

/-- If `0 < δ` and `2 * δ ≤ t`, then `cutoff δ t` equals one. -/
private theorem cutoff_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) : cutoff δ t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

/-- If `0 ≤ δ`, then the derivative of `cutoff δ` at `t` is nonnegative. -/
private theorem deriv_cutoff_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : 0 ≤ deriv (cutoff δ) t := by
  refine Monotone.deriv_nonneg fun a b hab ↦ Real.smoothTransition.monotone ?_
  have : a / δ ≤ b / δ := div_le_div_of_nonneg_right hab hδ
  linarith

/-- `χ_δ' = 0` on `(−∞, δ)`. -/
private theorem deriv_cutoff_eq_zero_of_lt {δ t : ℝ} (hδ : 0 < δ) (ht : t < δ) :
    deriv (cutoff δ) t = 0 := by
  have h : cutoff δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact cutoff_eq_zero hδ (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- `χ_δ' = 0` on `(2δ, ∞)`. -/
private theorem deriv_cutoff_eq_zero_of_gt {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ < t) :
    deriv (cutoff δ) t = 0 := by
  have h : cutoff δ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact cutoff_eq_one hδ (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "𝔼" => WithLp 2 (E × ℝ)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The vertical cutoff `p ↦ χ_δ(p.snd)` is smooth. -/
private theorem contDiff_cutoff_snd [NormedSpace ℝ E] (δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun p : WithLp 2 (E × ℝ) ↦ cutoff δ p.snd) :=
  (cutoff_contDiff δ).comp (WithLp.sndL 2 ℝ E ℝ).contDiff

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- `D(χ_δ ∘ snd)(y) w = χ_δ'(y.snd) w.snd`. -/
private theorem fderiv_cutoff_snd_apply [NormedSpace ℝ E] (δ : ℝ) (y w : WithLp 2 (E × ℝ)) :
    fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ cutoff δ p.snd) y w = deriv (cutoff δ) y.snd * w.snd := by
  have h : HasFDerivAt (fun p : WithLp 2 (E × ℝ) ↦ cutoff δ p.snd)
      (deriv (cutoff δ) y.snd • WithLp.sndL 2 ℝ E ℝ) y :=
    (((cutoff_contDiff δ (n := 1)).differentiable one_ne_zero y.snd).hasDerivAt).comp_hasFDerivAt
      y (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The gradient of a function `C²` at `y` is `C¹` at `y`. -/
private theorem contDiffAt_gradient {φ : 𝔼 → ℝ} {y : 𝔼} (hφ : ContDiffAt ℝ 2 φ y) :
    ContDiffAt ℝ 1 (gradient φ) y :=
  (toDual ℝ 𝔼).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (hφ.fderiv_right (m := 1) (by norm_num))

/-- The gradient of a function `C²` on an open set is `C¹` there. -/
private theorem contDiffOn_gradient {φ : 𝔼 → ℝ} {O : Set 𝔼} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ 2 φ O) : ContDiffOn ℝ 1 (gradient φ) O :=
  (toDual ℝ 𝔼).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hO (by norm_num))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `tr D(c • W) = Dc(W) + c tr DW`. -/
private theorem trace_fderiv_smul [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {c : WithLp 2 (E × ℝ) → ℝ}
    {W : WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ)} {y : WithLp 2 (E × ℝ)}
    (hc : DifferentiableAt ℝ c y) (hW : DifferentiableAt ℝ W y) :
    LinearMap.trace ℝ 𝔼 (fderiv ℝ (fun z ↦ c z • W z) y : 𝔼 →ₗ[ℝ] 𝔼) =
      fderiv ℝ c y (W y) + c y * LinearMap.trace ℝ 𝔼 (fderiv ℝ W y : 𝔼 →ₗ[ℝ] 𝔼) := by
  rw [fderiv_fun_smul hc hW, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul, add_comm]
  congr 1
  exact LinearMap.trace_smulRight _ _

/-- `tr D(u ∇ψ − ψ ∇u) = u Δψ − ψ Δu` where `u`, `ψ` are `C²`. -/
private theorem trace_fderiv_smul_gradient_sub {u ψ : WithLp 2 (E × ℝ) → ℝ}
    {y : WithLp 2 (E × ℝ)} (hu : ContDiffAt ℝ 2 u y) (hψ : ContDiffAt ℝ 2 ψ y) :
    LinearMap.trace ℝ 𝔼 (fderiv ℝ (fun z ↦ u z • gradient ψ z - ψ z • gradient u z) y :
      𝔼 →ₗ[ℝ] 𝔼) = u y * Δ ψ y - ψ y * Δ u y := by
  have hud := hu.differentiableAt (by norm_num)
  have hψd := hψ.differentiableAt (by norm_num)
  have hgψ := (contDiffAt_gradient hψ).differentiableAt one_ne_zero
  have hgu := (contDiffAt_gradient hu).differentiableAt one_ne_zero
  have key : fderiv ℝ u y (gradient ψ y) = fderiv ℝ ψ y (gradient u y) := by
    rw [← toDual_symm_apply (𝕜 := ℝ) (y := fderiv ℝ u y),
      ← toDual_symm_apply (𝕜 := ℝ) (y := fderiv ℝ ψ y)]
    exact real_inner_comm _ _
  have h1 : DifferentiableAt ℝ (fun z ↦ u z • gradient ψ z) y := hud.smul hgψ
  have h2 : DifferentiableAt ℝ (fun z ↦ ψ z • gradient u z) y := hψd.smul hgu
  rw [fderiv_fun_sub h1 h2, ContinuousLinearMap.toLinearMap_sub, map_sub,
    trace_fderiv_smul hud hgψ, trace_fderiv_smul hψd hgu,
    ← laplacian_eq_trace_fderiv_gradient, ← laplacian_eq_trace_fderiv_gradient, key]
  ring

end Calculus

/-! ### Integration by parts against test functions vanishing on the hyperplane -/

section IntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "𝔼" => WithLp 2 (E × ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Uniform smallness near the hyperplane**: if `u` is continuous on `K ∩ {z ≥ 0}` (`K`
compact) and vanishes on `K ∩ {z = 0}`, then for every `ε > 0` there is `δ > 0` with `|u| ≤ ε` on
`K ∩ {0 ≤ z ≤ δ}`. -/
private theorem exists_layer_bound {K : Set 𝔼} (hK : IsCompact K) {u : 𝔼 → ℝ}
    (hcont : ContinuousOn u (K ∩ {p | 0 ≤ p.snd})) (hzero : ∀ p ∈ K, p.snd = 0 → u p = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ p ∈ K, 0 ≤ p.snd → p.snd ≤ δ → |u p| ≤ ε := by
  set K' := K ∩ {p : 𝔼 | 0 ≤ p.snd} with hK'
  have hK'c : IsCompact K' := hK.inter_right isClosed_nonneg_snd
  set C := K' ∩ u ⁻¹' {y : ℝ | ε ≤ |y|} with hC
  have hCc : IsClosed C :=
    hcont.preimage_isClosed_of_isClosed hK'c.isClosed (isClosed_le continuous_const continuous_abs)
  have hCcomp : IsCompact C := hK'c.of_isClosed_subset hCc inter_subset_left
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · refine ⟨1, one_pos, fun p hp hp0 _ ↦ ?_⟩
    by_contra hlt
    have hpC : p ∈ C := ⟨⟨hp, hp0⟩, le_of_lt (not_le.mp hlt)⟩
    rw [hCe] at hpC
    exact hpC
  · obtain ⟨z, hzC, hzmin⟩ := hCcomp.exists_isMinOn hCne continuous_snd'.continuousOn
    have hz0' : (0 : ℝ) ≤ z.snd := hzC.1.2
    have hz0 : 0 < z.snd := by
      rcases lt_or_eq_of_le hz0' with h | h
      · exact h
      · exfalso
        have h2 : ε ≤ |u z| := hzC.2
        rw [hzero z hzC.1.1 h.symm, abs_zero] at h2
        exact absurd h2 (not_le.mpr hε)
    refine ⟨z.snd / 2, by positivity, fun p hp hp0 hpδ ↦ ?_⟩
    by_contra hlt
    have := hzmin (show p ∈ C from ⟨⟨hp, hp0⟩, le_of_lt (not_le.mp hlt)⟩)
    simp only [mem_ofPred_eq] at this
    linarith

/-- The "boundary layer" bound `∫_{B(x₀,r)} χ_δ'(y.snd) dy ≤ |∂B(x₀,r)|`, from the divergence
theorem applied to `y ↦ χ_δ(y.snd)` in the direction `(0, 1)`. -/
private theorem integral_deriv_cutoff_le (x₀ : 𝔼) {r : ℝ} (hr : 0 < r) (δ : ℝ) :
    ∫ y in ball x₀ r, deriv (cutoff δ) y.snd ≤ (boundaryMeasure (ball x₀ r)).real univ := by
  have h := (hasCkBoundary_ball x₀ r 1).setIntegral_fderiv_apply_eq isBounded_ball isOpen_univ
    (subset_univ _) (contDiff_cutoff_snd δ).contDiffOn (halfSpaceNormal E)
  simp only [fderiv_cutoff_snd_apply, halfSpaceNormal_snd, mul_one] at h
  rw [h]
  have : IsFiniteMeasure (boundaryMeasure (ball x₀ r)) := by
    rw [boundaryMeasure_ball x₀ hr.ne']
    exact isFiniteMeasure_restrict_sphere x₀ hr
  have hb : ∀ y : 𝔼,
      ‖⟪halfSpaceNormal E, outwardNormal (ball x₀ r) y⟫ • cutoff δ y.snd‖ ≤ 1 := by
    intro y
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg δ _)]
    have h2 : |⟪halfSpaceNormal E, outwardNormal (ball x₀ r) y⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (halfSpaceNormal E) (outwardNormal (ball x₀ r) y)
      rw [norm_halfSpaceNormal, one_mul] at this
      exact this.trans (norm_outwardNormal_le_one y)
    calc |⟪halfSpaceNormal E, outwardNormal (ball x₀ r) y⟫| * cutoff δ y.snd ≤ 1 * 1 :=
          mul_le_mul h2 (cutoff_le_one δ _) (cutoff_nonneg δ _) zero_le_one
      _ = 1 := one_mul 1
  have h3 := norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
    (μ := boundaryMeasure (ball x₀ r))
  rw [one_mul] at h3
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

omit [MeasurableSpace E] [BorelSpace E] in
/-- The divergence of `F` on `B`: the main term and the term with the derivative of the cut-off
(step in the proof of `setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero`). -/
private theorem setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hdivpt {Ω : Set 𝔼} {u : 𝔼 → ℝ}
    (x₀ : 𝔼) (ρ : ℝ) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 2 φ) {S : Set 𝔼} (hS_def : S = upperHalfSpace E)
    (hu : ContDiffOn ℝ 2 u (Ω ∩ upperHalfSpace E)) (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0)
    {B : Set 𝔼} (hB_def : B = ball x₀ ρ) (hOS : IsOpen (Ω ∩ S)) (hBΩ : B ⊆ Ω) (ρ₂ δ₀ : ℝ) {δ : ℝ}
    (hδ_def : δ = min (δ₀ / 3) ((ρ₂ - ρ) / 2)) (hδ : 0 < δ) {c : 𝔼 → ℝ}
    (hc_def : c = fun y ↦ cutoff δ y.snd) {W : 𝔼 → 𝔼}
    (hW_def : W = fun y ↦ u y • gradient φ y - φ y • gradient u y) {F : 𝔼 → 𝔼}
    (hF_def : F = fun y ↦ c y • W y) (hWc1 : ContDiffOn ℝ 1 W (Ω ∩ S)) (hcc : ContDiff ℝ 1 c) :
    ∀ y ∈ B, LinearMap.trace ℝ 𝔼 (fderiv ℝ F y : 𝔼 →ₗ[ℝ] 𝔼) = c y * (u y * Δ φ y) + deriv (cutoff δ)
    y.snd * (W y).snd := by
  subst hF_def hW_def hc_def hδ_def hB_def hS_def
  set S : Set 𝔼 := upperHalfSpace E with hS_def
  set B : Set 𝔼 := ball x₀ ρ with hB_def
  set δ : ℝ := min (δ₀ / 3) ((ρ₂ - ρ) / 2) with hδ_def
  set c : 𝔼 → ℝ := fun y ↦ cutoff δ y.snd with hc_def
  set W : 𝔼 → 𝔼 := fun y ↦ u y • gradient φ y - φ y • gradient u y with hW_def
  set F : 𝔼 → 𝔼 := fun y ↦ c y • W y with hF_def
  intro y hy
  by_cases hy0 : 0 < y.snd
  · have hyO : y ∈ Ω ∩ S := ⟨hBΩ hy, hy0⟩
    have hcd : DifferentiableAt ℝ c y := hcc.differentiable one_ne_zero y
    have hWd : DifferentiableAt ℝ W y :=
      (hWc1.contDiffAt (hOS.mem_nhds hyO)).differentiableAt one_ne_zero
    rw [hF_def, trace_fderiv_smul hcd hWd]
    have h1 : fderiv ℝ c y (W y) = deriv (cutoff δ) y.snd * (W y).snd :=
      fderiv_cutoff_snd_apply δ y (W y)
    rw [h1, hW_def, trace_fderiv_smul_gradient_sub (hu.contDiffAt (hOS.mem_nhds hyO))
      hφ.contDiffAt, hharm y hyO, mul_zero, sub_zero, add_comm]
  · have hF0 : F =ᶠ[𝓝 y] fun _ ↦ (0 : 𝔼) := by
      filter_upwards [(isOpen_snd_lt δ).mem_nhds (show y.snd < δ by linarith)] with z hz
      change cutoff δ z.snd • W z = 0
      rw [cutoff_eq_zero hδ (le_of_lt hz), zero_smul]
    rw [hF0.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.toLinearMap_zero, map_zero]
    have hcy : c y = 0 := cutoff_eq_zero hδ (by linarith)
    have hdy : deriv (cutoff δ) y.snd = 0 := deriv_cutoff_eq_zero_of_lt hδ (by linarith)
    rw [hcy, hdy, zero_mul, zero_mul, add_zero]

/-- Bound of `W` in the layer `δ ≤ y.snd ≤ 2 * δ` (step in the proof of
`setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero`). -/
private theorem setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hW {Ω : Set 𝔼} {u : 𝔼 → ℝ} (x₀ : 𝔼)
    {ρ : ℝ} {φ : 𝔼 → ℝ} {S : Set 𝔼} (hS_def : S = upperHalfSpace E)
    (hu : ContDiffOn ℝ 2 u (Ω ∩ upperHalfSpace E)) (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0)
    {B : Set 𝔼} (hB_def : B = ball x₀ ρ) {N : ℝ} (hN_def : N = (finrank ℝ 𝔼 : ℝ))
    (hOS : IsOpen (Ω ∩ S)) {ρ₂ : ℝ} {K : Set 𝔼} (hK_def : K = closedBall x₀ ρ₂) (hB₂ : K ⊆ Ω)
    (hBK : B ⊆ K) {Cφ : ℝ} (hCφ0 : 0 ≤ Cφ) (hφbound : ∀ y : 𝔼, |φ y| ≤ Cφ * |y.snd|)
    (hgradφ : ∀ z, ‖gradient φ z‖ ≤ Cφ) {ε : ℝ} (hε : ε > 0) {δ₀ : ℝ}
    (hlayer : ∀ p ∈ K, 0 ≤ p.snd → p.snd ≤ δ₀ → |u p| ≤ ε) {δ : ℝ}
    (hδ_def : δ = min (δ₀ / 3) ((ρ₂ - ρ) / 2)) (hδ : 0 < δ) (hδ1 : 3 * δ ≤ δ₀)
    (hδ2 : 2 * δ ≤ ρ₂ - ρ) {W : 𝔼 → 𝔼}
    (hW_def : W = fun y ↦ u y • gradient φ y - φ y • gradient u y) {Kw : ℝ}
    (hKw_def : Kw = ε * Cφ * (1 + 2 * N)) : ∀ y ∈ B, δ ≤ y.snd → y.snd ≤ 2 * δ → ‖W y‖ ≤ Kw := by
  subst hKw_def hW_def hδ_def hK_def hN_def hB_def hS_def
  set S : Set 𝔼 := upperHalfSpace E with hS_def
  set B : Set 𝔼 := ball x₀ ρ with hB_def
  set N : ℝ := (finrank ℝ 𝔼 : ℝ) with hN_def
  set K : Set 𝔼 := closedBall x₀ ρ₂ with hK_def
  set δ : ℝ := min (δ₀ / 3) ((ρ₂ - ρ) / 2) with hδ_def
  set W : 𝔼 → 𝔼 := fun y ↦ u y • gradient φ y - φ y • gradient u y with hW_def
  set Kw : ℝ := ε * Cφ * (1 + 2 * N) with hKw_def
  intro y hy hyδ hy2δ
  have hyK : y ∈ K := hBK hy
  have hypos : 0 < y.snd := lt_of_lt_of_le hδ hyδ
  set r := y.snd / 2 with hr_def
  have hr : 0 < r := by positivity
  have hyx : dist y x₀ < ρ := mem_ball.mp hy
  have hzsnd : ∀ z ∈ closedBall y r, |z.snd - y.snd| ≤ r := fun z hz ↦ by
    have := WithLp.norm_snd_le (x := z - y)
    rw [WithLp.sub_snd, Real.norm_eq_abs, ← dist_eq_norm] at this
    exact this.trans (mem_closedBall.mp hz)
  have hzK : ∀ z ∈ closedBall y r, z ∈ K := fun z hz ↦ by
    rw [mem_closedBall]
    calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle _ _ _
      _ ≤ r + ρ := by linarith [mem_closedBall.mp hz]
      _ ≤ ρ₂ := by linarith
  have hsub : closedBall y r ⊆ Ω ∩ S := fun z hz ↦
    ⟨hB₂ (hzK z hz), by change 0 < z.snd; linarith [abs_le.mp (hzsnd z hz)]⟩
  have huz : ∀ z ∈ closedBall y r, |u z| ≤ ε := fun z hz ↦
    hlayer z (hzK z hz) (le_of_lt (hsub hz).2) (by linarith [abs_le.mp (hzsnd z hz)])
  have hgrad : ‖gradient u y‖ ≤ (N / r) * ε := norm_gradient_le_sup hOS hr hsub hu hharm huz
  have huy : |u y| ≤ ε := hlayer y hyK hypos.le (by linarith)
  have hφy : |φ y| ≤ Cφ * y.snd := by
    have := hφbound y
    rwa [abs_of_pos hypos] at this
  calc ‖W y‖ = ‖u y • gradient φ y - φ y • gradient u y‖ := rfl
    _ ≤ ‖u y • gradient φ y‖ + ‖φ y • gradient u y‖ := norm_sub_le _ _
    _ = |u y| * ‖gradient φ y‖ + |φ y| * ‖gradient u y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ε * Cφ + (Cφ * y.snd) * ((N / r) * ε) :=
      add_le_add (mul_le_mul huy (hgradφ y) (norm_nonneg _) hε.le)
        (mul_le_mul hφy hgrad (norm_nonneg _) (by positivity))
    _ = Kw := by
      rw [hKw_def, hr_def]
      field_simp

/-- The integral with the derivative of the cut-off is at most `Kw * σ` (step in the proof of
`setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero`). -/
private theorem setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hterm2 (u : 𝔼 → ℝ) (x₀ : 𝔼) {ρ : ℝ}
    (hρ : 0 < ρ) (φ : 𝔼 → ℝ) {B : Set 𝔼} (hB_def : B = ball x₀ ρ) {N : ℝ}
    (hN_def : N = (finrank ℝ 𝔼 : ℝ)) (ρ₂ Cφ : ℝ) {σ : ℝ}
    (hσ_def : σ = (boundaryMeasure B).real univ) (ε δ₀ : ℝ) {δ : ℝ}
    (hδ_def : δ = min (δ₀ / 3) ((ρ₂ - ρ) / 2)) (hδ : 0 < δ) {W : 𝔼 → 𝔼}
    (hW_def : W = fun y ↦ u y • gradient φ y - φ y • gradient u y) {Kw : ℝ}
    (hKw_def : Kw = ε * Cφ * (1 + 2 * N)) (hKw0 : 0 ≤ Kw)
    (hW : ∀ y ∈ B, δ ≤ y.snd → y.snd ≤ 2 * δ → ‖W y‖ ≤ Kw) :
    |∫ y in B, deriv (cutoff δ) y.snd * (W y).snd| ≤ Kw * σ := by
  subst hKw_def hW_def hδ_def hσ_def hN_def hB_def
  set B : Set 𝔼 := ball x₀ ρ with hB_def
  set N : ℝ := (finrank ℝ 𝔼 : ℝ) with hN_def
  set σ : ℝ := (boundaryMeasure B).real univ with hσ_def
  set δ : ℝ := min (δ₀ / 3) ((ρ₂ - ρ) / 2) with hδ_def
  set W : 𝔼 → 𝔼 := fun y ↦ u y • gradient φ y - φ y • gradient u y with hW_def
  set Kw : ℝ := ε * Cφ * (1 + 2 * N) with hKw_def
  have hderc : Continuous (fun y : 𝔼 ↦ deriv (cutoff δ) y.snd * Kw) :=
    (((cutoff_contDiff δ (n := 2)).continuous_deriv (by norm_num)).comp
      continuous_snd').mul continuous_const
  have hgint : Integrable (fun y : 𝔼 ↦ deriv (cutoff δ) y.snd * Kw) (volume.restrict B) :=
    integrableOn_ball_of_continuousOn hderc.continuousOn
  have hpt : ∀ y ∈ B,
      ‖deriv (cutoff δ) y.snd * (W y).snd‖ ≤ deriv (cutoff δ) y.snd * Kw := by
    intro y hy
    by_cases h1 : δ ≤ y.snd
    · by_cases h2 : y.snd ≤ 2 * δ
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (deriv_cutoff_nonneg hδ.le _)]
        refine mul_le_mul_of_nonneg_left ?_ (deriv_cutoff_nonneg hδ.le _)
        exact (Real.norm_eq_abs _ ▸ WithLp.norm_snd_le (x := W y)).trans (hW y hy h1 h2)
      · rw [deriv_cutoff_eq_zero_of_gt hδ (not_le.mp h2), zero_mul, zero_mul, norm_zero]
    · rw [deriv_cutoff_eq_zero_of_lt hδ (not_le.mp h1), zero_mul, zero_mul, norm_zero]
  have h := norm_integral_le_of_norm_le hgint
    (ae_restrict_of_forall_mem isOpen_ball.measurableSet hpt)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [integral_mul_const, mul_comm Kw σ]
  exact mul_le_mul_of_nonneg_right (integral_deriv_cutoff_le x₀ hρ δ) hKw0

/-- The cut-off integral `c * u * Δ φ` is within `ε * C₂` of the full integral `I` (step in the
proof of `setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero`). -/
private theorem setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hterm1 {u : 𝔼 → ℝ} (x₀ : 𝔼) (ρ : ℝ)
    {φ : 𝔼 → ℝ} {S : Set 𝔼} (hS_def : S = upperHalfSpace E) {B : Set 𝔼} (hB_def : B = ball x₀ ρ)
    (ρ₂ : ℝ) {K : Set 𝔼} (hK_def : K = closedBall x₀ ρ₂) (hBK : B ⊆ K) (hΔφc : Continuous (Δ φ))
    (hKS : IsCompact (K ∩ {p : 𝔼 | 0 ≤ p.snd})) (hBSK : B ∩ S ⊆ K ∩ {p : 𝔼 | 0 ≤ p.snd})
    (hIint : IntegrableOn (fun y ↦ u y * Δ φ y) (B ∩ S)) {I : ℝ}
    (hI_def : I = ∫ y in B ∩ S, u y * Δ φ y) {C₂ : ℝ} (hC₂_def : C₂ = ∫ y in B ∩ S, |Δ φ y|) {ε : ℝ}
    (hε : ε > 0) {δ₀ : ℝ} (hlayer : ∀ p ∈ K, 0 ≤ p.snd → p.snd ≤ δ₀ → |u p| ≤ ε) {δ : ℝ}
    (hδ_def : δ = min (δ₀ / 3) ((ρ₂ - ρ) / 2)) (hδ : 0 < δ) (hδ1 : 3 * δ ≤ δ₀) {c : 𝔼 → ℝ}
    (hc_def : c = fun y ↦ cutoff δ y.snd) (hint1 : IntegrableOn (fun y ↦ c y * (u y * Δ φ y)) B) :
    |I - ∫ y in B, c y * (u y * Δ φ y)| ≤ ε * C₂ := by
  subst hc_def hδ_def hC₂_def hI_def hK_def hB_def hS_def
  set S : Set 𝔼 := upperHalfSpace E with hS_def
  set B : Set 𝔼 := ball x₀ ρ with hB_def
  set K : Set 𝔼 := closedBall x₀ ρ₂ with hK_def
  set I : ℝ := ∫ y in B ∩ S, u y * Δ φ y with hI_def
  set C₂ : ℝ := ∫ y in B ∩ S, |Δ φ y| with hC₂_def
  set δ : ℝ := min (δ₀ / 3) ((ρ₂ - ρ) / 2) with hδ_def
  set c : 𝔼 → ℝ := fun y ↦ cutoff δ y.snd with hc_def
  have hres : ∫ y in B, c y * (u y * Δ φ y) = ∫ y in B ∩ S, c y * (u y * Δ φ y) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet
      inter_subset_left fun y hy ↦ ?_
    have hyS : ¬ 0 < y.snd := fun h ↦ hy.2 ⟨hy.1, h⟩
    change cutoff δ y.snd * (u y * Δ φ y) = 0
    rw [cutoff_eq_zero hδ (by linarith [not_lt.mp hyS]), zero_mul]
  rw [hres, hI_def, ← integral_sub hIint (hint1.mono_set inter_subset_left)]
  have hgint : Integrable (fun y : 𝔼 ↦ ε * |Δ φ y|) (volume.restrict (B ∩ S)) :=
    ((hΔφc.abs.continuousOn.integrableOn_compact hKS).mono_set hBSK).const_mul ε
  have hpt : ∀ y ∈ B ∩ S, ‖u y * Δ φ y - c y * (u y * Δ φ y)‖ ≤ ε * |Δ φ y| := by
    intro y hy
    have hypos : 0 < y.snd := hy.2
    by_cases h2 : 2 * δ ≤ y.snd
    · have hcy : c y = 1 := cutoff_eq_one hδ h2
      rw [hcy, one_mul, sub_self, norm_zero]
      positivity
    · have huy : |u y| ≤ ε := hlayer y (hBK hy.1) hypos.le (by linarith [not_le.mp h2])
      have hc01 : |1 - c y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [cutoff_nonneg δ y.snd, cutoff_le_one δ y.snd]
      calc ‖u y * Δ φ y - c y * (u y * Δ φ y)‖ = |1 - c y| * |u y| * |Δ φ y| := by
            rw [Real.norm_eq_abs, ← abs_mul, ← abs_mul]
            congr 1
            ring
        _ ≤ 1 * ε * |Δ φ y| := by gcongr
        _ = ε * |Δ φ y| := by ring
  have h := norm_integral_le_of_norm_le hgint
    (ae_restrict_of_forall_mem (isOpen_ball.inter isOpen_upperHalfSpace).measurableSet hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact h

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
  set S : Set 𝔼 := upperHalfSpace E with hS_def
  set B : Set 𝔼 := ball x₀ ρ with hB_def
  set N : ℝ := (finrank ℝ 𝔼 : ℝ) with hN_def
  have hOS : IsOpen (Ω ∩ S) := hΩ.inter isOpen_upperHalfSpace
  have hBΩ : B ⊆ Ω := ball_subset_closedBall.trans hB
  obtain ⟨ρ₂, hρρ₂, hB₂⟩ := exists_closedBall_subset hΩ hρ.le hB
  set K : Set 𝔼 := closedBall x₀ ρ₂ with hK_def
  have hKc : IsCompact K := isCompact_closedBall x₀ ρ₂
  have hBK : B ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall hρρ₂.le)
  -- bounds for the test function
  have hφcs : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall x₀ ρ) fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (ball_subset_closedBall (hφs h))
  obtain ⟨Cφ, hCφ⟩ :=
    (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hφcs.fderiv (𝕜 := ℝ))
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφbound : ∀ y : 𝔼, |φ y| ≤ Cφ * |y.snd| := by
    intro y
    have h0 : φ (y - y.snd • halfSpaceNormal E) = 0 := by
      apply hφ0
      rw [WithLp.sub_snd, WithLp.smul_snd, halfSpaceNormal_snd, smul_eq_mul, mul_one, sub_self]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hφdiff z)
      (fun z _ ↦ hCφ z) convex_univ (mem_univ (y - y.snd • halfSpaceNormal E)) (mem_univ y)
    rw [h0, sub_zero, sub_sub_cancel, norm_smul, norm_halfSpaceNormal, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    exact h
  have hgradφ : ∀ z, ‖gradient φ z‖ ≤ Cφ := fun z ↦ by
    rw [norm_gradient_eq_norm_fderiv]; exact hCφ z
  have hΔφc : Continuous (Δ φ) := hφ.continuous_laplacian
  -- the integrand `u Δφ` is integrable on `B ∩ S`
  have hKS : IsCompact (K ∩ {p : 𝔼 | 0 ≤ p.snd}) := hKc.inter_right isClosed_nonneg_snd
  have huK : ContinuousOn u (K ∩ {p : 𝔼 | 0 ≤ p.snd}) :=
    hcont.mono (inter_subset_inter_left _ hB₂)
  have hBSK : B ∩ S ⊆ K ∩ {p : 𝔼 | 0 ≤ p.snd} :=
    inter_subset_inter hBK fun p hp ↦ show (0 : ℝ) ≤ p.snd from le_of_lt hp
  have hIint : IntegrableOn (fun y ↦ u y * Δ φ y) (B ∩ S) :=
    ((huK.mul hΔφc.continuousOn).integrableOn_compact hKS).mono_set hBSK
  set I := ∫ y in B ∩ S, u y * Δ φ y with hI_def
  set C₂ := ∫ y in B ∩ S, |Δ φ y| with hC₂_def
  set σ := (boundaryMeasure B).real univ with hσ_def
  set C₁ := C₂ + Cφ * (1 + 2 * N) * σ with hC₁_def
  have hC₂0 : 0 ≤ C₂ := integral_nonneg fun y ↦ abs_nonneg _
  have hσ0 : 0 ≤ σ := measureReal_nonneg
  have hC₁0 : 0 ≤ C₁ := by positivity
  have htr : Continuous fun A : 𝔼 →L[ℝ] 𝔼 ↦ LinearMap.trace ℝ 𝔼 (A : 𝔼 →ₗ[ℝ] 𝔼) :=
    (LinearMap.trace ℝ 𝔼 ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  -- the key estimate: `|I| ≤ ε C₁` for every `ε > 0`
  have hI : ∀ ε > 0, |I| ≤ ε * C₁ := by
    intro ε hε
    obtain ⟨δ₀, hδ₀, hlayer⟩ := exists_layer_bound hKc huK
      (fun p hp h0 ↦ hzero p (hB₂ hp) h0) hε
    set δ := min (δ₀ / 3) ((ρ₂ - ρ) / 2) with hδ_def
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ1 : 3 * δ ≤ δ₀ := by
      have := min_le_left (δ₀ / 3) ((ρ₂ - ρ) / 2); linarith
    have hδ2 : 2 * δ ≤ ρ₂ - ρ := by
      have := min_le_right (δ₀ / 3) ((ρ₂ - ρ) / 2); linarith
    -- the cutoff field
    set c : 𝔼 → ℝ := fun y ↦ cutoff δ y.snd with hc_def
    set W : 𝔼 → 𝔼 := fun y ↦ u y • gradient φ y - φ y • gradient u y with hW_def
    set F : 𝔼 → 𝔼 := fun y ↦ c y • W y with hF_def
    set O : Set 𝔼 := {y | y.snd < δ} ∪ (Ω ∩ S) with hO_def
    have hO : IsOpen O := (isOpen_snd_lt δ).union hOS
    have hBO : closedBall x₀ ρ ⊆ O := by
      intro y hy
      by_cases h : y.snd < δ
      · exact Or.inl h
      · exact Or.inr ⟨hB hy, by change 0 < y.snd; linarith [not_lt.mp h]⟩
    have hWc1 : ContDiffOn ℝ 1 W (Ω ∩ S) :=
      ((hu.of_le one_le_two).smul
        ((contDiffOn_gradient isOpen_univ hφ.contDiffOn).mono (subset_univ _))).sub
        (((hφ.of_le one_le_two).contDiffOn.mono (subset_univ _)).smul (contDiffOn_gradient hOS hu))
    have hcc : ContDiff ℝ 1 c := contDiff_cutoff_snd δ
    have hF : ContDiffOn ℝ 1 F O := by
      refine contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_
      rcases hy with hy | hy
      · refine ⟨{y : 𝔼 | y.snd < δ}, isOpen_snd_lt δ, hy, ?_⟩
        refine (contDiffOn_const (c := (0 : 𝔼))).congr fun z hz ↦ ?_
        change cutoff δ z.snd • W z = 0
        have hcut : cutoff δ z.snd = 0 := cutoff_eq_zero hδ (show z.snd ≤ δ from le_of_lt hz.2)
        rw [hcut, zero_smul]
      · exact ⟨Ω ∩ S, hOS, hy,
          ((hcc.contDiffOn.mono (subset_univ _)).smul hWc1).mono inter_subset_right⟩
    -- the divergence theorem, with vanishing boundary term
    have hdiv := (hasCkBoundary_ball x₀ ρ 1).setIntegral_divergence_eq isBounded_ball hO
      (by rw [closure_ball x₀ hρ.ne']; exact hBO) hF
    have hbdry : ∫ y, ⟪F y, outwardNormal B y⟫ ∂boundaryMeasure B = 0 := by
      rw [boundaryMeasure_ball x₀ hρ.ne']
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hy' : y ∉ tsupport φ := fun h ↦ by
        have := hφs h
        rw [mem_ball] at this
        rw [mem_sphere] at hy
        linarith
      have hWy : W y = 0 := by
        change u y • gradient φ y - φ y • gradient u y = 0
        have hg : gradient φ y = 0 := by
          rw [gradient, (notMem_tsupport_iff_eventuallyEq.mp hy').fderiv_eq]
          simp
        rw [image_eq_zero_of_notMem_tsupport hy', hg, smul_zero, zero_smul, sub_zero]
      change ⟪c y • W y, _⟫ = 0
      rw [hWy, smul_zero, inner_zero_left]
    rw [hbdry] at hdiv
    -- pointwise divergence on the ball
    have hdivpt : ∀ y ∈ B, LinearMap.trace ℝ 𝔼 (fderiv ℝ F y : 𝔼 →ₗ[ℝ] 𝔼) = c y * (u y * Δ φ y) +
        deriv (cutoff δ) y.snd * (W y).snd :=
        setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hdivpt x₀ ρ hφ rfl hu hharm rfl hOS hBΩ ρ₂
        δ₀ rfl hδ rfl hW_def hF_def hWc1 hcc
    -- integrability of the two terms on the ball
    have hterm1c : ContinuousOn (fun y ↦ c y * (u y * Δ φ y)) (closedBall x₀ ρ) := by
      intro y hy
      apply ContinuousAt.continuousWithinAt
      by_cases hy0 : 0 < y.snd
      · have hyO : y ∈ Ω ∩ S := ⟨hB hy, hy0⟩
        exact hcc.continuous.continuousAt.mul
          ((hu.continuousOn.continuousAt (hOS.mem_nhds hyO)).mul hΔφc.continuousAt)
      · have h0 : (fun y ↦ c y * (u y * Δ φ y)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_snd_lt δ).mem_nhds
            (show y.snd < δ by linarith [not_lt.mp hy0])] with z hz
          change cutoff δ z.snd * (u z * Δ φ z) = 0
          rw [cutoff_eq_zero hδ (le_of_lt hz), zero_mul]
        exact continuousAt_const.congr h0.symm
    have hint1 : IntegrableOn (fun y ↦ c y * (u y * Δ φ y)) B :=
      integrableOn_ball_of_continuousOn hterm1c
    have hintdiv : IntegrableOn (fun y ↦ LinearMap.trace ℝ 𝔼 (fderiv ℝ F y : 𝔼 →ₗ[ℝ] 𝔼)) B :=
      integrableOn_ball_of_continuousOn
        ((htr.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen hO le_rfl)).mono hBO)
    have hint2 : IntegrableOn (fun y ↦ deriv (cutoff δ) y.snd * (W y).snd) B := by
      refine (hintdiv.sub hint1).congr_fun (fun y hy ↦ ?_) isOpen_ball.measurableSet
      simp only [Pi.sub_apply]
      rw [hdivpt y hy]
      ring
    have hsplit : (∫ y in B, c y * (u y * Δ φ y))
        + ∫ y in B, deriv (cutoff δ) y.snd * (W y).snd = 0 := by
      rw [← integral_add hint1 hint2, ← hdiv]
      exact (setIntegral_congr_fun isOpen_ball.measurableSet hdivpt).symm
    -- the boundary-layer bound on `W`
    set Kw : ℝ := ε * Cφ * (1 + 2 * N) with hKw_def
    have hKw0 : 0 ≤ Kw := by positivity
    have hW : ∀ y ∈ B, δ ≤ y.snd → y.snd ≤ 2 * δ → ‖W y‖ ≤ Kw :=
        setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hW x₀ rfl hu hharm rfl rfl hOS rfl hB₂ hBK
        hCφ0 hφbound hgradφ hε hlayer rfl hδ hδ1 hδ2 rfl hKw_def
    -- bound on the second term
    have hterm2 : |∫ y in B, deriv (cutoff δ) y.snd * (W y).snd| ≤ Kw * σ :=
        setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hterm2 u x₀ hρ φ rfl rfl ρ₂ Cφ rfl ε δ₀ rfl
        hδ rfl rfl hKw0 hW
    -- the first term approximates `I`
    have hterm1 : |I - ∫ y in B, c y * (u y * Δ φ y)| ≤ ε * C₂ :=
        setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero_hterm1 x₀ ρ rfl rfl ρ₂ rfl hBK hΔφc hKS
        hBSK hIint hI_def rfl hε hlayer rfl hδ hδ1 rfl hint1
    -- combine
    have hterm1' : |∫ y in B, c y * (u y * Δ φ y)| ≤ Kw * σ := by
      have h : ∫ y in B, c y * (u y * Δ φ y) = -∫ y in B, deriv (cutoff δ) y.snd * (W y).snd := by
        linarith
      rw [h, abs_neg]
      exact hterm2
    calc |I| = |(I - ∫ y in B, c y * (u y * Δ φ y)) + ∫ y in B, c y * (u y * Δ φ y)| := by
          ring_nf
      _ ≤ |I - ∫ y in B, c y * (u y * Δ φ y)| + |∫ y in B, c y * (u y * Δ φ y)| :=
          abs_add_le _ _
      _ ≤ ε * C₂ + Kw * σ := add_le_add hterm1 hterm1'
      _ = ε * C₁ := by rw [hC₁_def, hKw_def]; ring
  -- conclude `I = 0`
  by_contra hne
  have hpos : 0 < |I| := abs_pos.mpr hne
  have h := hI (|I| / (2 * (C₁ + 1))) (by positivity)
  have h2 : |I| / (2 * (C₁ + 1)) * C₁ < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end IntegrationByParts

/-! ### The reflection principle -/

section ReflectionPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "𝔼" => WithLp 2 (E × ℝ)

/-- **Reflection of the lower half ball**: for `x₀` on the hyperplane, `u` vanishing on the
hyperplane with `oddExtSnd u` continuous on `B̄(x₀, ρ)`, and `g` continuous,
`∫_{B(x₀,ρ)} (oddExtSnd u) g = ∫_{B(x₀,ρ) ∩ {z > 0}} u (g − g ∘ reflectSnd)`. -/
private theorem setIntegral_oddExtSnd_mul_eq {u : 𝔼 → ℝ} {x₀ : 𝔼} (hx₀ : x₀.snd = 0) {ρ : ℝ}
    (hzero : ∀ p ∈ ball x₀ ρ, p.snd = 0 → u p = 0)
    (hvc : ContinuousOn (oddExtSnd u) (closedBall x₀ ρ)) {g : 𝔼 → ℝ} (hg : Continuous g) :
    ∫ t in ball x₀ ρ, oddExtSnd u t * g t =
      ∫ t in ball x₀ ρ ∩ upperHalfSpace E, u t * (g t - g (reflectSnd t)) := by
  set B := ball x₀ ρ with hB_def
  set S : Set 𝔼 := upperHalfSpace E with hS_def
  set S' : Set 𝔼 := {t | t.snd < 0} with hS'_def
  set F : 𝔼 → ℝ := fun t ↦ oddExtSnd u t * g t with hF_def
  have hint : IntegrableOn F B := integrableOn_ball_of_continuousOn (hvc.mul hg.continuousOn)
  have hmS : MeasurableSet (B ∩ S) := (isOpen_ball.inter isOpen_upperHalfSpace).measurableSet
  have hmS' : MeasurableSet (B ∩ S') := (isOpen_ball.inter (isOpen_snd_lt 0)).measurableSet
  -- split the ball along the (null) hyperplane
  have hae : B =ᵐ[volume] ((B ∩ S) ∪ (B ∩ S') : Set 𝔼) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ volume_setOf_snd_eq_zero
      intro t ht
      have h1 : ¬ 0 < t.snd := fun h ↦ ht.2 (Or.inl ⟨ht.1, h⟩)
      have h2 : ¬ t.snd < 0 := fun h ↦ ht.2 (Or.inr ⟨ht.1, h⟩)
      exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    · rw [Set.sdiff_eq_empty.mpr (union_subset inter_subset_left inter_subset_left), measure_empty]
  have hdisj : Disjoint (B ∩ S) (B ∩ S') := by
    rw [Set.disjoint_left]
    rintro t ⟨_, ht1⟩ ⟨_, ht2⟩
    have h1 : 0 < t.snd := ht1
    have h2 : t.snd < 0 := ht2
    linarith
  have hsplit : ∫ t in B, F t = (∫ t in B ∩ S, F t) + ∫ t in B ∩ S', F t := by
    rw [setIntegral_congr_set hae]
    exact setIntegral_union hdisj hmS' (hint.mono_set inter_subset_left)
      (hint.mono_set inter_subset_left)
  -- reflect the lower half
  have himg : reflectSnd '' (B ∩ S) = B ∩ S' := by
    rw [reflectSnd_image_eq_preimage]
    ext t
    simp only [mem_preimage, mem_inter_iff, hB_def, mem_ball, hS_def, hS'_def, mem_ofPred_eq,
      mem_upperHalfSpace, reflectSnd_snd, dist_reflectSnd_of_snd_eq_zero t hx₀]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have hcov : ∫ t in B ∩ S', F t = ∫ t in B ∩ S, F (reflectSnd t) := by
    rw [← himg]
    have hm : MeasurePreserving (reflectSnd : 𝔼 → 𝔼) volume volume :=
      LinearIsometryEquiv.measurePreserving (reflectSnd : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    exact hm.setIntegral_image_emb (reflectSnd : 𝔼 ≃ₗᵢ[ℝ] 𝔼).toHomeomorph.measurableEmbedding
      F (B ∩ S)
  have hFr : EqOn (fun t ↦ F (reflectSnd t)) (fun t ↦ -(u t * g (reflectSnd t))) (B ∩ S) := by
    intro t ht
    change oddExtSnd u (reflectSnd t) * g (reflectSnd t) = -(u t * g (reflectSnd t))
    rw [oddExtSnd_reflectSnd u (fun h0 ↦ hzero t ht.1 h0), oddExtSnd_of_nonneg u (le_of_lt ht.2),
      neg_mul]
  have hFu : EqOn F (fun t ↦ u t * g t) (B ∩ S) := fun t ht ↦ by
    change oddExtSnd u t * g t = u t * g t
    rw [oddExtSnd_of_nonneg u (le_of_lt ht.2)]
  have hint1 : IntegrableOn (fun t ↦ u t * g t) (B ∩ S) :=
    (hint.mono_set inter_subset_left).congr_fun hFu hmS
  have hint2 : IntegrableOn (fun t ↦ u t * g (reflectSnd t)) (B ∩ S) :=
    ((integrableOn_ball_of_continuousOn
      (hvc.mul (hg.comp reflectSnd.continuous).continuousOn)).mono_set inter_subset_left).congr_fun
      (fun t ht ↦ by
        change oddExtSnd u t * g (reflectSnd t) = u t * g (reflectSnd t)
        rw [oddExtSnd_of_nonneg u (le_of_lt ht.2)]) hmS
  rw [hsplit, hcov, setIntegral_congr_fun hmS hFr, setIntegral_congr_fun hmS hFu, integral_neg,
    ← sub_eq_add_neg, ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun hmS fun t _ ↦ ?_
  change u t * g t - u t * g (reflectSnd t) = u t * (g t - g (reflectSnd t))
  ring

/-- **The reflection principle** (Schwarz; Evans, Problem 2.10): let `Ω ⊆ E ⊕ ℝ` be open and
symmetric under the reflection `(x, z) ↦ (x, −z)`, and let `u ∈ C²(Ω⁺) ∩ C(Ω ∩ {z ≥ 0})` be
harmonic in `Ω⁺ = Ω ∩ {z > 0}` with `u = 0` on `Ω ∩ {z = 0}`. Then the odd extension
`oddExtSnd u` is `C^∞` and harmonic on all of `Ω`. -/
theorem harmonic_oddExtSnd {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsymm : ∀ p ∈ Ω, reflectSnd p ∈ Ω)
    {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u (Ω ∩ upperHalfSpace E))
    (hharm : ∀ p ∈ Ω ∩ upperHalfSpace E, Δ u p = 0)
    (hcont : ContinuousOn u (Ω ∩ {p | 0 ≤ p.snd})) (hzero : ∀ p ∈ Ω, p.snd = 0 → u p = 0) :
    ContDiffOn ℝ ∞ (oddExtSnd u) Ω ∧ ∀ p ∈ Ω, Δ (oddExtSnd u) p = 0 := by
  have hvc : ContinuousOn (oddExtSnd u) Ω := continuousOn_oddExtSnd hsymm hcont hzero
  have hOS : IsOpen (Ω ∩ upperHalfSpace E) := hΩ.inter isOpen_upperHalfSpace
  have husmooth : ContDiffOn ℝ ∞ u (Ω ∩ upperHalfSpace E) := contDiffOn_of_harmonic hOS hu hharm
  have hloc : ∀ p ∈ Ω, ∃ U : Set 𝔼, IsOpen U ∧ p ∈ U ∧
      ContDiffOn ℝ ∞ (oddExtSnd u) U ∧ ∀ q ∈ U, Δ (oddExtSnd u) q = 0 := by
    intro p hp
    by_cases hp0 : p.snd = 0
    · -- near the hyperplane: weak harmonicity and Weyl's lemma
      obtain ⟨ρ₀, hρ₀, hB₀⟩ := Metric.isOpen_iff.mp hΩ p hp
      have hρ : 0 < ρ₀ / 2 := by positivity
      have hB : closedBall p (ρ₀ / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hB₀
      have hvB : ContinuousOn (oddExtSnd u) (ball p (ρ₀ / 2)) :=
        hvc.mono (ball_subset_closedBall.trans hB)
      have hweak : IsWeaklyHarmonicOn (oddExtSnd u) ⟨ball p (ρ₀ / 2), isOpen_ball⟩ := by
        refine ⟨hvB.locallyIntegrableOn isOpen_ball.measurableSet, fun φ ↦ ?_⟩
        have hφ2 : ContDiff ℝ 2 (φ : 𝔼 → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
        have hφs : tsupport (φ : 𝔼 → ℝ) ⊆ ball p (ρ₀ / 2) := φ.tsupport_subset
        set ψ : 𝔼 → ℝ := (φ : 𝔼 → ℝ) - (φ : 𝔼 → ℝ) ∘ reflectSnd with hψ_def
        have hφR : ContDiff ℝ 2 ((φ : 𝔼 → ℝ) ∘ reflectSnd) :=
          hφ2.comp ((reflectSnd (E := E)).contDiff (n := 2))
        have hψ : ContDiff ℝ 2 ψ := hφ2.sub hφR
        have hRB : ∀ t : 𝔼, reflectSnd t ∈ ball p (ρ₀ / 2) ↔ t ∈ ball p (ρ₀ / 2) := fun t ↦ by
          rw [mem_ball, mem_ball, dist_reflectSnd_of_snd_eq_zero t hp0]
        have hψs : tsupport ψ ⊆ ball p (ρ₀ / 2) := by
          refine (tsupport_sub _ _).trans (union_subset hφs ?_)
          exact (tsupport_comp_subset_preimage _ reflectSnd.continuous).trans
            fun t ht ↦ (hRB t).mp (hφs ht)
        have hψ0 : ∀ t : 𝔼, t.snd = 0 → ψ t = 0 := fun t ht ↦ by
          rw [hψ_def, Pi.sub_apply, Function.comp_apply, reflectSnd_eq_self ht, sub_self]
        have hΔψ : ∀ t, Δ ψ t = Δ (φ : 𝔼 → ℝ) t - Δ (φ : 𝔼 → ℝ) (reflectSnd t) := fun t ↦ by
          rw [hψ_def, hφ2.contDiffAt.laplacian_sub hφR.contDiffAt,
            laplacian_comp_linearIsometryEquiv]
        have hkey := setIntegral_mul_laplacian_eq_zero_of_snd_eq_zero hΩ hu hharm hcont hzero hρ
          hB hψ hψs hψ0
        change ∫ x in ball p (ρ₀ / 2), oddExtSnd u x * Δ (φ : 𝔼 → ℝ) x = 0
        rw [setIntegral_oddExtSnd_mul_eq hp0
          (fun q hq h0 ↦ hzero q (hB (ball_subset_closedBall hq)) h0) (hvc.mono hB)
          hφ2.continuous_laplacian, ← hkey]
        refine setIntegral_congr_fun (isOpen_ball.inter isOpen_upperHalfSpace).measurableSet
          fun t _ ↦ ?_
        rw [hΔψ]
      have h := harmonic_of_weakly_harmonic_continuousOn hvB hweak
      exact ⟨ball p (ρ₀ / 2), isOpen_ball, mem_ball_self hρ, h.1, h.2⟩
    · -- off the hyperplane
      refine ⟨Ω \ {q : 𝔼 | q.snd = 0}, hΩ.sdiff (isClosed_eq continuous_snd' continuous_const),
        ⟨hp, hp0⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
      · exact (contDiffAt_oddExtSnd_of_snd_ne_zero hΩ hsymm husmooth hq.1 hq.2).contDiffWithinAt
      · exact laplacian_oddExtSnd_of_snd_ne_zero hsymm hharm hq.1 hq.2
  refine ⟨contDiffOn_of_locally_contDiffOn fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨U, hU, hpU, hs, _⟩ := hloc p hp
    exact ⟨U, hU, hpU, hs.mono inter_subset_right⟩
  · obtain ⟨U, _, hpU, _, hh⟩ := hloc p hp
    exact hh p hpU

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

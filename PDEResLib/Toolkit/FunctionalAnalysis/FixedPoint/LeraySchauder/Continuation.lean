import Mathlib.Topology.UrysohnsLemma
import PDEResLib.Toolkit.FunctionalAnalysis.FixedPoint.Schaefer.Schaefer

/-!
# The Leray–Schauder continuation principle

This is the homotopy form of the Leray–Schauder theorem, proved from Schauder's theorem by
Granas' argument, with no degree theory. It is the tool needed for existence by continuation in
a parameter, as in Leray's method for the steady Navier–Stokes problem or Jia–Šverák's
self-similar solutions. There, existence comes from a priori bounds along a homotopy.

`exists_mem_ball_fixedPoint_of_homotopy`: Let `X` be a real normed space, `M > 0`, and
`H : X × ℝ → X` continuous on `closedBall 0 M ×ˢ Icc 0 1` with image in a compact set. Assume
* (a priori bound) `H (x, t) ≠ x` for `‖x‖ = M` and `t ∈ [0, 1]`;
* (trivial start) `H (x, 0) = p` for a fixed `p` with `‖p‖ < M`.

Then `H (·, 1)` has a fixed point in the open ball `ball 0 M`.

Degree theory would allow any starting map of nonzero degree. Here the start must be constant,
which is Granas' "essential map" case and covers the standard applications. To start from a
general compact map, first compose with a homotopy to a constant.

## Proof

The set `S` of all `x` in the closed ball with `H (x, t) = x` for some `t ∈ [0, 1]` is closed. It
is disjoint from the sphere by the a priori bound. Urysohn's lemma gives `φ : X → [0, 1]` with
`φ = 0` on the sphere and `φ = 1` on `S`. Let `ρ` be the radial retraction onto the closed ball.
The map `G x = H (ρ x, φ (ρ x))` is continuous with compact image, and equals `p` outside the open
ball. Schauder's theorem gives `G x = x`. A fixed point outside the open ball would equal `p`,
which is impossible. So `x = H (x, φ x)`, hence `x ∈ S`, hence `φ x = 1`.
-/

open Set Metric Filter Topology

noncomputable section

namespace FixedPoint.LeraySchauder

open FixedPoint.Schaefer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The radial retraction is the identity on the closed ball of radius `M`. -/
theorem radialRetraction_eq_self {M : ℝ} {x : X} (hx : ‖x‖ ≤ M) (hM : M ≠ 0) :
    radialRetraction M x = x := by
  simp [radialRetraction, max_eq_right hx, div_self hM]

/-- The radial retraction sends points outside the ball to the sphere of radius `M`. -/
theorem norm_radialRetraction_of_le {M : ℝ} {x : X} (hx : M ≤ ‖x‖) (hM : 0 < M) :
    ‖radialRetraction M x‖ = M := by
  have hx0 : 0 < ‖x‖ := hM.trans_le hx
  simp only [radialRetraction, max_eq_left hx, norm_smul]
  rw [Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **Leray–Schauder continuation principle.** -/
theorem exists_mem_ball_fixedPoint_of_homotopy {M : ℝ} (hM : 0 < M) {H : X × ℝ → X}
    (hH : ContinuousOn H (closedBall (0 : X) M ×ˢ Icc (0 : ℝ) 1)) {C : Set X} (hC : IsCompact C)
    (hHC : H '' (closedBall (0 : X) M ×ˢ Icc (0 : ℝ) 1) ⊆ C)
    (hbdry : ∀ x ∈ sphere (0 : X) M, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) ≠ x)
    {p : X} (hp : p ∈ ball (0 : X) M) (hstart : ∀ x ∈ closedBall (0 : X) M, H (x, 0) = p) :
    ∃ x ∈ ball (0 : X) M, H (x, 1) = x := by
  -- the set of fixed points along the homotopy is compact
  set D := closedBall (0 : X) M ×ˢ Icc (0 : ℝ) 1
  set S := Prod.fst '' (D ∩ (fun q ↦ H q - q.1) ⁻¹' {0})
  have hS : IsClosed S := by
    have hcl := (hH.sub continuousOn_fst).preimage_isClosed_of_isClosed
      (isClosed_closedBall.prod isClosed_Icc) (isClosed_singleton (x := (0 : X)))
    refine (((hC.prod (isCompact_Icc (a := 0) (b := 1))).of_isClosed_subset hcl ?_).image
      continuous_fst).isClosed
    exact fun q hq ↦ ⟨sub_eq_zero.1 hq.2 ▸ hHC (mem_image_of_mem H hq.1), hq.1.2⟩
  have hdisj : Disjoint (sphere (0 : X) M) S := by
    rw [Set.disjoint_left]
    rintro _ hxs ⟨q, ⟨hq, h⟩, rfl⟩
    exact hbdry _ hxs q.2 hq.2 (sub_eq_zero.1 h)
  -- an Urysohn function, `0` on the sphere and `1` on `S`
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed isClosed_sphere hS hdisj
  -- the cut-off map
  have hρc : Continuous (radialRetraction (X := X) M) := continuous_radialRetraction hM
  have hρB : ∀ x : X, radialRetraction M x ∈ closedBall (0 : X) M := fun x ↦
    mem_closedBall_zero_iff.mpr (norm_radialRetraction_le hM x)
  obtain ⟨x, -, hx⟩ := FixedPoint.Schauder.exists_fixedPoint_of_isClosed_of_image_subset_isCompact
    convex_univ isClosed_univ univ_nonempty
    (A := fun x ↦ H (radialRetraction M x, φ (radialRetraction M x)))
    (hH.comp_continuous (hρc.prodMk (φ.continuous.comp hρc)) fun x ↦ ⟨hρB x, hφI _⟩).continuousOn
    (mapsTo_univ _ _) hC (by rintro _ ⟨x, -, rfl⟩; exact hHC ⟨_, ⟨hρB x, hφI _⟩, rfl⟩)
  -- the fixed point lies in the open ball
  have hxlt : x ∈ ball 0 M := by
    by_contra hle
    have hle : M ≤ ‖x‖ := by simpa using hle
    simp only [hφ0 (mem_sphere_zero_iff_norm.2 (norm_radialRetraction_of_le hle hM)),
      Pi.zero_apply, hstart _ (hρB x)] at hx
    exact hle.not_gt (by simpa [hx] using hp)
  simp only [radialRetraction_eq_self (mem_ball_zero_iff.1 hxlt).le hM.ne'] at hx
  have h1 : φ x = 1 :=
    hφ1 ⟨(x, φ x), ⟨⟨ball_subset_closedBall hxlt, hφI x⟩, sub_eq_zero.2 hx⟩, rfl⟩
  exact ⟨x, hxlt, h1 ▸ hx⟩

end FixedPoint.LeraySchauder

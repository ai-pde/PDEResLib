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
theorem radialRetraction_eq_self {M : ℝ} {x : X} (hx : ‖x‖ ≤ M) (hM : 0 < M) :
    radialRetraction M x = x := by
  simp [radialRetraction, max_eq_right hx, div_self hM.ne']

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
  set Bc := closedBall (0 : X) M with hBcdef
  -- the set of fixed points along the homotopy
  set S := {x ∈ Bc | ∃ t ∈ Icc (0 : ℝ) 1, H (x, t) = x} with hSdef
  have hSclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    obtain ⟨u, huS, hux⟩ := mem_closure_iff_seq_limit.mp hx
    choose huB t ht hfix using huS
    obtain ⟨s, hs, φ, hφ, hts⟩ := isCompact_Icc.tendsto_subseq ht
    have hxB : x ∈ Bc :=
      isClosed_closedBall.mem_of_tendsto hux (Eventually.of_forall huB)
    have hpair : Tendsto (fun k ↦ (u (φ k), t (φ k))) atTop (𝓝 (x, s)) :=
      (hux.comp hφ.tendsto_atTop).prodMk_nhds hts
    have hlim : Tendsto (fun k ↦ H (u (φ k), t (φ k))) atTop (𝓝 (H (x, s))) :=
      (hH (x, s) ⟨hxB, hs⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hpair, Eventually.of_forall fun k ↦ ⟨huB (φ k), ht (φ k)⟩⟩)
    have hlim' : Tendsto (fun k ↦ H (u (φ k), t (φ k))) atTop (𝓝 x) := by
      simp only [hfix]
      exact hux.comp hφ.tendsto_atTop
    exact ⟨hxB, s, hs, tendsto_nhds_unique hlim hlim'⟩
  have hdisj : Disjoint (sphere (0 : X) M) S := by
    rw [Set.disjoint_left]
    rintro x hxs ⟨-, t, ht, hfix⟩
    exact hbdry x hxs t ht hfix
  -- an Urysohn function, `0` on the sphere and `1` on `S`
  obtain ⟨φ, hφ0, hφ1, hφI⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_sphere hSclosed hdisj
  -- the cut-off map
  set ρ : X → X := radialRetraction M with hρdef
  have hρc : Continuous ρ := continuous_radialRetraction hM
  have hρB : ∀ x, ρ x ∈ Bc := fun x ↦
    mem_closedBall_zero_iff.mpr (norm_radialRetraction_le hM x)
  set G : X → X := fun x ↦ H (ρ x, φ (ρ x)) with hGdef
  have hGc : Continuous G :=
    hH.comp_continuous (hρc.prodMk (φ.continuous.comp hρc)) fun x ↦ ⟨hρB x, hφI (ρ x)⟩
  have hGC : ∀ x, G x ∈ C := fun x ↦ hHC ⟨(ρ x, φ (ρ x)), ⟨hρB x, hφI (ρ x)⟩, rfl⟩
  -- a large ball containing `C`
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ M with hRdef
  have hCR : C ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨x, -, hx⟩ := FixedPoint.Schauder.exists_fixedPoint_of_isClosed_of_image_subset_isCompact
      (convex_closedBall 0 R)
    isClosed_closedBall ⟨0, by simp [hRdef, hM.le.trans (le_max_right _ _)]⟩
    hGc.continuousOn (fun x _ ↦ hCR (hGC x)) hC (by rintro _ ⟨x, -, rfl⟩; exact hGC x)
  -- the fixed point lies in the open ball
  have hxlt : ‖x‖ < M := by
    by_contra hle
    push Not at hle
    have hρs : ρ x ∈ sphere (0 : X) M := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_radialRetraction_of_le hle hM
    have hGp : G x = p := by
      simp only [hGdef, hφ0 hρs, Pi.zero_apply]
      exact hstart _ (hρB x)
    have : ‖x‖ < M := by
      rw [← hx, hGp]
      simpa using hp
    linarith
  have hρx : ρ x = x := radialRetraction_eq_self hxlt.le hM
  have hxS : x ∈ S := ⟨mem_closedBall_zero_iff.mpr hxlt.le, φ x, hφI x, by
    have := hx
    simp only [hGdef, hρx] at this
    exact this⟩
  refine ⟨x, mem_ball_zero_iff.mpr hxlt, ?_⟩
  have h1 : φ x = 1 := hφ1 hxS
  have := hx
  simp only [hGdef, hρx, h1] at this
  exact this

end FixedPoint.LeraySchauder

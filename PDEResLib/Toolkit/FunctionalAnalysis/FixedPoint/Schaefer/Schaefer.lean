import PDEResLib.Toolkit.FunctionalAnalysis.FixedPoint.Schauder.Schauder

/-!
# Schaefer's fixed point theorem

Source: Evans §9.2.2 (`pde_latex/PDE/Methods/FixedPoint/SchaeferFixedPoint.tex`).

A map `A` is *compact* on `K` if it sends bounded subsets of `K` to relatively compact sets
(`FixedPoint.Schaefer.IsCompactOn`). In a metric space this is Evans' condition that bounded
sequences have images with convergent subsequences.

* `exists_fixedPoint_of_isCompactOn_of_isBounded_of_convex`: let `K` be a closed convex set
  containing `0`, and `A : K → K` continuous and compact. Suppose the set
  `{u ∈ K | u = λ • A u for some λ ∈ [0, 1]}` is bounded. Then `A` has a fixed point in `K`.
* `exists_fixedPoint_of_isCompactOn_of_isBounded`: the special case `K = X` (Evans' Theorem 4).

Evans' corollary for convex sets does not assume `K` is closed. We assume it, because the fixed
point is obtained as a limit inside `K`.

## Proof

Fix `M` larger than the a priori bound and let `ρ v = (M / max ‖v‖ M) • v` be the radial
retraction onto the closed ball of radius `M`. Then `Ã = ρ ∘ A` maps `K ∩ closedBall 0 M` into
itself, and its image lies in the compact set `ρ '' closure (A '' (K ∩ closedBall 0 M))`. This
replaces Evans' use of a compact closed convex hull. By
`exists_fixedPoint_of_isClosed_of_image_subset_isCompact` we get
`ρ (A u) = u`. If `‖A u‖ > M`, then `u = λ • A u` with `λ = M / ‖A u‖ < 1` and `‖u‖ = M`, which
contradicts the bound. Hence `A u = u`.
-/

open Set Metric

noncomputable section

namespace FixedPoint.Schaefer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `A` is a compact map on `K`: bounded subsets of `K` have relatively compact images. -/
def IsCompactOn (A : X → X) (K : Set X) : Prop :=
  ∀ s ⊆ K, Bornology.IsBounded s → IsCompact (closure (A '' s))

/-- The radial retraction onto the closed ball of radius `M`. -/
def radialRetraction (M : ℝ) (v : X) : X := (M / max ‖v‖ M) • v

/-- The radial retraction is continuous. -/
theorem continuous_radialRetraction {M : ℝ} (hM : 0 < M) :
    Continuous (radialRetraction (X := X) M) := by
  unfold radialRetraction
  refine Continuous.smul (continuous_const.div (continuous_norm.max continuous_const) fun v ↦ ?_)
    continuous_id
  exact (lt_of_lt_of_le hM (le_max_right _ _)).ne'

/-- The radial retraction takes values in the closed ball of radius `M`. -/
theorem norm_radialRetraction_le {M : ℝ} (hM : 0 < M) (v : X) :
    ‖radialRetraction M v‖ ≤ M := by
  unfold radialRetraction
  have hmax : 0 < max ‖v‖ M := lt_of_lt_of_le hM (le_max_right _ _)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hmax.le), div_mul_eq_mul_div,
    div_le_iff₀ hmax]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le

/-- On a convex set containing `0`, the radial retraction stays in the set. -/
theorem radialRetraction_mem {K : Set X} (hconv : Convex ℝ K) (h0 : (0 : X) ∈ K) {M : ℝ}
    (hM : 0 < M) {v : X} (hv : v ∈ K) : radialRetraction M v ∈ K := by
  unfold radialRetraction
  have hmax : 0 < max ‖v‖ M := lt_of_lt_of_le hM (le_max_right _ _)
  have hc0 : 0 ≤ M / max ‖v‖ M := div_nonneg hM.le hmax.le
  have hc1 : M / max ‖v‖ M ≤ 1 := (div_le_one hmax).mpr (le_max_right _ _)
  have := hconv hv h0 hc0 (sub_nonneg.mpr hc1) (by ring)
  simpa using this

/-- **Fixed points from an a priori bound, on a closed convex set containing `0`.** Let `K` be a
closed convex set containing `0` and `A` a continuous compact map of `K` into itself. If the set
`{u ∈ K | u = λ • A u for some λ ∈ [0, 1]}` is bounded, then `A` has a fixed point in `K`.
This is Schaefer's fixed point theorem on a closed convex set. -/
theorem exists_fixedPoint_of_isCompactOn_of_isBounded_of_convex {K : Set X} (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (h0 : (0 : X) ∈ K) {A : X → X} (hA : ContinuousOn A K) (hmaps : MapsTo A K K)
    (hcpt : IsCompactOn A K)
    (hbdd : Bornology.IsBounded {u ∈ K | ∃ t ∈ Icc (0 : ℝ) 1, u = t • A u}) :
    ∃ u ∈ K, A u = u := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  set M : ℝ := max R 0 + 1 with hMdef
  have hM : 0 < M := by positivity
  have hRM : R < M := by simp only [hMdef]; linarith [le_max_left R 0]
  set B := K ∩ closedBall (0 : X) M with hBdef
  set Ã : X → X := fun u ↦ radialRetraction M (A u) with hÃdef
  have hBconv : Convex ℝ B := hconv.inter (convex_closedBall 0 M)
  have hBclosed : IsClosed B := hclosed.inter isClosed_closedBall
  have hBne : B.Nonempty := ⟨0, h0, by simp [hM.le]⟩
  have hÃc : ContinuousOn Ã B :=
    (continuous_radialRetraction hM).comp_continuousOn (hA.mono inter_subset_left)
  have hÃmaps : MapsTo Ã B B := fun u hu ↦
    ⟨radialRetraction_mem hconv h0 hM (hmaps hu.1),
      mem_closedBall_zero_iff.mpr (norm_radialRetraction_le hM _)⟩
  have hcompact : IsCompact (radialRetraction M '' closure (A '' B)) :=
    (hcpt B inter_subset_left (isBounded_closedBall.subset inter_subset_right) |>.image
      (continuous_radialRetraction hM))
  have himage : Ã '' B ⊆ radialRetraction M '' closure (A '' B) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨A u, subset_closure (mem_image_of_mem A hu), rfl⟩
  obtain ⟨u, huB, hu⟩ := FixedPoint.Schauder.exists_fixedPoint_of_isClosed_of_image_subset_isCompact
      hBconv hBclosed hBne
    hÃc hÃmaps hcompact himage
  refine ⟨u, huB.1, ?_⟩
  by_contra hne
  -- otherwise `‖A u‖ > M`, and `u = λ • A u` with `λ = M / ‖A u‖ ∈ [0, 1]`
  have hu₀ : radialRetraction M (A u) = u := hu
  have hgt : M < ‖A u‖ := by
    by_contra hle
    push Not at hle
    have : radialRetraction M (A u) = A u := by
      simp [radialRetraction, max_eq_right hle, div_self hM.ne']
    exact hne (this.symm.trans hu₀)
  have hmax : max ‖A u‖ M = ‖A u‖ := max_eq_left hgt.le
  have hAupos : 0 < ‖A u‖ := hM.trans hgt
  have hu' : u = (M / ‖A u‖) • A u :=
    hu₀.symm.trans (by simp only [radialRetraction, hmax])
  have hmem : u ∈ {u ∈ K | ∃ t ∈ Icc (0 : ℝ) 1, u = t • A u} :=
    ⟨huB.1, M / ‖A u‖, ⟨by positivity, (div_le_one hAupos).mpr hgt.le⟩, hu'⟩
  have hnormu : ‖u‖ = M := by
    rw [hu', norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have := mem_closedBall_zero_iff.mp (hR hmem)
  linarith

/-- **Fixed points from an a priori bound** (Evans §9.2.2, Theorem 4). Let `A : X → X` be
continuous and compact. If the set `{u | u = λ • A u for some λ ∈ [0, 1]}` is bounded, then `A`
has a fixed point. This is Schaefer's fixed point theorem. -/
theorem exists_fixedPoint_of_isCompactOn_of_isBounded {A : X → X} (hA : Continuous A)
    (hcpt : IsCompactOn A univ)
    (hbdd : Bornology.IsBounded {u | ∃ t ∈ Icc (0 : ℝ) 1, u = t • A u}) : ∃ u, A u = u := by
  obtain ⟨u, -, hu⟩ := exists_fixedPoint_of_isCompactOn_of_isBounded_of_convex convex_univ
    isClosed_univ (mem_univ 0) hA.continuousOn (mapsTo_univ _ _) hcpt (by simpa using hbdd)
  exact ⟨u, hu⟩

end FixedPoint.Schaefer

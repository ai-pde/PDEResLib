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

/-- The radial retraction is Lipschitz with constant `2`. -/
theorem lipschitzWith_radialRetraction {M : ℝ} (hM : 0 < M) :
    LipschitzWith 2 (radialRetraction (X := X) M) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  set a := max ‖v‖ M with ha
  set b := max ‖w‖ M with hb
  have ha0 : 0 < a := lt_max_of_lt_right hM
  have hb0 : 0 < b := lt_max_of_lt_right hM
  have hab : |b - a| ≤ ‖v - w‖ := (abs_max_sub_max_le_abs _ _ _).trans
    (abs_norm_sub_norm_le w v |>.trans_eq (norm_sub_rev w v))
  have hcoef : |M / a - M / b| * ‖w‖ ≤ |b - a| := by
    rw [div_sub_div _ _ ha0.ne' hb0.ne', mul_comm a M, ← mul_sub, abs_div, abs_mul, abs_of_pos hM,
      abs_of_pos (mul_pos ha0 hb0), div_mul_eq_mul_div, div_le_iff₀ (mul_pos ha0 hb0)]
    calc M * |b - a| * ‖w‖ ≤ a * |b - a| * b := by
          gcongr
          exacts [le_max_right _ _, le_max_left _ _]
      _ = |b - a| * (a * b) := by ring
  have hsplit : radialRetraction M v - radialRetraction M w =
      (M / a) • (v - w) + (M / a - M / b) • w := by
    simp only [radialRetraction, ← ha, ← hb]
    module
  rw [dist_eq_norm, dist_eq_norm, hsplit, NNReal.coe_ofNat, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (le_max_right _ _) ha0.le)
  · rw [norm_smul, Real.norm_eq_abs]
    exact hcoef.trans hab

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
  obtain ⟨M, hM⟩ := exists_gt (max R 0)
  obtain ⟨hRM, hM⟩ := max_lt_iff.1 hM
  set B := K ∩ closedBall (0 : X) M
  have hρ := continuous_radialRetraction (X := X) hM
  obtain ⟨u, huB, hu⟩ := FixedPoint.Schauder.exists_fixedPoint_of_isClosed_of_image_subset_isCompact
    (hconv.inter (convex_closedBall 0 M)) (hclosed.inter isClosed_closedBall)
    ⟨0, h0, by simp [hM.le]⟩ (A := fun u ↦ radialRetraction M (A u))
    (hρ.comp_continuousOn (hA.mono inter_subset_left))
    (fun u hu ↦ ⟨radialRetraction_mem hconv h0 hM (hmaps hu.1),
      mem_closedBall_zero_iff.mpr (norm_radialRetraction_le hM _)⟩)
    ((hcpt B inter_subset_left (isBounded_closedBall.subset inter_subset_right)).image hρ)
    (image_subset_iff.2 fun u hu ↦ mem_image_of_mem _ (subset_closure (mem_image_of_mem A hu)))
  refine ⟨u, huB.1, ?_⟩
  -- `u = λ • A u` with `λ = M / max ‖A u‖ M ∈ [0, 1]`, so `‖u‖ ≤ R < M`, hence `‖A u‖ ≤ M`
  have hmax : 0 < max ‖A u‖ M := lt_max_of_lt_right hM
  have hnorm : ‖u‖ ≤ R := mem_closedBall_zero_iff.1 <| hR
    ⟨huB.1, M / max ‖A u‖ M, ⟨by positivity, div_le_one_of_le₀ (le_max_right _ _) hmax.le⟩, hu.symm⟩
  simp only [radialRetraction] at hu
  rcases le_total ‖A u‖ M with hle | hge
  · simpa [max_eq_right hle, hM.ne'] using hu
  · have hpos := hM.trans_le hge
    rw [← hu, max_eq_left hge, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hpos.ne',
      Real.norm_of_nonneg hM.le] at hnorm
    exact absurd hnorm hRM.not_ge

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

import PDE.Background.CalculusMeasureTheory.GraphHausdorffMeasure.R3GraphMeasureBasic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normalization of the planar Hausdorff measure

Continuation of `R3GraphMeasureBasic` (split off `R3GraphMeasure` for the file-size limit):
* `isodiametric` : the isodiametric inequality via Steiner symmetrization (paper Thm 4.1);
* `hausdorffMeasure_two_eq_smul_volume` : `μH[2] = (4/π) • volume` on the plane (paper Thm 5.1),
  resolving Mathlib's `proof_wanted` normalization constant in dimension 2;
* `euclideanHausdorffMeasure_two_eq` : `μHE[2] = (π/4) • μH[2]` on every metric space;
* `area_formula_hausdorffMeasure` : the area formula in the raw gauge `μH[2]`.
-/

noncomputable section

open MeasureTheory Measure Module Matrix Set
open scoped RealInnerProductSpace ENNReal NNReal Real

namespace GraphAreaFull

-- the namespace-level variable of `R3GraphMeasureBasic` (keeps universe names unchanged)
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-
# Normalization: identifying μHE[2], the paper's ℋ², and μH[2]
(paper §4 and §5)

Mathlib's `μHE[2]` is *defined* as `c • μH[2]` for the abstract Haar
scalar `c = addHaarScalarFactor volume μH[2]` on the model plane; the
concrete value of the constant is an open `proof_wanted` in Mathlib
(`MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq`).
This file states exactly the missing content: `c = π/4`, equivalently
paper Theorem 5.1 in the raw gauge, equivalently the isodiametric
inequality plus greedy disk-filling.

None of this is needed for `GraphArea.area_formula`; it is needed only
to restate results in terms of the unnormalized gauge measure `μH[2]`
(where every flat identity picks up `4/π`).  Everything here is now
fully proven: the isodiametric inequality via a lean Steiner
symmetrization (no convexity needed), and the constant via Besicovitch
coverings — resolving Mathlib's `proof_wanted` in dimension 2.
-/




/-! **Paper Theorem 4.1** (isodiametric inequality, Bieberbach):
`m(E) ≤ π (diam E / 2)²`.  Stated in `ℝ≥0∞` so that unbounded sets
(`diam = ∞`) are handled uniformly.

Proof plan (paper §4): reduce to the compact convex set
`K = conv (closure E)` (`convexHull`, `EMetric.diam_convexHull` — check
availability; closure/hull do not increase the diameter, Lem 4.2);
Steiner-symmetrize vertically then horizontally (Def 4.4, Lem 4.5:
volume preserved via Tonelli on slices, diameter non-increasing via the
two-point estimate, convexity/compactness preserved); a set symmetric
about both axes is centrally symmetric, hence contained in
`closedBall 0 (diam/2)`; finish with `EuclideanSpace.volume_ball`.
Steiner symmetrization is not in Mathlib — this is the deep part. -/
/-! ### Steiner symmetrization, formalized without convexity

The classical proof symmetrizes a *compact convex* set and tracks
convexity/semicontinuity through the construction.  Here we use a
leaner scheme: the symmetrized set is *defined* by witness pairs, so it
is a continuous image of a compact parameter set (compactness and
measurability are free), volumes are compared by a slicewise
*inequality* (`≤` is all that is needed — no interval structure), and
the diameter bound uses the witnesses instead of attained extrema. -/

/-- Points of the plane from coordinates. -/
private def mk2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

private lemma mk2_zero (x y : ℝ) : (mk2 x y) 0 = x := rfl
private lemma mk2_one (x y : ℝ) : (mk2 x y) 1 = y := rfl

private lemma mk2_eta (p : E2) : mk2 (p 0) (p 1) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private lemma mk2_dist (a b c d : ℝ) :
    dist (mk2 a b) (mk2 c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : dist ((mk2 a b) 0) ((mk2 c d) 0) ^ 2 = (a - c) ^ 2 := by
    rw [show ((mk2 a b) 0) = a from rfl, show ((mk2 c d) 0) = c from rfl,
      Real.dist_eq, sq_abs]
  have h1 : dist ((mk2 a b) 1) ((mk2 c d) 1) ^ 2 = (b - d) ^ 2 := by
    rw [show ((mk2 a b) 1) = b from rfl, show ((mk2 c d) 1) = d from rfl,
      Real.dist_eq, sq_abs]
  rw [h0, h1]

private lemma mk2_continuous :
    Continuous fun v : (E2 × E2) × ℝ => mk2 ((v.1.1) 0) v.2 := by
  have heq : ∀ (x y : ℝ), mk2 x y
      = x • EuclideanSpace.single 0 (1:ℝ) + y • EuclideanSpace.single 1 (1:ℝ) := by
    intro x y
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mk2]
  simp only [heq]
  have hc : Continuous fun v : (E2 × E2) × ℝ => (v.1.1) 0 := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp
      (continuous_fst.comp continuous_fst)
  fun_prop

private lemma abs_coord_le_norm (p : E2) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  have h := EuclideanSpace.real_norm_sq_eq p
  have h0 : p i ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
  calc |p i| = Real.sqrt (p i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖p‖ ^ 2) := Real.sqrt_le_sqrt h0
    _ = ‖p‖ := Real.sqrt_sq (norm_nonneg _)

/-- Steiner symmetrization in the vertical direction, defined by
witness pairs: `(x, t)` belongs to the symmetrization iff `|t|` is at
most half the gap between two points of `K` on the vertical through
`x`. -/
private def symmSet (K : Set E2) : Set E2 :=
  {p | ∃ u ∈ K, ∃ w ∈ K, u 0 = p 0 ∧ w 0 = p 0 ∧ |p 1| ≤ (u 1 - w 1) / 2}

/-- The symmetrization of a compact set is compact. -/
private lemma symmSet_isCompact {K : Set E2} (hK : IsCompact K) :
    IsCompact (symmSet K) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  set A : Set ((E2 × E2) × ℝ) :=
    {v | v.1.1 ∈ K ∧ v.1.2 ∈ K ∧ v.1.1 0 = v.1.2 0
      ∧ |v.2| ≤ (v.1.1 1 - v.1.2 1) / 2} with hA
  -- coordinate maps are continuous
  have hc0 : Continuous fun v : (E2 × E2) × ℝ => (v.1.1) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp
      (continuous_fst.comp continuous_fst)
  have hc0' : Continuous fun v : (E2 × E2) × ℝ => (v.1.2) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp
      (continuous_snd.comp continuous_fst)
  have hc1 : Continuous fun v : (E2 × E2) × ℝ => (v.1.1) 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).comp
      (continuous_fst.comp continuous_fst)
  have hc1' : Continuous fun v : (E2 × E2) × ℝ => (v.1.2) 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).comp
      (continuous_snd.comp continuous_fst)
  have hAclosed : IsClosed A := by
    rw [hA, Set.setOf_and, Set.setOf_and, Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact hK.isClosed.preimage (continuous_fst.comp continuous_fst)
    · exact hK.isClosed.preimage (continuous_snd.comp continuous_fst)
    · exact isClosed_eq hc0 hc0'
    · exact isClosed_le (continuous_abs.comp continuous_snd)
        (Continuous.div_const (hc1.sub hc1') 2)
  have hAsub : A ⊆ (K ×ˢ K) ×ˢ Set.Icc (-C) C := by
    rintro ⟨⟨u, w⟩, t⟩ ⟨hu, hw, -, ht⟩
    have h1 := abs_le.mp (abs_coord_le_norm u 1)
    have h2 := abs_le.mp (abs_coord_le_norm w 1)
    have h3 := hC u hu
    have h4 := hC w hw
    have h5 : |t| ≤ C := by
      have h6 := le_abs_self t
      have h7 := neg_abs_le t
      rw [abs_le]
      constructor
      · simp only at ht
        nlinarith [abs_nonneg t]
      · simp only at ht
        nlinarith [abs_nonneg t]
    exact ⟨⟨hu, hw⟩, Set.mem_Icc.mpr (abs_le.mp h5)⟩
  have hAcomp : IsCompact A :=
    IsCompact.of_isClosed_subset ((hK.prod hK).prod isCompact_Icc) hAclosed hAsub
  have himg : symmSet K = (fun v : (E2 × E2) × ℝ => mk2 ((v.1.1) 0) v.2) '' A := by
    ext p
    constructor
    · rintro ⟨u, hu, w, hw, hux, hwx, ht⟩
      refine ⟨((u, w), p 1), ⟨hu, hw, by rw [hux, hwx], ht⟩, ?_⟩
      show mk2 (u 0) (p 1) = p
      rw [hux, mk2_eta]
    · rintro ⟨⟨⟨u, w⟩, t⟩, ⟨hu, hw, heq0, hle⟩, rfl⟩
      exact ⟨u, hu, w, hw, rfl, by rw [← heq0]; rfl, hle⟩
  rw [himg]
  exact hAcomp.image mk2_continuous

/-- The symmetrization does not increase the diameter (paper Lem
4.5(iii), via witness pairs). -/
private lemma symmSet_diam_le {K : Set E2} (hK : IsCompact K) :
    Metric.diam (symmSet K) ≤ Metric.diam K := by
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  rintro p ⟨u, hu, w, hw, hux, hwx, ht⟩ q ⟨u', hu', w', hw', hux', hwx', ht'⟩
  -- `|p₁ - q₁| ≤ (A + B)/2` with `A := u₁ - w'₁`, `B := u'₁ - w₁`.
  have hkey : ∀ (a : E2) (b : E2), a ∈ K → b ∈ K → a 0 = p 0 → b 0 = q 0 →
      |p 1 - q 1| ≤ |a 1 - b 1| → dist p q ≤ Metric.diam K := by
    intro a b ha hb ha0 hb0 hab
    have hd : dist p q ≤ dist a b := by
      rw [← mk2_eta p, ← mk2_eta q, mk2_dist, ← mk2_eta a, ← mk2_eta b, mk2_dist]
      apply Real.sqrt_le_sqrt
      have e0 : (a 0 - b 0) ^ 2 = (p 0 - q 0) ^ 2 := by rw [ha0, hb0]
      have e1 : (p 1 - q 1) ^ 2 ≤ (a 1 - b 1) ^ 2 := by
        have h1 := mul_self_le_mul_self (abs_nonneg (p 1 - q 1)) hab
        nlinarith [sq_abs (p 1 - q 1), sq_abs (a 1 - b 1)]
      linarith
    exact hd.trans (Metric.dist_le_diam_of_mem hK.isBounded ha hb)
  have habs : |p 1 - q 1| ≤ |p 1| + |q 1| := by
    calc |p 1 - q 1| = |p 1 + -(q 1)| := by rw [sub_eq_add_neg]
      _ ≤ |p 1| + |-(q 1)| := abs_add_le _ _
      _ = |p 1| + |q 1| := by rw [abs_neg]
  rcases le_total (u' 1 - w 1) (u 1 - w' 1) with hcase | hcase
  · refine hkey u w' hu hw' hux (by rw [hwx']) ?_
    calc |p 1 - q 1| ≤ u 1 - w' 1 := by linarith
      _ ≤ |u 1 - w' 1| := le_abs_self _
  · refine hkey w u' hw hu' hwx (by rw [hux']) ?_
    calc |p 1 - q 1| ≤ u' 1 - w 1 := by linarith
      _ = |-(u' 1 - w 1)| := by rw [abs_neg, abs_of_nonneg (by linarith [abs_nonneg (p 1 - q 1)])]
      _ = |w 1 - u' 1| := by rw [neg_sub]

/-- The symmetrization does not decrease the volume (paper Lem 4.5(ii),
weakened to an inequality — all that is needed). -/
private lemma symmSet_volume_le {K : Set E2} (hK : IsCompact K) :
    volume K ≤ volume (symmSet K) := by
  classical
  -- Transport to `ℝ × ℝ` and slice.
  set Fm : (ℝ × ℝ) ≃ᵐ E2 :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) with hFmdef
  have hFm : MeasurePreserving Fm volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
        (volume : Measure (ℝ × ℝ)) volume := by
      have h := measurePreserving_finTwoArrow (volume : Measure ℝ)
      rw [← volume_pi, ← volume_eq_prod] at h
      exact h.symm
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp h1
  have hFmapp : ∀ x y : ℝ, (Fm (x, y) : E2) = mk2 x y := fun x y => rfl
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hSm : MeasurableSet (symmSet K) :=
    (symmSet_isCompact hK).isClosed.measurableSet
  rw [← hFm.measure_preimage hKm.nullMeasurableSet,
    ← hFm.measure_preimage hSm.nullMeasurableSet,
    volume_eq_prod, Measure.prod_apply (hFm.measurable hKm),
    Measure.prod_apply (hFm.measurable hSm)]
  apply lintegral_mono
  intro x
  -- vertical slices
  set PK : Set ℝ := {y | mk2 x y ∈ K} with hPK
  set PS : Set ℝ := {y | mk2 x y ∈ symmSet K} with hPS
  show volume (Prod.mk x ⁻¹' (Fm ⁻¹' K)) ≤ volume (Prod.mk x ⁻¹' (Fm ⁻¹' symmSet K))
  have hpre1 : Prod.mk x ⁻¹' (Fm ⁻¹' K) = PK := rfl
  have hpre2 : Prod.mk x ⁻¹' (Fm ⁻¹' symmSet K) = PS := rfl
  rw [hpre1, hpre2]
  rcases Set.eq_empty_or_nonempty PK with hemp | hne
  · rw [hemp]
    simp
  -- the slice is compact
  have hPKcomp : IsCompact PK := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    have hclosed : IsClosed PK := by
      have hcont : Continuous fun y : ℝ => mk2 x y := by
        have heq : ∀ y : ℝ, mk2 x y
            = x • EuclideanSpace.single 0 (1:ℝ) + y • EuclideanSpace.single 1 (1:ℝ) := by
          intro y
          apply PiLp.ext
          intro i
          fin_cases i <;> simp [mk2]
        simp only [heq]
        fun_prop
      exact hK.isClosed.preimage hcont
    have hbdd : PK ⊆ Set.Icc (-C) C := by
      intro y hy
      have h1 := abs_coord_le_norm (mk2 x y) 1
      rw [mk2_one] at h1
      have h2 := hC _ hy
      exact Set.mem_Icc.mpr (abs_le.mp (h1.trans h2))
    exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hbdd
  have hMmem : sSup PK ∈ PK := hPKcomp.sSup_mem hne
  have hmmem : sInf PK ∈ PK := hPKcomp.sInf_mem hne
  set M := sSup PK
  set m := sInf PK
  have hsub1 : PK ⊆ Set.Icc m M := fun y hy =>
    Set.mem_Icc.mpr ⟨csInf_le hPKcomp.bddBelow hy, le_csSup hPKcomp.bddAbove hy⟩
  have hsub2 : Set.Icc (-((M - m) / 2)) ((M - m) / 2) ⊆ PS := by
    intro t ht
    rw [Set.mem_Icc] at ht
    refine ⟨mk2 x M, hMmem, mk2 x m, hmmem, rfl, rfl, ?_⟩
    rw [mk2_one, mk2_one, mk2_one]
    rw [abs_le]
    constructor <;> [linarith [ht.1]; linarith [ht.2]]
  calc volume PK ≤ volume (Set.Icc m M) := measure_mono hsub1
    _ = ENNReal.ofReal (M - m) := Real.volume_Icc
    _ = volume (Set.Icc (-((M - m) / 2)) ((M - m) / 2)) := by
        rw [Real.volume_Icc]
        congr 1
        ring
    _ ≤ volume PS := measure_mono hsub2

/-- The symmetrization is symmetric in the second coordinate. -/
private lemma symmSet_sym1 {K : Set E2} {p : E2} (hp : p ∈ symmSet K) :
    mk2 (p 0) (-(p 1)) ∈ symmSet K := by
  obtain ⟨u, hu, w, hw, hux, hwx, ht⟩ := hp
  exact ⟨u, hu, w, hw, by rw [mk2_zero, hux], by rw [mk2_zero, hwx],
    by rw [mk2_one, abs_neg]; exact ht⟩

/-- The symmetrization preserves symmetry in the first coordinate. -/
private lemma symmSet_preserves_sym0 {K : Set E2}
    (hKsym : ∀ p ∈ K, mk2 (-(p 0)) (p 1) ∈ K) {p : E2} (hp : p ∈ symmSet K) :
    mk2 (-(p 0)) (p 1) ∈ symmSet K := by
  obtain ⟨u, hu, w, hw, hux, hwx, ht⟩ := hp
  refine ⟨mk2 (-(u 0)) (u 1), hKsym u hu, mk2 (-(w 0)) (w 1), hKsym w hw, ?_, ?_, ?_⟩
  · rw [mk2_zero, mk2_zero, hux]
  · rw [mk2_zero, mk2_zero, hwx]
  · rw [mk2_one, mk2_one, mk2_one]
    exact ht

/-- The coordinate swap of the plane. -/
private def swap2 (p : E2) : E2 := mk2 (p 1) (p 0)

private lemma swap2_isometry : Isometry swap2 := by
  apply Isometry.of_dist_eq
  intro p q
  rw [show swap2 p = mk2 (p 1) (p 0) from rfl, show swap2 q = mk2 (q 1) (q 0) from rfl,
    mk2_dist, ← mk2_eta p, ← mk2_eta q, mk2_dist]
  rw [mk2_zero, mk2_one, mk2_zero, mk2_one]
  rw [add_comm]

private lemma swap2_swap2 (p : E2) : swap2 (swap2 p) = p := by
  rw [show swap2 p = mk2 (p 1) (p 0) from rfl,
    show swap2 (mk2 (p 1) (p 0)) = mk2 ((mk2 (p 1) (p 0)) 1) ((mk2 (p 1) (p 0)) 0) from rfl,
    mk2_zero, mk2_one, mk2_eta]

private lemma swap2_volume (A : Set E2) : volume (swap2 '' A) = volume A := by
  have h1 : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 2))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2
  calc volume (swap2 '' A) = μHE[2] (swap2 '' A) := by rw [h1]
    _ = μHE[2] A := swap2_isometry.euclideanHausdorffMeasure_image A
    _ = volume A := by rw [h1]

private lemma swap2_diam (A : Set E2) :
    Metric.diam (swap2 '' A) = Metric.diam A := by
  unfold Metric.diam
  rw [swap2_isometry.ediam_image]

/-- **Paper Theorem 4.1** (isodiametric inequality, Bieberbach):
`m(E) ≤ π (diam E / 2)²`, proven by two Steiner symmetrizations. -/
theorem isodiametric (E : Set E2) :
    volume E ≤ ENNReal.ofReal Real.pi * (Metric.ediam E / 2) ^ 2 := by
  rcases eq_or_ne (Metric.ediam E) ⊤ with htop | hbdd
  · rw [htop]
    have h2 : (⊤ : ℝ≥0∞) / 2 = ⊤ := by
      rw [ENNReal.top_div]
      norm_num
    rw [h2]
    have h3 : (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by norm_num
    rw [h3, ENNReal.mul_top (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.pi_pos)]
    exact le_top
  -- the bounded case
  have hEb : Bornology.IsBounded E := Metric.isBounded_iff_ediam_ne_top.mpr hbdd
  set K := closure E with hKdef
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hEb.closure
  have hdiamKE : Metric.diam K = Metric.diam E := by
    unfold Metric.diam
    rw [Metric.ediam_closure]
  -- the two symmetrizations
  set S1 := symmSet K with hS1
  set Q := swap2 '' S1 with hQ
  set S2 := symmSet Q with hS2
  set T := swap2 '' S2 with hT
  have hS1comp : IsCompact S1 := symmSet_isCompact hKcomp
  have hQcomp : IsCompact Q := hS1comp.image swap2_isometry.continuous
  have hS2comp : IsCompact S2 := symmSet_isCompact hQcomp
  have hTcomp : IsCompact T := hS2comp.image swap2_isometry.continuous
  -- volume chain
  have hvol : volume E ≤ volume T := by
    calc volume E ≤ volume K := measure_mono subset_closure
      _ ≤ volume S1 := symmSet_volume_le hKcomp
      _ = volume Q := (swap2_volume S1).symm
      _ ≤ volume S2 := symmSet_volume_le hQcomp
      _ = volume T := (swap2_volume S2).symm
  -- diameter chain
  have hdiam : Metric.diam T ≤ Metric.diam E := by
    calc Metric.diam T = Metric.diam S2 := swap2_diam S2
      _ ≤ Metric.diam Q := symmSet_diam_le hQcomp
      _ = Metric.diam S1 := swap2_diam S1
      _ ≤ Metric.diam K := symmSet_diam_le hKcomp
      _ = Metric.diam E := hdiamKE
  -- central symmetry of `T`
  have hTsym : ∀ p ∈ T, -p ∈ T := by
    intro p hp
    -- symmetry in coordinate 0 (coming from `symmSet_sym1` on `S2`)
    have hsym0 : mk2 (-(p 0)) (p 1) ∈ T := by
      obtain ⟨q, hq, rfl⟩ := hp
      have h1 := symmSet_sym1 (K := Q) hq
      refine ⟨mk2 (q 0) (-(q 1)), h1, ?_⟩
      show mk2 ((mk2 (q 0) (-(q 1))) 1) ((mk2 (q 0) (-(q 1))) 0)
        = mk2 (-((swap2 q) 0)) ((swap2 q) 1)
      rw [mk2_zero, mk2_one]
      rfl
    -- symmetry in coordinate 1 (coming from preserved symmetry of `Q`)
    have hQsym : ∀ r ∈ Q, mk2 (-(r 0)) (r 1) ∈ Q := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := hr
      have h2 := symmSet_sym1 (K := K) ht
      refine ⟨mk2 (t 0) (-(t 1)), h2, ?_⟩
      show mk2 ((mk2 (t 0) (-(t 1))) 1) ((mk2 (t 0) (-(t 1))) 0)
        = mk2 (-((swap2 t) 0)) ((swap2 t) 1)
      rw [mk2_zero, mk2_one]
      rfl
    have hsym1 : ∀ r ∈ T, mk2 (r 0) (-(r 1)) ∈ T := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := hr
      have h3 := symmSet_preserves_sym0 hQsym hq
      refine ⟨mk2 (-(q 0)) (q 1), h3, ?_⟩
      show mk2 ((mk2 (-(q 0)) (q 1)) 1) ((mk2 (-(q 0)) (q 1)) 0)
        = mk2 ((swap2 q) 0) (-((swap2 q) 1))
      rw [mk2_zero, mk2_one]
      rfl
    have h4 := hsym1 _ hsym0
    rw [mk2_zero, mk2_one] at h4
    have h5 : mk2 (-(p 0)) (-(p 1)) = -p := by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    rwa [h5] at h4
  -- `T` sits in the ball of radius `diam E / 2`
  have hTball : T ⊆ Metric.closedBall 0 (Metric.diam E / 2) := by
    intro p hp
    have h1 := hTsym p hp
    have h2 : dist p (-p) ≤ Metric.diam T :=
      Metric.dist_le_diam_of_mem hTcomp.isBounded hp h1
    have h3 : dist p (-p) = 2 * ‖p‖ := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul]
      norm_num
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hdiam]
  -- conclude
  have hfinal : volume E ≤ volume (Metric.closedBall (0:E2) (Metric.diam E / 2)) :=
    hvol.trans (measure_mono hTball)
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,
    EuclideanSpace.volume_ball_fin_two] at hfinal
  have hediam : Metric.ediam E = ENNReal.ofReal (Metric.diam E) := by
    unfold Metric.diam
    rw [ENNReal.ofReal_toReal hbdd]
  rw [hediam]
  have hdiv : ENNReal.ofReal (Metric.diam E) / 2 = ENNReal.ofReal (Metric.diam E / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hdiv]
  calc volume E ≤ ENNReal.ofReal (Metric.diam E / 2) ^ 2 * ENNReal.ofReal Real.pi :=
      hfinal
    _ = ENNReal.ofReal Real.pi * ENNReal.ofReal (Metric.diam E / 2) ^ 2 := mul_comm _ _



/-! **Paper Theorem 5.1** in Mathlib's raw normalization:
on the Euclidean plane, `μH[2] = (4/π) • volume`.

Proof plan: Mathlib already knows `μH[2]` is an additive Haar measure
on `E2` (instance in `Mathlib.Geometry.Euclidean.Volume.Measure`), so
`μH[2] = c⁻¹ • volume` for a constant; pin the constant by evaluating
both sides on the closed unit disk `B`:
* `volume B = π` (`EuclideanSpace.volume_ball` / `EuclideanSpace.volume_ball_fin_two`);
* `μH[2] B ≥ 4`: for any cover `{Eᵢ}` of `B`,
  `Σ (diam Eᵢ)² ≥ (4/π) Σ vol Eᵢ ≥ (4/π) vol B = 4` by `isodiametric`
  and countable subadditivity (paper Prop 5.2);
* `μH[2] B ≤ 4`: cover `B` by small disjoint disks plus a null
  remainder — the greedy disk-filling Lemma 5.3 (or Mathlib's
  Besicovitch/Vitali covering machinery,
  `Besicovitch.exists_disjoint_closedBall_covering_ae`); a disk of
  radius `r` costs `(2r)² = (4/π)·(its area)` (paper Prop 5.4). -/

/-- Splitting an `ℝ≥0∞`-valued `tsum` over a sum type. -/
private lemma tsum_sum_type {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    ∑' x, f x = (∑' a, f (Sum.inl a)) + ∑' b, f (Sum.inr b) := by
  have h1 : HasSum (fun x : Set.range (Sum.inl : α → α ⊕ β) => f x)
      (∑' a, f (Sum.inl a)) :=
    (Function.Injective.hasSum_range_iff Sum.inl_injective).mpr
      ENNReal.summable.hasSum
  have h2 : HasSum (fun x : Set.range (Sum.inr : β → α ⊕ β) => f x)
      (∑' b, f (Sum.inr b)) :=
    (Function.Injective.hasSum_range_iff Sum.inr_injective).mpr
      ENNReal.summable.hasSum
  exact (h1.add_isCompl Set.isCompl_range_inl_range_inr h2).tsum_eq

/-- Diameter bound for closed balls, in `ℝ≥0∞` form. -/
private lemma ediam_closedBall_le (x : E2) (r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  apply Metric.ediam_le
  intro y hy z hz
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
    _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hy)
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp hz)
    _ = 2 * r := by ring

/-- Diameter bound for squares, in `ℝ≥0∞` form. -/
private lemma ediam_closedSquare_le (z₀ : E2) {t : ℝ} (ht : 0 ≤ t) :
    Metric.ediam (closedSquare z₀ t) ≤ ENNReal.ofReal (t * Real.sqrt 2) := by
  calc Metric.ediam (closedSquare z₀ t)
      ≤ Metric.ediam (Metric.closedBall z₀ (t * Real.sqrt 2 / 2)) :=
        Metric.ediam_mono (closedSquare_subset_closedBall z₀ ht)
    _ ≤ ENNReal.ofReal (2 * (t * Real.sqrt 2 / 2)) :=
        ediam_closedBall_le _ _
    _ = ENNReal.ofReal (t * Real.sqrt 2) := by ring_nf

/-- Volume-null sets admit square covers of arbitrarily small diameter
and arbitrarily small total Hausdorff price (paper: subdividing a cheap
open cover; here via `dyadic_decomposition`). -/
private lemma null_cover {Z : Set E2} (hZ : volume Z = 0) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ w : ℕ → Set E2, Z ⊆ (⋃ m, w m) ∧
      (∀ m, Metric.ediam (w m) ≤ ENNReal.ofReal δ) ∧
      ∑' m, Metric.ediam (w m) ^ 2 ≤ ENNReal.ofReal η := by
  obtain ⟨V, hZV, hVopen, hVvol⟩ := Set.exists_isOpen_lt_of_lt Z
    (ENNReal.ofReal (η / 4)) (by rw [hZ]; positivity)
  rcases Set.eq_empty_or_nonempty V with rfl | hVne
  · refine ⟨fun _ => ∅, by simpa using hZV, ?_, ?_⟩
    · intro m
      simp
    · simp
  obtain ⟨z, t, hprop, hdisj, hunion⟩ := dyadic_decomposition hVopen hVne
    (show 0 < δ / 2 by positivity)
  refine ⟨fun m => closedSquare (z m) (t m), ?_, ?_, ?_⟩
  · rw [hunion]
    exact hZV
  · intro m
    calc Metric.ediam (closedSquare (z m) (t m))
        ≤ ENNReal.ofReal (t m * Real.sqrt 2) :=
          ediam_closedSquare_le _ (hprop m).1.le
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          have h2 : Real.sqrt 2 ≤ 2 := by
            have := Real.sqrt_le_sqrt (show (2:ℝ) ≤ 4 by norm_num)
            rwa [show Real.sqrt 4 = 2 by
              rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
          nlinarith [(hprop m).2.1, (hprop m).1.le, Real.sqrt_nonneg 2]
  · -- total price: `Σ 2 t² = 2 Σ vol ≤ 2 vol V ≤ η/2`
    have hstep : ∀ m, Metric.ediam (closedSquare (z m) (t m)) ^ 2
        ≤ 2 * volume (closedSquare (z m) (t m)) := by
      intro m
      rw [volume_closedSquare _ (hprop m).1.le]
      calc Metric.ediam (closedSquare (z m) (t m)) ^ 2
          ≤ ENNReal.ofReal (t m * Real.sqrt 2) ^ 2 := by
            exact pow_le_pow_left' (ediam_closedSquare_le _ (hprop m).1.le) 2
        _ = 2 * ENNReal.ofReal (t m ^ 2) := by
            rw [← ENNReal.ofReal_pow (mul_nonneg (hprop m).1.le (Real.sqrt_nonneg 2))]
            rw [show (t m * Real.sqrt 2) ^ 2 = 2 * t m ^ 2 by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring]
            rw [ENNReal.ofReal_mul (by norm_num)]
            norm_num
    have hvolsum : ∑' m, volume (closedSquare (z m) (t m)) ≤ volume V := by
      have hae : ∀ m, volume (closedSquare (z m) (t m))
          = volume (interior (closedSquare (z m) (t m))) := by
        intro m
        apply le_antisymm ?_ (measure_mono interior_subset)
        calc volume (closedSquare (z m) (t m))
            ≤ volume (interior (closedSquare (z m) (t m))
              ∪ (closedSquare (z m) (t m) \ interior (closedSquare (z m) (t m)))) := by
              refine measure_mono fun x hx => ?_
              by_cases h : x ∈ interior (closedSquare (z m) (t m))
              · exact Set.mem_union_left _ h
              · exact Set.mem_union_right _ ⟨hx, h⟩
          _ ≤ volume (interior (closedSquare (z m) (t m)))
              + volume (closedSquare (z m) (t m)
                \ interior (closedSquare (z m) (t m))) := measure_union_le _ _
          _ = volume (interior (closedSquare (z m) (t m))) := by
              rw [volume_frontier_closedSquare _ (hprop m).1.le, add_zero]
      calc ∑' m, volume (closedSquare (z m) (t m))
          = ∑' m, volume (interior (closedSquare (z m) (t m))) := by
            exact tsum_congr hae
        _ = volume (⋃ m, interior (closedSquare (z m) (t m))) := by
            rw [measure_iUnion ?_ fun m => isOpen_interior.measurableSet]
            intro m n hmn
            exact Set.disjoint_iff_inter_eq_empty.mpr (hdisj hmn)
        _ ≤ volume V := by
            apply measure_mono
            rw [← hunion]
            exact Set.iUnion_mono fun m => interior_subset
    calc ∑' m, Metric.ediam (closedSquare (z m) (t m)) ^ 2
        ≤ ∑' m, 2 * volume (closedSquare (z m) (t m)) := ENNReal.tsum_le_tsum hstep
      _ = 2 * ∑' m, volume (closedSquare (z m) (t m)) := ENNReal.tsum_mul_left
      _ ≤ 2 * ENNReal.ofReal (η / 4) := by
          exact mul_le_mul_right (hvolsum.trans hVvol.le) 2
      _ ≤ ENNReal.ofReal η := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          linarith

/-- One Besicovitch stage: countably many disjoint closed balls of radius
`< 1/(n+1)` inside the unit ball, plus cheap squares `w` covering the
null remainder. -/
private lemma exists_besicovitch_stage (n : ℕ) :
    ∃ (T : Set E2) (rad : E2 → ℝ) (w : ℕ → Set E2),
      T.Countable ∧
      (∀ x ∈ T, 0 < rad x ∧ rad x < 1 / (n + 1)
        ∧ Metric.closedBall x (rad x) ⊆ Metric.ball (0 : E2) 1) ∧
      T.PairwiseDisjoint (fun x => Metric.closedBall x (rad x)) ∧
      (Metric.ball (0 : E2) 1
        ⊆ (⋃ x ∈ T, Metric.closedBall x (rad x)) ∪ ⋃ m, w m) ∧
      (∀ m, Metric.ediam (w m) ≤ ENNReal.ofReal (1 / (n + 1))) ∧
      ∑' m, Metric.ediam (w m) ^ 2 ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have hn1 : (0:ℝ) < 1 / (n + 1) := by positivity
  obtain ⟨T, rad, hTc, hTsub, hTrad, hTnull, hTdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure E2)
      (fun x => Set.Ioo 0 (1 - dist x 0)) (Metric.ball 0 1)
      (fun x hx δ hδ => by
        have hd : dist x 0 < 1 := Metric.mem_ball.mp hx
        refine ⟨min ((1 - dist x 0) / 2) (δ / 2), ⟨?_, ?_⟩, ?_, ?_⟩
        · exact lt_min (by linarith) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · exact lt_min (by linarith) (by linarith)
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
      (fun _ => 1 / (n + 1)) (fun _ _ => hn1)
  obtain ⟨w, hwsub, hwdiam, hwsum⟩ := null_cover hTnull hn1 hn1
  refine ⟨T, rad, w, hTc, ?_, hTdisj, ?_, hwdiam, hwsum⟩
  · intro x hx
    obtain ⟨hfx, hlt⟩ := hTrad x hx
    have hd : dist x 0 < 1 := Metric.mem_ball.mp (hTsub hx)
    refine ⟨hfx.1, hlt.2, ?_⟩
    intro y hy
    rw [Metric.mem_ball]
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ rad x + dist x 0 := add_le_add (Metric.mem_closedBall.mp hy) le_rfl
      _ < (1 - dist x 0) + dist x 0 := by
          have := hfx.2
          linarith
      _ = 1 := by ring
  · intro y hy
    by_cases h : y ∈ ⋃ x ∈ T, Metric.closedBall x (rad x)
    · exact Set.mem_union_left _ h
    · refine Set.mem_union_right _ (hwsub ⟨hy, h⟩)

/-- Disjoint closed balls inside the unit ball have total squared
diameter at most `4`: `Σ (2r)² = (4/π)·Σ πr² = (4/π)·vol(⊔ balls)
≤ (4/π)·π` (the geometric heart of paper Prop 5.4). -/
private lemma tsum_ediam_sq_le_four {T : Set E2} {rad : E2 → ℝ}
    (hTc : T.Countable)
    (hsub : ∀ x ∈ T, Metric.closedBall x (rad x) ⊆ Metric.ball (0 : E2) 1)
    (hdisj : T.PairwiseDisjoint fun x => Metric.closedBall x (rad x)) :
    (∑' i : ↥T, Metric.ediam (Metric.closedBall (i : E2) (rad i)) ^ (2:ℕ))
      ≤ ENNReal.ofReal 4 := by
  haveI := hTc.to_subtype
  have hb1 : ∀ i : ↥T,
      Metric.ediam (Metric.closedBall (i : E2) (rad i)) ^ (2:ℕ)
      ≤ ENNReal.ofReal 4 * ENNReal.ofReal (rad i) ^ 2 := by
    intro i
    calc Metric.ediam (Metric.closedBall (i : E2) (rad i)) ^ (2:ℕ)
        ≤ ENNReal.ofReal (2 * rad i) ^ 2 :=
          pow_le_pow_left' (ediam_closedBall_le _ _) 2
      _ = ENNReal.ofReal 4 * ENNReal.ofReal (rad i) ^ 2 := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_pow]
          norm_num
  have hvol : (∑' i : ↥T, ENNReal.ofReal (rad i) ^ 2)
      * ENNReal.ofReal Real.pi ≤ ENNReal.ofReal Real.pi := by
    have hveq : ∀ i : ↥T, ENNReal.ofReal (rad i) ^ 2 * ENNReal.ofReal Real.pi
        = volume (Metric.closedBall (i : E2) (rad i)) := by
      intro i
      rw [Measure.addHaar_closedBall_eq_addHaar_ball, EuclideanSpace.volume_ball_fin_two]
    calc (∑' i : ↥T, ENNReal.ofReal (rad i) ^ 2) * ENNReal.ofReal Real.pi
        = ∑' i : ↥T, volume (Metric.closedBall (i : E2) (rad i)) := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr hveq
      _ = volume (⋃ x ∈ T, Metric.closedBall x (rad x)) :=
          (measure_biUnion hTc hdisj
            fun x _ => Metric.isClosed_closedBall.measurableSet).symm
      _ ≤ volume (Metric.ball (0:E2) 1) := by
          apply measure_mono
          exact Set.iUnion₂_subset fun x hx => hsub x hx
      _ = ENNReal.ofReal 1 ^ 2 * ENNReal.ofReal Real.pi :=
          EuclideanSpace.volume_ball_fin_two 0 1
      _ = ENNReal.ofReal Real.pi := by norm_num
  have hsum1 : (∑' i : ↥T, ENNReal.ofReal (rad i) ^ 2) ≤ 1 := by
    have hπ0 : ENNReal.ofReal Real.pi ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.pi_pos
    have h1 : (∑' i : ↥T, ENNReal.ofReal (rad i) ^ 2)
        * ENNReal.ofReal Real.pi ≤ 1 * ENNReal.ofReal Real.pi := by
      rw [one_mul]
      exact hvol
    exact (ENNReal.mul_le_mul_iff_left hπ0 ENNReal.ofReal_ne_top).mp h1
  calc (∑' i : ↥T, Metric.ediam (Metric.closedBall (i : E2) (rad i)) ^ (2:ℕ))
      ≤ ∑' i : ↥T, ENNReal.ofReal 4 * ENNReal.ofReal (rad i) ^ 2 :=
        ENNReal.tsum_le_tsum hb1
    _ = ENNReal.ofReal 4 * ∑' i : ↥T, ENNReal.ofReal (rad i) ^ 2 :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal 4 * 1 := mul_le_mul_right hsum1 _
    _ = ENNReal.ofReal 4 := mul_one _

/-- The Besicovitch scales tend to zero. -/
private lemma tendsto_ofReal_two_div_atTop :
    Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 / (n + 1))) Filter.atTop
      (nhds 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ => 2 * (1 / ((n:ℝ) + 1))) Filter.atTop
      (nhds (2 * 0)) :=
    Filter.Tendsto.const_mul 2 tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at h0
  have h0' : (fun n : ℕ => 2 * (1 / ((n:ℝ) + 1)))
      = fun n : ℕ => 2 / ((n:ℝ) + 1) := by
    funext n
    rw [mul_one_div]
  rw [h0'] at h0
  have h2 := ENNReal.tendsto_ofReal h0
  rwa [ENNReal.ofReal_zero] at h2

/-- The stage prices `4 + 1/(n+1)` converge down to `4` in liminf. -/
private lemma liminf_four_add_one_div :
    Filter.liminf (fun n : ℕ =>
      ENNReal.ofReal 4 + ENNReal.ofReal (1 / (n + 1))) Filter.atTop
      = ENNReal.ofReal 4 := by
  apply Filter.Tendsto.liminf_eq
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  have h3 := Filter.Tendsto.const_add (ENNReal.ofReal 4) h2
  rwa [add_zero] at h3

/-- The Besicovitch upper bound: `μH[2](B(0,1)) ≤ 4` (paper Prop 5.4:
covers by disjoint small disks cost their area, `(2r)² = (4/π)·πr²`). -/
private lemma hausdorff_ball_le :
    μH[(2:ℝ)] (Metric.ball (0 : E2) 1) ≤ ENNReal.ofReal 4 := by
  classical
  choose T rad w hTc hgood hdisj hcover hwdiam hwsum using exists_besicovitch_stage
  haveI hcnt : ∀ n : ℕ, Countable ↥(T n) := fun n => (hTc n).to_subtype
  -- Apply the liminf bound with the combined families.
  have hbound := hausdorffMeasure_le_liminf_tsum (2:ℝ) (Metric.ball (0:E2) 1)
    (l := Filter.atTop) (r := fun n : ℕ => ENNReal.ofReal (2 / (n + 1)))
    tendsto_ofReal_two_div_atTop
    (t := fun n => Sum.elim
      (fun i : ↥(T n) => Metric.closedBall (i : E2) (rad n i)) (w n))
    (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun n => ?_)
  · refine le_trans hbound ?_
    -- Each total price is at most `4 + 1/(n+1)`.
    have hFle : ∀ n : ℕ, (∑' i : ↥(T n) ⊕ ℕ,
        Metric.ediam (Sum.elim
          (fun i : ↥(T n) => Metric.closedBall (i : E2) (rad n i)) (w n) i) ^ (2:ℝ))
        ≤ ENNReal.ofReal 4 + ENNReal.ofReal (1 / (n + 1)) := by
      intro n
      have hrw : ∀ i : ↥(T n) ⊕ ℕ,
          Metric.ediam (Sum.elim
            (fun i : ↥(T n) => Metric.closedBall (i : E2) (rad n i)) (w n) i) ^ (2:ℝ)
          = Metric.ediam (Sum.elim
            (fun i : ↥(T n) => Metric.closedBall (i : E2) (rad n i)) (w n) i) ^ (2:ℕ) := by
        intro i
        rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
      simp_rw [hrw]
      rw [tsum_sum_type]
      exact add_le_add
        (tsum_ediam_sq_le_four (hTc n) (fun x hx => (hgood n x hx).2.2) (hdisj n))
        (hwsum n)
    calc Filter.liminf (fun n : ℕ => ∑' i : ↥(T n) ⊕ ℕ,
          Metric.ediam (Sum.elim
            (fun i : ↥(T n) => Metric.closedBall (i : E2) (rad n i)) (w n) i) ^ (2:ℝ))
          Filter.atTop
        ≤ Filter.liminf (fun n : ℕ =>
            ENNReal.ofReal 4 + ENNReal.ofReal (1 / (n + 1))) Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hFle)
      _ = ENNReal.ofReal 4 := liminf_four_add_one_div
  · -- diameters bounded by the scale
    intro i
    rcases i with i | m
    · have h2 := (hgood n i i.2).2.1
      calc Metric.ediam (Metric.closedBall (i : E2) (rad n i))
          ≤ ENNReal.ofReal (2 * rad n i) := ediam_closedBall_le _ _
        _ ≤ ENNReal.ofReal (2 / (n + 1)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [show (2:ℝ) / ((n:ℝ) + 1) = 2 * (1 / ((n:ℝ) + 1)) by rw [mul_one_div]]
            linarith [h2]
    · calc Metric.ediam (w n m) ≤ ENNReal.ofReal (1 / (n + 1)) := hwdiam n m
        _ ≤ ENNReal.ofReal (2 / (n + 1)) := by
            apply ENNReal.ofReal_le_ofReal
            gcongr
            norm_num
  · -- the combined family covers
    intro y hy
    rw [Set.iUnion_sumElim]
    rcases hcover n hy with h | h
    · obtain ⟨x, hxT, hxball⟩ := Set.mem_iUnion₂.mp h
      exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨⟨x, hxT⟩, hxball⟩)
    · exact Set.mem_union_right _ h

theorem hausdorffMeasure_two_eq_smul_volume :
    (μH[2] : Measure E2) = ENNReal.ofReal (4 / Real.pi) • volume := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Lower bound: `(4/π)•volume ≤ μH[2]`, from the isodiametric inequality.
  have hlow : (ENNReal.ofReal (4 / Real.pi) • volume : Measure E2) ≤ μH[(2:ℝ)] := by
    apply le_hausdorffMeasure _ _ 1 one_pos
    intro u _
    rw [Measure.smul_apply, smul_eq_mul]
    calc ENNReal.ofReal (4 / Real.pi) * volume u
        ≤ ENNReal.ofReal (4 / Real.pi)
          * (ENNReal.ofReal Real.pi * (Metric.ediam u / 2) ^ 2) :=
          mul_le_mul_right (isodiametric u) _
      _ = Metric.ediam u ^ (2:ℝ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show 4 / Real.pi * Real.pi = 4 by field_simp, ENNReal.ofReal_ofNat,
            div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
            show ((2:ℝ≥0∞)) ^ 2 = 4 by norm_num,
            mul_comm (Metric.ediam u ^ 2) _, ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
            show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
  -- `μH[2]` of the unit ball is exactly 4.
  have hball_ge : ENNReal.ofReal 4 ≤ μH[(2:ℝ)] (Metric.ball (0:E2) 1) := by
    have h1 := hlow (Metric.ball (0:E2) 1)
    rw [Measure.smul_apply, smul_eq_mul, EuclideanSpace.volume_ball_fin_two] at h1
    calc ENNReal.ofReal 4
        = ENNReal.ofReal (4 / Real.pi) * (ENNReal.ofReal 1 ^ 2 * ENNReal.ofReal Real.pi) := by
          rw [ENNReal.ofReal_one, one_pow, one_mul,
            ← ENNReal.ofReal_mul (by positivity),
            show 4 / Real.pi * Real.pi = 4 by field_simp]
      _ ≤ μH[(2:ℝ)] (Metric.ball (0:E2) 1) := h1
  have hball : μH[(2:ℝ)] (Metric.ball (0:E2) 1) = ENNReal.ofReal 4 :=
    le_antisymm hausdorff_ball_le hball_ge
  -- Pin the abstract Haar scalar.
  have key : (volume : Measure E2)
      = addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          μH[(((2:ℕ)):ℝ)] • μH[(((2:ℕ)):ℝ)] :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set c := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    μH[(((2:ℕ)):ℝ)] with hcdef
  simp only [Nat.cast_ofNat] at key
  have hkey_ball := congrArg (fun m : Measure E2 => m (Metric.ball 0 1)) key
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hkey_ball
  rw [EuclideanSpace.volume_ball_fin_two, hball] at hkey_ball
  have hcval : (c : ℝ≥0∞) = ENNReal.ofReal (Real.pi / 4) := by
    have h4ne : (ENNReal.ofReal (4:ℝ)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      norm_num
    apply (ENNReal.mul_left_inj h4ne ENNReal.ofReal_ne_top).mp
    calc (c : ℝ≥0∞) * ENNReal.ofReal 4
        = ENNReal.ofReal 1 ^ 2 * ENNReal.ofReal Real.pi := hkey_ball.symm
      _ = ENNReal.ofReal (Real.pi / 4) * ENNReal.ofReal 4 := by
          rw [ENNReal.ofReal_one, one_pow, one_mul,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  -- Conclude the measure identity.
  apply Measure.ext
  intro A _
  have hAeq := congrArg (fun m : Measure E2 => m A) key
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hAeq
  rw [hcval] at hAeq
  rw [Measure.smul_apply, smul_eq_mul, hAeq, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    show 4 / Real.pi * (Real.pi / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- The scalar in Mathlib's `proof_wanted
addHaarScalarFactor_hausdorffMeasure_eq`, in dimension 2: `μHE[2]` is
`(π/4) • μH[2]` on **every** metric space — i.e. `μHE[2]` *is* the
paper's ℋ² of Definition 2.1 (gauge `π (diam/2)² = (π/4) diam²`).
Follows from `hausdorffMeasure_two_eq_smul_volume` by unfolding
`euclideanHausdorffMeasure_def` and `addHaarScalarFactor`. -/
theorem euclideanHausdorffMeasure_two_eq {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (μHE[2] : Measure X) = ENNReal.ofReal (Real.pi / 4) • μH[2] := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Work in the ℕ-cast index, where Mathlib's Haar instance for `μH`
  -- on Euclidean space lives; convert to the plain-numeral index at
  -- the very end.
  have key : (volume : Measure E2)
      = addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          μH[(((2:ℕ)):ℝ)] • μH[(((2:ℕ)):ℝ)] :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hflat : (μH[(((2:ℕ)):ℝ)] : Measure E2)
      = ENNReal.ofReal (4 / Real.pi) • volume := by
    simp only [Nat.cast_ofNat]
    exact hausdorffMeasure_two_eq_smul_volume
  set c := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    μH[(((2:ℕ)):ℝ)] with hcdef
  rw [hflat] at key
  -- Pin the scalar by evaluating on a ball.
  have hball := congrArg (fun μ : Measure E2 => μ (Metric.ball 0 1)) key
  simp only [ENNReal.smul_def, Measure.smul_apply, smul_eq_mul] at hball
  have hvol_pos : 0 < (volume : Measure E2) (Metric.ball 0 1) :=
    Metric.measure_ball_pos _ _ one_pos
  have hvol_ne_top : (volume : Measure E2) (Metric.ball 0 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hscalar : (c : ℝ≥0∞) * ENNReal.ofReal (4 / Real.pi) = 1 := by
    have hv : ((c : ℝ≥0∞) * ENNReal.ofReal (4 / Real.pi))
          * (volume : Measure E2) (Metric.ball 0 1)
        = 1 * (volume : Measure E2) (Metric.ball 0 1) := by
      rw [one_mul, mul_assoc]
      exact hball.symm
    exact (ENNReal.mul_left_inj hvol_pos.ne' hvol_ne_top).mp hv
  have hcval : (c : ℝ≥0∞) = ENNReal.ofReal (Real.pi / 4) := by
    have := ENNReal.eq_inv_of_mul_eq_one_left hscalar
    rw [this, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  -- Unfold the definition of `μHE[2]` and substitute.
  rw [Measure.euclideanHausdorffMeasure_def, ENNReal.smul_def, ← hcdef, hcval]
  simp only [Nat.cast_ofNat]

/-- **Paper Theorem 1.1, raw-gauge form**: with Mathlib's unnormalized
`μH[2]`, the area formula reads
`μH[2](Γ_f) = (4/π) ∫_U √(1 + |∇f|²)`.
One-line consequence of `area_formula` and
`euclideanHausdorffMeasure_two_eq`. -/
theorem area_formula_hausdorffMeasure {U : Set E2} {f : E2 → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    μH[2] (graph f U)
      = ENNReal.ofReal (4 / Real.pi) * ∫⁻ z in U, ENNReal.ofReal (jac f z) := by
  have h := area_formula hU hf
  rw [euclideanHausdorffMeasure_two_eq, Measure.smul_apply, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    (show 4 / Real.pi * (Real.pi / 4) = 1 by field_simp),
    ENNReal.ofReal_one, one_mul]

end GraphAreaFull

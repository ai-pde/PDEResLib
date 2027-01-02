import PDEResLib.EllipticRegularity.Kinetic.Schauder.Polynomials

/-!
# Two-sided kinetic cylinders

The cylinders `|t − t₀| < r²`, `|x − x₀ − (t − t₀) v₀| < r³`, `|v − v₀| < r` are the images of the
unit ball under the Galilean scalings. They are open, and the cylinders around two points are
contained in each other after doubling the radius, for both orders of the two times.

## Main results

* `twoSidedKinetic`, `cylTwo`: the cylinder geometry and the cylinders.
* `cylTwo_subset_cylTwo_two_mul`, `mem_cyl_or_mem_cyl`: cylinders around two points, and the
  relation to the cylinders with a final time.
* `twoSidedAffineSpace`, `exists_twoSided_affine_coeff_le`: the approximation space of affine
  functions of the velocity, and the bound of their coefficients.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Two-sided kinetic cylinders**: the images of the unit ball of phase space under the Galilean
scalings. They contain the times `|t − t₀| < r²`. -/
def twoSidedKinetic (d : ℕ) : CylinderGeometry (Phase d) volume where
  cyl z r := {q | |q.1 - z.1| < r ^ 2 ∧ ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < r ^ 3 ∧
    ‖q.2.2 - z.2.2‖ < r}
  origin := 0
  map := (kinetic d).map
  dim := (kinetic d).dim
  dim_nonneg := (kinetic d).dim_nonneg
  measurableSet_cyl _ _ := by
    simp only [Set.ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
  cyl_mono z r r' h q := by
    rintro ⟨h1, h2, h3⟩
    have hr : 0 < r := (norm_nonneg _).trans_lt h3
    exact ⟨h1.trans_le (by gcongr), h2.trans_le (by gcongr), h3.trans_le h⟩
  measurableEmbedding_map := (kinetic d).measurableEmbedding_map
  surjective_map := (kinetic d).surjective_map
  map_cyl z r ρ hr _ := by
    have h (p : Phase d) : (|((kinetic d).map z r p).1 - z.1| < (r * ρ) ^ 2 ∧
        ‖((kinetic d).map z r p).2.1 - z.2.1 - (((kinetic d).map z r p).1 - z.1) • z.2.2‖ <
          (r * ρ) ^ 3 ∧ ‖((kinetic d).map z r p).2.2 - z.2.2‖ < r * ρ) ↔
        |p.1| < ρ ^ 2 ∧ ‖p.2.1‖ < ρ ^ 3 ∧ ‖p.2.2‖ < ρ := by
      have h1 : z.2.1 + r ^ 3 • p.2.1 + (r ^ 2 * p.1) • z.2.2 - z.2.1 - (r ^ 2 * p.1) • z.2.2 =
        r ^ 3 • p.2.1 := by abel
      simp only [kinetic, add_sub_cancel_left, h1, abs_mul, abs_pow, abs_of_pos hr, mul_pow,
        mul_lt_mul_iff_right₀ (pow_pos hr 2), norm_smul_lt_mul_iff hr,
        norm_smul_lt_mul_iff (pow_pos hr 3)]
    ext q
    obtain ⟨p, rfl⟩ := (kinetic d).surjective_map z r hr q
    rw [((kinetic d).measurableEmbedding_map z r hr).injective.mem_set_image]
    simpa using (h p).symm
  map_measure := (kinetic d).map_measure
  measure_cyl_pos := (kinetic d).measure_cyl_pos.trans_le <| measure_mono fun q hq ↦ by
    have hq : q ∈ cyl 0 1 := hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hq
    exact ⟨abs_lt.2 ⟨by linarith, (sub_nonpos.2 h2).trans_lt (by simp)⟩, h3, h4⟩
  measure_cyl_lt_top := (measure_mono (t := ball 0 1) fun q hq ↦ by
    have h : |q.1 - 0| < 1 ^ 2 ∧ ‖q.2.1 - 0 - (q.1 - 0) • (0 : EuclideanSpace ℝ (Fin d))‖ < 1 ^ 3 ∧
      ‖q.2.2 - 0‖ < 1 := hq
    simpa [Prod.norm_def] using h).trans_lt measure_ball_lt_top
  cyl_subset z hz r hr0 hr q hq := by
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at hz hq ⊢
    obtain ⟨hz1, hz2, hz3⟩ := hz
    obtain ⟨h1, h2, h3⟩ := hq
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 8 := by nlinarith
    have hst : |q.1 - z.1| * ‖z.2.2‖ ≤ 1 / 4 * (1 / 2) := by gcongr; linarith
    have h4 := norm_add₃_le (a := q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2) (b := z.2.1)
      (c := (q.1 - z.1) • z.2.2)
    rw [show q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2 + z.2.1 + (q.1 - z.1) • z.2.2 = q.2.1 by abel,
      norm_smul, Real.norm_eq_abs] at h4
    refine ⟨?_, by linarith, ?_⟩
    · linarith [abs_sub_abs_le_abs_sub q.1 z.1]
    · linarith [norm_sub_norm_le q.2.2 z.2.2]

/-- The two-sided kinetic cylinder with the center `z` and the radius `r`. -/
abbrev cylTwo (z : Phase d) (r : ℝ) : Set (Phase d) := (twoSidedKinetic d).cyl z r

/-- Membership in a two-sided cylinder. -/
theorem mem_cylTwo {z q : Phase d} {r : ℝ} :
    q ∈ cylTwo z r ↔ |q.1 - z.1| < r ^ 2 ∧ ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < r ^ 3 ∧
      ‖q.2.2 - z.2.2‖ < r :=
  Iff.rfl

/-- The unit cylinder is the unit ball. -/
theorem cylTwo_zero_one : cylTwo (0 : Phase d) 1 = ball 0 1 := by
  ext q
  simp [mem_cylTwo, Prod.norm_def]

/-- Two-sided cylinders are open. -/
theorem isOpen_cylTwo (z : Phase d) (r : ℝ) : IsOpen (cylTwo z r) := by
  change IsOpen {q : Phase d | |q.1 - z.1| < r ^ 2 ∧
    ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < r ^ 3 ∧ ‖q.2.2 - z.2.2‖ < r}
  simp only [ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))

/-- The cylinders with the final time `t₀` lie in the two-sided cylinders. -/
theorem cyl_subset_cylTwo (z : Phase d) (r : ℝ) : cyl z r ⊆ cylTwo z r := fun q hq ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hq
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h3, h4⟩

/-- A cylinder around a point of a cylinder with the same radius lies in the cylinder with twice the
radius. -/
theorem cylTwo_subset_cylTwo_two_mul {z w : Phase d} {r : ℝ} (hw : w ∈ cylTwo z r) :
    cylTwo w r ⊆ cylTwo z (2 * r) := fun q ⟨h1, h2, h3⟩ ↦ by
  obtain ⟨k1, k2, k3⟩ := hw
  have hr : 0 < r := (norm_nonneg _).trans_lt h3
  have h4 : ‖(q.1 - w.1) • (w.2.2 - z.2.2)‖ ≤ r ^ 2 * r := by rw [norm_smul]; gcongr; exact h1.le
  refine ⟨(abs_sub_le q.1 w.1 z.1).trans_lt (by nlinarith), ?_,
    (norm_sub_le_norm_sub_add_norm_sub q.2.2 w.2.2 z.2.2).trans_lt (by linarith)⟩
  have h5 := norm_add₃_le (a := q.2.1 - w.2.1 - (q.1 - w.1) • w.2.2)
    (b := w.2.1 - z.2.1 - (w.1 - z.1) • z.2.2) (c := (q.1 - w.1) • (w.2.2 - z.2.2))
  have e : q.2.1 - w.2.1 - (q.1 - w.1) • w.2.2 + (w.2.1 - z.2.1 - (w.1 - z.1) • z.2.2) +
    (q.1 - w.1) • (w.2.2 - z.2.2) = q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2 := by module
  rw [e] at h5
  nlinarith [pow_pos hr 3]

/-- Small cylinders around the points of the half cylinder lie in the cylinder. -/
theorem cylTwo_subset_of_mem_half {z₀ z : Phase d} {R ρ : ℝ} (hz : z ∈ cylTwo z₀ (R / 2))
    (hρ : ρ ≤ R / 2) : cylTwo z ρ ⊆ cylTwo z₀ R :=
  ((twoSidedKinetic d).cyl_mono z hρ).trans
    ((cylTwo_subset_cylTwo_two_mul hz).trans_eq (by rw [mul_div_cancel₀ R two_ne_zero]))

/-- If `q` lies in the two-sided cylinder with the center `z`, then one of the points lies in the
cylinder of twice the radius whose final time is the time of the other point. -/
theorem mem_cyl_or_mem_cyl {z q : Phase d} {r : ℝ} (hq : q ∈ cylTwo z r) :
    q ∈ cyl z (2 * r) ∨ z ∈ cyl q (2 * r) := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hr : 0 < r := (norm_nonneg _).trans_lt h3
  have r2 := pow_pos hr 2
  have r3 := pow_pos hr 3
  rw [abs_lt] at h1
  rcases le_total q.1 z.1 with h | h
  · exact .inl (mem_cyl.2 ⟨by nlinarith, h, by nlinarith, by linarith⟩)
  · refine .inr (mem_cyl.2 ⟨by nlinarith, h, ?_, by rw [norm_sub_rev]; linarith⟩)
    have h4 : ‖(q.1 - z.1) • (q.2.2 - z.2.2)‖ ≤ r ^ 2 * r := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h)]
      gcongr
      exact h1.2.le
    have e : z.2.1 - q.2.1 - (z.1 - q.1) • q.2.2 =
      (q.1 - z.1) • (q.2.2 - z.2.2) - (q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2) := by module
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by nlinarith)

/-! ### Affine functions of the velocity -/

/-- Affine functions of the velocity are bounded on the unit cylinder. -/
private theorem memLp_velocityAffineFun (s : ℝ≥0∞)
    (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    MemLp (velocityAffineFun d v) s ((twoSidedKinetic d).avgMeasure 0 1) := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := twoSidedKinetic d) 0 one_pos
  have hc : Continuous (velocityAffineFun d v) := by
    change Continuous fun y : Phase d ↦ v.1 + v.2 y.2.2
    fun_prop
  refine .of_bound hc.aestronglyMeasurable (|v.1| + ‖v.2‖ * 1) ?_
  rw [CylinderGeometry.ae_avgMeasure_iff _ one_pos]
  filter_upwards [ae_restrict_mem ((twoSidedKinetic d).measurableSet_cyl 0 1)] with y hy
  have h1 := (mem_cylTwo.1 hy).2.2.le
  rw [Prod.snd_zero, Prod.snd_zero, sub_zero] at h1
  exact (norm_add_le _ _).trans (add_le_add le_rfl (v.2.le_opNorm_of_le h1))

/-- An affine function of the velocity is determined by its values on the unit cylinder. -/
private theorem eq_zero_of_velocityAffineFun (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (h : velocityAffineFun d v =ᵐ[(twoSidedKinetic d).avgMeasure 0 1] 0) : v = 0 := by
  have h1 := (kineticAffineSpace d le_rfl).eq_zero_of_ae _ ⟨v, rfl⟩
    ((CylinderGeometry.ae_avgMeasure_iff _ one_pos).2 (ae_restrict_of_ae_restrict_of_subset
      (cyl_subset_cylTwo 0 1) ((CylinderGeometry.ae_avgMeasure_iff _ one_pos).1 h)))
  have h2 (w : EuclideanSpace ℝ (Fin d)) : v.1 + v.2 w = 0 := congrFun h1 (0, 0, w)
  have h3 : v.1 = 0 := by simpa using h2 0
  exact Prod.ext h3 (ContinuousLinearMap.ext fun w ↦ by simpa [h3] using h2 w)

/-- The **approximation space of affine functions of the velocity** on two-sided cylinders. -/
def twoSidedAffineSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ApproximationSpace (twoSidedKinetic d) s 1 := by
  refine ApproximationSpace.ofLinearMap hs (velocityAffineFun d) (memLp_velocityAffineFun s)
    eq_zero_of_velocityAffineFun (fun v z r _ ↦ ⟨_, velocityAffineFun_comp_map v z r⟩)
    fun v r hr hr1 ↦ ⟨_, velocityAffineFun_comp_map v _ r, ?_⟩
  change ‖v‖ ≤ r ^ (-1 : ℝ) * ‖(v.1 + v.2 0, r • v.2)‖
  rw [map_zero, add_zero]
  exact norm_affineCoeff_le v.1 v.2 hr hr1

/-- The elements of the space are the functions `c + l(v − v₀)`, for any center. -/
theorem mem_twoSidedAffineSpace {s : ℝ≥0∞} {hs : 1 ≤ s} {p : Phase d → ℝ} (z : Phase d) :
    p ∈ (twoSidedAffineSpace d hs).carrier ↔
      ∃ w : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), (fun y ↦ w.1 + w.2 (y.2.2 - z.2.2)) = p := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(v.1 + v.2 z.2.2, v.2), funext fun y ↦ ?_⟩
    change v.1 + v.2 z.2.2 + v.2 (y.2.2 - z.2.2) = v.1 + v.2 y.2.2
    rw [map_sub]
    ring
  · rintro ⟨w, rfl⟩
    refine ⟨(w.1 - w.2 z.2.2, w.2), funext fun y ↦ ?_⟩
    change w.1 - w.2 z.2.2 + w.2 y.2.2 = w.1 + w.2 (y.2.2 - z.2.2)
    rw [map_sub]
    ring

/-- **The coefficients of an affine function of the velocity** are bounded by its average on a
two-sided cylinder. -/
theorem exists_twoSided_affine_coeff_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Phase d) (r c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      ENNReal.ofReal (max |c| (r * ‖l‖)) ≤ ENNReal.ofReal K *
        eLpNorm (fun y : Phase d ↦ c + l (y.2.2 - z.2.2)) s
          ((twoSidedKinetic d).avgMeasure z r) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_equiv_eLpNorm hs (velocityAffineFun d)
    (memLp_velocityAffineFun s) eq_zero_of_velocityAffineFun
  refine ⟨K, hK0, fun z r c l hr ↦ ?_⟩
  have h1 := (hK (c, r • l)).1
  have h2 := CylinderGeometry.eLpNorm_comp_map (G := twoSidedKinetic d) s z hr one_pos
    (fun y : Phase d ↦ c + l (y.2.2 - z.2.2))
  have h3 : (fun y : Phase d ↦ c + l (y.2.2 - z.2.2)) ∘ (twoSidedKinetic d).map z r =
      velocityAffineFun d (c, r • l) := funext fun y ↦ by
    change c + l (z.2.2 + r • y.2.2 - z.2.2) = c + (r • l) y.2.2
    simp
  rw [h3, mul_one] at h2
  change _ ≤ _ * eLpNorm _ s ((twoSidedKinetic d).avgMeasure (twoSidedKinetic d).origin 1) at h1
  rw [h2, Prod.norm_def, norm_smul, Real.norm_of_nonneg hr.le] at h1
  exact h1

end EllipticRegularity.Kinetic

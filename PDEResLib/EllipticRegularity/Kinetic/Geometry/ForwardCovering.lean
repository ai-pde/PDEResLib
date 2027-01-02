import PDEResLib.EllipticRegularity.Kinetic.Geometry.LebesgueDifferentiation

/-!
# A covering lemma with a time delay for kinetic cylinders

Suppose that whenever a set `E` has density above `δ` in a kinetic cylinder `Q_r(z)`, a later
cylinder of half the radius is contained in `F`. Then `|E| ≤ 30^{4d+2} δ |F|`. For small `δ` the
factor is small, and no estimate of stacked cylinders is needed: the cylinders are chosen such that
`E` has density at most `δ` in an enlargement which contains the later cylinder.

## Main definitions

* `freeFlow z a`: the point reached from `z` by free transport in the time `a`.

## Main results

* `ae_exists_lt_volume_inter_cyl`: almost every point of `E` lies in cylinders of large density.
* `volume_le_mul_of_forall_cyl`: the covering lemma.

## References

* J. Guerand, C. Mouhot, *Quantitative De Giorgi methods in kinetic theory*, J. Éc. polytech. Math.
  9 (2022), Section 4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The point `z ∘ (a, 0, 0) = (t + a, x + a v, v)` reached by free transport in the time `a`. -/
def freeFlow (z : Phase d) (a : ℝ) : Phase d :=
  (z.1 + a, z.2.1 + a • z.2.2, z.2.2)

/-- Free transport in the time zero. -/
@[simp]
theorem freeFlow_zero (z : Phase d) : freeFlow z 0 = z := by simp [freeFlow]

/-- The measures of cylinders with proportional radii. -/
theorem volume_cyl_mul (z w : Phase d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    volume (cyl z (s * r)) = ENNReal.ofReal (s ^ (4 * d + 2)) * volume (cyl w r) := by
  have e : (4 * (d : ℝ) + 2) = ((4 * d + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [volume_cyl _ (by positivity), volume_cyl _ hr, ← mul_assoc, e, Real.rpow_natCast,
    Real.rpow_natCast, ← ENNReal.ofReal_mul (by positivity), mul_pow]

/-- The measures of cylinders are ordered like their radii. -/
theorem lt_of_volume_cyl_lt {z w : Phase d} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : volume (cyl z r) < volume (cyl w s)) : r < s := by
  contrapose! h
  rw [volume_cyl z hr, volume_cyl w hs]
  gcongr

/-- A cylinder lies in every cylinder around a later point that is long enough. -/
theorem cyl_subset_cyl_freeFlow (z : Phase d) {a r R : ℝ} (ha : 0 ≤ a) (hr : r ≤ R)
    (haR : r ^ 2 + a ≤ R ^ 2) : cyl z r ⊆ cyl (freeFlow z a) R := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hq
  refine mem_cyl.2 ⟨by simp only [freeFlow]; linarith, by simp only [freeFlow]; linarith, ?_,
    h4.trans_le hr⟩
  have e : q.2.1 - (freeFlow z a).2.1 - (q.1 - (freeFlow z a).1) • (freeFlow z a).2.2 =
      q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2 := by
    simp only [freeFlow]
    module
  rw [e]
  exact h3.trans_le (pow_le_pow_left₀ ((norm_nonneg _).trans h4.le) hr 3)

/-- **Density points**: almost every point of `E` is the top of a kinetic cylinder in which `E` has
density above `δ < 1`. -/
theorem ae_exists_lt_volume_inter_cyl {E : Set (Phase d)} (hE : MeasurableSet E)
    (hEt : volume E ≠ ⊤) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) : ∀ᵐ z, z ∈ E →
      ∃ r, 0 < r ∧ ENNReal.ofReal δ * volume (cyl z r) < volume (E ∩ cyl z r) := by
  have hi : Integrable (E.indicator (1 : Phase d → ℝ)) :=
    (integrable_indicator_iff hE).2 (integrableOn_const hEt)
  filter_upwards [ae_tendsto_average hi] with z hz hzE
  obtain ⟨r, hr, hr0⟩ := ((hz.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (sub_pos.2 hδ1)))).and self_mem_nhdsWithin).exists
  have hV := (volume_cyl_lt_top z hr0).ne
  refine ⟨r, hr0, not_le.1 fun hle ↦ ?_⟩
  have e : ∫⁻ y in cyl z r, ‖E.indicator (1 : Phase d → ℝ) y - E.indicator 1 z‖ₑ =
      volume (cyl z r \ E) := by
    rw [sdiff_eq, inter_comm, ← Measure.restrict_apply hE.compl, ← lintegral_indicator_one hE.compl]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ E <;> simp [hy, hzE]
  rw [kineticAverage, e, ENNReal.div_lt_iff (.inl (volume_cyl_pos z hr0).ne') (.inl hV)] at hr
  refine (measure_inter_add_sdiff (μ := volume) (cyl z r) hE).not_lt ?_
  rw [inter_comm]
  refine (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hV (measure_mono inter_subset_right))
    hle hr).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add hδ (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul]

/-- The enlarged cylinder of the later cylinder of `Q_r(z)`. -/
private def bigCyl (a : Phase d × ℝ) : Set (Phase d) :=
  cyl (enlarge (freeFlow a.1 (5 * a.2 ^ 2)) (3 * a.2)) (5 * (3 * a.2))

/-- The cylinder is contained in the enlarged cylinder. -/
private theorem cyl_subset_bigCyl {a : Phase d × ℝ} (ha : 0 < a.2) : cyl a.1 a.2 ⊆ bigCyl a := by
  have h := cyl_subset_cyl_freeFlow a.1 (a := 5 * a.2 ^ 2) (r := a.2) (R := 3 * a.2)
    (by positivity) (by linarith) (by nlinarith)
  have h3 : 0 < 3 * a.2 := by positivity
  exact h.trans (cyl_subset_cyl_enlarge h3 ⟨_, self_mem_cyl _ h3, self_mem_cyl _ h3⟩
    (by linarith))

/-- If a point lies in cylinders in which `E` has density above `δ`, then it lies in such a cylinder
for which the density in the enlarged cylinder is at most `δ`. -/
private theorem exists_cyl_density {E : Set (Phase d)} {δ : ℝ} {ϱ : ℝ}
    (hϱ : ∀ z r, 0 < r → ENNReal.ofReal δ * volume (cyl z r) < volume (E ∩ cyl z r) → r ≤ ϱ)
    {z : Phase d} {r : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal δ * volume (cyl z r) < volume (E ∩ cyl z r)) :
    ∃ a : Phase d × ℝ, (0 < a.2 ∧ ENNReal.ofReal δ * volume (cyl a.1 a.2) <
      volume (E ∩ cyl a.1 a.2) ∧ volume (E ∩ bigCyl a) ≤ ENNReal.ofReal δ * volume (bigCyl a)) ∧
        z ∈ cyl a.1 a.2 := by
  set T : Set ℝ := {s | 0 < s ∧ ∃ w : Phase d, z ∈ cyl w s ∧
    ENNReal.ofReal δ * volume (cyl w s) < volume (E ∩ cyl w s)}
  have hT : BddAbove T := ⟨ϱ, fun s ⟨hs, w, _, hw⟩ ↦ hϱ w s hs hw⟩
  have hrT : r ∈ T := ⟨hr, z, self_mem_cyl z hr, h⟩
  have hT0 : 0 < sSup T := hr.trans_le (le_csSup hT hrT)
  obtain ⟨s, ⟨hs, w, hzw, hw⟩, hsT⟩ := exists_lt_of_lt_csSup ⟨r, hrT⟩
    (div_lt_self hT0 (by norm_num : (1 : ℝ) < 15))
  refine ⟨(w, s), ⟨hs, hw, not_lt.1 fun hlt ↦ ?_⟩, hzw⟩
  have := le_csSup hT (show 5 * (3 * s) ∈ T from
    ⟨by positivity, _, cyl_subset_bigCyl (a := (w, s)) hs hzw, hlt⟩)
  linarith

/-- **The covering lemma with a time delay.** If every cylinder in which `E` has density above `δ`
is followed by a cylinder of half the radius in `F`, then `|E| ≤ 30^{4d+2} δ |F|`. -/
theorem volume_le_mul_of_forall_cyl {E F : Set (Phase d)} (hE : MeasurableSet E)
    (hEt : volume E ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (h : ∀ z r, 0 < r → ENNReal.ofReal δ * volume (cyl z r) < volume (E ∩ cyl z r) →
      cyl (freeFlow z (5 * r ^ 2)) (r / 2) ≤ᵐ[volume] F) :
    volume E ≤ ENNReal.ofReal δ * 30 ^ (4 * d + 2) * volume F := by
  have hg (A : Set (Phase d)) : ∫⁻ y in A, ‖E.indicator (1 : Phase d → ℝ) y‖ₑ = volume (E ∩ A) := by
    rw [← Measure.restrict_apply hE, ← lintegral_indicator_one hE]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ E <;> simp [hy]
  obtain ⟨ϱ, hϱ⟩ := exists_radius_bound (g := E.indicator 1) (ENNReal.ofReal_pos.2 hδ).ne'
    (by rw [← setLIntegral_univ, hg, inter_univ]; exact hEt)
  simp only [hg] at hϱ
  obtain ⟨u, hut, hcount, hdisj, hcover⟩ := exists_disjoint_cyl_covering
    (fun a : Phase d × ℝ ↦ freeFlow a.1 (5 * a.2 ^ 2)) (fun a ↦ 3 * a.2) (ϱ := 3 * ϱ)
    (t := {a | 0 < a.2 ∧ ENNReal.ofReal δ * volume (cyl a.1 a.2) < volume (E ∩ cyl a.1 a.2) ∧
      volume (E ∩ bigCyl a) ≤ ENNReal.ofReal δ * volume (bigCyl a)})
    (fun a ha ↦ mul_pos three_pos ha.1) fun a ha ↦ by linarith [hϱ a.1 a.2 ha.1 ha.2.1]
  have hsmall (a : u) : cyl (freeFlow a.1.1 (5 * a.1.2 ^ 2)) (a.1.2 / 2) ⊆
      cyl (freeFlow a.1.1 (5 * a.1.2 ^ 2)) (3 * a.1.2) :=
    (kinetic d).cyl_mono _ (by linarith [(hut a.2).1])
  have : Countable u := hcount.to_subtype
  have hsub : E ≤ᵐ[volume] ⋃ a ∈ u, E ∩ bigCyl a := by
    filter_upwards [ae_exists_lt_volume_inter_cyl hE hEt hδ.le hδ1] with z hz hzE
    obtain ⟨r, hr, hzr⟩ := hz hzE
    obtain ⟨a, ha, hza⟩ := exists_cyl_density hϱ hr hzr
    obtain ⟨b, hbu, hb⟩ := hcover a ha
    refine mem_biUnion hbu ⟨hzE, hb (cyl_subset_cyl_freeFlow a.1 (by positivity) ?_ ?_ hza)⟩ <;>
      nlinarith [ha.1]
  have hvol (a : u) : volume (bigCyl a.1) =
      30 ^ (4 * d + 2) * volume (cyl (freeFlow a.1.1 (5 * a.1.2 ^ 2)) (a.1.2 / 2)) := by
    rw [bigCyl, show 5 * (3 * a.1.2) = 30 * (a.1.2 / 2) by ring,
      volume_cyl_mul _ _ (by norm_num) (half_pos (hut a.2).1), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  calc volume E ≤ ∑' a : u, volume (E ∩ bigCyl a) :=
        (measure_mono_ae hsub).trans (measure_biUnion_le _ hcount _)
    _ ≤ ∑' a : u, ENNReal.ofReal δ * 30 ^ (4 * d + 2) *
          volume (cyl (freeFlow a.1.1 (5 * a.1.2 ^ 2)) (a.1.2 / 2)) := by
        gcongr with a
        exact (hut a.2).2.2.trans_eq (by rw [hvol, mul_assoc])
    _ = ENNReal.ofReal δ * 30 ^ (4 * d + 2) *
          volume (⋃ a : u, cyl (freeFlow a.1.1 (5 * a.1.2 ^ 2)) (a.1.2 / 2)) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (fun a b hab ↦ (hdisj a.2 b.2
          (Subtype.coe_injective.ne hab)).mono (hsmall a) (hsmall b))
          fun _ ↦ measurableSet_cyl _ _]
    _ ≤ _ := by
        gcongr 1
        refine measure_mono_ae ?_
        have hF := ae_all_iff.2 fun a : u ↦ h a.1.1 a.1.2 (hut a.2).1 (hut a.2).2.1
        filter_upwards [hF] with z hz hzu
        exact (mem_iUnion.1 hzu).elim hz

end EllipticRegularity.Kinetic

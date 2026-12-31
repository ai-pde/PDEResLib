import PDEResLib.EllipticRegularity.Foundations.Covering.Parabolic

/-!
# Coverings by cylinders followed by forward cylinders

In the covering lemma of Krylov and Safonov for parabolic equations, the information on a cylinder
`(a, c] × X` is available only on the *forward cylinder* `(c, c + m(c − a)] × X`. The measure of a
union of cylinders is at most `(m + 1)/m` times the measure of the union of the forward cylinders,
so the loss is arbitrarily small for large `m`.

## Main results

* `volume_iUnion_Ioc_le`: the estimate for intervals.
* `volume_iUnion_cylinder_le`: the estimate for cylinders over measurable sets.
* `measure_le_mul_of_forwardCube`: the covering lemma for the parabolic dyadic system.

## References

* C. Imbert, L. Silvestre, *An introduction to fully nonlinear parabolic equations*, in: An
  Introduction to the Kähler–Ricci Flow, Springer, 2013.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-! ### Intervals -/

/-- The estimate for a finite family of intervals. -/
private theorem volume_biUnion_Ioc_le {ι : Type*} {m : ℝ} (hm : 0 < m) (a c : ι → ℝ) (n : ℕ) :
    ∀ J : Finset ι, J.card = n → (∀ i ∈ J, a i ≤ c i) →
      volume (⋃ i ∈ J, Ioc (a i) (c i)) ≤
        ENNReal.ofReal ((m + 1) / m) * volume (⋃ i ∈ J, Ioc (c i) (c i + m * (c i - a i))) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hJ hac
    rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    -- the interval with the smallest left endpoint
    obtain ⟨i, hi, hmin⟩ := J.exists_min_image a hne
    set b : ℝ := c i + m * (c i - a i) with hb
    have hil : 0 ≤ c i - a i := sub_nonneg.2 (hac i hi)
    have hcb : c i ≤ b := le_add_of_nonneg_right (by positivity)
    set J' := J.filter fun j ↦ b < c j with hJ'
    have hcard : J'.card < n := by
      rw [← hJ]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, not_lt.2 hcb⟩)
    have h1 := ih _ hcard J' rfl fun j hj ↦ hac j (Finset.mem_filter.1 hj).1
    set A := ⋃ j ∈ J', Ioc (c j) (c j + m * (c j - a j)) with hA
    have hsub : (⋃ j ∈ J, Ioc (a j) (c j)) ⊆ (⋃ j ∈ J', Ioc (a j) (c j)) ∪ Ioc (a i) b := by
      refine iUnion₂_subset fun j hj s hs ↦ ?_
      by_cases h : b < c j
      · exact Or.inl (mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, h⟩, hs⟩)
      · exact Or.inr ⟨(hmin j hj).trans_lt hs.1, hs.2.trans (not_lt.1 h)⟩
    have hdisj : Disjoint A (Ioc (c i) b) := by
      rw [hA, disjoint_iUnion₂_left]
      refine fun j hj ↦ Set.disjoint_left.2 fun s hs hs' ↦ ?_
      exact absurd (hs'.2.trans_lt (Finset.mem_filter.1 hj).2) (not_lt.2 hs.1.le)
    have hsup : A ∪ Ioc (c i) b ⊆ ⋃ j ∈ J, Ioc (c j) (c j + m * (c j - a j)) :=
      union_subset (iUnion₂_subset fun j hj ↦
        subset_iUnion₂_of_subset j (Finset.mem_filter.1 hj).1 subset_rfl)
        (subset_iUnion₂_of_subset i hi subset_rfl)
    have hlen : volume (Ioc (a i) b) = ENNReal.ofReal ((m + 1) / m) * volume (Ioc (c i) b) := by
      rw [Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity), hb]
      congr 1
      field_simp
      ring
    calc volume (⋃ j ∈ J, Ioc (a j) (c j))
        ≤ volume (⋃ j ∈ J', Ioc (a j) (c j)) + volume (Ioc (a i) b) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((m + 1) / m) * volume A +
            ENNReal.ofReal ((m + 1) / m) * volume (Ioc (c i) b) := by
          rw [hlen]
          gcongr
      _ = ENNReal.ofReal ((m + 1) / m) * volume (A ∪ Ioc (c i) b) := by
          rw [measure_union hdisj measurableSet_Ioc, mul_add]
      _ ≤ _ := by gcongr

/-- **Intervals and forward intervals.** The measure of a countable union of intervals `(a, c]` is
at most `(m + 1)/m` times that of the union of the intervals `(c, c + m(c − a)]`. -/
theorem volume_iUnion_Ioc_le {ι : Type*} [Countable ι] {m : ℝ} (hm : 0 < m) {a c : ι → ℝ}
    (hac : ∀ i, a i ≤ c i) :
    volume (⋃ i, Ioc (a i) (c i)) ≤
      ENNReal.ofReal ((m + 1) / m) * volume (⋃ i, Ioc (c i) (c i + m * (c i - a i))) := by
  rw [iUnion_eq_iUnion_finset fun i ↦ Ioc (a i) (c i), Directed.measure_iUnion]
  · refine iSup_le fun J ↦ (volume_biUnion_Ioc_le hm a c _ J rfl fun i _ ↦ hac i).trans ?_
    gcongr
    exact iUnion_subset fun _ ↦ subset_rfl
  · exact directed_of_isDirected_le fun J J' h ↦ biUnion_subset_biUnion_left h

/-- **Cylinders and forward cylinders.** The measure of a countable union of cylinders
`(a, c] × X` is at most `(m + 1)/m` times that of the union of the forward cylinders
`(c, c + m(c − a)] × X`. -/
theorem volume_iUnion_cylinder_le {ι Y : Type*} [Countable ι] [MeasurableSpace Y] (ν : Measure Y)
    [SFinite ν] {m : ℝ} (hm : 0 < m) {a c : ι → ℝ} (hac : ∀ i, a i ≤ c i) {X : ι → Set Y}
    (hX : ∀ i, MeasurableSet (X i)) :
    (volume.prod ν) (⋃ i, Ioc (a i) (c i) ×ˢ X i) ≤ ENNReal.ofReal ((m + 1) / m) *
      (volume.prod ν) (⋃ i, Ioc (c i) (c i + m * (c i - a i)) ×ˢ X i) := by
  have hslice : ∀ (I : ι → Set ℝ) (y : Y),
      (fun s ↦ (s, y)) ⁻¹' (⋃ i, I i ×ˢ X i) = ⋃ i : {i // y ∈ X i}, I i := by
    intro I y
    ext s
    simp [and_comm]
  rw [Measure.prod_apply_symm (.iUnion fun i ↦ measurableSet_Ioc.prod (hX i)),
    Measure.prod_apply_symm (.iUnion fun i ↦ measurableSet_Ioc.prod (hX i)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  simp only [hslice]
  exact volume_iUnion_Ioc_le hm fun i ↦ hac i

/-! ### The covering lemma -/

variable {d : ℕ}

/-- The cylinder of `m` times the height which follows a parabolic dyadic cylinder in time. -/
def forwardCube (m : ℝ) (k : ℕ) (j : ℤ) (n : Fin d → ℤ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Ioc (-(j : ℝ) / 4 ^ k) (-(j : ℝ) / 4 ^ k + m / 4 ^ k) ×ˢ dyadicCube k n

/-- **The covering lemma with a time delay.** Let `E ⊆ Q₀ = (−1, 0] × [0, 1)ᵈ` have density `≤ δ`
in `Q₀`. If, for every dyadic cylinder `Q` in which `E` has density `> δ`, the forward cylinder of
the parent of `Q` lies in `F`, then `|E| ≤ δ (m + 1)/m |F|`. -/
theorem measure_le_mul_of_forwardCube {E F : Set (ℝ × EuclideanSpace ℝ (Fin d))} {δ m : ℝ}
    (hm : 0 < m) (hE : MeasurableSet E) (hEtop : E ⊆ (parabolicUnitCube d).top) (hδ1 : δ < 1)
    (hsmall : volume E ≤ ENNReal.ofReal δ * volume (parabolicUnitCube d).top)
    (hpred : ∀ (k : ℕ) (j : ℤ) (n : Fin d → ℤ), (0 ≤ j ∧ j < 4 ^ (k + 1)) →
      (∀ i, 0 ≤ n i ∧ n i < 2 ^ (k + 1)) →
      ENNReal.ofReal δ * volume (parabolicDyadicCube (k + 1) j n) <
        volume (E ∩ parabolicDyadicCube (k + 1) j n) →
      forwardCube m k (j / 4) (fun i ↦ n i / 2) ⊆ F) :
    volume E ≤ ENNReal.ofReal δ * (ENNReal.ofReal ((m + 1) / m) * volume F) := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) → Prop := fun P ↦
    ∃ q : ℕ × ℤ × (Fin d → ℤ), P = parabolicDyadicCube q.1 q.2.1 q.2.2 ∧
      forwardCube m q.1 q.2.1 q.2.2 ⊆ F with hS
  refine ((parabolicUnitCube d).measure_le_mul_sUnion_maximalCubes (S := S) hE hEtop hδ1 hsmall
    ?_).trans ?_
  · rintro k _ ⟨j, n, hj, hn, rfl⟩ hbad
    exact ⟨(k, j / 4, fun i ↦ n i / 2), parabolicParent_parabolicDyadicCube k j n,
      hpred k j n hj hn hbad⟩
  gcongr
  set 𝓖 := (parabolicUnitCube d).maximalCubes fun P ↦
    S P ∧ volume (E ∩ P) ≤ ENNReal.ofReal δ * volume P with h𝓖
  have : Countable 𝓖 := ((parabolicUnitCube d).countable_maximalCubes _).to_subtype
  have hex : ∀ P : 𝓖, S P := fun P ↦
    let ⟨_, _, ⟨h, _⟩, _⟩ := P.property; h
  choose q hq hqF using hex
  have hpow : ∀ P : 𝓖, (0 : ℝ) < 4 ^ (q P).1 := fun P ↦ by positivity
  have hdiff : ∀ P : 𝓖, -((q P).2.1 : ℝ) / 4 ^ (q P).1 - -(((q P).2.1 : ℝ) + 1) / 4 ^ (q P).1 =
      1 / 4 ^ (q P).1 := fun P ↦ by ring
  calc volume (⋃₀ 𝓖) = volume (⋃ P : 𝓖, Ioc (-(((q P).2.1 : ℝ) + 1) / 4 ^ (q P).1)
          (-((q P).2.1 : ℝ) / 4 ^ (q P).1) ×ˢ dyadicCube (q P).1 (q P).2.2) := by
        rw [sUnion_eq_iUnion]
        congr 1
        exact iUnion_congr fun P ↦ hq P
    _ ≤ ENNReal.ofReal ((m + 1) / m) * volume (⋃ P : 𝓖, Ioc (-((q P).2.1 : ℝ) / 4 ^ (q P).1)
          (-((q P).2.1 : ℝ) / 4 ^ (q P).1 + m * (-((q P).2.1 : ℝ) / 4 ^ (q P).1 -
            -(((q P).2.1 : ℝ) + 1) / 4 ^ (q P).1)) ×ˢ dyadicCube (q P).1 (q P).2.2) := by
        refine volume_iUnion_cylinder_le volume hm (fun P ↦ ?_)
          fun P ↦ measurableSet_dyadicCube _ _
        have := hdiff P
        have := one_div_pos.2 (hpow P)
        linarith
    _ ≤ _ := by
        gcongr
        refine iUnion_subset fun P ↦ ?_
        rw [hdiff P, mul_one_div]
        exact hqF P

end EllipticRegularity

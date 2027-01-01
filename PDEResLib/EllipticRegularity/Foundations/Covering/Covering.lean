import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Krylov–Safonov covering lemma ("ink spots")

A **dyadic system** on a measure space is a top set `Q₀` with generations of "dyadic cubes": each
generation is a countable partition of `Q₀` into measurable sets of positive measure, every cube of
generation `k + 1` lies in its parent of generation `k`, cubes of different generations are nested
or disjoint, and almost every point of a measurable set `E ⊆ Q₀` lies in a cube in which `E` has
density arbitrarily close to `1` (Lebesgue differentiation along the system).

* `measure_le_mul_of_dyadic` — **the covering lemma** (Krylov–Safonov; Caffarelli–Cabré, Lemma 4.2):
  let `E ⊆ F ⊆ Q₀` with `E` measurable, and `δ < 1` with `|E| ≤ δ |Q₀|`. If every dyadic cube `Q`
  (of generation `≥ 1`) with `|E ∩ Q| > δ |Q|` has its parent inside `F`, then `|E| ≤ δ |F|`.

## Instances

* `Euclidean.lean` — `euclideanUnitCube d`, the dyadic cubes of `[0, 1)ᵈ ⊆ ℝᵈ`;
* `Parabolic.lean` — `parabolicUnitCube d`, the parabolic dyadic cylinders of
  `(−1, 0] × [0, 1)ᵈ ⊆ ℝ × ℝᵈ` (time side the square of the space side).

The time-shifted ("stacked") version needed for parabolic and kinetic weak Harnack inequalities is
treated with the Harnack inequality.

## References

* N. V. Krylov, M. V. Safonov, *A property of the solutions of parabolic equations with measurable
  coefficients*, Mathematics of the USSR-Izvestiya 16 (1981), 151–164.
* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 4.2.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- A **dyadic system** on `(X, μ)`. -/
structure DyadicSystem (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The top cube `Q₀`. -/
  top : Set X
  /-- The cubes of generation `k`. -/
  cubes : ℕ → Set (Set X)
  /-- The parent of a cube. -/
  parent : Set X → Set X
  /-- The top cube is the only cube of generation zero. -/
  cubes_zero : cubes 0 = {top}
  /-- Each generation contains at most countably many cubes. -/
  countable_cubes : ∀ k, (cubes k).Countable
  /-- Every dyadic cube is measurable. -/
  measurableSet_of_mem : ∀ k, ∀ Q ∈ cubes k, MeasurableSet Q
  /-- Every dyadic cube has positive measure. -/
  measure_pos : ∀ k, ∀ Q ∈ cubes k, 0 < μ Q
  /-- The top cube has finite measure. -/
  measure_top_lt_top : μ top < ⊤
  /-- The cubes of each generation cover the top cube exactly. -/
  sUnion_cubes : ∀ k, ⋃₀ cubes k = top
  /-- The parent of a cube belongs to the preceding generation. -/
  parent_mem : ∀ k, ∀ Q ∈ cubes (k + 1), parent Q ∈ cubes k
  /-- Every cube of positive generation lies in its parent. -/
  subset_parent : ∀ k, ∀ Q ∈ cubes (k + 1), Q ⊆ parent Q
  /-- A finer cube is either contained in a given coarser cube or disjoint from it. -/
  subset_or_disjoint : ∀ k l, k ≤ l → ∀ Q ∈ cubes k, ∀ Q' ∈ cubes l, Q' ⊆ Q ∨ Disjoint Q Q'
  /-- Lebesgue differentiation along the system. -/
  density : ∀ E, MeasurableSet E → E ⊆ top → ∀ᵐ x ∂μ.restrict E, ∀ δ : ℝ, δ < 1 →
    ∃ k, ∃ Q ∈ cubes k, x ∈ Q ∧ ENNReal.ofReal δ * μ Q < μ (E ∩ Q)

namespace DyadicSystem

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (D : DyadicSystem X μ)

/-- Two distinct cubes of the same generation are disjoint. -/
lemma disjoint_of_mem_cubes {k : ℕ} {Q Q' : Set X} (hQ : Q ∈ D.cubes k) (hQ' : Q' ∈ D.cubes k)
    (hne : Q ≠ Q') : Disjoint Q Q' := by
  rcases D.subset_or_disjoint k k le_rfl Q hQ Q' hQ' with h | h
  · rcases D.subset_or_disjoint k k le_rfl Q' hQ' Q hQ with h' | h'
    · exact absurd (h'.antisymm h) hne
    · exact h'.symm
  · exact h

/-- The **maximal cubes** with property `good`: good cubes of some generation `k` disjoint from
every good cube of smaller generation. -/
def maximalCubes (good : Set X → Prop) : Set (Set X) :=
  {P | ∃ k, P ∈ D.cubes k ∧ good P ∧ ∀ j < k, ∀ Q ∈ D.cubes j, good Q → Disjoint Q P}

/-- The maximal good cubes form a countable family. -/
lemma countable_maximalCubes (good : Set X → Prop) : (D.maximalCubes good).Countable :=
  (Set.countable_iUnion D.countable_cubes).mono fun _ ⟨k, hP, _⟩ ↦ Set.mem_iUnion.2 ⟨k, hP⟩

/-- The maximal good cubes are measurable. -/
lemma measurableSet_of_mem_maximalCubes {good : Set X → Prop} {P : Set X}
    (hP : P ∈ D.maximalCubes good) : MeasurableSet P :=
  let ⟨k, hk, _⟩ := hP; D.measurableSet_of_mem k P hk

/-- The maximal good cubes are pairwise disjoint. -/
lemma pairwise_disjoint_maximalCubes (good : Set X → Prop) :
    (D.maximalCubes good).Pairwise Disjoint := by
  rintro P ⟨k, hP, hgP, hmax⟩ P' ⟨l, hP', hgP', hmax'⟩ hne
  rcases lt_trichotomy k l with h | rfl | h
  · exact hmax' k h P hP hgP
  · exact D.disjoint_of_mem_cubes hP hP' hne
  · exact (hmax l h P' hP' hgP').symm

/-- Every point of a good cube lies in a maximal good cube (one of smallest generation). -/
lemma exists_mem_maximalCubes {good : Set X → Prop} {x : X}
    (hx : ∃ k, ∃ Q ∈ D.cubes k, good Q ∧ x ∈ Q) : ∃ P ∈ D.maximalCubes good, x ∈ P := by
  classical
  obtain ⟨P, hP, hgP, hxP⟩ := Nat.find_spec hx
  refine ⟨P, ⟨Nat.find hx, hP, hgP, fun j hj Q hQ hgQ ↦ ?_⟩, hxP⟩
  by_contra hQP
  have hPQ := (D.subset_or_disjoint j _ hj.le Q hQ P hP).resolve_right hQP
  exact Nat.find_min hx hj ⟨Q, hQ, hgQ, hPQ hxP⟩

/-- If `x` lies in a cube in which `E` has density `> δ`, while `Q₀` has density `≤ δ`, and the
parents of all such cubes have the property `S`, then `x` lies in a cube with the property `S` in
which `E` has density `≤ δ`: the parent of the largest such cube. -/
lemma exists_of_bad {E : Set X} {S : Set X → Prop} {δ : ℝ≥0∞} (hEtop : E ⊆ D.top)
    (hsmall : μ E ≤ δ * μ D.top)
    (hpred : ∀ k, ∀ Q ∈ D.cubes (k + 1), δ * μ Q < μ (E ∩ Q) → S (D.parent Q)) {x : X}
    (k : ℕ) : ∀ Q ∈ D.cubes k, x ∈ Q → δ * μ Q < μ (E ∩ Q) →
      ∃ j, ∃ P ∈ D.cubes j, (S P ∧ μ (E ∩ P) ≤ δ * μ P) ∧ x ∈ P := by
  induction k with
  | zero =>
    intro Q hQ _ hbad
    rw [D.cubes_zero, Set.mem_singleton_iff] at hQ
    subst hQ
    rw [Set.inter_eq_left.2 hEtop] at hbad
    exact absurd hsmall (not_le.2 hbad)
  | succ k ih =>
    intro Q hQ hx hbad
    have hpar := D.parent_mem k Q hQ
    have hxpar := D.subset_parent k Q hQ hx
    by_cases hgood : μ (E ∩ D.parent Q) ≤ δ * μ (D.parent Q)
    · exact ⟨k, _, hpar, ⟨hpred k Q hQ hbad, hgood⟩, hxpar⟩
    · exact ih _ hpar hxpar (not_le.1 hgood)

/-- If `x` lies in a cube in which `E` has density `> δ`, while `Q₀` has density `≤ δ`, then `x`
lies in a cube `P ⊆ F` in which `E` has density `≤ δ`: the parent of the largest such cube. -/
lemma exists_good_of_bad {E F : Set X} {δ : ℝ≥0∞} (hEtop : E ⊆ D.top)
    (hsmall : μ E ≤ δ * μ D.top)
    (hpred : ∀ k, ∀ Q ∈ D.cubes (k + 1), δ * μ Q < μ (E ∩ Q) → D.parent Q ⊆ F) {x : X}
    (k : ℕ) : ∀ Q ∈ D.cubes k, x ∈ Q → δ * μ Q < μ (E ∩ Q) →
      ∃ j, ∃ P ∈ D.cubes j, (P ⊆ F ∧ μ (E ∩ P) ≤ δ * μ P) ∧ x ∈ P :=
  D.exists_of_bad (S := fun P ↦ P ⊆ F) hEtop hsmall hpred k

/-- **The Calderón–Zygmund covering by parents.** Let `E ⊆ Q₀` have density `≤ δ < 1` in `Q₀`, and
let the parent of every cube in which `E` has density `> δ` have the property `S`. Then the measure
of `E` is at most `δ` times that of the union of the maximal cubes with the property `S` in which
`E` has density `≤ δ`. -/
theorem measure_le_mul_sUnion_maximalCubes {E : Set X} (hE : MeasurableSet E) (hEtop : E ⊆ D.top)
    {S : Set X → Prop} {δ : ℝ} (hδ1 : δ < 1) (hsmall : μ E ≤ ENNReal.ofReal δ * μ D.top)
    (hpred : ∀ k, ∀ Q ∈ D.cubes (k + 1), ENNReal.ofReal δ * μ Q < μ (E ∩ Q) → S (D.parent Q)) :
    μ E ≤ ENNReal.ofReal δ *
      μ (⋃₀ D.maximalCubes fun P ↦ S P ∧ μ (E ∩ P) ≤ ENNReal.ofReal δ * μ P) := by
  set δ' := ENNReal.ofReal δ
  set 𝓖 := D.maximalCubes fun P ↦ S P ∧ μ (E ∩ P) ≤ δ' * μ P
  have hcount := D.countable_maximalCubes fun P ↦ S P ∧ μ (E ∩ P) ≤ δ' * μ P
  -- a.e. point of `E` lies in a cube of `𝓖`
  have hcover : ∀ᵐ x ∂μ.restrict E, x ∈ ⋃₀ 𝓖 := by
    filter_upwards [D.density E hE hEtop] with x hx
    obtain ⟨k, Q, hQ, hxQ, hbad⟩ := hx δ hδ1
    obtain ⟨P, hP, hxP⟩ := D.exists_mem_maximalCubes
      (D.exists_of_bad hEtop hsmall hpred k Q hQ hxQ hbad)
    exact ⟨P, hP, hxP⟩
  rw [ae_restrict_iff' hE] at hcover
  calc μ E ≤ μ (⋃ P ∈ 𝓖, E ∩ P) := by
        refine measure_mono_ae (hcover.mono fun x hx hxE ↦ ?_)
        obtain ⟨P, hP, hxP⟩ := hx hxE
        exact Set.mem_iUnion₂.2 ⟨P, hP, hxE, hxP⟩
    _ ≤ ∑' P : 𝓖, μ (E ∩ P) := measure_biUnion_le μ hcount _
    _ ≤ ∑' P : 𝓖, δ' * μ P := tsum_le_tsum fun P ↦
        let ⟨_, _, ⟨_, h⟩, _⟩ := P.property; h
    _ = δ' * μ (⋃₀ 𝓖) := by
        rw [ENNReal.tsum_mul_left, measure_sUnion hcount (D.pairwise_disjoint_maximalCubes _)
          fun _ ↦ D.measurableSet_of_mem_maximalCubes]

end DyadicSystem

/-- If `A` fills a fraction `c` of `Q` (of finite measure), then the rest of `Q` has at most the
measure `(1 − c) μ(Q)`. -/
theorem measure_sdiff_le_of_le_measure_inter {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q A : Set X} (hQ : μ Q ≠ ⊤) (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal c * μ Q ≤ μ (Q ∩ A)) : μ (Q \ A) ≤ ENNReal.ofReal (1 - c) * μ Q := by
  rw [ENNReal.ofReal_sub _ hc, ENNReal.ofReal_one, ENNReal.sub_mul fun _ _ ↦ hQ, one_mul,
    ENNReal.eq_sub_of_add_eq (measure_ne_top_of_subset Set.inter_subset_left hQ)
      (measure_sdiff_add_inter Q hA)]
  exact tsub_le_tsub_left h _

/-- **The Krylov–Safonov covering lemma up to null sets.** Let `E ⊆ Q₀` have density `≤ δ < 1` in
`Q₀`, and let `F` contain almost all of the parent of every cube in which `E` has density `> δ`.
Then `μ E ≤ δ μ F`. -/
theorem measure_le_mul_of_dyadic_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : DyadicSystem X μ) {E F : Set X} (hE : MeasurableSet E) (hEtop : E ⊆ D.top) {δ : ℝ}
    (hδ1 : δ < 1) (hsmall : μ E ≤ ENNReal.ofReal δ * μ D.top)
    (hpred : ∀ k, ∀ Q ∈ D.cubes (k + 1), ENNReal.ofReal δ * μ Q < μ (E ∩ Q) →
      D.parent Q ≤ᵐ[μ] F) : μ E ≤ ENNReal.ofReal δ * μ F := by
  refine (D.measure_le_mul_sUnion_maximalCubes (S := fun P ↦ P ≤ᵐ[μ] F) hE hEtop hδ1 hsmall
    hpred).trans ?_
  gcongr 1
  have h : ∀ P ∈ D.maximalCubes fun P ↦ P ≤ᵐ[μ] F ∧ μ (E ∩ P) ≤ ENNReal.ofReal δ * μ P,
      ∀ᵐ x ∂μ, x ∈ P → x ∈ F := fun P ⟨_, _, ⟨h, _⟩, _⟩ ↦ h
  refine measure_mono_ae ?_
  filter_upwards [(ae_ball_iff (D.countable_maximalCubes _)).2 h] with x hx ⟨P, hP, hxP⟩
  exact hx P hP hxP

/-- **The Krylov–Safonov covering lemma.** -/
theorem measure_le_mul_of_dyadic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : DyadicSystem X μ) {E F : Set X} (hE : MeasurableSet E)
    (hEF : E ⊆ F) (hF0 : F ⊆ D.top) {δ : ℝ} (hδ1 : δ < 1)
    (hsmall : μ E ≤ ENNReal.ofReal δ * μ D.top)
    (hpred : ∀ k, ∀ Q ∈ D.cubes (k + 1), ENNReal.ofReal δ * μ Q < μ (E ∩ Q) → D.parent Q ⊆ F) :
    μ E ≤ ENNReal.ofReal δ * μ F :=
  measure_le_mul_of_dyadic_ae D hE (hEF.trans hF0) hδ1 hsmall
    fun k Q hQ h ↦ .of_forall fun _ hx ↦ hpred k Q hQ h hx

end EllipticRegularity

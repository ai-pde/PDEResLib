import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseCollisionLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DerivativeProduct
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives

/-! # Coordinate expansion of the tested Leibniz rule

The recursive expansion `phaseLeibnizPairing` of `PhaseCollisionLeibniz` is rewritten as an
explicit finite list of terms of (4.4) in [AMUXY12]. A word `w` of coordinate directions (spatial
`inl i` or velocity `inr i`) represents the multi-index `phaseWordIndex w = (α, β)`, and each
term records the multi-indices `(α₁, β₁)`, `(α₂, β₂)` on the two inputs and the velocity
directions `β₃` on the Maxwellian. Repeated terms are kept with multiplicity, which replaces the
multinomial coefficients `C^{α₁, α₂}_{β₁, β₂, β₃}` of the paper.

## Main definitions

* `PhaseLeibnizTerm`: the derivatives on the first input, the second input and the Maxwellian.
* `phaseWordIndex w`: the multi-index counted by a word of directions.
* `phaseLeibnizTerms w t`: all terms obtained by distributing the directions of `w`.

## Main results

* `phaseLeibnizTerm_order_le`: `|α₁ + β₁| + |α₂ + β₂| ≤ |α + β|` in every term.
* `phaseLeibnizTerm_second_velocityOrder_le`: `|β₂| ≤ |β|` in every term.
* `phaseLeibnizPairing_eq_sum_terms`: the recursive expansion equals the sum over the term list.
* `IsPowerLawNonCutoff.phaseLeibnizTerms_eq_tested`: the term sum equals
  `(-1)^{|w|} (Γ(f, g), ∂^{(α, β)} h)` on the smooth core.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ContDiff

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => (Fin 3 ⊕ Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- One term records the derivatives on each input and those on the
Maxwellian. Repeated terms retain their multiplicity. It represents the summand
`T(∂^{α₁}_{β₁} f, ∂^{α₂}_{β₂} g, ∂^{β₃} μ^{1/2})` of (4.4). -/
structure PhaseLeibnizTerm where
  /-- Derivatives on the first collision input. -/
  first : A
  /-- Derivatives on the second collision input. -/
  second : A
  /-- Velocity directions differentiating the background. -/
  maxwellian : List V

/-- The coordinate directions as spatial or velocity vectors. -/
def phaseCoordinateWord : I → V ⊕ V
  | .inl i => .inl (e i)
  | .inr i => .inr (e i)

/-- The multi-index represented by a list of coordinate directions. -/
def phaseWordIndex : List I → A
  | [] => 0
  | i :: w => Pi.single i 1 + phaseWordIndex w

/-- The total order `|a|` of a phase multi-index is additive. -/
theorem phaseOrder_add (a b : A) : (∑ i, (a + b) i) = (∑ i, a i) + ∑ i, b i := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- A single coordinate direction has total order one. -/
private theorem phaseOrder_single (i : I) : (∑ j, (Pi.single i 1 : A) j) = 1 := by
  simp only [Finset.sum_pi_single', Finset.mem_univ, if_true]

/-- The multi-index of a word has total order equal to the length of the word. -/
theorem phaseOrder_wordIndex (w : List I) : (∑ i, phaseWordIndex w i) = w.length := by
  induction w with
  | nil => simp [phaseWordIndex]
  | cons i w ih =>
    rw [phaseWordIndex, phaseOrder_add, phaseOrder_single, ih, List.length_cons, Nat.add_comm]

/-- Every coordinate derivative has a word of exactly its total order. -/
theorem exists_phaseWordIndex_eq (a : A) : ∃ w : List I, phaseWordIndex w = a := by
  generalize hn : (∑ i, a i) = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · exact ⟨[], ha.symm⟩
    · have hi : ∃ i, a i ≠ 0 := by
        by_contra! h
        exact ha (funext h)
      obtain ⟨i, hi⟩ := hi
      let b := a - Pi.single i 1
      have hba : Pi.single i 1 + b = a := by
        funext j
        by_cases hj : j = i
        · subst j
          simp only [b, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [b, Ne.symm hj]
      have hlt : (∑ j, b j) < n := by
        rw [← hba, phaseOrder_add, phaseOrder_single] at hn
        omega
      obtain ⟨w, hw⟩ := ih _ hlt b rfl
      exact ⟨i :: w, by rw [phaseWordIndex, hw, hba]⟩

/-- The phase vector of a coordinate direction is the embedded basis vector in the spatial or the
velocity factor. -/
theorem phaseDirection_eq_coordinateWord (i : I) :
    (phaseDirection i : Phase) = (phaseCoordinateWord i).elim (·, 0) (0, ·) := by
  cases i <;> simp [phaseDirection, phaseCoordinateWord, EuclideanSpace.basisFun_apply]

/-- Differentiating a smooth graph coordinate increments its index:
`∂_i (∂^a f) = ∂^{a + e_i} f` for the coordinate derivatives of `smoothPhaseDerivatives`. -/
theorem phaseDirectionalDerivative_coordinate_eq {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : A) (i : I) :
    phaseDirectionalDerivative (phaseDirection i)
      (smoothPhaseDerivatives f a) = smoothPhaseDerivatives f (a + Pi.single i 1) := by
  funext z
  change fderiv ℝ (smoothPhaseDerivatives f a) z _ = _
  rw [fderiv_smoothPhaseDerivatives hf]

/-- The test derivative for a coordinate word is the ordinary
multi-index derivative used by the phase graph. -/
theorem foldr_phaseDirectionalDerivative_eq {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (w : List I) :
    w.foldr (fun i u => phaseDirectionalDerivative ((phaseCoordinateWord i).elim (·, 0) (0, ·)) u)
      f = smoothPhaseDerivatives f (phaseWordIndex w) := by
  induction w with
  | nil => simp [phaseWordIndex]
  | cons i w ih =>
    rw [List.foldr_cons, ih, ← phaseDirection_eq_coordinateWord,
      phaseDirectionalDerivative_coordinate_eq hf, phaseWordIndex, add_comm]

/-- List of Leibniz terms obtained by assigning each direction to its
available slots, in the order used by `phaseLeibnizPairing`. A spatial direction goes to the first
or the second input; a velocity direction also may go to the Maxwellian. -/
def phaseLeibnizTerms : List I → PhaseLeibnizTerm → List PhaseLeibnizTerm
  | [], t => [t]
  | i :: w, t =>
    let l := phaseLeibnizTerms w {t with first := t.first + Pi.single i 1}
    let r := phaseLeibnizTerms w {t with second := t.second + Pi.single i 1}
    match i with
    | .inl _ => l ++ r
    | .inr j => l ++ r ++ phaseLeibnizTerms w {t with maxwellian := e j :: t.maxwellian}

/-- The two input derivative orders add up to at most the total order. -/
theorem phaseLeibnizTerm_order_le (w : List I) (t : PhaseLeibnizTerm)
    {q : PhaseLeibnizTerm} (hq : q ∈ phaseLeibnizTerms w t) :
    (∑ i, q.first i) + (∑ i, q.second i) ≤
      (∑ i, t.first i) + (∑ i, t.second i) + w.length := by
  induction w generalizing t with
  | nil =>
    have ht : q = t := by simpa [phaseLeibnizTerms] using hq
    simp [ht]
  | cons i w ih =>
    have hL (h : q ∈ phaseLeibnizTerms w {t with first := t.first + Pi.single i 1}) := ih _ h
    have hR (h : q ∈ phaseLeibnizTerms w {t with second := t.second + Pi.single i 1}) := ih _ h
    cases i with
    | inl j =>
      simp only [phaseLeibnizTerms, List.mem_append] at hq
      rcases hq with h | h
      · simpa only [phaseOrder_add, phaseOrder_single, List.length_cons, add_assoc,
          add_left_comm, add_comm] using hL h
      · simpa only [phaseOrder_add, phaseOrder_single, List.length_cons, add_assoc,
          add_left_comm, add_comm] using hR h
    | inr j =>
      simp only [phaseLeibnizTerms, List.mem_append] at hq
      rcases hq with (h | h) | h
      · simpa only [phaseOrder_add, phaseOrder_single, List.length_cons, add_assoc,
          add_left_comm, add_comm] using hL h
      · simpa only [phaseOrder_add, phaseOrder_single, List.length_cons, add_assoc,
          add_left_comm, add_comm] using hR h
      · exact (ih {t with maxwellian := e j :: t.maxwellian} h).trans
          (Nat.add_le_add_left (Nat.le_succ _) _)

/-- Velocity order on the second input never exceeds the tested
velocity order, including when a derivative falls on the Maxwellian. -/
theorem phaseLeibnizTerm_second_velocityOrder_le (w : List I) (t : PhaseLeibnizTerm)
    {q : PhaseLeibnizTerm} (hq : q ∈ phaseLeibnizTerms w t) :
    velocityOrder q.second ≤ velocityOrder t.second + velocityOrder (phaseWordIndex w) := by
  have hAdd (a b : A) : velocityOrder (a + b) = velocityOrder a + velocityOrder b := by
    simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]
  induction w generalizing t with
  | nil =>
    have ht : q = t := by simpa [phaseLeibnizTerms] using hq
    simp [ht, velocityOrder, phaseWordIndex]
  | cons i w ih =>
    have hL (h : q ∈ phaseLeibnizTerms w {t with first := t.first + Pi.single i 1}) := ih _ h
    have hR (h : q ∈ phaseLeibnizTerms w {t with second := t.second + Pi.single i 1}) := ih _ h
    have hl : velocityOrder t.second + velocityOrder (phaseWordIndex w) ≤
        velocityOrder t.second + velocityOrder (phaseWordIndex (i :: w)) := by
      simp only [phaseWordIndex, hAdd]
      omega
    have hr (h : q ∈ phaseLeibnizTerms w {t with second := t.second + Pi.single i 1}) :
        velocityOrder q.second ≤
          velocityOrder t.second + velocityOrder (phaseWordIndex (i :: w)) := by
      simpa [phaseWordIndex, hAdd, add_assoc] using hR h
    cases i with
    | inl j =>
      simp only [phaseLeibnizTerms, List.mem_append] at hq
      exact hq.elim (fun h => (hL h).trans hl) hr
    | inr j =>
      simp only [phaseLeibnizTerms, List.mem_append] at hq
      exact hq.elim (fun h => h.elim (fun h' => (hL h').trans hl) hr)
        (fun h => (ih {t with maxwellian := e j :: t.maxwellian} h).trans hl)

/-- The list expansion and the distributional derivative use the same
test form on smooth phase functions: the recursive pairing equals the sum of
`phaseBackgroundPairing K (∂^{β₃} μ^{1/2}) (∂^{α₁}_{β₁} f) (∂^{α₂}_{β₂} g) h` over the term list. -/
theorem phaseLeibnizPairing_eq_sum_terms (K : CollisionKernel 3)
    (w : List I) (t : PhaseLeibnizTerm) {f g : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : Phase → ℝ) :
    phaseLeibnizPairing K (w.map phaseCoordinateWord) t.maxwellian
        (smoothPhaseDerivatives f t.first) (smoothPhaseDerivatives g t.second) h =
      ((phaseLeibnizTerms w t).map fun q =>
        phaseBackgroundPairing K (maxwellianDerivative q.maxwellian)
          (smoothPhaseDerivatives f q.first) (smoothPhaseDerivatives g q.second) h).sum := by
  induction w generalizing t with
  | nil => simp [phaseLeibnizPairing, phaseLeibnizTerms]
  | cons i w ih =>
    have hl := phaseDirectionalDerivative_coordinate_eq hf t.first i
    have hr := phaseDirectionalDerivative_coordinate_eq hg t.second i
    rw [phaseDirection_eq_coordinateWord] at hl hr
    cases i with
    | inl j =>
      simp only [phaseCoordinateWord, Sum.elim_inl] at hl hr
      simp only [List.map_cons, phaseCoordinateWord, phaseLeibnizPairing, phaseLeibnizTerms, hl, hr,
        List.map_append, List.sum_append]
      exact congrArg₂ (· + ·)
        (ih {t with first := t.first + Pi.single (Sum.inl j) 1})
        (ih {t with second := t.second + Pi.single (Sum.inl j) 1})
    | inr j =>
      simp only [phaseCoordinateWord, Sum.elim_inr] at hl hr
      simp only [List.map_cons, phaseCoordinateWord, phaseLeibnizPairing, phaseLeibnizTerms, hl, hr,
        List.map_append, List.sum_append]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (ih {t with first := t.first + Pi.single (Sum.inr j) 1})
        (ih {t with second := t.second + Pi.single (Sum.inr j) 1}))
        (ih {t with maxwellian := e j :: t.maxwellian})

/-- On the smooth core the sum of differentiated collision terms is
the distributional derivative of the original pairing: the sum of the terms generated from
`⟨0, 0, []⟩` equals `(-1)^{|w|} phaseBackgroundPairing K μ^{1/2} f g (∂^{phaseWordIndex w} h)`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.phaseLeibnizTerms_eq_tested
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (w : List I) {f g h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    ((phaseLeibnizTerms w ⟨0, 0, []⟩).map fun q =>
        phaseBackgroundPairing K (maxwellianDerivative q.maxwellian)
          (smoothPhaseDerivatives f q.first) (smoothPhaseDerivatives g q.second) h).sum =
      (-1 : ℝ) ^ w.length * phaseBackgroundPairing K (maxwellianDerivative []) f g
        (smoothPhaseDerivatives h (phaseWordIndex w)) := by
  rw [← phaseLeibnizPairing_eq_sum_terms K w ⟨0, 0, []⟩ hf hg]
  simp only [smoothPhaseDerivatives_zero]
  rw [hK.phaseLeibnizPairing_eq_tested _ _ hf hg hh hfc hgc hhc, List.length_map,
    List.foldr_map, foldr_phaseDirectionalDerivative_eq hh]

end KineticTheory.Boltzmann.AMUXY.JFA

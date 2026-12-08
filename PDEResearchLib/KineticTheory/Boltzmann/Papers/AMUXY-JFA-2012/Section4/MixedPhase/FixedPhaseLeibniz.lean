import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.FixedBackgroundPhase

/-!
# The tested derivatives of the two linearized operators

The linearized operators `L₁ g = −Γ(μ^{1/2}, g)` and `L₂ g = −Γ(g, μ^{1/2})` have one fixed Schwartz
input. The Leibniz formula (4.4) of the paper (p. 976) then says that a mixed derivative `∂^α_β` of
`L₁ g` or `L₂ g` is a sum of terms in which each spatial derivative falls on the field `g` and each
velocity derivative falls on the field, on the fixed input or on the Maxwellian background factor.
This file records the expansion for phase-space fields, one coordinate direction (spatial
`Sum.inl i` or velocity `Sum.inr j`) at a time.

## Main results

* `FixedCollisionInput.Term`, `FixedCollisionInput.terms`: the terms of the expansion.
* `FixedCollisionInput.lowerTerms`, `FixedCollisionInput.terms_eq_cons_lowerTerms`: the leading
  term, with all derivatives on the field, and the lower-order terms.
* `FixedCollisionInput.lowerTerms_order_lt`: every lower-order term has strictly fewer velocity
  derivatives on the field, which is what makes the weight `W^{ℓ−|β|}` work in Propositions 4.5 and
  4.8.
* `FixedCollisionInput.leibnizPairing_eq_tested`: the expansion equals the collision form tested
  against the classical phase derivative.
-/

open PDEResLib MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => (Fin 3 ⊕ Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace FixedCollisionInput

/-- The phase direction of the spatial coordinate `i` is `(eᵢ, 0)`. -/
private theorem phaseDirection_inl (i : Fin 3) : (phaseDirection (Sum.inl i) : Phase) = (e i, 0)
  := by
  simp [phaseDirection, EuclideanSpace.basisFun_apply]

/-- The phase direction of the velocity coordinate `i` is `(0, eᵢ)`. -/
private theorem phaseDirection_inr (i : Fin 3) : (phaseDirection (Sum.inr i) : Phase) = (0, e i)
  := by
  simp [phaseDirection, EuclideanSpace.basisFun_apply]

/-- The derivatives in one term of the linearized phase pairing. -/
structure Term where
  /-- Derivative index of the phase field. -/
  field : A
  /-- Derivatives on the fixed collision input. -/
  fixed : List V
  /-- Derivatives on the background factor in the collision integrand. -/
  background : List V

/-- The linearized Leibniz terms distribute velocity derivatives over
all three factors and spatial derivatives over the field. -/
def terms : List I → Term → List Term
  | [], t => [t]
  | i :: w, t =>
    let L := terms w {t with field := t.field + Pi.single i 1}
    match i with
    | .inl _ => L
    | .inr j => L ++ terms w {t with fixed := e j :: t.fixed} ++
      terms w {t with background := e j :: t.background}

/-- A coordinate multi-index `Pi.single i 1` has total order one. -/
private theorem phaseOrder_coordinate (i : I) : (∑ j, (Pi.single i 1 : A) j) = 1 := by
  simp only [Finset.sum_pi_single', Finset.mem_univ, if_true]

/-- No linearized term exceeds the tested derivative order. -/
theorem term_fieldOrder_le (w : List I) (t : Term) {q : Term} (hq : q ∈ terms w t) :
    (∑ i, q.field i) ≤ (∑ i, t.field i) + w.length := by
  induction w generalizing t with
  | nil =>
    have he : q = t := by simpa only [terms, List.mem_singleton] using hq
    simp [he]
  | cons i w ih =>
    have hD (h : q ∈ terms w {t with field := t.field + Pi.single i 1}) :
        (∑ i, q.field i) ≤ (∑ i, t.field i) + (i :: w).length := by
      have h₀ := ih {t with field := t.field + Pi.single i 1} h
      simp only [phaseOrder_add, phaseOrder_coordinate, List.length_cons] at h₀ ⊢
      omega
    cases i with
    | inl j => exact hD hq
    | inr j =>
      simp only [terms, List.mem_append] at hq
      rcases hq with (h | h) | h
      · exact hD h
      · exact (ih {t with fixed := e j :: t.fixed} h).trans
          (Nat.add_le_add_left (Nat.le_succ _) _)
      · exact (ih {t with background := e j :: t.background} h).trans
          (Nat.add_le_add_left (Nat.le_succ _) _)

/-- The linearized terms in which a velocity derivative acted on one
of the two Maxwellians. -/
def lowerTerms : List I → Term → List Term
  | [], _ => []
  | i :: w, t =>
    let L := lowerTerms w {t with field := t.field + Pi.single i 1}
    match i with
    | .inl _ => L
    | .inr j => L ++ terms w {t with fixed := e j :: t.fixed} ++
      terms w {t with background := e j :: t.background}

/-- The term in which every derivative acts on the field is the leading term. -/
theorem terms_eq_cons_lowerTerms (w : List I) (t : Term) :
    terms w t = {t with field := t.field + phaseWordIndex w} :: lowerTerms w t := by
  induction w generalizing t with
  | nil => simp [terms, lowerTerms, phaseWordIndex]
  | cons i w ih => cases i <;>
      simp only [terms, lowerTerms, ih, phaseWordIndex, add_assoc, List.cons_append]

/-- The velocity order of phase multi-indices is additive. -/
private theorem velocityOrder_add' (a b : A) :
    velocityOrder (a + b) = velocityOrder a + velocityOrder b := by
  simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]

/-- A spatial coordinate multi-index has velocity order zero. -/
private theorem velocityOrder_spatial (j : Fin 3) : velocityOrder (Pi.single (Sum.inl j) 1) = 0
  := by
  simp [velocityOrder]

/-- A velocity coordinate multi-index has velocity order one. -/
private theorem velocityOrder_velocity (j : Fin 3) : velocityOrder (Pi.single (Sum.inr j) 1) = 1
  := by
  simp only [velocityOrder, Pi.single_apply, Sum.inr.injEq]
  simp

/-- In every term of the expansion of a word `w`, the field carries at most the velocity derivatives
it had before plus those of `w`. -/
private theorem terms_velocityOrder_le (w : List I) (t : Term) {q : Term} (hq : q ∈ terms w t) :
    velocityOrder q.field ≤ velocityOrder t.field + velocityOrder (phaseWordIndex w) := by
  induction w generalizing t with
  | nil =>
    have he : q = t := by simpa only [terms, List.mem_singleton] using hq
    simp [he, phaseWordIndex, velocityOrder]
  | cons i w ih =>
    have hl (h : q ∈ terms w {t with field := t.field + Pi.single i 1}) :
        velocityOrder q.field ≤ velocityOrder t.field + velocityOrder (phaseWordIndex (i :: w))
          := by
      simpa only [phaseWordIndex, velocityOrder_add', add_assoc] using ih _ h
    have hle : velocityOrder t.field + velocityOrder (phaseWordIndex w) ≤
        velocityOrder t.field + velocityOrder (phaseWordIndex (i :: w)) := by
      simp only [phaseWordIndex, velocityOrder_add']
      omega
    cases i with
    | inl j => exact hl hq
    | inr j =>
      simp only [terms, List.mem_append] at hq
      exact hq.elim (fun h => h.elim hl (fun h' => (ih {t with fixed := e j :: t.fixed} h').trans
        hle))
        (fun h => (ih {t with background := e j :: t.background} h).trans hle)

/-- Each lower term leaves one velocity derivative available in the
original field budget. -/
theorem lowerTerms_order_lt (w : List I) (t : Term) {q : Term} (hq : q ∈ lowerTerms w t) :
    (∑ i, q.field i) < (∑ i, t.field i) + w.length ∧
      velocityOrder q.field < velocityOrder t.field + velocityOrder (phaseWordIndex w) := by
  induction w generalizing t with
  | nil => simp [lowerTerms] at hq
  | cons i w ih =>
    have hl (h : q ∈ lowerTerms w {t with field := t.field + Pi.single i 1}) :
        (∑ i, q.field i) < (∑ i, t.field i) + (i :: w).length ∧
          velocityOrder q.field < velocityOrder t.field + velocityOrder (phaseWordIndex (i :: w))
            := by
      obtain ⟨h₁, h₂⟩ := ih _ h
      simp only [phaseOrder_add, phaseOrder_coordinate, List.length_cons] at h₁ ⊢
      refine ⟨by omega, ?_⟩
      simpa only [phaseWordIndex, velocityOrder_add', add_assoc] using h₂
    cases i with
    | inl j => exact hl hq
    | inr j =>
      simp only [lowerTerms, List.mem_append] at hq
      rcases hq with (h | h) | h
      · exact hl h
      · have h₁ := term_fieldOrder_le w {t with fixed := e j :: t.fixed} h
        have h₂ := terms_velocityOrder_le w {t with fixed := e j :: t.fixed} h
        change (∑ i, q.field i) ≤ (∑ i, t.field i) + w.length at h₁
        change velocityOrder q.field ≤
          velocityOrder t.field + velocityOrder (phaseWordIndex w) at h₂
        simp only [List.length_cons, phaseWordIndex, velocityOrder_add', velocityOrder_velocity]
        exact ⟨by omega, by omega⟩
      · have h₁ := term_fieldOrder_le w {t with background := e j :: t.background} h
        have h₂ := terms_velocityOrder_le w {t with background := e j :: t.background} h
        change (∑ i, q.field i) ≤ (∑ i, t.field i) + w.length at h₁
        change velocityOrder q.field ≤
          velocityOrder t.field + velocityOrder (phaseWordIndex w) at h₂
        simp only [List.length_cons, phaseWordIndex, velocityOrder_add', velocityOrder_velocity]
        exact ⟨by omega, by omega⟩

/-- Evaluate the linearized phase pairing after distributing the derivatives. -/
def leibnizPairing (side : FixedCollisionInput) (K : CollisionKernel 3)
    (w : List I) (t : Term) (f h : Phase → ℝ) : ℝ :=
  ((terms w t).map fun q =>
    side.pairing K q.fixed q.background (smoothPhaseDerivatives f q.field) h).sum

/-- A spatial direction at the head of the word only differentiates the field. -/
private theorem leibnizPairing_cons_inl (side : FixedCollisionInput) (K : CollisionKernel 3)
    (j : Fin 3) (w : List I) (t : Term) (f h : Phase → ℝ) :
    side.leibnizPairing K (Sum.inl j :: w) t f h =
      side.leibnizPairing K w {t with field := t.field + Pi.single (Sum.inl j) 1} f h := rfl

/-- A velocity direction at the head of the word splits into three terms: the derivative falls on
the field, on the fixed input or on the background factor. -/
private theorem leibnizPairing_cons_inr (side : FixedCollisionInput) (K : CollisionKernel 3)
    (j : Fin 3) (w : List I) (t : Term) (f h : Phase → ℝ) :
    side.leibnizPairing K (Sum.inr j :: w) t f h =
      side.leibnizPairing K w {t with field := t.field + Pi.single (Sum.inr j) 1} f h +
        side.leibnizPairing K w {t with fixed := e j :: t.fixed} f h +
        side.leibnizPairing K w {t with background := e j :: t.background} f h := by
  simp only [leibnizPairing, terms, List.map_append, List.sum_append]

/-- The linearized derivative expansion agrees with the common collision
form tested against the classical phase derivative. -/
theorem leibnizPairing_eq_tested {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (w : List I) (t : Term) {f h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    side.leibnizPairing K w t f h =
      (-1 : ℝ) ^ w.length * side.pairing K t.fixed t.background
        (smoothPhaseDerivatives f t.field) (smoothPhaseDerivatives h (phaseWordIndex w)) := by
  induction w generalizing t with
  | nil => simp [leibnizPairing, terms, phaseWordIndex]
  | cons i w ih =>
    let H := smoothPhaseDerivatives h (phaseWordIndex w)
    have hH := contDiff_smoothPhaseDerivatives hh (phaseWordIndex w)
    have hHC := hasCompactSupport_smoothPhaseDerivatives hhc (phaseWordIndex w)
    have hF := contDiff_smoothPhaseDerivatives hf t.field
    have hFC := hasCompactSupport_smoothPhaseDerivatives hfc t.field
    have hD := phaseDirectionalDerivative_coordinate_eq hf t.field i
    have hDH := phaseDirectionalDerivative_coordinate_eq hh (phaseWordIndex w) i
    rw [phaseWordIndex, add_comm (Pi.single i 1), ← hDH, List.length_cons, pow_succ]
    cases i with
    | inl j =>
      rw [phaseDirection_inl] at hD ⊢
      rw [leibnizPairing_cons_inl, ih]
      change (-1 : ℝ) ^ w.length * side.pairing K t.fixed t.background _ H =
        (-1 : ℝ) ^ w.length * (-1) * side.pairing K t.fixed t.background _
          (phaseDirectionalDerivative (e j, 0) H)
      rw [← hD, ← side.pairing_spatial_lineDeriv hK _ _ _ hF hH hFC hHC]
      ring
    | inr j =>
      rw [phaseDirection_inr] at hD ⊢
      rw [leibnizPairing_cons_inr, ih, ih, ih]
      change (-1 : ℝ) ^ w.length * side.pairing K t.fixed t.background _ H +
          (-1 : ℝ) ^ w.length * side.pairing K (e j :: t.fixed) t.background _ H +
          (-1 : ℝ) ^ w.length * side.pairing K t.fixed (e j :: t.background) _ H =
        (-1 : ℝ) ^ w.length * (-1) * side.pairing K t.fixed t.background _
          (phaseDirectionalDerivative (0, e j) H)
      rw [← hD, ← mul_add, ← mul_add,
        ← side.pairing_velocity_lineDeriv hK _ _ _ hF hH hFC hHC]
      ring

end FixedCollisionInput

end KineticTheory.Boltzmann.AMUXY.JFA

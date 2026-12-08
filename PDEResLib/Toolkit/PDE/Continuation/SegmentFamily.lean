import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Segment families of evolution problems

A *segment family* `P : ℝ → ℝ → X → (ℝ → Y) → X → Prop` abstracts the solution notion of an
evolution problem: `P a b x u y` says that the trajectory `u` solves the problem on the time
interval `[a, b]`, from the state `x` at time `a` to the state `y` at time `b`. The end states
are part of the data because for solution classes defined almost everywhere in time (weak
solutions, `L∞`-in-time solutions) the trajectory has no pointwise values; for continuous
classes `P a b x u y` typically implies `u a = x` and `u b = y`.

A family is a segment family (`IsSegmentFamily`) if it is

* **local in time**: `P a b x u y` depends on `u` only through its values on `[a, b]`;
* **closed under concatenation**: a segment from `x` to `y` on `[a, b]` followed by a segment
  from `y` to `z` on `[b, c]` is a segment from `x` to `z` on `[a, c]`, with the trajectory
  `(Iic b).piecewise u v`.

These are the only axioms used by the continuation theorems of this folder; no uniqueness,
continuity in time or restriction to subintervals is assumed.

## Main definitions and results

* `PDEResLib.IsSegmentFamily`: the two axioms.
* `PDEResLib.IsSegmentFamily.and`, `PDEResLib.IsSegmentFamily.ae`,
  `PDEResLib.IsSegmentFamily.aemeasurable`: closure under conjunction, time-local constraints
  holding almost everywhere, and almost-everywhere measurability.
* `PDEResLib.IsSegmentFamily.IsAutonomous`: segments can be translated in time.
* `PDEResLib.ae_restrict_Ioo_iff_of_le`, `PDEResLib.setLIntegral_Ioo_eq_add`,
  `PDEResLib.aemeasurable_restrict_Ioo_iff_of_le`: splitting `Ioo a c` at `b` (the junction is a
  null set), used for gluing bounds.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PDEResLib

variable {X Y : Type*}

/-! ### Splitting an interval at a point -/

section Split

variable {a b c : ℝ}

/-- An almost-everywhere statement on `(a, c)` is the conjunction of the statements on `(a, b)`
and `(b, c)`; the junction `b` is a null set. -/
theorem ae_restrict_Ioo_iff_of_le {p : ℝ → Prop} (hab : a ≤ b) (hbc : b ≤ c) :
    (∀ᵐ t ∂volume.restrict (Ioo a c), p t) ↔
      (∀ᵐ t ∂volume.restrict (Ioo a b), p t) ∧ ∀ᵐ t ∂volume.restrict (Ioo b c), p t := by
  simp only [restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, ae_restrict_union_iff]

/-- The lower Lebesgue integral over `(a, c)` is the sum of the integrals over `(a, b)` and
`(b, c)`, for any function. -/
theorem setLIntegral_Ioo_eq_add (f : ℝ → ℝ≥0∞) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ t in Ioo a c, f t = (∫⁻ t in Ioo a b, f t) + ∫⁻ t in Ioo b c, f t := by
  simp only [restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Almost-everywhere measurability on `(a, c)` is measurability on `(a, b)` and on `(b, c)`. -/
theorem aemeasurable_restrict_Ioo_iff_of_le {β : Type*} [MeasurableSpace β] {f : ℝ → β}
    (hab : a ≤ b) (hbc : b ≤ c) :
    AEMeasurable f (volume.restrict (Ioo a c)) ↔
      AEMeasurable f (volume.restrict (Ioo a b)) ∧ AEMeasurable f (volume.restrict (Ioo b c)) := by
  simp only [restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, aemeasurable_union_iff]

/-- The concatenated trajectory is the first trajectory on `(a, b)`. -/
theorem ae_restrict_Ioo_piecewise_eq_left (u v : ℝ → Y) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), (Iic b).piecewise u v t = u t :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
    piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht.2.le)

/-- The concatenated trajectory is the second trajectory on `(b, c)`. -/
theorem ae_restrict_Ioo_piecewise_eq_right (u v : ℝ → Y) :
    ∀ᵐ t ∂volume.restrict (Ioo b c), (Iic b).piecewise u v t = v t :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
    piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 ht.1)

end Split

/-! ### Segment families -/

/-- A **segment family**: `P a b x u y` means that `u` solves the evolution problem on the time
interval `[a, b]`, from the state `x` at time `a` to the state `y` at time `b`. The family is
local in time (`congr`) and closed under concatenation at a common state (`glue`). -/
structure IsSegmentFamily (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) : Prop where
  /-- Locality: a segment depends only on the trajectory on `[a, b]`. -/
  congr : ∀ ⦃a b : ℝ⦄ ⦃x y : X⦄ ⦃u v : ℝ → Y⦄, P a b x u y → EqOn u v (Icc a b) → P a b x v y
  /-- Concatenation at a common state, with the trajectory `(Iic b).piecewise u v`. -/
  glue : ∀ ⦃a b c : ℝ⦄ ⦃x y z : X⦄ ⦃u v : ℝ → Y⦄, a < b → b < c → P a b x u y →
    P b c y v z → P a c x ((Iic b).piecewise u v) z

namespace IsSegmentFamily

variable {P Q : ℝ → ℝ → X → (ℝ → Y) → X → Prop}

/-- Segment families are closed under conjunction. -/
protected theorem and (hP : IsSegmentFamily P) (hQ : IsSegmentFamily Q) :
    IsSegmentFamily fun a b x u y => P a b x u y ∧ Q a b x u y where
  congr _ _ _ _ _ _ h huv := ⟨hP.congr h.1 huv, hQ.congr h.2 huv⟩
  glue _ _ _ _ _ _ _ _ hab hbc h₁ h₂ := ⟨hP.glue hab hbc h₁.1 h₂.1, hQ.glue hab hbc h₁.2 h₂.2⟩

/-- A constraint on the trajectory holding almost everywhere in time (a sign condition, a
conservation law, a pointwise bound) is a segment family. -/
protected theorem ae (C : Y → Prop) :
    IsSegmentFamily fun a b (_ : X) u (_ : X) => ∀ᵐ t ∂volume.restrict (Ioo a b), C (u t) where
  congr a b _ _ u v h huv := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rwa [← huv (Ioo_subset_Icc_self htI)]
  glue a b c _ _ _ u v hab hbc h₁ h₂ := by
    rw [ae_restrict_Ioo_iff_of_le hab.le hbc.le]
    constructor
    · filter_upwards [h₁, ae_restrict_Ioo_piecewise_eq_left u v] with t ht he
      rwa [he]
    · filter_upwards [h₂, ae_restrict_Ioo_piecewise_eq_right u v] with t ht he
      rwa [he]

/-- Almost-everywhere measurability of an observable of the trajectory is a segment family. -/
protected theorem aemeasurable {β : Type*} [MeasurableSpace β] (f : Y → β) :
    IsSegmentFamily fun a b (_ : X) u (_ : X) =>
      AEMeasurable (fun t => f (u t)) (volume.restrict (Ioo a b)) where
  congr a b _ _ u v h huv := h.congr <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [huv (Ioo_subset_Icc_self ht)]
  glue a b c _ _ _ u v hab hbc h₁ h₂ := by
    rw [aemeasurable_restrict_Ioo_iff_of_le hab.le hbc.le]
    refine ⟨h₁.congr ?_, h₂.congr ?_⟩
    · filter_upwards [ae_restrict_Ioo_piecewise_eq_left u v] with t ht
      rw [ht]
    · filter_upwards [ae_restrict_Ioo_piecewise_eq_right u v] with t ht
      rw [ht]

/-- An **autonomous** family: every segment can be translated in time. -/
def IsAutonomous (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) : Prop :=
  ∀ ⦃a b : ℝ⦄ ⦃x y : X⦄ ⦃u : ℝ → Y⦄ (d : ℝ), P a b x u y →
    P (a + d) (b + d) x (fun t => u (t - d)) y

end IsSegmentFamily

end PDEResLib

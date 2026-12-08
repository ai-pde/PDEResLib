import PDEResearchLib.Toolkit.PDE.Continuation.UniformStep

/-!
# Uniqueness by segments

Continuation (`IsSegmentFamily.exists_forall_of_uniformStep`) builds a global trajectory without
using uniqueness. This file proves uniqueness of global trajectories separately, from uniqueness
on short segments: if two segments of length at most `τ > 0` that start at the same admissible
state agree almost everywhere and end at the same state, and admissible states stay admissible,
then two trajectories from the same admissible state whose restrictions are segments reaching
every horizon agree almost everywhere on `(0, ∞)`.

Besides locality and concatenation, the argument needs **restriction**: a segment on `[a, c]`
splits at every `b ∈ [a, c]` into a segment on `[a, b]` followed by one on `[b, c]`, through some
intermediate state. For weak solution classes with a continuous representative this state is the
value of the representative at time `b`.

## Main results

* `PDEResLib.ae_eq_of_uniqueStep`: uniqueness on segments of length `τ` gives uniqueness of
  global trajectories, almost everywhere on `(0, ∞)`;
* `PDEResLib.IsSegmentFamily.exists_ae_unique_of_uniformStep`: continuation by uniform steps
  together with uniqueness on segments gives a global trajectory, unique almost everywhere.

## Implementation notes

Uniqueness is stated almost everywhere in time, as for weak solutions; the end states, which are
part of the segment data, are required to coincide exactly, since they are the data of the next
segment. The induction runs over the times `n τ`, `n ∈ ℕ`.
-/

open MeasureTheory Set

namespace PDEResLib

variable {X Y : Type*} {P : ℝ → ℝ → X → (ℝ → Y) → X → Prop} {I : Set X} {τ : ℝ}

/-- Uniqueness on `[0, n τ]` from uniqueness on segments of length `τ`: two segments on
`[0, n τ]` from the same admissible state agree almost everywhere, end at the same state, and
that state is admissible. -/
theorem ae_eq_and_eq_of_uniqueStep_natCast (hτ : 0 < τ)
    (hrestrict : ∀ ⦃a b c : ℝ⦄ ⦃x z : X⦄ ⦃u : ℝ → Y⦄, a ≤ b → b ≤ c → P a c x u z →
      ∃ y, P a b x u y ∧ P b c y u z)
    (hstay : ∀ ⦃a b : ℝ⦄ ⦃x y : X⦄ ⦃u : ℝ → Y⦄, x ∈ I → P a b x u y → y ∈ I)
    (hunique : ∀ a, 0 ≤ a → ∀ x ∈ I, ∀ b, a ≤ b → b ≤ a + τ → ∀ (u v : ℝ → Y) (y z : X),
      P a b x u y → P a b x v z → (∀ᵐ t ∂volume.restrict (Ioo a b), u t = v t) ∧ y = z)
    {x : X} (hx : x ∈ I) (n : ℕ) {u v : ℝ → Y} {y z : X}
    (hu : P 0 (n * τ) x u y) (hv : P 0 (n * τ) x v z) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 (n * τ)), u t = v t) ∧ y = z ∧ y ∈ I := by
  induction n generalizing y z with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hu hv ⊢
    obtain ⟨-, hyz⟩ := hunique 0 le_rfl x hx 0 le_rfl (by linarith) u v y z hu hv
    exact ⟨by simp, hyz, hstay hx hu⟩
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n * τ := by positivity
    have hn1 : (n : ℝ) * τ ≤ (n + 1 : ℕ) * τ := by push_cast; nlinarith
    obtain ⟨y₁, hu₁, hu₂⟩ := hrestrict hn hn1 hu
    obtain ⟨z₁, hv₁, hv₂⟩ := hrestrict hn hn1 hv
    obtain ⟨hae, rfl, hy₁⟩ := ih hu₁ hv₁
    obtain ⟨hae₂, hyz⟩ := hunique (n * τ) hn y₁ hy₁ ((n + 1 : ℕ) * τ) hn1
      (by push_cast; linarith) u v y z hu₂ hv₂
    refine ⟨(ae_restrict_Ioo_iff_of_le hn hn1).2 ⟨hae, hae₂⟩, hyz, hstay hy₁ hu₂⟩

/-- **Uniqueness by segments.** Let `P` be a family of segments that can be restricted to
subintervals, let admissible states (`I`) stay admissible, and let two segments of length at most
`τ > 0` starting at the same admissible state at a time `a ≥ 0` agree almost everywhere on
`(a, b)` and end at the same state. Then two trajectories from the same admissible state whose
restrictions are segments from time `0` reaching every horizon agree almost everywhere on
`(0, ∞)`. -/
theorem ae_eq_of_uniqueStep (hτ : 0 < τ)
    (hrestrict : ∀ ⦃a b c : ℝ⦄ ⦃x z : X⦄ ⦃u : ℝ → Y⦄, a ≤ b → b ≤ c → P a c x u z →
      ∃ y, P a b x u y ∧ P b c y u z)
    (hstay : ∀ ⦃a b : ℝ⦄ ⦃x y : X⦄ ⦃u : ℝ → Y⦄, x ∈ I → P a b x u y → y ∈ I)
    (hunique : ∀ a, 0 ≤ a → ∀ x ∈ I, ∀ b, a ≤ b → b ≤ a + τ → ∀ (u v : ℝ → Y) (y z : X),
      P a b x u y → P a b x v z → (∀ᵐ t ∂volume.restrict (Ioo a b), u t = v t) ∧ y = z)
    {x : X} (hx : x ∈ I) {u v : ℝ → Y}
    (hu : ∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y, P 0 b x u y) (hv : ∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ z, P 0 b x v z) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), u t = v t := by
  refine ae_restrict_Ioi_of_forall_exists_le fun T => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (T / τ)
  have hT : T ≤ n * τ := by rwa [div_le_iff₀ hτ] at hn
  have hn0 : (0 : ℝ) ≤ n * τ := by positivity
  obtain ⟨b, hb, y, hy⟩ := hu (n * τ)
  obtain ⟨c, hc, z, hz⟩ := hv (n * τ)
  obtain ⟨y', hy', -⟩ := hrestrict hn0 hb hy
  obtain ⟨z', hz', -⟩ := hrestrict hn0 hc hz
  exact ⟨n * τ, hT, (ae_eq_and_eq_of_uniqueStep_natCast hτ hrestrict hstay hunique hx n hy'
    hz').1⟩

/-- **Global existence and uniqueness by segments.** Continuation by uniform steps
(`IsSegmentFamily.exists_forall_of_uniformStep`) gives a trajectory from every admissible state
whose restrictions are segments reaching every horizon; uniqueness on segments
(`ae_eq_of_uniqueStep`) makes every other such trajectory equal to it almost everywhere on
`(0, ∞)`. -/
theorem IsSegmentFamily.exists_ae_unique_of_uniformStep (hP : IsSegmentFamily P) (hτ : 0 < τ)
    (hstep : ∀ a, 0 ≤ a → ∀ x ∈ I, ∃ b, a + τ ≤ b ∧ ∃ u y, P a b x u y ∧ y ∈ I)
    (hrestrict : ∀ ⦃a b c : ℝ⦄ ⦃x z : X⦄ ⦃u : ℝ → Y⦄, a ≤ b → b ≤ c → P a c x u z →
      ∃ y, P a b x u y ∧ P b c y u z)
    (hstay : ∀ ⦃a b : ℝ⦄ ⦃x y : X⦄ ⦃u : ℝ → Y⦄, x ∈ I → P a b x u y → y ∈ I)
    (hunique : ∀ a, 0 ≤ a → ∀ x ∈ I, ∀ b, a ≤ b → b ≤ a + τ → ∀ (u v : ℝ → Y) (y z : X),
      P a b x u y → P a b x v z → (∀ᵐ t ∂volume.restrict (Ioo a b), u t = v t) ∧ y = z)
    {x : X} (hx : x ∈ I) :
    ∃ u : ℝ → Y, (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y) ∧
      ∀ v : ℝ → Y, (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ z, P 0 b x v z) →
        ∀ᵐ t ∂volume.restrict (Ioi 0), v t = u t := by
  obtain ⟨u, hu⟩ := hP.exists_forall_of_uniformStep hτ hstep hx
  refine ⟨u, hu, fun v hv => ae_eq_of_uniqueStep hτ hrestrict hstay hunique hx hv fun T => ?_⟩
  obtain ⟨b, hb, y, -, h⟩ := hu T
  exact ⟨b, hb, y, h⟩

end PDEResLib

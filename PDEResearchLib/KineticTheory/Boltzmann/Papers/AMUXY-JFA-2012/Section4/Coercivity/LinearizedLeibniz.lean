import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.VelocityDerivativeExpansion

/-!
# The leading and lower-order terms of the first linearized operator

The proof of the second part of Proposition 4.8 (p. 984) uses the Leibniz formula
`∂_β L₁(g) = L₁(∂_β g) + ∑_{|β₁|<|β|} C_{β₁,β₂} T(∂_{β₂}μ, ∂_{β₁}g, ∂_{β₃}μ)`, a special case of
(4.4). Here the formula is organized as a list of terms indexed by partitions of the list of
derivative directions among the incoming Maxwellian, the perturbation and the outgoing Maxwellian.

## Main results

* `LinearizedDerivativeTerm`, `LinearizedDerivativeTerm.all`, `LinearizedDerivativeTerm.lower`: the
  terms of the expansion and the lower-order terms.
* `LinearizedDerivativeTerm.field_length_lt_of_mem_lower`: every lower-order term differentiates the
  perturbation strictly fewer times.
* `LinearizedDerivativeTerm.velocityLeibnizPairing_eq_leading_add`: the tested derivative equals the
  leading term `(L₁ ∂_β g, h)` plus the lower-order sum.
-/

open PDEResLib
open scoped SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- Apply a sequence of velocity derivatives in the order in which they
are assigned in the Leibniz expansion. -/
def velocityDerivatives (E : List V) (g : S) : S :=
  E.foldl (fun u e => ∂_{e} u) g

/-- A partition of the derivative directions among the incoming
Maxwellian, the perturbation and the outgoing Maxwellian. -/
structure LinearizedDerivativeTerm where
  /-- Velocity derivatives on the incoming Gaussian factor. -/
  incoming : List V
  /-- Velocity derivatives on the perturbation. -/
  field : List V
  /-- Velocity derivatives on the outgoing Gaussian factor. -/
  outgoing : List V

namespace LinearizedDerivativeTerm

/-- All terms in the directional Leibniz rule. -/
def all : List V → List LinearizedDerivativeTerm
  | [] => [⟨[], [], []⟩]
  | e :: E =>
    (all E).map (fun t => { t with incoming := e :: t.incoming }) ++
      (all E).map (fun t => { t with field := e :: t.field }) ++
      (all E).map (fun t => { t with outgoing := e :: t.outgoing })

/-- Terms in which at least one derivative falls on a Maxwellian. -/
def lower : List V → List LinearizedDerivativeTerm
  | [] => []
  | e :: E =>
    (all E).map (fun t => { t with incoming := e :: t.incoming }) ++
      (lower E).map (fun t => { t with field := e :: t.field }) ++
      (all E).map (fun t => { t with outgoing := e :: t.outgoing })

/-- The perturbation receives a sublist of the original directions. -/
theorem field_sublist_of_mem_all {E : List V} {t : LinearizedDerivativeTerm} (ht : t ∈ all E) :
    List.Sublist t.field E := by
  induction E generalizing t with
  | nil =>
    simp only [all, List.mem_singleton] at ht
    subst t
    exact List.Sublist.slnil
  | cons e E ih =>
    simp only [all, List.mem_append, List.mem_map] at ht
    rcases ht with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · exact (ih hu).cons e
    · exact (ih hu).cons_cons e
    · exact (ih hu).cons e

/-- The first input also receives a sublist of the original directions. -/
theorem incoming_sublist_of_mem_all {E : List V} {t : LinearizedDerivativeTerm}
    (ht : t ∈ all E) : List.Sublist t.incoming E := by
  induction E generalizing t with
  | nil =>
    simp only [all, List.mem_singleton] at ht
    subst t
    exact List.Sublist.slnil
  | cons e E ih =>
    simp only [all, List.mem_append, List.mem_map] at ht
    rcases ht with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · exact (ih hu).cons_cons e
    · exact (ih hu).cons e
    · exact (ih hu).cons e

/-- Every remainder term differentiates the perturbation strictly fewer times. -/
theorem field_length_lt_of_mem_lower {E : List V} {t : LinearizedDerivativeTerm}
    (ht : t ∈ lower E) : t.field.length < E.length := by
  induction E generalizing t with
  | nil => simp [lower] at ht
  | cons e E ih =>
    simp only [lower, List.mem_append, List.mem_map] at ht
    rcases ht with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · exact Nat.lt_succ_of_le (field_sublist_of_mem_all hu).length_le
    · exact Nat.succ_lt_succ (ih hu)
    · exact Nat.lt_succ_of_le (field_sublist_of_mem_all hu).length_le

/-- Pair a single term of the expansion against a velocity test. -/
def pairing (K : CollisionKernel 3) (A B : List V) (g h : S)
    (t : LinearizedDerivativeTerm) : ℝ :=
  backgroundCollisionPairing K (maxwellianDerivative (t.outgoing.reverse ++ B))
    (maxwellianDerivative (t.incoming.reverse ++ A)) (velocityDerivatives t.field g) h

/-- The directional Leibniz pairing with a differentiated outgoing Maxwellian `∂_A μ^{1/2}` is the
sum, over all partitions in `all E`, of the pairings of the individual terms. This is the
multi-index form of (4.4) for `L₁`, used to split off the leading term. -/
theorem velocityLeibnizPairing_eq_sum_all (K : CollisionKernel 3)
    (E A B : List V) (g h : S) :
    velocityLeibnizPairing K E B (maxwellianDerivative A) g h =
      ((all E).map (pairing K A B g h)).sum := by
  induction E generalizing A B g with
  | nil => simp [all, pairing, velocityDerivatives, velocityLeibnizPairing]
  | cons e E ih =>
    change velocityLeibnizPairing K E B (maxwellianDerivative (e :: A)) g h +
        velocityLeibnizPairing K E B (maxwellianDerivative A) (∂_{e} g) h +
        velocityLeibnizPairing K E (e :: B) (maxwellianDerivative A) g h =
      ((all (e :: E)).map (pairing K A B g h)).sum
    rw [ih, ih, ih]
    unfold pairing
    simp only [all, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.reverse_cons, List.append_assoc, List.singleton_append, velocityDerivatives,
      List.foldl_cons]
    abel

/-- The exact leading term and lower-order sum of Proposition 4.8. -/
theorem velocityLeibnizPairing_eq_leading_add (K : CollisionKernel 3)
    (E A B : List V) (g h : S) :
    velocityLeibnizPairing K E B (maxwellianDerivative A) g h =
      backgroundCollisionPairing K (maxwellianDerivative B) (maxwellianDerivative A)
        (velocityDerivatives E g) h + ((lower E).map (pairing K A B g h)).sum := by
  induction E generalizing A B g with
  | nil => simp [lower, velocityDerivatives, velocityLeibnizPairing]
  | cons e E ih =>
    change velocityLeibnizPairing K E B (maxwellianDerivative (e :: A)) g h +
        velocityLeibnizPairing K E B (maxwellianDerivative A) (∂_{e} g) h +
        velocityLeibnizPairing K E (e :: B) (maxwellianDerivative A) g h = _
    rw [velocityLeibnizPairing_eq_sum_all, ih, velocityLeibnizPairing_eq_sum_all]
    unfold pairing
    simp only [lower, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.reverse_cons, List.append_assoc, List.singleton_append, velocityDerivatives,
      List.foldl_cons]
    abel

end LinearizedDerivativeTerm
end KineticTheory.Boltzmann.AMUXY.JFA

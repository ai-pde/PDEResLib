import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportDerivatives

/-! # The frozen solver's transport domain

The local existence proofs of Section 5 of [AMUXY12] solve a linear equation
`∂_t g + v · ∇_x g + …` by an energy method. In the Hilbert space framework used here the transport
operator `v · ∇_x` is defined on a smaller test space: the derivative family is enlarged by one
spatial order and every weight gains one power of `⟨v⟩`, so that `v · ∇_x ∂^α_β g` is bounded in the
energy space. This file defines this domain and the component estimates it provides.

## Main definitions

* `TransportSpace N M p`: the phase Sobolev space with orders `|α| + |β| ≤ N + 1`, `|β| ≤ M` and
  weights `⟨v⟩^{p(a) + 1}`.
* `SpatialTransportSpace`, `PolynomialTransportSpace`, `ModifiedTransportSpace`: the three cases
  of the energy spaces in `EnergySpace`.
* `transportComponentRepresentative u`: the physical derivatives of `u`.

## Main results

* `transportComponent_estimate`: a multiplier bounded by `⟨v⟩^{p(a)+1}` times a component is in
  `L²` with norm at most `‖u‖`.
* `memPhaseSobolev_of_transportSpace`: elements of the transport space lie in the energy space.
* `transport_leading_estimate`: the leading term `⟨v⟩^{p(a)} v_i ∂^{a + e_{x_i}} u` is bounded.
* `transport_commutator_estimate`: the commutator terms `∂_{x_i} ∂^{a - e_{v_i}} u` of
  `[∂^a, v · ∇_x]` are bounded by the energy norm when the weight does not decrease under trading a
  velocity derivative for a spatial one.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3
/-- Local notation for `fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)`. -/
local notation "X" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
/-- Local notation for `fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)`. -/
local notation "B" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)
/-- The polynomial bracket weight on three-dimensional velocity space. -/
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

/-- The transport space has one additional spatial order and one extra bracket power.
The admissible velocity orders are those of the energy space: total order at most `N + 1`,
velocity order at most `M`, weight `⟨v⟩^{p(a) + 1}` on the component of index `a`. -/
abbrev TransportSpace (N M : ℕ) (p : A → ℝ) :=
  PhaseSobolevSpace (derivativeOrders (N + 1) M) (w ∘ fun a => p a + 1)

/-- The spatial-only transport domain for AMUXY JFA (2012), §5.2. -/
abbrev SpatialTransportSpace (N : ℕ) := TransportSpace N 0 (fun _ => 0)

/-- The ordinary polynomial transport domain for AMUXY JFA (2012), §5.1. -/
abbrev PolynomialTransportSpace (N : ℕ) (ℓ : ℝ) :=
  TransportSpace N N (polynomialWeightExponent ℓ)

/-- The modified polynomial transport domain for AMUXY JFA (2012), §6.2. -/
abbrev ModifiedTransportSpace (N : ℕ) (s γ ℓ : ℝ) :=
  TransportSpace N N (modifiedWeightExponent s γ ℓ)

/-- The physical derivatives of the transport field: `a ↦ ∂^a u`, recovered from the weighted
components (and zero off the derivative family). -/
def transportComponentRepresentative {N M : ℕ} {p : A → ℝ}
    (u : TransportSpace N M p) : A → Phase → ℝ :=
  phaseComponentRepresentative (w ∘ fun a => p a + 1) u.components

/-- Weighted L² control of one component in the transport domain: if `|m(z)| ≤ c ⟨v⟩^{p(a)+1}`,
then `m ∂^a u ∈ L²` with `‖m ∂^a u‖_{L²} ≤ c ‖u‖`. -/
theorem transportComponent_estimate {N M : ℕ} {p : A → ℝ} (u : TransportSpace N M p)
    {a : A} (ha : a ∈ (derivativeOrders (N + 1) M).indices)
    {m : Phase → ℝ} (hm : Measurable m) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hb : ∀ z, ‖m z‖ₑ ≤ c * ENNReal.ofReal (bracket z.2 ^ (p a + 1))) :
    MemLp (fun z => m z * transportComponentRepresentative u a z) 2 volume ∧
      eLpNorm (fun z => m z * transportComponentRepresentative u a z) 2 volume ≤ c * ‖u‖ₑ := by
  let j : PhaseDerivativeIndex (derivativeOrders (N + 1) M) := ⟨a, ha⟩
  let D := transportComponentRepresentative u
  have hEq (z : Phase) : (w (p a + 1)) z.2 * D a z = u.components j z :=
    phaseWeight_mul_componentRepresentative (w ∘ fun a => p a + 1) u.components j z
  have hD : Measurable (D a) := by
    have he := phaseComponentRepresentative_apply (w ∘ fun a => p a + 1) u.components j
    change D a = _ at he
    rw [he]
    exact (continuous_inv_phaseWeight (w (p a + 1))).measurable.mul
      (Lp.stronglyMeasurable _).measurable
  have hle : eLpNorm (fun z => m z * D a z) 2 volume ≤ c * eLpNorm (u.components j) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (Lp.aestronglyMeasurable _)
    refine ae_of_all _ fun z => ?_
    have hpos := bracket_rpow_pos z.2 (p a + 1)
    rw [enorm_mul]
    calc
      _ ≤ c * ENNReal.ofReal (bracket z.2 ^ (p a + 1)) * ‖D a z‖ₑ := by
        gcongr
        exact hb z
      _ = _ := by
        have hw : ENNReal.ofReal (bracket z.2 ^ (p a + 1)) =
            ‖bracket z.2 ^ (p a + 1)‖ₑ := by
          rw [← ofReal_norm, Real.norm_of_nonneg hpos.le]
        rw [mul_assoc, hw, ← enorm_mul]
        exact congrArg (fun r : ℝ => c * ‖r‖ₑ) (hEq z)
  have hj : ‖u.components j‖ ≤ ‖u‖ := PiLp.norm_apply_le u.components j
  have hEN : eLpNorm (u.components j) 2 volume ≤ ‖u‖ₑ := by
    rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hj
  refine ⟨⟨(hm.mul hD).aestronglyMeasurable, ?_⟩, hle.trans (mul_le_mul_right hEN c)⟩
  exact hle.trans_lt (ENNReal.mul_lt_top hc.lt_top (Lp.memLp _).2)

/-- An index of the energy family belongs to the enlarged transport family. -/
private theorem mem_enlarged_orders {N M : ℕ} {a : A} (ha : a ∈ (derivativeOrders N M).indices) :
    a ∈ (derivativeOrders (N + 1) M).indices := ⟨ha.1.trans (Nat.le_succ _), ha.2⟩

/-- The energy representative of an element of the transport domain, using the original weights. -/
theorem memPhaseSobolev_of_transportSpace {N M : ℕ} {p : A → ℝ}
    (u : TransportSpace N M p) :
    MemPhaseSobolev (derivativeOrders N M) (w ∘ p) u.representative := by
  let D := transportComponentRepresentative u
  have hD := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  refine ⟨D, rfl, fun a i ha => hD a i (mem_enlarged_orders ha), fun a ha => ?_⟩
  apply (transportComponent_estimate u (mem_enlarged_orders ha)
    (c := 1) ((continuous_bracket_rpow _).measurable.comp measurable_snd) (by simp) ?_).1
  intro z
  change ‖bracket z.2 ^ p a‖ₑ ≤ _
  rw [← ofReal_norm, Real.norm_of_nonneg (bracket_rpow_pos _ _).le, one_mul]
  exact ENNReal.ofReal_le_ofReal (bracket_rpow_mono (by linarith))

/-- The weighted leading transport term has the bound supplied by the extra bracket power:
`‖⟨v⟩^{p(a)} v_i ∂^{a + e_{x_i}} u‖_{L²} ≤ ‖u‖` when spatial derivatives do not change the weight.
-/
theorem transport_leading_estimate {N M : ℕ} {p : A → ℝ} (u : TransportSpace N M p)
    {a : A} (ha : a ∈ (derivativeOrders N M).indices) (i : Fin 3)
    (hp : p (a + X i) = p a) :
    let L := fun z => bracket z.2 ^ p a * z.2 i *
      transportComponentRepresentative u (a + X i) z
    MemLp L 2 volume ∧ eLpNorm L 2 volume ≤ ‖u‖ₑ := by
  intro L
  have h := transportComponent_estimate u (add_spatial_mem_derivativeOrders ha i)
    (m := fun z => bracket z.2 ^ p a * z.2 i) (c := 1) (by
      exact ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
        ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd)) (by simp) ?_
  · simpa only [one_mul] using h
  · intro z
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (bracket_rpow_pos _ _), one_mul,
      hp, Real.rpow_add_one (bracket_pos _).ne']
    apply ENNReal.ofReal_le_ofReal
    have hv : |z.2 i| ≤ ‖z.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 i
    exact mul_le_mul_of_nonneg_left (hv.trans (norm_le_bracket _)) (bracket_rpow_pos _ _).le

/-- Each transport commutator component is bounded by the corresponding component of H: the term
`a_{v_i} ⟨v⟩^{p(a)} ∂^{a - e_{v_i} + e_{x_i}} u` produced by `∂^a (v_i ∂_{x_i} u)`, with the
multiplicity bounded by `min N M`. -/
theorem transport_commutator_estimate_min {N M : ℕ} {p : A → ℝ}
    (u : PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)) {a : A}
    (ha : a ∈ (derivativeOrders N M).indices) (i : Fin 3)
    (hp : a (.inr i) ≠ 0 → p a ≤ p (a - B i + X i)) :
    let D := phaseComponentRepresentative (w ∘ p) u.components
    let R := fun z => bracket z.2 ^ p a * (a (.inr i) : ℝ) * D (a - B i + X i) z
    MemLp R 2 volume ∧ eLpNorm R 2 volume ≤ ((min N M : ℕ) : ℝ≥0∞) * ‖u‖ₑ := by
  classical
  intro D R
  by_cases hi : a (.inr i) = 0
  · have hzero : R = 0 := by funext z; simp [R, hi]
    simp [hzero, MemLp.zero]
  let b := a - B i + X i
  let j : PhaseDerivativeIndex (derivativeOrders N M) :=
    ⟨b, transport_commutator_mem_derivativeOrders ha hi⟩
  have hb : p a - p b ≤ 0 := sub_nonpos.mpr (hp hi)
  let m (z : Phase) := (a (.inr i) : ℝ) * bracket z.2 ^ (p a - p b)
  have hm : Measurable m := measurable_const.mul ((continuous_bracket_rpow _).measurable.comp
    measurable_snd)
  have he : R = m * ⇑(u.components j) := by
    funext z
    rw [Pi.mul_apply, ← phaseWeight_mul_componentRepresentative (w ∘ p) u.components j z]
    have hr := Real.rpow_add (bracket_pos z.2) (p a - p b) (p b)
    rw [sub_add_cancel] at hr
    change bracket z.2 ^ p a * (a (.inr i) : ℝ) * D b z =
      m z * (bracket z.2 ^ p b * D b z)
    dsimp only [m]
    rw [hr]
    ring
  have hle : eLpNorm R 2 volume ≤ ((min N M : ℕ) : ℝ≥0∞) * eLpNorm (u.components j) 2 volume := by
    rw [he]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (Lp.aestronglyMeasurable _)
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply, enorm_mul]
    gcongr
    have hN : a (.inr i) ≤ N :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans ha.1
    have hM : a (.inr i) ≤ M :=
      (Finset.single_le_sum (s := Finset.univ) (f := fun j => a (Sum.inr j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha.2
    have hbr : bracket z.2 ^ (p a - p b) ≤ 1 := by
      simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) hb
    rw [← ofReal_norm, Real.norm_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (bracket_rpow_pos _ _).le)]
    have hnm : m z ≤ ((min N M : ℕ) : ℝ) := by
      dsimp only [m]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hbr).trans (by exact_mod_cast le_min hN hM)
    exact (ENNReal.ofReal_le_ofReal hnm).trans_eq (ENNReal.ofReal_natCast (min N M))
  have hEN : eLpNorm (u.components j) 2 volume ≤ ‖u‖ₑ := by
    rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.components j)
  refine ⟨⟨?_, hle.trans_lt (ENNReal.mul_lt_top (by simp) (Lp.memLp _).2)⟩,
    hle.trans (mul_le_mul_right hEN _)⟩
  rw [he]
  exact (hm.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable

/-- The transport commutator bound using the total derivative order: the same estimate with the
multiplicity bounded by `N`. -/
theorem transport_commutator_estimate {N M : ℕ} {p : A → ℝ}
    (u : PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)) {a : A}
    (ha : a ∈ (derivativeOrders N M).indices) (i : Fin 3)
    (hp : a (.inr i) ≠ 0 → p a ≤ p (a - B i + X i)) :
    let D := phaseComponentRepresentative (w ∘ p) u.components
    let R := fun z => bracket z.2 ^ p a * (a (.inr i) : ℝ) * D (a - B i + X i) z
    MemLp R 2 volume ∧ eLpNorm R 2 volume ≤ (N : ℝ≥0∞) * ‖u‖ₑ := by
  have h := transport_commutator_estimate_min u ha i hp
  exact ⟨h.1, h.2.trans (mul_le_mul' (by exact_mod_cast min_le_left N M) le_rfl)⟩

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportSpace

/-! # Bounded transport from the test space into the energy space

This file constructs the transport operator `u ↦ v · ∇_x u` of [AMUXY12] as a bounded linear map
from the transport domain `TransportSpace N M p` into the energy space with weights `⟨v⟩^{p(a)}`.
Its components are computed by the Leibniz rule
`∂^a(v · ∇_x u) = v · ∇_x ∂^a u + ∑_i a_{v_i} ∂_{x_i} ∂^{a - e_{v_i}} u`, and the weights used in
the
paper are admissible: they do not depend on spatial derivatives and do not decrease when a velocity
derivative is traded for a spatial one.

## Main definitions

* `IsTransportWeight p`: the two admissibility conditions on the weight exponents.
* `spatialTransport hp u`, `spatialTransportCLM hp`: the transport operator.
* `transportToEnergy u`: the inclusion of the transport domain into the energy space.

## Main results

* `isTransportWeight_spatial`, `isTransportWeight_polynomial`, `isTransportWeight_modified`: the
  three weights of the paper are admissible.
* `spatialTransport_representative`: the operator represents `v · ∇_x u`.
* `spatialTransport_component_le`, `norm_spatialTransport_le`: bounds with constants depending
  only on the derivative family.
* `norm_transportToEnergy_le`: boundedness of the inclusion.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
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
/-- Local notation for `fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)`. -/
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)

/-- The paper's weights depend only on velocity derivatives, and decrease with their order:
`p(a + e_{x_i}) = p(a)`, and `p(a) ≤ p(a - e_{v_i} + e_{x_i})` whenever `a_{v_i} ≠ 0`. -/
structure IsTransportWeight (p : A → ℝ) : Prop where
  /-- For every `a i`, `p (a + X i)` equals `p a`. -/
  spatial : ∀ a i, p (a + X i) = p a
  /-- For every `a i`, if `a (.inr i)` is nonzero, then `p a` is bounded above by `p (a - B i + X
  i)`. -/
  commutator : ∀ a i, a (.inr i) ≠ 0 → p a ≤ p (a - B i + X i)

/-- The zero weight of the spatial energy space is admissible. -/
theorem isTransportWeight_spatial : IsTransportWeight (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩

/-- The polynomial weight `ℓ - |β|` of `H^N_ℓ` is admissible. -/
theorem isTransportWeight_polynomial (ℓ : ℝ) :
    IsTransportWeight (polynomialWeightExponent ℓ) := by
  constructor
  · intro a i
    simp [polynomialWeightExponent, velocityOrder, Pi.add_apply, Pi.single_apply]
  · intro a i _
    apply sub_le_sub_left
    apply Nat.cast_le.mpr
    simp only [velocityOrder, Pi.add_apply, Pi.single_apply, Sum.inl_ne_inr, if_false, add_zero]
    exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _

/-- The modified weight of Theorem 1.5 is admissible. -/
theorem isTransportWeight_modified (s γ ℓ : ℝ) :
    IsTransportWeight (modifiedWeightExponent s γ ℓ) := by
  let h := isTransportWeight_polynomial ℓ
  exact ⟨fun a i => congrArg (|2 * s + γ| * ·) (h.spatial a i),
    fun a i hi => mul_le_mul_of_nonneg_left (h.commutator a i hi) (abs_nonneg _)⟩

/-- `v · ∇_x u` has weak derivatives `transportDerivatives` in the energy space. -/
private theorem transport_memPhaseSobolev {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N M p) :
    MemPhaseSobolev (derivativeOrders N M) (w ∘ p)
      (transportDerivatives (transportComponentRepresentative u) 0) := by
  let D := transportComponentRepresentative u
  have hD := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  refine ⟨transportDerivatives D, rfl, hasPhaseWeakDerivatives_transport hD, ?_⟩
  intro a ha
  have hTerm (i : Fin 3) :
      MemLp (fun z => bracket z.2 ^ p a * (z.2 i * D (a + X i) z +
        (a (.inr i) : ℝ) * D (a - B i + X i) z)) 2 volume := by
    have hL := (transport_leading_estimate u ha i (hp.spatial a i)).1
    by_cases hi : a (.inr i) = 0
    · simpa only [hi, Nat.cast_zero, zero_mul, add_zero, mul_assoc] using hL
    · let b := a - B i + X i
      have hb := transport_commutator_mem_derivativeOrders ha hi
      have hV : b ∈ (derivativeOrders (N + 1) M).indices := ⟨hb.1.trans (Nat.le_succ _), hb.2⟩
      have hN : a (.inr i) ≤ N :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans ha.1
      have hR := (transportComponent_estimate u hV
        (m := fun z => bracket z.2 ^ p a * (a (.inr i) : ℝ)) (c := N)
        (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul measurable_const)
        (by simp) (fun z => by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (bracket_rpow_pos _ _).le
            (Nat.cast_nonneg _)), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_comm (N : ℝ)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul
            (bracket_rpow_mono (by linarith [hp.commutator a i hi]))
            (Nat.cast_le.mpr hN) (Nat.cast_nonneg _) (bracket_rpow_pos _ _).le))).1
      convert hL.add hR using 1
      funext z
      simp only [Pi.add_apply, D, b, mul_add]
      ring
  change MemLp (fun z : Phase => bracket z.2 ^ p a * transportDerivatives D a z) 2 volume
  simp only [transportDerivatives, Finset.mul_sum]
  exact memLp_finsetSum Finset.univ fun i _ => hTerm i

/-- Transport realized as an energy-space element, with its original weights. -/
def spatialTransport {N M : ℕ} {p : A → ℝ} (hp : IsTransportWeight p)
    (u : TransportSpace N M p) : H N M p :=
  (transport_memPhaseSobolev hp u).exists_representative.choose

/-- The transport element represents the physical field (v\cdot\nabla_x u). -/
theorem spatialTransport_representative {N M : ℕ} {p : A → ℝ} (hp : IsTransportWeight p)
    (u : TransportSpace N M p) :
    (spatialTransport hp u).representative =ᵐ[volume]
      transportDerivatives (transportComponentRepresentative u) 0 :=
  (transport_memPhaseSobolev hp u).exists_representative.choose_spec

/-- Canonical change from the transport domain to the energy weights. -/
def transportToEnergy {N M : ℕ} {p : A → ℝ} (u : TransportSpace N M p) : H N M p :=
  (memPhaseSobolev_of_transportSpace u).exists_representative.choose

/-- The inclusion keeps the physical representative. -/
theorem transportToEnergy_representative {N M : ℕ} {p : A → ℝ} (u : TransportSpace N M p) :
    (transportToEnergy u).representative =ᵐ[volume] u.representative :=
  (memPhaseSobolev_of_transportSpace u).exists_representative.choose_spec

/-- Weighted components agree with the derivatives of any equal physical representative. -/
theorem energy_components_ae_eq {N M : ℕ} {p : A → ℝ} (u : H N M p) {D : A → Phase → ℝ}
    (hD : HasPhaseWeakDerivatives (derivativeOrders N M) D)
    (h0 : u.representative =ᵐ[volume] D 0)
    (a : PhaseDerivativeIndex (derivativeOrders N M)) :
    ⇑(u.components a) =ᵐ[volume] fun z => bracket z.2 ^ p a.val * D a.val z := by
  have hu := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  filter_upwards [hu.ae_eq hD h0 a.val a.property] with z hz
  rw [← phaseWeight_mul_componentRepresentative _ u.components a z, hz]
  rfl

/-- Restriction preserves every physical derivative in the smaller family. -/
theorem transportToEnergy_partials {N M : ℕ} {p : A → ℝ} (u : TransportSpace N M p)
    (a : PhaseDerivativeIndex (derivativeOrders N M)) :
    phaseComponentRepresentative (w ∘ p) (transportToEnergy u).components a.val =ᵐ[volume]
      transportComponentRepresentative u a.val := by
  have hu := (mem_phaseSobolevGraph_iff _ (transportToEnergy u).components).mp
    (transportToEnergy u).ofGraph.property
  have hv := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  exact hu.ae_eq (fun b i hb => hv b i ⟨hb.1.trans (Nat.le_succ _), hb.2⟩)
    (transportToEnergy_representative u) a.val a.property

/-- The spatial transport components are given by the weighted Leibniz identities. -/
theorem spatialTransport_components {N M : ℕ} {p : A → ℝ} (hp : IsTransportWeight p)
    (u : TransportSpace N M p) (a : PhaseDerivativeIndex (derivativeOrders N M)) :
    ⇑((spatialTransport hp u).components a) =ᵐ[volume] fun z =>
      bracket z.2 ^ p a.val * transportDerivatives (transportComponentRepresentative u) a.val z :=
  energy_components_ae_eq _ (hasPhaseWeakDerivatives_transport
    ((mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property))
    (spatialTransport_representative hp u) a

/-- Each weighted transport component has a bound in the transport and energy norms. -/
theorem spatialTransport_component_le {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N M p)
    (a : PhaseDerivativeIndex (derivativeOrders N M)) :
    ‖(spatialTransport hp u).components a‖ₑ ≤
      3 * (‖u‖ₑ + (N : ℝ≥0∞) * ‖transportToEnergy u‖ₑ) := by
  let D := transportComponentRepresentative u
  let v := transportToEnergy u
  let L (i : Fin 3) (z : Phase) := bracket z.2 ^ p a.val * z.2 i * D (a.val + X i) z
  let R (i : Fin 3) (z : Phase) := bracket z.2 ^ p a.val * (a.val (.inr i) : ℝ) *
    D (a.val - B i + X i) z
  have hL (i : Fin 3) := transport_leading_estimate u a.property i (hp.spatial _ _)
  have hR (i : Fin 3) : MemLp (R i) 2 volume ∧
      eLpNorm (R i) 2 volume ≤ (N : ℝ≥0∞) * ‖v‖ₑ := by
    have h := transport_commutator_estimate v a.property i (hp.commutator _ i)
    by_cases hi : a.val (.inr i) = 0
    · have he : R i = 0 := by funext z; simp [R, hi]
      simp [he, MemLp.zero]
    · let b : PhaseDerivativeIndex (derivativeOrders N M) :=
        ⟨_, transport_commutator_mem_derivativeOrders a.property hi⟩
      obtain ⟨hm, hn⟩ := h
      have he : (fun z => bracket z.2 ^ p a.val * (a.val (.inr i) : ℝ) *
          phaseComponentRepresentative (w ∘ p) v.components b.val z) =ᵐ[volume] R i :=
        (transportToEnergy_partials u b).mono fun z hz =>
          congrArg (bracket z.2 ^ p a.val * (a.val (.inr i) : ℝ) * ·) hz
      exact ⟨hm.ae_eq he, (eLpNorm_congr_ae (p := 2) he).symm.trans_le hn⟩
  rw [Lp.enorm_def, eLpNorm_congr_ae (spatialTransport_components hp u a)]
  have he : (fun z => bracket z.2 ^ p a.val * transportDerivatives D a.val z) =
      ∑ i : Fin 3, (L i + R i) := by
    funext z
    simp only [transportDerivatives, Finset.sum_apply, Pi.add_apply, Finset.mul_sum,
      L, R, mul_add, mul_assoc]
  rw [he]
  refine (eLpNorm_sum_le (fun i _ => ((hL i).1.add (hR i).1).aestronglyMeasurable)
    (by norm_num)).trans ?_
  let Z := ‖u‖ₑ + (N : ℝ≥0∞) * ‖v‖ₑ
  calc
    _ ≤ ∑ _i : Fin 3, Z := Finset.sum_le_sum fun i _ =>
      (eLpNorm_add_le (hL i).1.aestronglyMeasurable (hR i).1.aestronglyMeasurable
      (by norm_num)).trans (add_le_add (hL i).2 (hR i).2)
    _ = _ := by simp [Z, v, nsmul_eq_mul, mul_add]

/-- A uniform bound `c` on the components gives `‖u‖ ≤ √(#family) c`. -/
private theorem norm_le_of_component_bound {N M : ℕ} {p : A → ℝ} (u : H N M p)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, ‖u.components a‖ ≤ c) :
    ‖u‖ ≤ Real.sqrt (Fintype.card (PhaseDerivativeIndex (derivativeOrders N M))) * c := by
  have hsq :
      ‖u‖ ^ 2 ≤ (Fintype.card (PhaseDerivativeIndex (derivativeOrders N M)) : ℝ) * c ^ 2 := by
    rw [u.norm_sq]
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h a) 2)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg (Real.sqrt_nonneg _) hc)
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Forgetting the extra spatial order and bracket power is bounded. -/
theorem norm_transportToEnergy_le {N M : ℕ} {p : A → ℝ} (u : TransportSpace N M p) :
    ‖transportToEnergy u‖ ≤ Real.sqrt
      (Fintype.card (PhaseDerivativeIndex (derivativeOrders N M))) * ‖u‖ := by
  apply norm_le_of_component_bound _ (norm_nonneg _)
  intro a
  have hV : a.val ∈ (derivativeOrders (N + 1) M).indices :=
    ⟨a.property.1.trans (Nat.le_succ _), a.property.2⟩
  have h := (transportComponent_estimate u hV (m := fun z => bracket z.2 ^ p a.val)
    (c := 1) ((continuous_bracket_rpow _).measurable.comp measurable_snd) (by simp)
    (fun z => by
      have h' := bracket_rpow_mono (ξ := z.2) (show p a.val ≤ p a.val + 1 by linarith)
      rw [← ofReal_norm, Real.norm_of_nonneg (bracket_rpow_pos _ _).le, one_mul]
      exact ENNReal.ofReal_le_ofReal h')).2
  have he := energy_components_ae_eq (transportToEnergy u)
    (fun b i hb => ((mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property) b i
      ⟨hb.1.trans (Nat.le_succ _), hb.2⟩) (transportToEnergy_representative u) a
  rw [Lp.norm_def, eLpNorm_congr_ae he]
  have h' := ENNReal.toReal_mono (enorm_ne_top (x := u)) (by simpa only [one_mul] using h)
  simpa only [toReal_enorm, transportComponentRepresentative] using h'

/-- Component representatives are additive almost everywhere. -/
private theorem phaseComponent_add_ae {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (u v : PhaseSobolevSpace I wt) (j : PhaseDerivativeIndex I) :
    phaseComponentRepresentative wt (u + v).components j.val =ᵐ[volume]
      phaseComponentRepresentative wt u.components j.val +
        phaseComponentRepresentative wt v.components j.val := by
  simp only [phaseComponentRepresentative_apply wt _ j]
  change unweightPhase _ (u.components j + v.components j) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (u.components j) (v.components j)] with z hz
  simp only [unweightPhase, Pi.add_apply, hz, mul_add]

/-- Component representatives are homogeneous almost everywhere. -/
private theorem phaseComponent_smul_ae {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (r : ℝ) (u : PhaseSobolevSpace I wt) (j : PhaseDerivativeIndex I) :
    phaseComponentRepresentative wt (r • u).components j.val =ᵐ[volume]
      r • phaseComponentRepresentative wt u.components j.val := by
  simp only [phaseComponentRepresentative_apply wt _ j]
  change unweightPhase _ (r • u.components j) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul r (u.components j)] with z hz
  simp only [unweightPhase, Pi.smul_apply, hz, smul_eq_mul]
  ring

/-- The frozen transport operator is bounded from V to H with constants
depending only on the derivative family. -/
theorem norm_spatialTransport_le {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N M p) :
    let d := Real.sqrt (Fintype.card (PhaseDerivativeIndex (derivativeOrders N M)))
    ‖spatialTransport hp u‖ ≤ d * (3 * (1 + (N : ℝ) * d)) * ‖u‖ := by
  intro d
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have h := norm_le_of_component_bound (spatialTransport hp u)
    (c := 3 * (‖u‖ + (N : ℝ) * (d * ‖u‖))) (by positivity) ?_
  · convert h using 1
    ring
  · intro a
    have h' := spatialTransport_component_le hp u a
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
      at h'
    have he : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [he, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] at h'
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h').trans (by
      gcongr
      exact norm_transportToEnergy_le u)

/-- The linear spatial transport operator between the frozen solver's test
space and the energy space. -/
def spatialTransportCLM {N M : ℕ} {p : A → ℝ} (hp : IsTransportWeight p) :
    TransportSpace N M p →L[ℝ] H N M p := by
  let A₀ : TransportSpace N M p →ₗ[ℝ] H N M p :=
    { toFun := spatialTransport hp
      map_add' := by
        intro u v
        apply PhaseSobolevSpace.ext_ae
        have hh (i : Fin 3) := phaseComponent_add_ae u v
          ⟨X i, by simpa only [zero_add] using
            add_spatial_mem_derivativeOrders ((derivativeOrders N M).zero_mem) i⟩
        have he := phaseComponent_add_ae (spatialTransport hp u) (spatialTransport hp v)
          ⟨0, (derivativeOrders N M).zero_mem⟩
        filter_upwards [spatialTransport_representative hp (u + v),
          spatialTransport_representative hp u, spatialTransport_representative hp v,
          ae_all_iff.mpr hh, he] with z h₀ h₁ h₂ hz hsum
        change (spatialTransport hp u + spatialTransport hp v).representative z =
          (spatialTransport hp u).representative z + (spatialTransport hp v).representative z
          at hsum
        change (spatialTransport hp (u + v)).representative z =
          (spatialTransport hp u + spatialTransport hp v).representative z
        rw [hsum, h₀, h₁, h₂]
        simp only [transportDerivatives_zero, transportComponentRepresentative, hz, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        apply PhaseSobolevSpace.ext_ae
        have hh (i : Fin 3) := phaseComponent_smul_ae r u
          ⟨X i, by simpa only [zero_add] using
            add_spatial_mem_derivativeOrders ((derivativeOrders N M).zero_mem) i⟩
        have he := phaseComponent_smul_ae r (spatialTransport hp u)
          ⟨0, (derivativeOrders N M).zero_mem⟩
        filter_upwards [spatialTransport_representative hp (r • u),
          spatialTransport_representative hp u, ae_all_iff.mpr hh, he] with z h₀ h₁ hz hsum
        change (r • spatialTransport hp u).representative z =
          r * (spatialTransport hp u).representative z at hsum
        change (spatialTransport hp (r • u)).representative z =
          (r • spatialTransport hp u).representative z
        rw [hsum, h₀, h₁, transportDerivatives_zero, transportDerivatives_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [transportComponentRepresentative, hz, Pi.smul_apply, smul_eq_mul]
        ring }
  exact A₀.mkContinuous _ (norm_spatialTransport_le hp)

end KineticTheory.Boltzmann.AMUXY.JFA

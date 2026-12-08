import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.DirectionalSkew

/-! # The energy pairing of transport on the whole space

In the energy estimates of [AMUXY12] the transport term contributes
`∑_{α, β} (W^{2(ℓ-|β|)} ∂^α_β (v · ∇_x g), ∂^α_β g)`. The leading part
`(W^{2(ℓ-|β|)} v · ∇_x ∂^α_β g, ∂^α_β g)` vanishes by skew symmetry, and only the commutator
terms `β_i (W^{2(ℓ-|β|)} ∂_{x_i} ∂^α_{β - e_i} g, ∂^α_β g)` remain, which are bounded by the
energy norm. This file proves the corresponding statements for the transport operator of
`TransportOperator`.

## Main results

* `integral_transport_leading_mul_eq_zero`: the leading term cancels in every diagonal pairing.
* `abs_inner_spatialTransport_le_min`, `abs_inner_spatialTransport_le`:
  `|(v · ∇_x u, u)_H| ≤ #family · 3 min(N, M) ‖u‖²_H` (respectively with `N`).
* `inner_spatialTransport_spatial_eq_zero`: with spatial derivatives only, `(v · ∇_x u, u)_H = 0`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal InnerProductSpace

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

/-- The velocity weight `⟨v⟩^p` has zero spatial derivative. -/
private theorem fderiv_bracket_phaseDirection_spatial (p : ℝ) (z : Phase) (i : Fin 3) :
    fderiv ℝ (fun z : Phase => bracket z.2 ^ p) z (phaseDirection (Sum.inl i)) = 0 := by
  let L : Phase →L[ℝ] Vel 3 := ContinuousLinearMap.snd ℝ _ _
  let g (v : Vel 3) := bracket v ^ p
  have hg : Differentiable ℝ g := (contDiff_bracket_rpow p).differentiable (by simp)
  change fderiv ℝ (g ∘ L) z (phaseDirection (Sum.inl i)) = 0
  rw [fderiv_comp z (hg (L z)) L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply]
  simp [L, phaseDirection]

/-- The leading transport term cancels in every weighted diagonal pairing. -/
theorem integral_transport_leading_mul_eq_zero {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N M p)
    {a : A} (ha : a ∈ (derivativeOrders N M).indices) (i : Fin 3) :
    let D := transportComponentRepresentative u
    ∫ z, (bracket z.2 ^ p a * z.2 i * D (a + X i) z) * (bracket z.2 ^ p a * D a z) = 0 := by
  intro D
  let f (z : Phase) := bracket z.2 ^ p a * D a z
  let g (z : Phase) := bracket z.2 ^ p a * D (a + X i) z
  let b (z : Phase) := z.2 i
  have ht (a' : A) (ha' : a' ∈ (derivativeOrders (N + 1) M).indices)
      (hP : p a ≤ p a') :
      MemLp (fun z => bracket z.2 ^ p a * D a' z) 2 volume := by
    refine (transportComponent_estimate u ha' (m := fun z => bracket z.2 ^ p a) (c := 1)
      ((continuous_bracket_rpow _).measurable.comp measurable_snd) (by simp) ?_).1
    intro z
    rw [← ofReal_norm, Real.norm_of_nonneg (bracket_rpow_pos _ _).le, one_mul]
    exact ENNReal.ofReal_le_ofReal (bracket_rpow_mono (by linarith))
  have ha' : a ∈ (derivativeOrders (N + 1) M).indices := ⟨ha.1.trans (Nat.le_succ _), ha.2⟩
  have hf : MemLp f 2 volume := ht a ha' le_rfl
  have hax := add_spatial_mem_derivativeOrders ha i
  have hg : MemLp g 2 volume := ht _ hax (hp.spatial _ _).ge
  have hb : MemLp (b * f) 2 volume := by
    convert (transportComponent_estimate u ha'
      (m := fun z => bracket z.2 ^ p a * z.2 i) (c := 1)
      (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
        ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd))
      (by simp) (fun z => by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (bracket_rpow_pos _ _),
          one_mul, Real.rpow_add_one (bracket_pos z.2).ne']
        apply ENNReal.ofReal_le_ofReal
        have hv : |z.2 i| ≤ ‖z.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 i
        exact mul_le_mul_of_nonneg_left (hv.trans (norm_le_bracket _))
          (bracket_rpow_pos _ _).le)).1 using 1
    funext z
    simp only [Pi.mul_apply, b, f]
    ring
  have hWeak := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  have hD : HasWeakLineDeriv volume ⊤ f (phaseDirection (Sum.inl i)) g := by
    have hw : ContDiff ℝ ∞ (fun z : Phase => bracket z.2 ^ p a) :=
      (contDiff_bracket_rpow _).comp contDiff_snd
    have h := (hWeak a (Sum.inl i) hax).contDiff_smul hw
    simpa only [f, g, D, transportComponentRepresentative, smul_eq_mul,
      fderiv_bracket_phaseDirection_spatial, zero_mul, add_zero] using h
  have h := integral_mul_directionalDerivative_eq_zero hD hf hg hb (fun z t => by
    simp [b, phaseDirection])
  rw [← h]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp [f, g, b]; ring

/-- Integrating a transport component leaves only the commutator terms after cancellation. -/
private theorem transportComponent_inner_eq_commutator
    (g f : PhaseL2 3 3) (L R : Fin 3 → Phase → ℝ)
    (hL : ∀ i, MemLp (L i) 2 volume) (hR : ∀ i, MemLp (R i) 2 volume)
    (h0 : ∀ i, ∫ z, L i z * f z = 0)
    (he : (g : Phase → ℝ) =ᵐ[volume] ∑ i, (L i + R i)) :
    inner ℝ g f = ∑ i, ∫ z, R i z * f z := by
  have hf : MemLp (f : Phase → ℝ) 2 volume := Lp.memLp f
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, ∑ i : Fin 3, (L i z * f z + R i z * f z) := by
      refine integral_congr_ae (he.mono fun z hz => ?_)
      change inner ℝ (g z) (f z) = _
      rw [Real.inner_apply, hz]
      simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      have hInt (i : Fin 3) : Integrable
          (fun z : Phase => L i z * f z + R i z * f z) volume :=
        ((hL i).integrable_mul hf).add ((hR i).integrable_mul hf)
      have hi := integral_finsetSum (Finset.univ : Finset (Fin 3))
        (f := fun (i : Fin 3) (z : Phase) => L i z * f z + R i z * f z)
        (fun i _ => hInt i)
      refine hi.trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      have hadd := integral_add ((hL i).integrable_mul hf) ((hR i).integrable_mul hf)
      change (∫ z, L i z * f z + R i z * f z) =
        (∫ z, L i z * f z) + (∫ z, R i z * f z) at hadd
      rw [hadd, h0 i, zero_add]

/-- The energy pairing of transport is quasi-skew, with a bound in H alone; the commutator count is
bounded by `min N M`, the largest velocity order that can be traded. -/
theorem abs_inner_spatialTransport_le_min {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N M p) :
    |inner ℝ (spatialTransport hp u) (transportToEnergy u)| ≤
      (Fintype.card (PhaseDerivativeIndex (derivativeOrders N M)) : ℝ) *
        (3 * ((min N M : ℕ) : ℝ)) * ‖transportToEnergy u‖ ^ 2 := by
  classical
  let v := transportToEnergy u
  let D := transportComponentRepresentative u
  let L (a : A) (i : Fin 3) (z : Phase) :=
    bracket z.2 ^ p a * z.2 i * D (a + X i) z
  let R (a : A) (i : Fin 3) (z : Phase) := bracket z.2 ^ p a * (a (.inr i) : ℝ) *
    phaseComponentRepresentative (w ∘ p) v.components (a - B i + X i) z
  have hR (a : PhaseDerivativeIndex (derivativeOrders N M)) (i : Fin 3) :=
    transport_commutator_estimate_min v a.property i (hp.commutator a.val i)
  have hRb (a : PhaseDerivativeIndex (derivativeOrders N M)) (i : Fin 3) :
      ((eLpNorm (R a.val i) 2 volume).toReal) ≤ ((min N M : ℕ) : ℝ) * ‖v‖ := by
    have hinf : ((min N M : ℕ) : ℝ≥0∞) * ‖v‖ₑ ≠ ⊤ := ENNReal.mul_ne_top (by simp) enorm_ne_top
    have h := ENNReal.toReal_mono hinf (hR a i).2
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_enorm] using h
  have he (a : PhaseDerivativeIndex (derivativeOrders N M)) :
      ⇑((spatialTransport hp u).components a) =ᵐ[volume]
        (∑ i : Fin 3, (L a.val i + R a.val i)) := by
    have hcomm (i : Fin 3) : (fun z => bracket z.2 ^ p a.val * (a.val (.inr i) : ℝ) *
        D (a.val - B i + X i) z) =ᵐ[volume] R a.val i := by
      by_cases hi : a.val (.inr i) = 0
      · exact ae_of_all _ fun z => by simp [R, hi]
      · exact (transportToEnergy_partials u
          ⟨_, transport_commutator_mem_derivativeOrders a.property hi⟩).symm.mono fun z hz =>
            congrArg (bracket z.2 ^ p a.val * (a.val (.inr i) : ℝ) * ·) hz
    filter_upwards [spatialTransport_components hp u a, ae_all_iff.mpr hcomm] with z hz hzR
    rw [hz]
    simp only [transportDerivatives, Finset.mul_sum, Finset.sum_apply, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [mul_add, L, D, mul_assoc] using
      congrArg (bracket z.2 ^ p a.val * (z.2 i * D (a.val + X i) z) + ·) (hzR i)
  have ha (a : PhaseDerivativeIndex (derivativeOrders N M)) :
      |inner ℝ ((spatialTransport hp u).components a) (v.components a)| ≤
        3 * ((min N M : ℕ) : ℝ) * ‖v‖ ^ 2 := by
    let f : Phase → ℝ := v.components a
    have hf : MemLp f 2 volume := Lp.memLp _
    have hL (i : Fin 3) : MemLp (L a.val i) 2 volume :=
      (transport_leading_estimate u a.property i (hp.spatial _ i)).1
    have h0 (i : Fin 3) : ∫ z, L a.val i z * f z = 0 := by
      have hEq : f =ᵐ[volume] fun z => bracket z.2 ^ p a.val * D a.val z := by
        filter_upwards [transportToEnergy_partials u a] with z hz
        change v.components a z = _
        rw [← phaseWeight_mul_componentRepresentative (w ∘ p) v.components a z, hz]
        rfl
      calc
        _ = ∫ z, L a.val i z * (bracket z.2 ^ p a.val * D a.val z) := by
          exact integral_congr_ae (hEq.mono fun z hz => congrArg (L a.val i z * ·) hz)
        _ = _ := integral_transport_leading_mul_eq_zero hp u a.property i
    have hsplit := transportComponent_inner_eq_commutator
      ((spatialTransport hp u).components a) (v.components a) (L a.val) (R a.val)
      hL (fun i => (hR a i).1) h0 (he a)
    have hnorm : (eLpNorm f 2 volume).toReal ≤ ‖v‖ := by
      rw [← Lp.norm_def]
      exact PiLp.norm_apply_le v.components a
    rw [hsplit]
    calc
      _ ≤ ∑ i : Fin 3, |∫ z, R a.val i z * f z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, (((min N M : ℕ) : ℝ) * ‖v‖) * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (L2Convergence.abs_integral_mul_le (hR a i).1 hf).trans
          (mul_le_mul (hRb a i) hnorm ENNReal.toReal_nonneg (by positivity))
      _ = _ := by simp [nsmul_eq_mul]; ring
  change |inner ℝ (spatialTransport hp u).components v.components| ≤ _
  rw [PiLp.inner_apply]
  calc
    _ ≤ ∑ a : PhaseDerivativeIndex (derivativeOrders N M),
        |inner ℝ ((spatialTransport hp u).components a) (v.components a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : PhaseDerivativeIndex (derivativeOrders N M), 3 * ((min N M : ℕ) : ℝ) * ‖v‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => ha a
    _ = _ := by simp [nsmul_eq_mul, v, mul_assoc]

/-- The energy pairing of transport is quasi-skew, with a bound in H alone. -/
theorem abs_inner_spatialTransport_le {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N M p) :
    |inner ℝ (spatialTransport hp u) (transportToEnergy u)| ≤
      (Fintype.card (PhaseDerivativeIndex (derivativeOrders N M)) : ℝ) *
        (3 * (N : ℝ)) * ‖transportToEnergy u‖ ^ 2 := by
  refine (abs_inner_spatialTransport_le_min hp u).trans ?_
  gcongr
  exact_mod_cast min_le_left N M

/-- With only spatial derivatives, the transport diagonal vanishes exactly. -/
theorem inner_spatialTransport_spatial_eq_zero {N : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (u : TransportSpace N 0 p) :
    inner ℝ (spatialTransport hp u) (transportToEnergy u) = 0 := by
  have h := abs_inner_spatialTransport_le_min hp u
  simpa using h

end KineticTheory.Boltzmann.AMUXY.JFA

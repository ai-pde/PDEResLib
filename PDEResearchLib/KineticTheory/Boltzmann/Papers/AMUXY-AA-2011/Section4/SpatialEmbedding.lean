import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.CoreDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.CollisionEmbedding
/-! # Hard-potential spatial embedding for the non-isotropic energy -/
open Filter MeasureTheory Metric PDEResLib
open scoped ContDiff ENNReal Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "I" => derivativeOrders 2 0
local notation "wt" => fun _ => ContinuousWeight.bracketRpow V 0
local notation "W" => fun K => PhaseDissipationSpace K I wt
private theorem measurable_spatialRep {K : CollisionKernel 3} (u : W K) :
    Measurable u.toEnergy.representative := by
  let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  unfold PhaseSobolevSpace.representative
  rw [show (0 : PhaseMultiIndex 3 3) = a.val from rfl, phaseComponentRepresentative_apply]
  exact (continuous_inv_phaseWeight (wt a.val)).measurable.mul (Lp.stronglyMeasurable _).measurable
private theorem sliceEnergy_le_spatialCore {K : CollisionKernel 3} {C : ℝ≥0∞}
    (hC : ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ x, nonIsotropicEnergy K (fun v => f (x, v)) ≤ C * ∑ j : Fin 3, ∑ t : Fin j → Fin 3,
        sliceDissipation K (smoothPhaseDerivatives f (spatialTupleIndex t)))
    (u : W K) (hu : u ∈ smoothDissipationCore K I wt) :
    ∀ᵐ x ∂(volume : Measure V),
      nonIsotropicEnergy K (fun v => u.toEnergy.representative (x, v)) ≤
        (C * ∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)) *
          phaseDissipation K u.toEnergy := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  obtain ⟨f, hf, hfc, he⟩ := hu
  have hD := (mem_phaseSobolevGraph_iff wt u.toEnergy.components).mp u.toEnergy.ofGraph.property
  have hle (j : Fin 3) (t : Fin j → Fin 3) :
      sliceDissipation K (smoothPhaseDerivatives f (spatialTupleIndex t)) ≤
        phaseDissipation K u.toEnergy := by
    let a : PhaseDerivativeIndex I :=
      ⟨spatialTupleIndex t, spatialTupleIndex_mem_orders t (Nat.le_of_lt_succ j.isLt)⟩
    have ha := hD.ae_eq (smoothPhaseDerivatives_hasWeakDerivatives hf)
      (by simpa only [PhaseSobolevSpace.representative, smoothPhaseDerivatives_zero] using he)
      a.val a.property
    have hz : ⇑(u.toEnergy.components a) =ᵐ[volume]
        phaseComponentRepresentative wt u.toEnergy.components a.val := by
      refine ae_of_all _ fun z => ?_
      simpa only [ContinuousWeight.bracketRpow_apply_eq_bracket, Real.rpow_zero, one_mul] using
        (phaseWeight_mul_componentRepresentative wt u.toEnergy.components a z).symm
    rw [sliceDissipation_eq_eLpNorm_sq K
      (contDiff_smoothPhaseDerivatives hf _).continuous.measurable,
      ← eLpNorm_congr_ae (p := 2) (phaseCollisionVector_congr_ae K (hz.trans ha)),
      ← sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable]
    exact Finset.single_le_sum (f := fun a => sliceDissipation K (u.toEnergy.components a))
      (fun _ _ => bot_le) (Finset.mem_univ a)
  filter_upwards [Measure.ae_ae_of_ae_prod (phaseCollisionVector_congr_ae K he)] with x hx
  rw [sliceEnergy_eq_lintegral_collisionVector K (measurable_spatialRep u),
    lintegral_congr_ae (hx.mono fun y hy => by rw [hy]),
    ← sliceEnergy_eq_lintegral_collisionVector K hf.continuous.measurable]
  refine (hC hf hfc x).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  gcongr
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin j → Fin 3))) fun t _ => hle j t)
/-- Two pure spatial derivatives bound the collision energy at almost every position.
The extension uses the hard-range smooth-core density of the fixed-weight graph. -/
theorem exists_hard_spatialSliceEnergy_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W K, ∀ᵐ x ∂(volume : Measure V),
      nonIsotropicEnergy K (fun v => u.toEnergy.representative (x, v)) ≤
        C * phaseDissipation K u.toEnergy := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  obtain ⟨C, hC, h⟩ := exists_sliceEnergy_le_spatialDerivatives_of_compact (K := K)
  let B := C * ∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)
  have hB : B ≠ ⊤ :=
    ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.natCast_ne_top _)
  refine ⟨B, hB, fun u => ?_⟩
  obtain ⟨U, hU, ht⟩ := mem_closure_iff_seq_limit.mp (dense_smooth_fixed_dissipationSpace hK I 0 u)
  let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  have hCont : Continuous (fun u : W K => u.coordinates.snd) :=
    (WithLp.continuous_snd 2 _ _).comp PhaseDissipationSpace.coordinatesIsometry.continuous
  have ht' := (hCont.tendsto u).comp ht
  obtain ⟨m, hm, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((PiLp.continuous_apply 2 _ a).tendsto _).comp ht')).exists_seq_tendsto_ae
  have hc (w : W K) : ⇑(w.coordinates.snd a) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector w.toEnergy.representative :=
    (w.ofGraph.property a).trans (phaseCollisionVector_congr_ae K (ae_of_all _ fun z => by
      change w.toEnergy.components a z = phaseComponentRepresentative wt w.toEnergy.components 0 z
      simpa only [ContinuousWeight.bracketRpow_apply_eq_bracket, Real.rpow_zero, one_mul] using
        (phaseWeight_mul_componentRepresentative wt w.toEnergy.components a z).symm))
  have ht₀ : ∀ᵐ z ∂phaseCollisionMeasure K, Tendsto
      (fun n => phaseCollisionVector (U (m n)).toEnergy.representative z) atTop
      (𝓝 (phaseCollisionVector u.toEnergy.representative z)) := by
    filter_upwards [hlim, hc u, ae_all_iff.mpr fun n => hc (U (m n))] with z hz hu hUn
    rw [← hu]
    exact hz.congr hUn
  have hd : Tendsto (fun n => B * phaseDissipation K (U (m n)).toEnergy) atTop
      (𝓝 (B * phaseDissipation K u.toEnergy)) := by
    have heq (w : W K) : phaseDissipation K w.toEnergy = ‖w.coordinates.snd‖ₑ ^ 2 := by
      have h₁ := w.norm_sq
      have h₂ := WithLp.prod_norm_sq_eq_of_L2 w.coordinates
      have h : (phaseDissipation K w.toEnergy).toReal = ‖w.coordinates.snd‖ ^ 2 := by
        change ‖w‖ ^ 2 = ‖w.toEnergy‖ ^ 2 + ‖w.coordinates.snd‖ ^ 2 at h₂
        linarith
      rw [← ENNReal.ofReal_toReal w.finite_dissipation, h,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [heq]
    have he := continuous_enorm.continuousAt.tendsto.comp (ht'.comp hm.tendsto_atTop)
    exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp he)
      (Or.inr hB)
  have hMeas (w : W K) : Measurable w.toEnergy.representative := measurable_spatialRep w
  filter_upwards [Measure.ae_ae_of_ae_prod ht₀, ae_all_iff.mpr fun n =>
    sliceEnergy_le_spatialCore (fun {f} hf hfc => h (f := f) hf hfc) (U (m n)) (hU (m n))]
    with x hx hxB
  rw [sliceEnergy_eq_lintegral_collisionVector K (hMeas u), ← hd.liminf_eq]
  let F (n : ℕ) (y : Z) := ‖phaseCollisionVector (U (m n)).toEnergy.representative (x, y)‖ₑ ^ 2
  have hF (n : ℕ) : Measurable (F n) := (((measurable_phaseCollisionVector (hMeas (U (m n)))).comp
    (measurable_const.prodMk measurable_id)).enorm.pow_const 2)
  refine (le_trans (lintegral_mono_ae (hx.mono fun y hy => ?_))
    (lintegral_liminf_le (u := atTop) hF)).trans ?_
  · exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (continuous_enorm.continuousAt.tendsto.comp hy)).liminf_eq.symm.le
  · refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
      (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
    rw [← sliceEnergy_eq_lintegral_collisionVector K (hMeas (U (m n)))]
    exact hxB n
/-- The dissipation part of the two-derivative embedding for a differentiated spatial field. -/
theorem exists_hard_spatialComponent_dissipation_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {n : ℕ}
      (u : PhaseDissipationSpace K (derivativeOrders n 0) wt)
      (a : PhaseDerivativeIndex (derivativeOrders n 0)), (∑ j, a.val j) + 2 ≤ n →
      ∀ᵐ x ∂(volume : Measure V),
        nonIsotropicEnergy K (fun v => u.toEnergy.components a (x, v)) ≤
          C * phaseDissipation K u.toEnergy := by
  obtain ⟨C, hC, hEmb⟩ := exists_hard_spatialSliceEnergy_le hK
  let card : ℝ≥0∞ := Fintype.card (PhaseDerivativeIndex I)
  refine ⟨C * card, ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top _),
    fun {n} u a ha => ?_⟩
  let U := phaseComponentRepresentative wt u.toEnergy.components
  let D (b : PhaseMultiIndex 3 3) := U (a.val + b)
  have hs {b : PhaseMultiIndex 3 3} (hb : b ∈ (derivativeOrders 2 0).indices) :
      a.val + b ∈ (derivativeOrders n 0).indices := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact (Nat.add_le_add_left hb.1 _).trans ha
    · rw [show velocityOrder (a.val + b) = velocityOrder a.val + velocityOrder b from
        by simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib],
        Nat.eq_zero_of_le_zero a.property.2, zero_add]
      exact hb.2
  have hD : HasPhaseWeakDerivatives I D := by
    intro b i hb
    have h := (mem_phaseSobolevGraph_iff wt u.toEnergy.components).1 u.toEnergy.ofGraph.property
    have hab := hs hb
    rw [← add_assoc] at hab
    simpa only [D, U, add_assoc] using h (a.val + b) i hab
  have he (b : PhaseMultiIndex 3 3) (hb : b ∈ (derivativeOrders 2 0).indices) :
      D b = u.toEnergy.components ⟨a.val + b, hs hb⟩ := by
    funext z
    simpa only [ContinuousWeight.bracketRpow_apply_eq_bracket, Real.rpow_zero, one_mul] using
      phaseWeight_mul_componentRepresentative wt u.toEnergy.components
        ⟨a.val + b, hs hb⟩ z
  have hm b (hb : b ∈ (derivativeOrders 2 0).indices) : Measurable (D b) := by
    rw [he b hb]
    exact (Lp.stronglyMeasurable _).measurable
  have hE b (hb : b ∈ (derivativeOrders 2 0).indices) :
      sliceDissipation K (D b) ≤ phaseDissipation K u.toEnergy := by
    rw [he b hb, phaseDissipation]
    exact Finset.single_le_sum (f := fun c => sliceDissipation K (u.toEnergy.components c))
      (fun _ _ => bot_le) (Finset.mem_univ
        (⟨a.val + b, hs hb⟩ : PhaseDerivativeIndex (derivativeOrders n 0)))
  obtain ⟨v, hv, hcomp⟩ :=
    exists_dissipation_representative (K := K) («wt» := wt) hD hm (fun b hb => by
    simp only [ContinuousWeight.bracketRpow_apply_eq_bracket, Real.rpow_zero, one_mul]
    refine (phaseComponentNorm_ne_top (hm b hb)).2 ⟨?_, ?_⟩
    · rw [he b hb]
      exact Lp.memLp _
    · exact ne_top_of_le_ne_top u.finite_dissipation (hE b hb))
  have hV : phaseDissipation K v.toEnergy ≤ card * phaseDissipation K u.toEnergy := by
    have h (b : PhaseDerivativeIndex I) :
        sliceDissipation K (v.toEnergy.components b) ≤ phaseDissipation K u.toEnergy := by
      have hb : ⇑(v.toEnergy.components b) =ᵐ[volume] D b.val := by
        simpa only [ContinuousWeight.bracketRpow_apply_eq_bracket, Real.rpow_zero, one_mul]
          using hcomp b
      rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
        eLpNorm_congr_ae (p := 2) (phaseCollisionVector_congr_ae K hb),
        ← sliceDissipation_eq_eLpNorm_sq K (hm b.val b.property)]
      exact hE b.val b.property
    simpa only [phaseDissipation, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card] using
      (Finset.sum_le_sum (s := Finset.univ) fun b _ => h b)
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  have hz : D 0 = u.toEnergy.components a := by
    convert he 0 (derivativeOrders 2 0).zero_mem using 2
    simp
  have hv' := Measure.ae_ae_of_ae_prod
    (phaseCollisionVector_congr_ae K (hv.trans (EventuallyEq.of_eq hz)))
  filter_upwards [hv', hEmb v] with x hx h
  rw [sliceEnergy_eq_lintegral_collisionVector K (measurable_spatialRep v),
    lintegral_congr_ae (hx.mono fun y hy => by rw [hy]),
    ← sliceEnergy_eq_lintegral_collisionVector K (Lp.stronglyMeasurable _).measurable] at h
  exact h.trans ((mul_le_mul' le_rfl hV).trans_eq (mul_assoc ..).symm)
end KineticTheory.Boltzmann.AMUXY.AA

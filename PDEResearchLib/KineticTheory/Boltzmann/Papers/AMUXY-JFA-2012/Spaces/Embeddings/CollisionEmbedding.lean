import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.SliceEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DissipationDensity

/-! # The spatial embedding for the non-isotropic norm

Lemma 4.2 of [AMUXY12] states `sup_x |||f(x, ·)||| ≲ ‖f‖_{X²}`, where
`‖f‖²_{X²} = ∑_{|α| ≤ 2} ∫ |||∂^α_x f(x, ·)|||² dx`. As in the paper, the proof applies the Sobolev
embedding `H²(ℝ³_x) ⊂ L^∞` to the two collision increments at each fixed collision configuration
and then integrates in the collision variables. This file proves it for smooth compactly supported
fields and extends it, by density, to the spatial dissipation space `W` with spatial derivatives of
order at most two.

## Main results

* `AMUXY.JFA.exists_sliceEnergy_le_spatialDerivatives_of_compact`: for every `x`,
  `|||f(x, ·)|||² ≤ C ∑_{|t| ≤ 2} ∫ |||∂_t f(y, ·)|||² dy` on the smooth core.
* `AMUXY.JFA.phaseDissipation_eq_enorm_coordinates_sq`: the dissipation is the squared norm of the
  collision coordinates.
* `IsPowerLawNonCutoff.exists_sliceEnergy_le_spatialDissipation`: for `u ∈ W` and almost every
  `x`, `|||u(x, ·)|||² ≤ C D(u)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The derivative index set of spatial order at most two and velocity order zero. -/
local notation "I" => derivativeOrders 2 0
/-- Local notation for `(fun _ => ContinuousWeight.one ⊤ : PhaseWeight 3 3)`. -/
local notation "wt" => (fun _ => ContinuousWeight.one ⊤ : PhaseWeight 3 3)
/-- Local notation for `fun K => PhaseDissipationSpace K I wt`. -/
local notation "W" => fun K => PhaseDissipationSpace K I wt

/-- The squared norm of the collision vector is the sum of the squares of its two increments. -/
private theorem AMUXY.JFA.enorm_collisionVector_sq_split (f : Phase → ℝ) (x : V) (y : Z) :
    ‖phaseCollisionVector f (x, y)‖ₑ ^ 2 =
      ‖(phaseCollisionVector f (x, y)).fst‖ₑ ^ 2 + ‖(phaseCollisionVector f (x, y)).snd‖ₑ ^ 2 := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- Lemma 4.2 for smooth compactly supported fields. The ordinary spatial embedding is applied
to both collision increments and then integrated in the collision variables. -/
theorem AMUXY.JFA.exists_sliceEnergy_le_spatialDerivatives_of_compact {K : CollisionKernel 3} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ x, nonIsotropicEnergy K (fun v => f (x, v)) ≤ C * ∑ j : Fin 3, ∑ t : Fin j → Fin 3,
        sliceDissipation K (smoothPhaseDerivatives f (spatialTupleIndex t)) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  obtain ⟨C, hC, h⟩ := exists_spatialSlice_sq_le (ι := Bool) K.collisionMeasure
  let v (y : Z) := y.1.1
  let vs (y : Z) := y.1.2
  let vp (y : Z) := postVel (v y) (vs y) y.2
  let q (v : V) := Real.sqrt (stdMaxwellian 3 v)
  let x₁ (y : Z) (b : Bool) := if b then vp y else v y
  let c₁ (y : Z) (b : Bool) := if b then q (vs y) else -q (vs y)
  let x₂ (y : Z) (_ : Bool) := vs y
  let c₂ (y : Z) (b : Bool) := if b then q (vp y) - q (v y) else 0
  have h₁ {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :=
    h x₁ c₁ (by intro b; cases b <;> simp [x₁, vp, v, vs] <;> fun_prop)
    (by intro b; cases b <;> simp [c₁, q, vs, stdMaxwellian_def] <;> fun_prop) hf hc
  have h₂ {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :=
    h x₂ c₂ (by intro b; fun_prop)
    (by intro b; cases b <;> simp [c₂, q, vp, v, vs, stdMaxwellian_def] <;> fun_prop) hf hc
  have he₁ (f : Phase → ℝ) (z : PhaseCollision) :
      (∑ b : Bool, c₁ z.2 b * f (z.1, x₁ z.2 b)) = (phaseCollisionVector f z).fst := by
    simp [c₁, x₁, phaseCollisionVector, q, vs, v, vp]
    ring
  have he₂ (f : Phase → ℝ) (z : PhaseCollision) :
      (∑ b : Bool, c₂ z.2 b * f (z.1, x₂ z.2 b)) = (phaseCollisionVector f z).snd := by
    simp [c₂, x₂, phaseCollisionVector, q, vs, v, vp, mul_comm]
  refine ⟨C, hC, fun {f} hf hfc x => ?_⟩
  rw [sliceEnergy_eq_lintegral_collisionVector K hf.continuous.measurable]
  simp_rw [enorm_collisionVector_sq_split]
  have hfst : Measurable (fun z : PhaseCollision => (phaseCollisionVector f z).fst) :=
    (WithLp.continuous_fst 2 ℝ ℝ).measurable.comp
      (measurable_phaseCollisionVector hf.continuous.measurable)
  have hm : Measurable (fun y : Z => ‖(phaseCollisionVector f (x, y)).fst‖ₑ ^ 2) :=
    (hfst.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
  rw [lintegral_add_left hm]
  have hleft := h₁ hf hfc x
  have hright := h₂ hf hfc x
  dsimp only at hleft hright
  have hleftEq (g : Phase → ℝ) :
      (fun z : PhaseCollision => ∑ b, c₁ z.2 b * g (z.1, x₁ z.2 b)) =
        fun z => (phaseCollisionVector g z).fst := funext (he₁ g)
  have hrightEq (g : Phase → ℝ) :
      (fun z : PhaseCollision => ∑ b, c₂ z.2 b * g (z.1, x₂ z.2 b)) =
        fun z => (phaseCollisionVector g z).snd := funext (he₂ g)
  simp_rw [show ∀ (g : Phase → ℝ) (y : Z),
    (∑ b, c₁ y b * g (x, x₁ y b)) = (phaseCollisionVector g (x, y)).fst
    from fun g y => he₁ g (x, y), hleftEq] at hleft
  simp_rw [show ∀ (g : Phase → ℝ) (y : Z),
    (∑ b, c₂ y b * g (x, x₂ y b)) = (phaseCollisionVector g (x, y)).snd
    from fun g y => he₂ g (x, y), hrightEq] at hright
  refine (add_le_add hleft hright).trans_eq ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  let F := phaseCollisionVector (smoothPhaseDerivatives f (spatialTupleIndex t))
  have hm : Measurable F := measurable_phaseCollisionVector
    (contDiff_smoothPhaseDerivatives hf _).continuous.measurable
  simp only [sliceDissipation_eq_eLpNorm_sq K
    (contDiff_smoothPhaseDerivatives hf _).continuous.measurable, eLpNorm_two_sq]
  have hF : Measurable (fun z : PhaseCollision => ‖(F z).fst‖ₑ ^ 2) :=
    ((WithLp.continuous_fst 2 ℝ ℝ).measurable.comp hm).enorm.pow_const 2
  rw [← lintegral_add_left hF]
  exact lintegral_congr fun ⟨x, y⟩ => (enorm_collisionVector_sq_split _ x y).symm

/-- The phase dissipation is the squared norm of the collision coordinates of W. -/
theorem AMUXY.JFA.phaseDissipation_eq_enorm_coordinates_sq {K : CollisionKernel 3} (u : W K) :
    phaseDissipation K u.toEnergy = ‖u.coordinates.snd‖ₑ ^ 2 := by
  have h : (phaseDissipation K u.toEnergy).toReal = ‖u.coordinates.snd‖ ^ 2 := by
    have h₁ := u.norm_sq
    have h₂ : ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + ‖u.coordinates.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 u.coordinates
    linarith
  rw [← ENNReal.ofReal_toReal u.finite_dissipation, h, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

/-- The core bound for an element of `W` represented by a smooth compactly supported function,
with the ordered derivative tuples gathered by multi-index. -/
private theorem AMUXY.JFA.sliceEnergy_ae_le_dissipation_of_core {K : CollisionKernel 3}
    {C : ℝ≥0∞}
    (hC : ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ x, nonIsotropicEnergy K (fun v => f (x, v)) ≤ C * ∑ j : Fin 3, ∑ t : Fin j → Fin 3,
        sliceDissipation K (smoothPhaseDerivatives f (spatialTupleIndex t)))
    (u : W K) (hu : u ∈ smoothDissipationCore K I wt) :
    ∀ᵐ x ∂(volume : Measure V),
      nonIsotropicEnergy K (fun v => u.toEnergy.representative (x, v)) ≤
        C * (∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)) *
          phaseDissipation K u.toEnergy := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  let D := phaseComponentRepresentative wt u.toEnergy.components
  obtain ⟨f, hf, hfc, he⟩ := hu
  have hD := (mem_phaseSobolevGraph_iff wt u.toEnergy.components).mp u.toEnergy.ofGraph.property
  have hle (j : Fin 3) (t : Fin j → Fin 3) :
      sliceDissipation K (smoothPhaseDerivatives f (spatialTupleIndex t)) ≤
        phaseDissipation K u.toEnergy := by
    let a : PhaseDerivativeIndex I :=
      ⟨spatialTupleIndex t, spatialTupleIndex_mem_orders t (Nat.le_of_lt_succ j.isLt)⟩
    have ha := hD.ae_eq (smoothPhaseDerivatives_hasWeakDerivatives hf)
      (by simpa only [D, PhaseSobolevSpace.representative, smoothPhaseDerivatives_zero] using he)
      a.val a.property
    have hz : ⇑(u.toEnergy.components a) =ᵐ[volume] D a.val := by
      refine ae_of_all _ fun z => ?_
      simpa only [D, ContinuousWeight.one_apply, one_mul] using
        (phaseWeight_mul_componentRepresentative wt u.toEnergy.components a z).symm
    have he' := phaseCollisionVector_congr_ae K (hz.trans ha)
    have hmeas := (contDiff_smoothPhaseDerivatives hf (spatialTupleIndex t)).continuous.measurable
    rw [sliceDissipation_eq_eLpNorm_sq K hmeas,
      ← eLpNorm_congr_ae (p := 2) he',
      ← sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable]
    exact Finset.single_le_sum (f := fun a => sliceDissipation K (u.toEnergy.components a))
      (fun _ _ => bot_le) (Finset.mem_univ a)
  have hm : Measurable (u.toEnergy.representative) := by
    unfold PhaseSobolevSpace.representative
    let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 2 0).zero_mem⟩
    rw [show (0 : PhaseMultiIndex 3 3) = a.val from rfl, phaseComponentRepresentative_apply]
    exact (continuous_inv_phaseWeight (wt a.val)).measurable.mul
      (Lp.stronglyMeasurable _).measurable
  have hae := Measure.ae_ae_of_ae_prod (phaseCollisionVector_congr_ae K he)
  filter_upwards [hae] with x hx
  rw [sliceEnergy_eq_lintegral_collisionVector K hm,
    lintegral_congr_ae (hx.mono fun y hy => by rw [hy]),
    ← sliceEnergy_eq_lintegral_collisionVector K hf.continuous.measurable]
  refine (hC hf hfc x).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  gcongr
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin j → Fin 3))) fun t _ => hle j t)

/-- Lemma 4.2 on the spatial energy and dissipation intersection. Its bound
uses the dissipation alone and holds for almost every position. The extension from the core uses
density of the smooth core in `W` and Fatou's lemma along a subsequence. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceEnergy_le_spatialDissipation
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W K, ∀ᵐ x ∂(volume : Measure V),
      nonIsotropicEnergy K (fun v => u.toEnergy.representative (x, v)) ≤
        C * phaseDissipation K u.toEnergy := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  obtain ⟨C, hfin, hC⟩ := exists_sliceEnergy_le_spatialDerivatives_of_compact (K := K)
  let B := C * ∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hfin (by simp)
  refine ⟨B, hB, fun u => ?_⟩
  have hcore := hK.dense_spatialDissipationCore hsoft 2 u
  obtain ⟨U, hU, hlim⟩ := mem_closure_iff_seq_limit.mp hcore
  let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  have hCont : Continuous (fun u : W K => u.coordinates.snd) :=
    (WithLp.continuous_snd 2 _ _).comp
      PhaseDissipationSpace.coordinatesIsometry.continuous
  have hlim' := (hCont.tendsto u).comp hlim
  have hlpa := ((PiLp.continuous_apply 2 _ a).tendsto u.coordinates.snd).comp hlim'
  obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_Lp hlpa).exists_seq_tendsto_ae
  have hgraph (v : W K) :
      ⇑(v.coordinates.snd a) =ᵐ[phaseCollisionMeasure K]
        phaseCollisionVector v.toEnergy.representative := by
    refine (v.ofGraph.property a).trans (phaseCollisionVector_congr_ae K (ae_of_all _ ?_))
    intro z
    change v.toEnergy.components a z = phaseComponentRepresentative wt v.toEnergy.components 0 z
    simpa only [ContinuousWeight.one_apply, one_mul] using
      (phaseWeight_mul_componentRepresentative wt v.toEnergy.components a z).symm
  have hae : ∀ᵐ z ∂phaseCollisionMeasure K, Tendsto
      (fun n => phaseCollisionVector (U (m n)).toEnergy.representative z) atTop
      (𝓝 (phaseCollisionVector u.toEnergy.representative z)) := by
    filter_upwards [hm', hgraph u, ae_all_iff.mpr fun n => hgraph (U (m n))]
      with z hz hu hUn
    rw [← hu]
    exact hz.congr hUn
  have hb := ae_all_iff.mpr fun n => sliceEnergy_ae_le_dissipation_of_core hC
    (U (m n)) (hU (m n))
  have hEnergy : Tendsto (fun n => B * phaseDissipation K (U (m n)).toEnergy) atTop
      (𝓝 (B * phaseDissipation K u.toEnergy)) := by
    simp_rw [phaseDissipation_eq_enorm_coordinates_sq]
    have hE := continuous_enorm.continuousAt.tendsto.comp (hlim'.comp hm.tendsto_atTop)
    exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hE)
      (Or.inr hB)
  have hMeas (v : W K) : Measurable v.toEnergy.representative := by
    unfold PhaseSobolevSpace.representative
    rw [show (0 : PhaseMultiIndex 3 3) = a.val from rfl, phaseComponentRepresentative_apply]
    exact (continuous_inv_phaseWeight (wt a.val)).measurable.mul
      (Lp.stronglyMeasurable _).measurable
  filter_upwards [Measure.ae_ae_of_ae_prod hae, hb] with x hx hxB
  let F (n : ℕ) (y : Z) := ‖phaseCollisionVector (U (m n)).toEnergy.representative (x, y)‖ₑ ^ 2
  have hF (n : ℕ) : Measurable (F n) :=
    (((measurable_phaseCollisionVector (hMeas (U (m n)))).comp
      (measurable_const.prodMk measurable_id)).enorm.pow_const 2)
  rw [sliceEnergy_eq_lintegral_collisionVector K (hMeas u)]
  have hInt : (∫⁻ y, ‖phaseCollisionVector u.toEnergy.representative (x, y)‖ₑ ^ 2
      ∂K.collisionMeasure) ≤ liminf (fun n => ∫⁻ y, F n y ∂K.collisionMeasure) atTop := by
    apply le_trans _ (lintegral_liminf_le hF)
    apply lintegral_mono_ae
    refine hx.mono fun y hy => ?_
    have hh := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (continuous_enorm.continuousAt.tendsto.comp hy)
    exact le_of_eq hh.liminf_eq.symm
  refine hInt.trans ?_
  rw [← hEnergy.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
  exact (sliceEnergy_eq_lintegral_collisionVector K (hMeas (U (m n))) x).symm ▸ hxB n

end KineticTheory.Boltzmann

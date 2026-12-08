import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.VelocityTruncation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.CollisionEmbedding

/-! # The spatial collision embedding with pure dissipation data

Lemma 4.2 of [AMUXY12], `sup_x |||f(x, ·)||| ≲ ‖f‖_{X²}`, involves only the dissipation norm `X²`,
which in the soft range does not control `‖f‖_{L²}`. `CollisionEmbedding` proves it on the
intersection `W` of the energy and dissipation spaces. This file removes the `L²` assumption: a
weak derivative family with finite dissipation is truncated in velocity (`VelocityTruncation`),
the truncations lie in `W` and converge in dissipation, and the bound passes to the limit.

## Main results

* `IsPowerLawNonCutoff.exists_sliceEnergy_le_of_weakDerivatives`: for a weak derivative family `D`
  of spatial order at most two with finite dissipations, almost every `x` satisfies
  `|||D 0 (x, ·)|||² ≤ C ∑_{|α| ≤ 2} ∫ |||D α (y, ·)|||² dy`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology NNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "Idx" => PhaseMultiIndex 3 3
/-- The derivative index set of spatial order at most two and velocity order zero. -/
local notation "I" => derivativeOrders 2 0
/-- The unit weight on every component. -/
private abbrev AMUXY.JFA.unitPhaseWeight : PhaseWeight 3 3 := fun _ => ContinuousWeight.one ⊤
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Multiplying by the velocity cutoff `χ_n(v)` preserves spatial weak derivatives, since the
cutoff does not depend on `x`. -/
private theorem AMUXY.JFA.velocityCutoff_weakDerivatives {D : Idx → Phase → ℝ}
    (hD : HasPhaseWeakDerivatives I D) (n : ℕ) :
    HasPhaseWeakDerivatives I (fun a => velocityCutoff n * D a) := by
  intro a i ha
  have hw := (hD a i ha).contDiff_smul (contDiff_velocityCutoff n)
  rcases i with i | i
  · have hder (z : Phase) :
        fderiv ℝ (velocityCutoff n) z (phaseDirection (Sum.inl i)) = 0 := by
      let P : Phase →L[ℝ] Phase :=
        (ContinuousLinearMap.inr ℝ V V).comp (ContinuousLinearMap.snd ℝ V V)
      change fderiv ℝ (phaseCutoffDerivatives n 0 ∘ P) z (phaseDirection (.inl i)) = _
      rw [fderiv_comp z ((contDiff_phaseCutoffDerivatives n 0).differentiable (by simp) _)
        P.differentiableAt, P.fderiv, ContinuousLinearMap.comp_apply]
      simp [P, phaseDirection, show (0, 0) = (0 : Phase) from rfl]
    change HasWeakLineDeriv volume ⊤ (fun z : Phase => velocityCutoff n z * D a z)
      (phaseDirection (.inl i))
      (fun z => velocityCutoff n z * D (a + Pi.single (Sum.inl i) 1) z)
    simpa only [smul_eq_mul, hder, zero_mul, add_zero] using hw
  · have hab : velocityOrder (a + Pi.single (Sum.inr i) 1) ≤ 0 := ha.2
    have hh : (a + Pi.single (Sum.inr i) 1 : Idx) (Sum.inr i) ≤
        velocityOrder (a + Pi.single (Sum.inr i) 1) :=
      Finset.single_le_sum (f := fun j : Fin 3 =>
        (a + Pi.single (Sum.inr i) 1 : Idx) (Sum.inr j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
    rw [Pi.add_apply, Pi.single_eq_same] at hh
    omega

/-- Transfer the graph embedding to a measurable family of phase derivatives. -/
private theorem AMUXY.JFA.ae_sliceEnergy_le_of_dissipation_representative {K : CollisionKernel 3}
    {u : PhaseDissipationSpace K I unitPhaseWeight} {f D : Idx → Phase → ℝ} {C J : ℝ≥0∞}
    (hU : u.toEnergy.representative =ᵐ[volume] f 0)
    (hcomp : ∀ a : PhaseDerivativeIndex I,
      ⇑(u.toEnergy.components a) =ᵐ[volume] fun z => (unitPhaseWeight a.val) z.2 * f a.val z)
    (hf : ∀ a ∈ (derivativeOrders 2 0).indices, Measurable (f a))
    (hle : ∀ a ∈ (derivativeOrders 2 0).indices,
      sliceDissipation K (f a) ≤ J * sliceDissipation K (D a))
    (hEmb : ∀ᵐ x ∂(volume : Measure V),
      nonIsotropicEnergy K (fun v => u.toEnergy.representative (x, v)) ≤
        C * phaseDissipation K u.toEnergy) :
    ∀ᵐ x ∂(volume : Measure V), nonIsotropicEnergy K (fun v => f 0 (x, v)) ≤
      (C * J) * ∑ a : PhaseDerivativeIndex I, sliceDissipation K (D a.val) := by
  have hm0 : Measurable u.toEnergy.representative := by
    unfold PhaseSobolevSpace.representative
    let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 2 0).zero_mem⟩
    rw [show (0 : Idx) = a.val from rfl, phaseComponentRepresentative_apply]
    exact (continuous_inv_phaseWeight (unitPhaseWeight a.val)).measurable.mul
      (Lp.stronglyMeasurable _).measurable
  filter_upwards [hEmb, Measure.ae_ae_of_ae_prod (phaseCollisionVector_congr_ae K hU)]
    with x hx hx'
  have hZero := (derivativeOrders 2 0).zero_mem
  rw [sliceEnergy_eq_lintegral_collisionVector K (hf 0 hZero),
    ← lintegral_congr_ae (hx'.mono fun y hy => congrArg (fun r => ‖r‖ₑ ^ 2) hy),
    ← sliceEnergy_eq_lintegral_collisionVector K hm0]
  refine hx.trans ?_
  rw [mul_assoc, Finset.mul_sum]
  apply mul_le_mul_right
  refine Finset.sum_le_sum fun a _ => ?_
  have he : ⇑(u.toEnergy.components a) =ᵐ[volume] f a.val := by
    simpa only [unitPhaseWeight, ContinuousWeight.one_apply, one_mul] using hcomp a
  rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
    eLpNorm_congr_ae (p := 2) (phaseCollisionVector_congr_ae K he),
    ← sliceDissipation_eq_eLpNorm_sq K (hf a.val a.property)]
  exact hle a.val a.property

/-- Lemma 4.2 on the paper's pure spatial dissipation domain `X²`.
The spatial supremum is the essential supremum, as appropriate for measurable representatives. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceEnergy_le_of_weakDerivatives
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {D : Idx → Phase → ℝ}, HasPhaseWeakDerivatives I D →
      (∀ a ∈ (derivativeOrders 2 0).indices, Measurable (D a)) →
      (∀ a ∈ (derivativeOrders 2 0).indices, sliceDissipation K (D a) ≠ ⊤) →
      ∀ᵐ x ∂(volume : Measure V), nonIsotropicEnergy K (fun v => D 0 (x, v)) ≤
        C * ∑ a : PhaseDerivativeIndex I, sliceDissipation K (D a.val) := by
  obtain ⟨C, hC, hEmb⟩ := hK.exists_sliceEnergy_le_spatialDissipation hsoft
  obtain ⟨A₀, L, hA, hL⟩ := exists_velocityCutoff_bounds
  obtain ⟨B, hB, hWeight⟩ := exists_phaseWeightedSq_le_sliceDissipation hK
  obtain ⟨M, hM, hMul⟩ := hK.exists_sliceDissipation_mul_le_weighted
  let Q := max ((L : ℝ) ^ 2) ((2 * (A₀ : ℝ)) ^ 2)
  let J := 2 * (ENNReal.ofReal ((A₀ : ℝ) ^ 2) + ENNReal.ofReal Q * M * B)
  have hJ : J ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hB⟩)
  refine ⟨C * J, ENNReal.mul_ne_top hC hJ, ?_⟩
  intro D hD hm hfin
  let f (n : ℕ) (a : Idx) := velocityCutoff n * D a
  have hf (n : ℕ) (a : Idx) (ha : a ∈ (derivativeOrders 2 0).indices) : Measurable (f n a) :=
    (contDiff_velocityCutoff n).continuous.measurable.mul (hm a ha)
  have hle (n : ℕ) (a : Idx) (ha : a ∈ (derivativeOrders 2 0).indices) :
      sliceDissipation K (f n a) ≤ J * sliceDissipation K (D a) := by
    refine (hMul (q := velocityCutoff n) (f := D a) (A := (A₀ : ℝ) ^ 2) (B := Q)
      (contDiff_velocityCutoff n).continuous.measurable (hm a ha) (sq_nonneg _)
      (le_max_of_le_left (sq_nonneg _)) (fun z => ?_)
      (sq_velocityDifference_le (hA n) (hL n))).trans ?_
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA n z) 2
    · unfold J
      rw [mul_assoc, add_mul, mul_assoc (ENNReal.ofReal Q * M), mul_assoc (ENNReal.ofReal Q)]
      gcongr
      exact hWeight (hm a ha)
  have hexists (n : ℕ) : ∃ u : PhaseDissipationSpace K I unitPhaseWeight,
      u.toEnergy.representative =ᵐ[volume] f n 0 ∧
        ∀ a : PhaseDerivativeIndex I,
          ⇑(u.toEnergy.components a) =ᵐ[volume]
            fun z => (unitPhaseWeight a.val) z.2 * f n a.val z := by
    refine exists_dissipation_representative (wt := unitPhaseWeight)
      (velocityCutoff_weakDerivatives hD n) (hf n) ?_
    intro a ha
    simp only [unitPhaseWeight, ContinuousWeight.one_apply, one_mul]
    refine (phaseComponentNorm_ne_top (hf n a ha)).2 ⟨?_, ?_⟩
    · exact memLp_velocityCutoff (hm a ha) (γ + 2 * s)
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (hfin a ha)) (hWeight (hm a ha))) n
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hJ (hfin a ha)) (hle n a ha)
  choose U hU hcomp using hexists
  have hpoint (n : ℕ) :=
    ae_sliceEnergy_le_of_dissipation_representative (hU n) (hcomp n) (hf n) (hle n) (hEmb (U n))
  have hZero := (derivativeOrders 2 0).zero_mem
  filter_upwards [ae_all_iff.mpr hpoint] with x hx
  rw [sliceEnergy_eq_lintegral_collisionVector K (hm 0 hZero)]
  let F (n : ℕ) (y : Z) := ‖phaseCollisionVector (f n 0) (x, y)‖ₑ ^ 2
  have hF (n : ℕ) : Measurable (F n) :=
    ((measurable_phaseCollisionVector (hf n 0 hZero)).comp
      (measurable_const.prodMk measurable_id)).enorm.pow_const _
  refine le_trans (le_trans ?_ (lintegral_liminf_le (μ := K.collisionMeasure) (u := atTop) hF)) ?_
  · apply lintegral_mono
    intro y
    have ht (z : Phase) : Tendsto (fun n => f n 0 z) atTop (𝓝 (D 0 z)) := by
      simpa only [f, Pi.mul_apply, one_mul] using (tendsto_velocityCutoff z).mul_const (D 0 z)
    have hv : Tendsto (fun n => phaseCollisionVector (f n 0) (x, y)) atTop
        (𝓝 (phaseCollisionVector (D 0) (x, y))) := by
      unfold phaseCollisionVector
      apply (WithLp.prod_continuous_toLp 2 ℝ ℝ).continuousAt.tendsto.comp
      exact (((ht _).sub (ht _)).const_mul _).prodMk_nhds ((ht _).mul_const _)
    have he := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (continuous_enorm.continuousAt.tendsto.comp hv)
    exact he.liminf_eq.symm.le
  · rw [← liminf_const (f := (atTop : Filter ℕ))
      ((C * J) * ∑ a : PhaseDerivativeIndex I, sliceDissipation K (D a.val))]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
      (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
    exact (sliceEnergy_eq_lintegral_collisionVector K (hf n 0 hZero) x).symm ▸ hx n

end KineticTheory.Boltzmann

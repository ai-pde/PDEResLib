import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.CollisionEmbedding

/-! # The spatial collision embedding with pure dissipation data -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "Idx" => PhaseMultiIndex 3 3
/-- The derivative index set of spatial order at most two and velocity order zero. -/
local notation "I" => derivativeOrders 2 0
/-- The constant unit weight on phase space for every derivative component. -/
private abbrev unitPhaseWeight : PhaseWeight 3 3 := fun _ => ContinuousWeight.one ⊤
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- For a JFA collision kernel, the slice dissipation controls the integral of $|f|^2$ with
velocity weight $\langle v\rangle^{\gamma+2s}$. -/
private theorem exists_phaseWeightedSq_le_sliceDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      (∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) ≤
        B * sliceDissipation K f := by
  obtain ⟨J, hJ, _, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hb'⟩ := hJ.grazing_asymptotic
  obtain ⟨_, _, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto J hJ.s_pos hb hJ.measurable_angular
      hJ.angular_mass_finite hb'
  obtain ⟨B, hB, h⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy hJ.measurable_angular
    (by decide) hJ.s_pos.le ha haπ hc hlo hkin
  refine ⟨B, hB, ?_⟩
  intro f hf
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (hf.pow_const 2)).ennreal_ofReal
  change (∫⁻ z, _ ∂(volume : Measure V).prod volume) ≤ _
  rw [lintegral_prod _ hm.aemeasurable, sliceDissipation,
    ← lintegral_const_mul _ (measurable_sliceEnergy K hf)]
  apply lintegral_mono
  intro x
  have hE : nonIsotropicEnergy K (fun v => f (x, v)) =
      nonIsotropicEnergy J (fun v => f (x, v)) := by
    simp only [nonIsotropicEnergy, hmeasure]
  dsimp only
  rw [hE]
  exact h _ (hf.comp (measurable_const.prodMk measurable_id))

/-- The zeroth phase-cutoff component evaluated at position zero and velocity `z.2`. -/
private def velocityCutoff (n : ℕ) (z : Phase) : ℝ := phaseCutoffDerivatives n 0 (0, z.2)

/-- `velocityCutoff n` is smooth. -/
private theorem contDiff_velocityCutoff (n : ℕ) : ContDiff ℝ ∞ (velocityCutoff n) :=
  (contDiff_phaseCutoffDerivatives n 0).comp (contDiff_const.prodMk contDiff_snd)

/-- For each `n`, the velocity cutoff vanishes outside a compact set of velocities, uniformly in
the spatial variable. -/
private theorem velocityCutoff_eq_zero_of_notMem (n : ℕ) :
    ∃ S : Set V, IsCompact S ∧ ∀ z : Phase, z.2 ∉ S → velocityCutoff n z = 0 := by
  have hc := hasCompactSupport_phaseCutoffDerivatives n 0
  refine ⟨Prod.snd '' tsupport (phaseCutoffDerivatives n 0), hc.isCompact.image continuous_snd,
    fun z hz => Function.notMem_support.mp fun h => hz ?_⟩
  exact ⟨(0, z.2), subset_tsupport _ h, rfl⟩

/-- There exists `A₀ L : ℝ≥0` such that `(∀ n z, |velocityCutoff n z| ≤ A₀)` and for every `n x`,
`(fun v : V => velocityCutoff n (x, v))` is Lipschitz with constant `L`. -/
private theorem exists_velocityCutoff_bounds :
    ∃ A₀ L : ℝ≥0, (∀ n z, |velocityCutoff n z| ≤ A₀) ∧
      ∀ n x, LipschitzWith L (fun v : V => velocityCutoff n (x, v)) := by
  obtain ⟨C, L, hC, hL⟩ := exists_phaseCutoffCorrection_bounds (0 : Idx)
  have he (n : ℕ) (z : Phase) :
      velocityCutoff n z = phaseCutoffCorrection n 0 (0, z.2) + 1 := by
    simp [phaseCutoffCorrection, velocityCutoff]
  refine ⟨C + 1, L, ?_, ?_⟩
  · intro n z
    rw [he, NNReal.coe_add, NNReal.coe_one]
    exact (abs_add_le ..).trans (by rw [abs_one]; gcongr; exact hC n _)
  · intro n x
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [he, Real.dist_eq, add_sub_add_right_eq_sub]
    have h := (hL n).dist_le_mul ((0, v) : Phase) (0, w)
    simpa only [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h

/-- Multiplication by the velocity cutoff preserves the weak phase derivative identities under the
indicated derivative-index hypotheses. -/
private theorem velocityCutoff_weakDerivatives {D : Idx → Phase → ℝ}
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

/-- If `f` is measurable and `(∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2)) ≠ ⊤`,
then `velocityCutoff n * f` belongs to $L^2$ with respect to `volume`. -/
private theorem memLp_velocityCutoff {f : Phase → ℝ} (hf : Measurable f)
    (b : ℝ) (hfin : (∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2)) ≠ ⊤)
    (n : ℕ) : MemLp (velocityCutoff n * f) 2 volume := by
  obtain ⟨S, hS, hs⟩ := velocityCutoff_eq_zero_of_notMem n
  let r (v : V) := (velocityCutoff n (0, v)) ^ 2 * bracket v ^ (-b)
  have hr : Continuous r := (((contDiff_velocityCutoff n).continuous.comp
    (continuous_const.prodMk continuous_id)).pow 2).mul (continuous_bracket_rpow _)
  have hrc : HasCompactSupport r :=
    HasCompactSupport.of_support_subset_isCompact hS fun v hv =>
      by_contra fun h => hv (by simp [r, hs (0, v) h])
  obtain ⟨C, hC⟩ := hr.bounded_above_of_compact_support hrc
  refine ⟨((contDiff_velocityCutoff n).continuous.measurable.mul hf).aestronglyMeasurable,
    lt_top_iff_ne_top.mpr fun htop => ?_⟩
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2)) :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (hf.pow_const 2)).ennreal_ofReal
  have hle : eLpNorm (velocityCutoff n * f) 2 volume ^ 2 ≤
      ENNReal.ofReal C * ∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2) := by
    rw [eLpNorm_two_sq, ← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro z
    dsimp only
    rw [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs, mul_pow,
      ← ENNReal.ofReal_mul (show 0 ≤ C from (norm_nonneg _).trans (hC z.2))]
    apply ENNReal.ofReal_le_ofReal
    have hbound : r z.2 ≤ C := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z.2)
    have he : r z.2 * (bracket z.2 ^ b * f z ^ 2) = velocityCutoff n z ^ 2 * f z ^ 2 := by
      simp only [r]
      rw [← mul_assoc, mul_assoc (velocityCutoff n (0, z.2) ^ 2),
        ← Real.rpow_add (bracket_pos z.2), neg_add_cancel, Real.rpow_zero, mul_one]
      rfl
    rw [← he]
    exact mul_le_mul_of_nonneg_right hbound (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
  rw [htop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hle
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (top_le_iff.mp hle)

/-- The map `fun k => velocityCutoff k n` converges to `1` at infinity. -/
private theorem tendsto_velocityCutoff (n : Phase) :
    Tendsto (fun k => velocityCutoff k n) atTop (𝓝 1) := by
  have h := (tendsto_phaseCutoffCorrection (0 : Idx) (0, n.2)).add_const 1
  simpa [phaseCutoffCorrection, velocityCutoff] using h

/-- Lemma 4.2 on the paper's pure spatial dissipation domain `X²`.
The spatial supremum is essential for measurable representatives. -/
theorem JFAKernel.exists_sliceEnergy_le_of_weakDerivatives {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {D : Idx → Phase → ℝ}, HasPhaseWeakDerivatives I D →
      (∀ a ∈ (derivativeOrders 2 0).indices, Measurable (D a)) →
      (∀ a ∈ (derivativeOrders 2 0).indices, sliceDissipation K (D a) ≠ ⊤) →
      ∀ᵐ x ∂(volume : Measure V), nonIsotropicEnergy K (fun v => D 0 (x, v)) ≤
        C * ∑ a : PhaseDerivativeIndex I, sliceDissipation K (D a.val) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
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
  have hm0 (n : ℕ) : Measurable ((U n).toEnergy.representative) := by
    unfold PhaseSobolevSpace.representative
    let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 2 0).zero_mem⟩
    rw [show (0 : Idx) = a.val from rfl, phaseComponentRepresentative_apply]
    exact (continuous_inv_phaseWeight (unitPhaseWeight a.val)).measurable.mul
      (Lp.stronglyMeasurable _).measurable
  have hpoint (n : ℕ) : ∀ᵐ x ∂(volume : Measure V),
      nonIsotropicEnergy K (fun v => f n 0 (x, v)) ≤
        (C * J) * ∑ a : PhaseDerivativeIndex I, sliceDissipation K (D a.val) := by
    filter_upwards [hEmb (U n), Measure.ae_ae_of_ae_prod (phaseCollisionVector_congr_ae K (hU n))]
      with x hx hx'
    have hZero := (derivativeOrders 2 0).zero_mem
    rw [sliceEnergy_eq_lintegral_collisionVector K (hf n 0 hZero),
      ← lintegral_congr_ae (hx'.mono fun y hy => congrArg (fun r => ‖r‖ₑ ^ 2) hy),
      ← sliceEnergy_eq_lintegral_collisionVector K (hm0 n)]
    refine hx.trans ?_
    rw [mul_assoc, Finset.mul_sum]
    apply mul_le_mul_right
    refine Finset.sum_le_sum fun a _ => ?_
    have he : ⇑((U n).toEnergy.components a) =ᵐ[volume] f n a.val := by
      simpa only [unitPhaseWeight, ContinuousWeight.one_apply, one_mul] using hcomp n a
    rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
      eLpNorm_congr_ae (p := 2) (phaseCollisionVector_congr_ae K he),
      ← sliceDissipation_eq_eLpNorm_sq K (hf n a.val a.property)]
    exact hle n a.val a.property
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

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.DensityMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ExpandingCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Mollification
/-! # Cutoff and convolution for hard-potential fixed weights -/
open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff Convolution ENNReal NNReal Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "Idx" => PhaseMultiIndex 3 3
local notation "V" => Vel 3
/-- The scalar coefficients of the cutoff correction are bounded, are Lipschitz
in the velocity variable, and vanish pointwise in the cutoff limit. -/
private theorem correctionMultiplier_bounds (a : Idx) (r : ℝ) :
    let q := fun n (z : Phase) => r * phaseCutoffCorrection n a z
    ∃ B L : ℝ≥0, (∀ n, Measurable (q n)) ∧ (∀ n z, |q n z| ≤ B) ∧
      (∀ n x, LipschitzWith L (fun v : V => q n (x, v))) ∧
      ∀ z, Tendsto (fun n => q n z) atTop (𝓝 0) := by
  intro q
  obtain ⟨B, L, hB, hL⟩ := exists_phaseCutoffCorrection_bounds a
  refine ⟨‖r‖₊ * B, ‖r‖₊ * L, ?_, ?_, ?_, ?_⟩
  · intro n
    exact measurable_const.mul (((contDiff_phaseCutoffDerivatives n a).continuous).measurable.sub
      measurable_const)
  · intro n z
    simpa only [q, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (hB n z) (abs_nonneg r)
  · intro n x
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [Real.dist_eq, show q n (x, v) - q n (x, w) =
      r * (phaseCutoffCorrection n a (x, v) - phaseCutoffCorrection n a (x, w)) by
        dsimp only [q]; ring, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
    simpa [Real.dist_eq, dist_eq_norm, Prod.norm_def] using (hL n).dist_le_mul (x, v) (x, w)
  · intro z
    simpa only [mul_zero] using (tendsto_phaseCutoffCorrection a z).const_mul r
/-- One expanding cutoff approximates all the weighted components of the phase
derivative graph in both ordinary and non-isotropic energy. -/
theorem cutoff_fixedPhaseDerivatives
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {I : PhaseDerivativeSet 3 3} (ℓ : ℝ)
    {D : Idx → Phase → ℝ} (hD : HasPhaseWeakDerivatives I D) (hm : ∀ a, Measurable (D a))
    (hfin : ∀ a ∈ I.indices, phaseComponentNorm K (fun z => bracket z.2 ^ ℓ * D a z) ≠ ⊤) :
    let F := fun n => weakPhaseProduct (phaseCutoffDerivatives n) D
    (∀ n, HasPhaseWeakDerivatives I (F n)) ∧
      (∀ n a, HasCompactSupport (F n a) ∧ Measurable (F n a)) ∧
      ∀ a ∈ I.indices,
        let W := fun n z => bracket z.2 ^ ℓ * (F n a z - D a z)
        (∀ n, phaseComponentNorm K (W n) ≠ ⊤) ∧
          Tendsto (fun n => phaseComponentNorm K (W n)) atTop (𝓝 0) := by
  classical
  intro F
  refine ⟨fun n => HasPhaseWeakDerivatives.weakPhaseProduct hD (contDiff_phaseCutoffDerivatives n)
    (fderiv_phaseCutoffDerivatives n), ?_, ?_⟩
  · have h (a : Idx) : ∀ n, HasCompactSupport (F n a) ∧ Measurable (F n a) := by
      apply weakPhaseProduct_cases (C := phaseCutoffDerivatives) (D := D) a
        (P := fun E => ∀ n, HasCompactSupport (E n) ∧ Measurable (E n))
      · exact fun _ => ⟨HasCompactSupport.zero, measurable_zero⟩
      · exact fun hf hg n => ⟨(hf n).1.add (hg n).1, (hf n).2.add (hg n).2⟩
      · intro b c _ r n
        exact ⟨((hasCompactSupport_phaseCutoffDerivatives n b).mul_right
          (f' := D c)).mul_left, measurable_const.mul
            (((contDiff_phaseCutoffDerivatives n b).continuous.measurable).mul (hm c))⟩
    exact fun n a => h a n
  · intro a ha W
    let u (z : Phase) := bracket z.2 ^ ℓ
    let P (E : ℕ → Phase → ℝ) : Prop :=
      (∀ n, Measurable (fun z => u z * E n z)) ∧
      (∀ n, phaseComponentNorm K (fun z => u z * E n z) ≠ ⊤) ∧
      Tendsto (fun n => phaseComponentNorm K (fun z => u z * E n z)) atTop (𝓝 0)
    have hW : P (fun n => weakPhaseProduct (phaseCutoffCorrection n) D a) := by
      apply weakPhaseProduct_cases a (P := P)
      · simp only [P, Pi.zero_apply, mul_zero]
        change (∀ _ : ℕ, Measurable (0 : Phase → ℝ)) ∧
          (∀ _ : ℕ, phaseComponentNorm K (0 : Phase → ℝ) ≠ ⊤) ∧
          Tendsto (fun _ : ℕ => phaseComponentNorm K 0) atTop (𝓝 0)
        simp [measurable_zero]
      · rintro E G ⟨hE, hEf, hEt⟩ ⟨hG, hGf, hGt⟩
        have he (n : ℕ) : (fun z => u z * (E + G) n z) =
            (fun z => u z * E n z) + (fun z => u z * G n z) := by
          funext z
          simp only [Pi.add_apply, mul_add]
        have hle n := phaseComponentNorm_add_le (K := K) (hE n) (hG n)
        refine ⟨fun n => he n ▸ (hE n).add (hG n), fun n => ?_, ?_⟩
        · rw [he]
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hEf n, hGf n⟩) (hle n)
        · simp_rw [he]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa only [zero_add] using hEt.add hGt) (fun _ => bot_le) hle
      · intro b c hc r
        let Vc (z : Phase) := bracket z.2 ^ ℓ * D c z
        have hVc : Measurable Vc := ((continuous_bracket_rpow (ℓ)).measurable.comp
          measurable_snd).mul (hm c)
        obtain ⟨B, L, hq, hb, hl, ht⟩ := correctionMultiplier_bounds b r
        have he (n : ℕ) : (fun z => u z * (r * (phaseCutoffCorrection n b z * D c z))) =
            (fun z => r * phaseCutoffCorrection n b z) * Vc := by
          funext z
          simp only [u, Vc, Pi.mul_apply]
          ring
        obtain ⟨h₁, h₂⟩ := componentNorm_mul_of_tendsto_zero hK hVc
          (hfin c (I.downward_closed hc ha)) hq hb hl ht
        unfold P
        simp_rw [he]
        exact ⟨fun n => (hq n).mul hVc, h₁, h₂⟩
    have he (n : ℕ) (z : Phase) : F n a z - D a z =
        weakPhaseProduct (phaseCutoffCorrection n) D a z := weakPhaseProduct_sub _ _ _ _
    simpa only [W, he] using hW.2
/-- On compact phase support the common convolution approximates a component
in its bracket-weighted collision and ordinary square-integrability norms. -/
theorem mollifyPhaseComponent_weighted_converges
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {f : Phase → ℝ} (hf : Measurable f) (hc : HasCompactSupport f) (p : ℝ)
    (hfin : phaseComponentNorm K (fun z => bracket z.2 ^ p * f z) ≠ ⊤) :
    LocallyIntegrable f volume ∧
    (∀ n, ContDiff ℝ ∞ (mollifyPhaseComponent n f) ∧
      HasCompactSupport (mollifyPhaseComponent n f)) ∧
    Tendsto (fun n => phaseComponentNorm K
      (fun z => bracket z.2 ^ p * (mollifyPhaseComponent n f z - f z))) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase)
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hSupp (z : Phase) (hz : R < ‖z‖) : f z = 0 :=
    Function.notMem_support.mp fun hz' =>
      (not_le_of_gt hz) ((mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport f hz'))).trans
        (le_max_left _ _))
  obtain ⟨q, A, L, hq, hL, hEq⟩ := exists_bounded_lipschitz_eq_bracket_rpow (-p) (R + 1)
    (by linarith)
  let w (z : Phase) := bracket z.2 ^ p * f z
  have hw : Measurable w := ((continuous_bracket_rpow p).measurable.comp measurable_snd).mul hf
  obtain ⟨C, hC, hbound⟩ := exists_componentNorm_mul_le hK
    (q := q ∘ Prod.snd) (hL.continuous.measurable.comp measurable_snd)
    (fun z => hq z.2) (fun _ => hL)
  have he : (q ∘ Prod.snd) * w = f := by
    funext z
    by_cases hz : ‖z‖ ≤ R
    · simp only [Function.comp_apply, Pi.mul_apply, w,
        hEq _ ((norm_snd_le z).trans (hz.trans (by linarith)))]
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos z.2), neg_add_cancel,
        Real.rpow_zero, one_mul]
    · simp only [Pi.mul_apply, w, hSupp z (lt_of_not_ge hz), mul_zero]
  have hfa : phaseComponentNorm K f ≠ ⊤ := by
    rw [← he]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hfin) (hbound hw)
  obtain ⟨hLp, hD⟩ := (phaseComponentNorm_ne_top hf).mp hfa
  obtain ⟨hs, hcs, h₁, h₂⟩ := hK.mollifyPhaseComponent_converges_of_support hR hf hLp hD hSupp
  let e (n : ℕ) := mollifyPhaseComponent n f - f
  have hem (n : ℕ) : Measurable (e n) := (hs n).continuous.measurable.sub hf
  refine ⟨hLp.locallyIntegrable (by norm_num), fun n => ⟨hs n,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hcs n)⟩, ?_⟩
  obtain ⟨q', A', L', hq', hL', hEq'⟩ := exists_bounded_lipschitz_eq_bracket_rpow p (R + 1)
    (by linarith)
  obtain ⟨C', hC', hbound'⟩ := exists_componentNorm_mul_le hK
    (q := q' ∘ Prod.snd) (hL'.continuous.measurable.comp measurable_snd)
    (fun z => hq' z.2) (fun _ => hL')
  have he' (n : ℕ) : (fun z => bracket z.2 ^ p * e n z) = (q' ∘ Prod.snd) * e n := by
    funext z
    by_cases hz : ‖z‖ ≤ R + 1
    · simp [hEq' _ ((norm_snd_le z).trans hz)]
    · have hz' : mollifyPhaseComponent n f z = 0 := Function.notMem_support.mp fun hh =>
        hz (mem_closedBall_zero_iff.mp (hcs n hh))
      have hz₀ : f z = 0 := hSupp z (by linarith [lt_of_not_ge hz])
      simp [e, Pi.sub_apply, hz', hz₀]
  have ht := (tendsto_phaseComponentNorm_zero_iff (K := K) hem).mpr ⟨h₁, h₂⟩
  have hmul : Tendsto (fun n => phaseComponentNorm K ((q' ∘ Prod.snd) * e n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (a := C') (Or.inr hC'))
      (fun _ => bot_le) (fun n => hbound' (hem n))
  have hm (n : ℕ) : Measurable (fun z => bracket z.2 ^ p * e n z) :=
    ((continuous_bracket_rpow p).measurable.comp measurable_snd).mul (hem n)
  have hcollision := ((tendsto_phaseComponentNorm_zero_iff (K := K) hm).mp
    (by simpa only [he'] using hmul)).2
  have hweighted : MemLp f 2 ((phaseL2Weight p).measure volume) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_phaseL2Weight p hf]
    exact ((phaseComponentNorm_ne_top hw).mp hfin).1.eLpNorm_lt_top
  have hL2 := (phaseL2Weight p).tendsto_eLpNorm_normed_convolution_sub_of_isCompact
    (μ := volume) (isCompact_closedBall (0 : Phase) R)
    tendsto_phaseMollifierBump_rOut (by norm_num) (by norm_num)
    hweighted (ae_of_all _ fun z hz => hSupp z (lt_of_not_ge fun hh =>
      hz (mem_closedBall_zero_iff.mpr hh)))
  change Tendsto (fun n => eLpNorm (e n) 2 ((phaseL2Weight p).measure volume)) atTop
    (𝓝 0) at hL2
  simp_rw [eLpNorm_phaseL2Weight p (hem _)] at hL2
  exact (tendsto_phaseComponentNorm_zero_iff (K := K) hm).mpr ⟨hL2, hcollision⟩
end KineticTheory.Boltzmann.AMUXY.AA

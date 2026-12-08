import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.ParticleDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.MixedLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.CoreDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.ParticleFormExtension
/-! # The differentiated particle form on the fixed-weight collision graph -/
open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff FixedCollisionInput
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "D" => phaseCollisionNorm
local notation "order" => fun a : PhaseMultiIndex 3 3 => ∑ i, a i
/-- The common smooth core lifted into the fixed-weight graph. -/
abbrev fixedDissipationCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (ℓ : ℝ) : S →ₗ[ℝ] FixedDissipation K n ℓ :=
  hK.smoothDissipationLinear (I n n) (fun _ => ℓ)
/-- Compactly supported smooth fields are dense in the fixed-weight graph. -/
theorem denseRange_fixedDissipationCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (ℓ : ℝ) :
    DenseRange (fixedDissipationCore hK n ℓ) := by
  apply (dense_smooth_fixed_dissipationSpace hK (I n n) ℓ).mono
  rintro u ⟨f, hf, hfc, hu⟩
  let φ : S := ⟨f, hf, hfc⟩
  refine ⟨φ, PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae ?_)⟩
  rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
  exact (smoothEnergyLinear_spec _ _ φ).1.trans hu.symm
/-- Each collision coordinate is the slice dissipation of the corresponding
fixed-weight smooth derivative. -/
theorem fixedDissipationCore_component_eq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (f : S) (a : Ix (I n n)) :
    ‖(fixedDissipationCore hK n ℓ f).coordinates.snd a‖ₑ ^ 2 =
      sliceDissipation K (phaseBracketMul ℓ (smoothPhaseDerivatives f a.val)) := by
  let u := fixedDissipationCore hK n ℓ f
  let g := phaseBracketMul ℓ (smoothPhaseDerivatives f a.val)
  have hg : Measurable g :=
    (contDiff_phaseBracketMul ℓ
      (contDiff_smoothPhaseDerivatives f.property.1 a.val)).continuous.measurable
  have hE : u.toEnergy = smoothEnergyLinear (I n n) (fun _ => ℓ) f :=
    hK.smoothDissipationLinear_toEnergy _ _ _
  have hEq : ⇑(u.toEnergy.components a) =ᵐ[volume] g := by
    rw [hE]
    exact (smoothEnergyLinear_spec _ _ f).2 a
  have hAE : ⇑(u.coordinates.snd a) =ᵐ[phaseCollisionMeasure K] phaseCollisionVector g :=
    (u.ofGraph.property a).trans (phaseCollisionVector_congr_ae K hEq)
  rw [sliceDissipation_eq_eLpNorm_sq K hg]
  change ‖u.coordinates.snd a‖ₑ ^ 2 = _
  rw [Lp.enorm_def, eLpNorm_congr_ae hAE]
/-- A single term of the linearized Leibniz formula costs exactly the two
collision coordinates it uses. -/
private theorem exists_particleFixedTerm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (a b : Ix (I n n)) (t : Term) (hb : b.val = t.field) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖first.pairing K t.fixed t.background (smoothPhaseDerivatives f t.field)
        (phaseBracketMul (2 * ℓ) (smoothPhaseDerivatives h a.val))‖ ≤
        C * ‖(fixedDissipationCore hK n ℓ f).coordinates.snd b‖ *
          ‖(fixedDissipationCore hK n ℓ h).coordinates.snd a‖ := by
  obtain ⟨A, hA, hTerm⟩ := hK.exists_phaseParticlePairing_le ℓ hℓ t.fixed t.background
  refine ⟨A.toReal, ENNReal.toReal_nonneg, fun f h => ?_⟩
  let F := smoothPhaseDerivatives f t.field
  let H := phaseBracketMul ℓ (smoothPhaseDerivatives h a.val)
  have hF := contDiff_smoothPhaseDerivatives f.property.1 t.field
  have hH := contDiff_phaseBracketMul ℓ (contDiff_smoothPhaseDerivatives h.property.1 a.val)
  have hFc := hasCompactSupport_smoothPhaseDerivatives f.property.2 t.field
  have hHc := hasCompactSupport_phaseBracketMul ℓ
    (hasCompactSupport_smoothPhaseDerivatives h.property.2 a.val)
  have h₁ := hTerm hF hH hFc hHc
  have hPow (r : ℝ≥0∞) : (r ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = r := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have heF : sliceDissipation K (phaseBracketMul ℓ F) =
      ‖(fixedDissipationCore hK n ℓ f).coordinates.snd b‖ₑ ^ 2 := by
    rw [fixedDissipationCore_component_eq, hb]
  have heH := fixedDissipationCore_component_eq hK (ℓ := ℓ) h a
  change ‖first.pairing K t.fixed t.background F (phaseBracketMul ℓ H)‖ₑ ≤
    A * sliceDissipation K (phaseBracketMul ℓ F) ^ (1 / 2 : ℝ) *
      sliceDissipation K H ^ (1 / 2 : ℝ) at h₁
  dsimp only [H] at h₁
  rw [phaseBracketMul_twice, heF, ← heH, hPow, hPow] at h₁
  simpa only [ENNReal.toReal_mul, toReal_enorm] using ENNReal.toReal_mono (by finiteness) h₁
/-- The Leibniz decomposition expresses the first-linearized energy form
as its leading particle form and the triangular remainder. -/
theorem particleFixedComponent_eq_leibniz {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (a : PhaseMultiIndex 3 3) (ℓ : ℝ)
    (w : List (Fin 3 ⊕ Fin 3)) (hw : phaseWordIndex w = a) (f h : S) :
    first.energyComponentCore hK a ℓ f h =
      -first.pairing K [] [] (smoothPhaseDerivatives f a)
        (phaseBracketMul (2 * ℓ) (smoothPhaseDerivatives h a)) -
      ((lowerTerms w ⟨0, [], []⟩).map fun t =>
        first.pairing K t.fixed t.background (smoothPhaseDerivatives f t.field)
          (phaseBracketMul (2 * ℓ) (smoothPhaseDerivatives h a))).sum := by
  let T := smoothCollisionCoreWeight (2 * ℓ) (smoothCollisionCoreDerivative a h)
  have hLen : order a = w.length := hw ▸ phaseOrder_wordIndex w
  have ht := leibnizPairing_eq_tested hK .first w ⟨0, [], []⟩
    f.property.1 T.property.1 f.property.2 T.property.2
  rw [← hLen, hw] at ht
  simp only [smoothPhaseDerivatives_zero, leibnizPairing, terms_eq_cons_lowerTerms,
    zero_add, hw, List.map_cons, List.sum_cons] at ht
  rw [energyComponentCore_apply]
  change -((-1 : ℝ) ^ order a * first.pairing K [] [] f (smoothPhaseDerivatives T a)) = _
  rw [← ht]
  rw [neg_add, sub_eq_add_neg]
  rfl
/-- Sum the continuous velocity pairings with strictly lower velocity order. -/
theorem exists_lowerParticleFixedSum_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : Ix (I n n))
    (L : List Term)
    (hL : ∀ t ∈ L, ∃ b : Ix (I n n),
      b.val = t.field ∧ velocityOrder b.val < velocityOrder a.val) :
    let F := fixedDissipationCore hK n ℓ
    let R (f : S) := ∑ b : Ix (I n n), if velocityOrder b.val < velocityOrder a.val then
      ‖(F f).coordinates.snd b‖ else 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖(L.map fun t => first.pairing K t.fixed t.background (smoothPhaseDerivatives f t.field)
        (phaseBracketMul (2 * ℓ) (smoothPhaseDerivatives h a.val))).sum‖ ≤
        C * R f * ‖(F h).coordinates.snd a‖ := by
  intro F R
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons t L ih =>
    obtain ⟨A, hA, hSum⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨b, hb, hbOrder⟩ := hL t List.mem_cons_self
    obtain ⟨B, hB, hTerm⟩ := exists_particleFixedTerm_le hK hℓ a b t hb
    refine ⟨B + A, add_nonneg hB hA, fun f h => ?_⟩
    have hF : ‖(F f).coordinates.snd b‖ ≤ R f := by
      unfold R
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Ix (I n n) => if velocityOrder j.val < velocityOrder a.val then
          ‖(F f).coordinates.snd j‖ else 0)
        (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ b)
      rwa [if_pos hbOrder] at h
    have ht := (hTerm f h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hB) (norm_nonneg _))
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ht (hSum f h))
/-- The differentiated particle form is continuous on the fixed-weight
graph. On the core its diagonal loses only lower velocity orders. -/
theorem exists_particleFixedComponent {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) :
    let F := fixedDissipationCore hK n ℓ
    let R (u : FixedDissipation K n ℓ) := ∑ b : Ix (I n n),
      if velocityOrder b.val < velocityOrder a.val then ‖u.coordinates.snd b‖ else 0
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ P : FixedDissipation K n ℓ →L[ℝ]
        FixedDissipation K n ℓ →L[ℝ] ℝ,
      (∀ f h : S, P (F f) (F h) = first.energyComponentCore hK a.val ℓ f h) ∧
      ∀ u, (1 / 20 : ℝ) * ‖u.coordinates.snd a‖ ^ 2 - A * ‖u.toEnergy‖ ^ 2 -
        B * R u * ‖u.coordinates.snd a‖ ≤ P u u := by
  intro F R
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  let L := lowerTerms w ⟨0, [], []⟩
  have hL (t : Term) (ht : t ∈ L) : ∃ b : Ix (I n n),
      b.val = t.field ∧ velocityOrder b.val < velocityOrder a.val := by
    have ho := lowerTerms_order_lt w ⟨0, [], []⟩ ht
    have hLen : order a.val = w.length := hw ▸ phaseOrder_wordIndex w
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, hw,
      show velocityOrder (0 : PhaseMultiIndex 3 3) = 0 by simp [velocityOrder]] at ho
    exact ⟨⟨t.field, ho.1.le.trans (hLen ▸ a.property.1), ho.2.le.trans a.property.2⟩,
      rfl, ho.2⟩
  obtain ⟨B, hB, hLow⟩ := exists_lowerParticleFixedSum_le hK hℓ a L hL
  obtain ⟨C, hC, hTop⟩ := exists_particleFixedTerm_le hK hℓ a a ⟨a.val, [], []⟩ rfl
  let A₀ : ℝ := Fintype.card (Ix (I n n))
  have hR (u : FixedDissipation K n ℓ) : R u ≤ A₀ * ‖u‖ := by
    have h₁ (b : Ix (I n n)) : ‖u.coordinates.snd b‖ ≤ ‖u‖ :=
      (PiLp.norm_apply_le u.coordinates.snd b).trans (WithLp.norm_snd_le _ u.coordinates)
    calc
      _ ≤ ∑ _ : Ix (I n n), ‖u‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact h₁ b
        · exact norm_nonneg _
      _ = _ := by simp [A₀, nsmul_eq_mul]
  have hCoord (u : FixedDissipation K n ℓ) (b : Ix (I n n)) :
      ‖u.coordinates.snd b‖ ≤ ‖u‖ :=
    (PiLp.norm_apply_le u.coordinates.snd b).trans (WithLp.norm_snd_le _ u.coordinates)
  have hBound (f h : S) : ‖first.energyComponentCore hK a.val ℓ f h‖ ≤
      (C + B * A₀) * ‖F f‖ * ‖F h‖ := by
    rw [particleFixedComponent_eq_leibniz hK a.val ℓ w hw, sub_eq_add_neg, ← neg_add,
      norm_neg, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hTop f h).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hCoord (F f) a) hC) (hCoord (F h) a) (norm_nonneg _)
          (by positivity))
    · rw [mul_assoc B A₀]
      exact (hLow f h).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hR (F f)) hB) (hCoord (F h) a) (norm_nonneg _)
          (by positivity))
  have hDense := denseRange_fixedDissipationCore hK n ℓ
  obtain ⟨P, _, hP⟩ := exists_extend_phaseCoreBilinear F F hDense hDense
    (first.energyComponentCore hK a.val ℓ) (by positivity) hBound
  obtain ⟨A, hA, hDiag⟩ := exists_phaseParticleDiagonal hK ℓ hℓ
  refine ⟨A, B, hA, hB, P, hP, ?_⟩
  have hCont (b : Ix (I n n)) : Continuous
      (fun u : FixedDissipation K n ℓ => u.coordinates.snd b) :=
    (PiLp.continuous_apply 2 _ b).comp ((WithLp.continuous_snd 2 _ _).comp
      PhaseDissipationSpace.coordinatesIsometry.continuous)
  have hRcont : Continuous R := by
    refine continuous_finsetSum _ fun b _ => ?_
    by_cases hb : velocityOrder b.val < velocityOrder a.val
    · simpa only [if_pos hb] using (hCont b).norm
    · simpa only [if_neg hb] using (continuous_const (y := (0 : ℝ)))
  have hClosed : IsClosed {u : FixedDissipation K n ℓ |
      (1 / 20 : ℝ) * ‖u.coordinates.snd a‖ ^ 2 - A * ‖u.toEnergy‖ ^ 2 -
        B * R u * ‖u.coordinates.snd a‖ ≤ P u u} :=
    isClosed_le ((((hCont a).norm.pow 2).const_mul _).sub
      ((PhaseDissipationSpace.toEnergy.continuous.norm.pow 2).const_mul A) |>.sub
        ((hRcont.const_mul B).mul (hCont a).norm)) (P.continuous.clm_apply continuous_id)
  intro u
  refine hDense.induction_on (p := fun u : FixedDissipation K n ℓ =>
    (1 / 20 : ℝ) * ‖u.coordinates.snd a‖ ^ 2 - A * ‖u.toEnergy‖ ^ 2 -
      B * R u * ‖u.coordinates.snd a‖ ≤ P u u) u hClosed fun f => ?_
  rw [hP, particleFixedComponent_eq_leibniz hK a.val ℓ w hw]
  have hMain := hDiag (contDiff_smoothPhaseDerivatives f.property.1 a.val)
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 a.val)
  have hCoordEq := fixedDissipationCore_component_eq hK (ℓ := ℓ) f a
  rw [← hCoordEq, ENNReal.toReal_pow, toReal_enorm] at hMain
  have hEnergy : (eLpNorm (phaseBracketMul ℓ (smoothPhaseDerivatives f a.val)) 2 volume).toReal ≤
      ‖(F f).toEnergy‖ := by
    rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
    simpa only [toReal_enorm] using ENNReal.toReal_mono enorm_ne_top
      (weightedDerivative_eLpNorm_le le_rfl f a)
  have hEnergy' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hEnergy 2) hA
  have hErr := (le_abs_self _).trans (hLow f f)
  linarith only [hMain, hEnergy', hErr]
end KineticTheory.Boltzmann.AMUXY.AA

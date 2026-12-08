import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.MixedLinearized
/-! # Continuity of the differentiated linearized pairings -/
open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff FixedCollisionInput
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "Ix" => PhaseDerivativeIndex
local notation "I" => derivativeOrders
local notation "G" => fixedDissipationCore
local notation "D" => smoothPhaseDerivatives
local notation "size" => fun a : PhaseMultiIndex 3 3 => ∑ i, a i
private theorem exists_fixedParticleTerm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ r : ℝ} (hr : 0 ≤ r) (hrℓ : r ≤ ℓ)
    (t : Term) (b : Ix (I n n)) (hb : b.val = t.field) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : X, ‖first.pairing K t.fixed t.background
      (D f t.field) (phaseBracketMul r h)‖ ≤ C * ‖G hK n ℓ f‖ * ‖hK.smoothGraphLinear 0 0 0 h‖ := by
  obtain ⟨A, hA, hPair⟩ := hK.exists_phaseParticlePairing_le r hr t.fixed t.background
  obtain ⟨B, hB, hWeight⟩ := hK.exists_sliceDissipation_mul_nonposWeight_le (r - ℓ)
    (sub_nonpos.mpr hrℓ)
  let b₀ := B ^ (1 / 2 : ℝ)
  have hb₀ : b₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  refine ⟨(A * b₀).toReal, ENNReal.toReal_nonneg, fun f h => ?_⟩
  let F := D f t.field
  let L := G hK n ℓ f
  let H := hK.smoothGraphLinear 0 0 0 h
  have hF := contDiff_smoothPhaseDerivatives f.property.1 t.field
  have hT := hPair hF h.property.1
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 t.field) h.property.2
  have hMul : phaseBracketMul (r - ℓ) (phaseBracketMul ℓ F) = phaseBracketMul r F := by
    funext z
    change bracket z.2 ^ (r - ℓ) * (bracket z.2 ^ ℓ * F z) = bracket z.2 ^ r * F z
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), sub_add_cancel]
  have hF' := hWeight (contDiff_phaseBracketMul ℓ hF).continuous.measurable
  change sliceDissipation K (phaseBracketMul (r - ℓ) (phaseBracketMul ℓ F)) ≤
    B * sliceDissipation K (phaseBracketMul ℓ F) at hF'
  rw [hMul, show F = D f b.val from congrArg (D f) hb.symm,
    ← fixedDissipationCore_component_eq hK (ℓ := ℓ) f b] at hF'
  rw [hb] at hF'
  have hPow (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hQ := ENNReal.rpow_le_rpow hF' (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hPow] at hQ
  have hH := plainCollisionGraph_norm_eq H h.property.1.continuous.measurable
    (hK.smoothGraphLinear_spec 0 0 0 h).1
  rw [← hH] at hT
  have hBound := hT.trans (mul_le_mul' (mul_le_mul' le_rfl hQ) le_rfl)
  rw [← mul_assoc A] at hBound
  have hReal : ‖first.pairing K t.fixed t.background F (phaseBracketMul r h)‖ ≤
      (A * b₀).toReal * ‖L.coordinates.snd b‖ * ‖H.coordinates.snd‖ := by
    simpa only [ENNReal.toReal_mul, toReal_enorm] using
      ENNReal.toReal_mono (by finiteness) hBound
  have hL : ‖L.coordinates.snd b‖ ≤ ‖L‖ :=
    (PiLp.norm_apply_le _ b).trans (WithLp.norm_snd_le _ _)
  exact hReal.trans (mul_le_mul (mul_le_mul_of_nonneg_left hL ENNReal.toReal_nonneg)
    (WithLp.norm_snd_le _ _) (norm_nonneg _) (by positivity))
private theorem exists_fixedParticleDerivativeCore_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ r : ℝ} (hr : 0 ≤ r) (hrℓ : r ≤ ℓ)
    (a : Ix (I n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : X, ‖first.derivativeComponentCore hK a.val r f h‖ ≤
      C * ‖G hK n ℓ f‖ * ‖hK.smoothGraphLinear 0 0 0 h‖ := by
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a.val
  have hLen : size a.val = l.length := hl ▸ phaseOrder_wordIndex l
  let t : Term := ⟨0, [], []⟩
  let L := terms l t
  have hIndex (q : Term) (hq : q ∈ L) : q.field ∈ (I n n).indices := by
    rw [show L = {t with field := t.field + phaseWordIndex l} :: lowerTerms l t from
      terms_eq_cons_lowerTerms l t, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simpa only [t, zero_add, hl] using a.property
    have he := lowerTerms_order_lt l t hq
    simp only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, hl,
      show velocityOrder (0 : PhaseMultiIndex 3 3) = 0 by simp [velocityOrder]] at he
    exact ⟨he.1.le.trans (hLen ▸ a.property.1), he.2.le.trans a.property.2⟩
  choose C hC hBound using fun j : Fin L.length => exists_fixedParticleTerm_le hK hr hrℓ
    (L.get j) (⟨(L.get j).field, hIndex _ (List.get_mem _ _)⟩ : Ix (I n n)) rfl
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), fun f h => ?_⟩
  let H := smoothCollisionCoreWeight r h
  have he := leibnizPairing_eq_tested hK .first l t f.property.1 H.property.1
    f.property.2 H.property.2
  rw [← hLen, hl] at he
  simp only [t, smoothPhaseDerivatives_zero] at he
  rw [derivativeComponentCore_apply, norm_neg]
  change ‖(-1 : ℝ) ^ size a.val * first.pairing K [] [] f (D H a.val)‖ ≤ _
  rw [← he]
  change ‖(L.map fun q => first.pairing K q.fixed q.background (D f q.field) H).sum‖ ≤ _
  have hSum := Fin.sum_univ_fun_getElem (l := L)
    (f := fun q => first.pairing K q.fixed q.background (D f q.field) H)
  rw [← hSum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hBound j f h)).trans_eq
    (by simp only [Finset.sum_mul]))
private theorem exists_fixedMixedDerivativeCore_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ r : ℝ} (hℓ : 0 ≤ ℓ)
    (a : Ix (I n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : X, ‖second.derivativeComponentCore hK a.val r f h‖ ≤
      C * ‖G hK n ℓ f‖ * ‖hK.smoothGraphLinear 0 0 0 h‖ := by
  obtain ⟨C, hC, hPair⟩ := hK.exists_weightedMixedDerivativePairing_le r a.val
  obtain ⟨A, hA, hGaussian⟩ := exists_fixedEnergy_gaussian_le (n := n) hℓ
  refine ⟨(C * A).toReal, ENNReal.toReal_nonneg, fun f h => ?_⟩
  let F := G hK n ℓ f
  let H := hK.smoothGraphLinear 0 0 0 h
  have hL₂ : eLpNorm (h : Phase → ℝ) 2 volume = ‖(plainFieldL2 K H)‖ₑ := by
    rw [Lp.enorm_def]
    apply (eLpNorm_congr_ae ?_).symm
    rw [plainFieldL2_representative]
    exact (hK.smoothGraphLinear_spec 0 0 0 h).1
  have hPair' := hPair f.property.1 h.property.1 f.property.2 h.property.2
  have hF := (phaseIntegerNorm_mono a.property.1 _).trans (hGaussian f)
  have hH := eLpNorm_gaussianPhaseMul_le (show Phase → ℝ from h)
  rw [hL₂] at hH
  have hBound := hPair'.trans (mul_le_mul' (mul_le_mul' le_rfl hF) hH)
  rw [← mul_assoc C A, ← hK.smoothDissipationLinear_toEnergy] at hBound
  have he := ENNReal.toReal_mono (by finiteness) hBound
  rw [derivativeComponentCore_apply, norm_neg, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  have hReal : ‖second.pairing K [] [] f (D (phaseBracketMul r h) a.val)‖ ≤
      (C * A).toReal * ‖F.toEnergy‖ * ‖plainFieldL2 K H‖ := by
    simpa only [ENNReal.toReal_mul, toReal_enorm, FixedCollisionInput.pairing,
      FixedCollisionInput.left, FixedCollisionInput.right, phaseBackgroundPairing,
      phaseMixedBackgroundPairing, velocityOnly] using he
  refine hReal.trans (mul_le_mul (mul_le_mul_of_nonneg_left F.norm_toEnergy_le
    ENNReal.toReal_nonneg) ?_ (norm_nonneg _) (by positivity))
  exact (PiLp.norm_apply_le H.toEnergy.components plainZeroIndex).trans H.norm_toEnergy_le
/-- Both linearized terms with an independent order-zero test extend to the fixed-weight graph. -/
theorem exists_fixedLinearizedDerivativeForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ r : ℝ} (hr : 0 ≤ r) (hrℓ : r ≤ ℓ)
    (a : Ix (I n n)) (side : FixedCollisionInput) :
    ∃ F : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ, ∀ f h : X,
      F (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
        side.derivativeComponentCore hK a.val r f h := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : X, ‖side.derivativeComponentCore hK a.val r f h‖ ≤
      C * ‖G hK n ℓ f‖ * ‖hK.smoothGraphLinear 0 0 0 h‖ := by
    cases side
    · exact exists_fixedParticleDerivativeCore_le hK hr hrℓ a
    · exact exists_fixedMixedDerivativeCore_le hK (hr.trans hrℓ) a
  obtain ⟨C, hC, hB⟩ := h
  obtain ⟨F, _, hF⟩ := exists_extend_phaseCoreBilinear (G hK n ℓ) (hK.smoothGraphLinear 0 0 0)
    (denseRange_fixedDissipationCore hK n ℓ) (denseRange_plainCollisionCore hK) _ hC hB
  exact ⟨F, hF⟩
/-- The physical collision pairing with one Maxwellian input. -/
def linearizedPhysicalSlot (K : CollisionKernel 3) (side : FixedCollisionInput)
    (f ψ : Phase → ℝ) : ℝ :=
  let q (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
  match side with
  | .first => physicalPhaseCollision K q f ψ
  | .second => physicalPhaseCollision K f q ψ
/-- The independent differentiated linearized test uses the same Maxwellian slots as the physical
weak equation. Continuity lets us check this on the smooth core. -/
theorem fixedLinearizedDerivative_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {n : ℕ} {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) (side : FixedCollisionInput)
    (B : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ f h : X, B (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      side.derivativeComponentCore hK a.val r f h)
    (u : W K n ℓ) (φ : X) {f : Phase → ℝ} (hf : Measurable f)
    (hu : u.toEnergy.representative =ᵐ[volume] f) :
    let ψ := weightedDerivativePhysicalCore a r φ
    B u (hK.smoothGraphLinear 0 0 0 φ) = -((-1 : ℝ) ^ size a.val) *
      linearizedPhysicalSlot K side f ψ := by
  intro ψ
  let R := fixedToPlain (n := n) hK hℓ
  let Ψ := hK.smoothGraphLinear 0 0 0 ψ
  let T := ((spatialFixedInputCLM hK hγ side).flip Ψ).comp R
  let c := (-1 : ℝ) ^ size a.val
  have hT (u : W K n ℓ) {f : Phase → ℝ} (hf : Measurable f)
      (hu : u.toEnergy.representative =ᵐ[volume] f) :
      T u = -linearizedPhysicalSlot K side f ψ := by
    change spatialFixedInputCLM hK hγ side (R u) Ψ = _
    rw [spatialFixedInputCLM_apply]
    have he := spatialFixedInputForm_eq_physical hK hγ side (R u) Ψ hf
      ψ.property.1.continuous.measurable ((fixedToPlain_representative hK hℓ u).trans hu)
      (hK.smoothGraphLinear_spec 0 0 0 ψ).1
    cases side <;> exact he
  have hCore (g : X) : B (G hK n ℓ g) (hK.smoothGraphLinear 0 0 0 φ) =
      c * T (G hK n ℓ g) := by
    rw [hB, derivativeComponentCore_apply, hT _ g.property.1.continuous.measurable
      (by rw [hK.smoothDissipationLinear_toEnergy]; exact (smoothEnergyLinear_spec _ _ g).1)]
    have he : linearizedPhysicalSlot K side g ψ = side.pairing K [] [] g ψ := by
      cases side
      · exact hK.physicalFixedPairing_eq_core .first g ψ
      · exact hK.physicalFixedPairing_eq_core .second g ψ
    rw [he, mul_neg]
    rfl
  have he := congrFun ((denseRange_fixedDissipationCore hK n ℓ).equalizer
    (B.flip (hK.smoothGraphLinear 0 0 0 φ)).continuous
    (T.continuous.const_mul c) (funext hCore)) u
  change B u (hK.smoothGraphLinear 0 0 0 φ) = c * T u at he
  rw [he, hT u hf hu, mul_neg, neg_mul]
end KineticTheory.Boltzmann.AMUXY.AA

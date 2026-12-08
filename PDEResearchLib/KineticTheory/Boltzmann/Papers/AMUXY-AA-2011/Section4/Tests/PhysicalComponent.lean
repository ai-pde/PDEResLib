import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentBalance
import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestSeparation
/-! # Differentiated equations directly from compact physical tests -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "I" => derivativeOrders
local notation "J" => plainFieldL2
private theorem exists_physicalTensor {T : ℝ} (hT : 0 < T) (ψ : X)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {τ : ℝ} (hτ : τ < T)
    (hEnd : ∀ t ≥ τ, η t = 0) :
    ∃ φ : PhysicalPhaseTest T, (∀ t ≥ 0, ∀ z, φ.toFun (t, z) = η t * ψ.val z) ∧
      ∀ t ∈ Icc 0 T, ∀ z,
      φ.freeDerivative t z = deriv η t * ψ.val z + η t * (phaseTransportCore ψ).val z := by
  let χ : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by linarith, by linarith⟩
  let ρ (t : ℝ) := χ t * η t
  have hρ : ContDiff ℝ ∞ ρ := χ.contDiff.mul hη
  let f (z : ℝ × Phase) := ρ z.1 * ψ.val z.2
  have hf : ContDiff ℝ ∞ f := (hρ.comp contDiff_fst).mul (ψ.property.1.comp contDiff_snd)
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (χ.hasCompactSupport.isCompact.prod ψ.property.2.isCompact)
      fun z hz => ?_
    rcases not_and_or.1 (mt mem_prod.2 hz) with h | h
    · simp only [f, ρ, image_eq_zero_of_notMem_tsupport h, zero_mul]
    · simp only [f, image_eq_zero_of_notMem_tsupport h, mul_zero]
  let φ : PhysicalPhaseTest T := ⟨f, hf, hfc, τ, hτ, fun t ht z => by simp [f, ρ, hEnd t ht]⟩
  have hρ₁ (t : ℝ) (ht : t ∈ Icc 0 T) : ρ =ᶠ[𝓝 t] η := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (show t ∈ Metric.ball 0 χ.rIn by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by dsimp [χ]; linarith))] with s hs
    exact show χ s * η s = η s by rw [hs]; exact one_mul _
  refine ⟨φ, fun t ht z => ?_, fun t ht z => ?_⟩
  · change ρ t * ψ.val z = _
    rcases le_or_gt t T with h | h
    · rw [(hρ₁ t ⟨ht, h⟩).self_of_nhds]
    · simp only [ρ, hEnd t (hτ.trans h).le, mul_zero, zero_mul]
  · have hd₁ := ((hρ.differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := t)).comp (t, z) (ContinuousLinearMap.fst ℝ ℝ Phase).hasFDerivAt
    have hd₂ := ((ψ.property.1.differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := z)).comp (t, z) (ContinuousLinearMap.snd ℝ ℝ Phase).hasFDerivAt
    have hd := (hd₁.mul hd₂).fderiv
    change fderiv ℝ f (t, z) (1, 0) + ∑ i : Fin 3,
      z.2 i * fderiv ℝ f (t, z) (0, phaseDirection (.inl i)) = _
    have hD : fderiv ℝ ρ t 1 = deriv η t := (hρ₁ t ht).deriv_eq
    rw [show fderiv ℝ f (t, z) = _ from hd]
    simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_zero, mul_zero, add_zero, zero_add, hD, (hρ₁ t ht).self_of_nhds]
    rw [phaseTransportCore_apply, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by
        have h := fderiv_smoothPhaseDerivatives ψ.property.1 0 (.inl i) z
        rw [smoothPhaseDerivatives_zero, zero_add] at h
        rw [← h]
        ring
/-- The differentiated physical equation is valid on every smaller time interval. This uses only
the physical representative, the fixed graph, and the smooth-core identities of the forms. -/
theorem physicalSolution_componentTest {K : CollisionKernel 3} {s γ ℓ r T τ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (hτ : 0 < τ) (hτT : τ < T) (hr₀ : 0 ≤ r) (hr : r ≤ ℓ)
    (a : PhaseDerivativeIndex (I n n)) (B₁ B₂ : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (u₀ : FixedEnergy n ℓ) (u : ℝ → W K n ℓ) (g : ℝ → Phase → ℝ)
    (hsol : IsPhysicalWeakSolution K T u₀.representative g)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).toEnergy.representative =ᵐ[volume] g t)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 τ))) :
    let R := restrictFixedDissipation (n := n) hK hr
    let R₀ : FixedEnergy n ℓ →L[ℝ] FixedEnergy n r :=
      energyRestriction (fun _ ha => ha) (fun _ _ => hr)
    let F (t : ℝ) := Q (u t) (u t) - B₁ (u t) - B₂ (u t) -
      fixedTransportCommutator a (R (u t))
    let G := fixedDissipationCore hK n ℓ
    let j := hK.smoothGraphLinear 0 0 0
    ∀ (_h₁ : ∀ f h : X, B₁ (G f) (j h) =
      FixedCollisionInput.first.derivativeComponentCore hK a.val r f h)
      (_h₂ : ∀ f h : X, B₂ (G f) (j h) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val r f h)
      (_hQ : ∀ f g h : X, Q (G f) (G g) (j h) = fixedDerivativeCollisionCore hK a r f g h)
      (_hF : MemLp F 2 (volume.restrict (Ioo 0 τ)))
      (φ : X) (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η) (_hEnd : ∀ t ≥ τ, η t = 0),
      let y (t : ℝ) := (R (u t)).toEnergy.components a;
      -(∫ t in Ioo 0 τ, ⟪y t, J K (j φ)⟫ * deriv η t) =
        η 0 * ⟪(R₀ u₀).components a, J K (j φ)⟫ + ∫ t in Ioo 0 τ,
          (F t (j φ) + ⟪y t, J K (j (phaseTransportCore φ))⟫) * η t := by
  intro R R₀ F G j h₁ h₂ hQ hF φ η hη hEnd y
  let ψ := weightedDerivativePhysicalCore a r φ
  let σ := (-1 : ℝ) ^ (∑ i, a.val i)
  obtain ⟨p, hp, hd⟩ := exists_physicalTensor (hτ.trans hτT) ψ hη hτT hEnd
  obtain ⟨_, hg, hEq⟩ := hsol
  have hgM (t : ℝ) : Measurable (g t) := hg.comp (measurable_const.prodMk measurable_id)
  obtain ⟨_, _, _, he⟩ := hEq p
  let A (t : ℝ) := ⟪y t, J K (j φ)⟫
  let B (t : ℝ) := F t (j φ) + ⟪y t, J K (j (phaseTransportCore φ))⟫
  let C (t : ℝ) := -(∫ z, g t z * p.freeDerivative t z) +
    physicalLinearizedPairing K (g t) (fun z => p.toFun (t, z)) -
      physicalPhaseCollision K (g t) (g t) (fun z => p.toFun (t, z))
  have hC : ∀ᵐ t ∂volume.restrict (Ioo 0 T), σ * C t =
      -(A t * deriv η t) - B t * η t := by
    filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo] with t ht htI
    let φt := η t • φ
    have hpφ : (fun z => p.toFun (t, z)) =
        (weightedDerivativePhysicalCore a r φt : Phase → ℝ) := by
      rw [map_smul]
      exact funext (hp t htI.1.le)
    have hb (side : FixedCollisionInput) := fixedLinearizedDerivative_eq_physical hK hγ
      (hr₀.trans hr) a side
      (match side with | .first => B₁ | .second => B₂)
      (by cases side <;> assumption) (u t) φt (hgM t) ht
    have hq := fixedDerivativeCollision_eq_physical hK hγ (hr₀.trans hr) a Q hQ
      (u t) (u t) φt (hgM t) (hgM t) ht ht
    have hrep' : (R (u t)).toEnergy.representative =ᵐ[volume] g t :=
      (dissipationRestriction_representative hK (fun _ ha => ha) (fun _ _ => hr) (u t)).trans ht
    have hLg : MemLp (g t) 2 volume := by
      have h := (Lp.memLp (((fixedToPlain hK (hr₀.trans hr) (u t)).toEnergy).components
        plainZeroIndex))
      rw [plainCollisionGraph_component_eq] at h
      exact h.ae_eq ((fixedToPlain_representative hK (hr₀.trans hr) (u t)).trans ht)
    have hfree : σ * (∫ z, g t z * p.freeDerivative t z) =
        A t * deriv η t +
          (⟪y t, J K (j (phaseTransportCore φ))⟫ -
            fixedTransportCommutator a (R (u t)) (j φ)) * η t := by
      simp_rw [hd t (Ioo_subset_Icc_self htI), mul_add, mul_left_comm (g t _)]
      have hi (q : X) : Integrable (fun z => g t z * q.val z) volume :=
        hLg.integrable_mul ((compactCoreSchwartz q).memLp 2 volume)
      rw [integral_add ((hi ψ).const_mul _) ((hi (phaseTransportCore ψ)).const_mul _),
        integral_const_mul, integral_const_mul]
      have h₁' := fixedComponentPairing_eq hr₀ (R (u t)).toEnergy a φ
      have h₂' := fixedComponentTransport_eq hK hr₀ a (R (u t)) φ
      rw [← plainFieldL2_smoothGraphLinear_zero hK φ] at h₁'
      have he (q : X) : (∫ z, g t z * q.val z) =
          ∫ z, (R (u t)).toEnergy.representative z * q.val z :=
        integral_congr_ae (hrep'.symm.mul EventuallyEq.rfl)
      rw [he ψ, he (phaseTransportCore ψ)]
      dsimp only [A, y, ψ, j, σ] at h₁' h₂' ⊢
      linear_combination deriv η t * (-h₁') + η t * h₂'
    simp only [C, hpφ, physicalLinearizedPairing, mul_sub, mul_add, mul_neg, hfree]
    dsimp only [linearizedPhysicalSlot, φt, j, σ] at hb hq
    simp only [map_smul, smul_eq_mul] at hb hq
    have e₁ := hb .first
    have e₂ := hb .second
    dsimp only at e₁ e₂
    simp only [B, F, sub_apply, σ, j, φt, map_smul]
    linear_combination hq - e₁ - e₂
  have hρ₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ Ioo 0 τ → C t = 0 := by
    filter_upwards [hC, ae_restrict_mem measurableSet_Ioo,
      (volume : Measure ℝ).ae_ne τ |> ae_restrict_of_ae] with t ht htI hne ht₀
    have htτ : τ < t := lt_of_le_of_ne (le_of_not_gt (fun h => ht₀ ⟨htI.1,h⟩)) (Ne.symm hne)
    have hde : deriv η t = 0 := (Filter.EventuallyEq.deriv_eq
      (show η =ᶠ[𝓝 t] fun _ => (0 : ℝ) from
        Filter.mem_of_superset (Ioi_mem_nhds htτ) fun s hs => hEnd s hs.le)).trans (deriv_const _ _)
    rw [hEnd t htτ.le, hde, mul_zero, mul_zero, neg_zero, sub_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (by norm_num))
  have hC' : (∫ t in Ioo 0 τ, C t) = ∫ t in Ioo 0 T, C t :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (Ioo_subset_Ioo_right hτT.le) ((ae_imp_of_ae_restrict hρ₀).mono
        fun t ht h => ht h.1 h.2)).symm
  have e := congrArg (σ * ·) (hC'.trans he)
  rw [← integral_const_mul, integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτT.le) hC)] at e
  have hInit : η 0 * ⟪(R₀ u₀).components a, J K (j φ)⟫ =
      σ * ∫ z, u₀.representative z * p.toFun (0, z) := by
    rw [plainFieldL2_smoothGraphLinear_zero, fixedComponentPairing_eq hr₀]
    simp_rw [hp 0 le_rfl, mul_left_comm (u₀.representative _), integral_const_mul]
    have he : (∫ z, (R₀ u₀).representative z * ψ.val z) =
        ∫ z, u₀.representative z * ψ.val z :=
      integral_congr_ae ((energyRestriction_representative (fun _ ha => ha)
        (fun _ _ => hr) u₀).mul EventuallyEq.rfl)
    change η 0 * (σ * ∫ z, (R₀ u₀).representative z * ψ.val z) = _
    rw [he]
    ring
  let Y := (phaseComponentCLM a).comp (PhaseDissipationSpace.toEnergy.comp R)
  have hA : MemLp A 2 (volume.restrict (Ioo 0 τ)) :=
    ((innerSL ℝ).flip (J K (j φ))).comp_memLp' (Y.comp_memLp' hu)
  have hB : MemLp B 2 (volume.restrict (Ioo 0 τ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (j φ)).comp_memLp' hF).add
      (((innerSL ℝ).flip (J K (j (phaseTransportCore φ)))).comp_memLp' (Y.comp_memLp' hu))
  have hm (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo 0 τ))) {v : ℝ → ℝ}
      (hv : Continuous v) : IntegrableOn (fun t => f t * v t) (Ioo 0 τ) :=
    IntegrableOn.mul_continuousOn_of_subset (hf.integrable one_le_two) hv.continuousOn
      measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  change (∫ t in Ioo 0 τ, (-(fun t => A t * deriv η t)) t - B t * η t) =
    σ * ∫ z, u₀.representative z * p.toFun (0, z) at e
  rw [integral_sub (hm _ hA (contDiff_one_iff_deriv.mp (hη.of_le (by simp))).2).neg
    (hm _ hB hη.continuous)] at e
  simp only [Pi.neg_apply, integral_neg, ← hInit] at e
  dsimp only [A, B] at e
  linarith only [e]
end KineticTheory.Boltzmann.AMUXY.AA

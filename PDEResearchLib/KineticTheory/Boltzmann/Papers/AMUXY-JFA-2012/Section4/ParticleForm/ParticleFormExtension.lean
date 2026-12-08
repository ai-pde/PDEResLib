import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.WeightedParticleDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.PhaseBilinearExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph

/-!
# Continuous weighted forms for the first linearized operator

The local existence argument of Section 5.1 (p. 985) tests the linear equation (5.1) with
`W^{2ℓ−2|β|} ∂^α_β g` and needs the differentiated first linearized form
`(W^{ℓ−|β|} ∂^α_β L₁ g, W^{ℓ−|β|} ∂^α_β h)` as a continuous bilinear form on the weighted
dissipation space `B^N_ℓ ∩ H^N_ℓ`, together with its coercivity (Proposition 4.8 and (5.2)). This
file builds that extension from the smooth phase core.

## Main results

* `FixedCollisionInput.energyComponentCore`: the linearized pairing in one weighted energy
  coordinate on the Schwartz core.
* `IsPowerLawNonCutoff.exists_particleEnergyComponentForm`: the phase extension of one
  differentiated particle form, with its coercivity.
* `IsPowerLawNonCutoff.exists_particleEnergyForm`: the full first-linearized form is a Gårding form
  on the weighted graph, as required by the linear evolution framework.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

open FixedCollisionInput
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex

/-- The linearized pairing tested in one weighted energy coordinate. -/
def FixedCollisionInput.energyComponentCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (a : PhaseMultiIndex 3 3) (p : ℝ) :
    S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  (-(-1 : ℝ) ^ (∑ i, a i)) • (side.pairingCore hK [] []).compl₂
    ((smoothCollisionCoreDerivative a).comp
      ((smoothCollisionCoreWeight (2 * p)).comp (smoothCollisionCoreDerivative a)))

@[simp] theorem FixedCollisionInput.energyComponentCore_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (a : PhaseMultiIndex 3 3) (p : ℝ)
    (f h : S) :
    side.energyComponentCore hK a p f h =
      -((-1 : ℝ) ^ (∑ i, a i) * side.pairing K [] [] f
        (smoothPhaseDerivatives (phaseBracketMul (2 * p) (smoothPhaseDerivatives h a)) a)) := by
  change -(-1 : ℝ) ^ (∑ i, a i) * _ = _
  rw [neg_mul]
  rfl

/-- Applying the same velocity weight twice gives its doubled power. -/
theorem phaseBracketMul_twice (p : ℝ) (f : Phase → ℝ) :
    phaseBracketMul p (phaseBracketMul p f) = phaseBracketMul (2 * p) f := by
  funext z
  simp only [phaseBracketMul]
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos z.2), two_mul]

/-- One Leibniz term of the weighted particle form is bounded by the product of the graph collision
norms of `f` and `h`, provided the weight exponent `p` is below the weights of both the tested
coordinate and the term's field coordinate. -/
private theorem exists_particleCoreTerm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ p : ℝ} (q : Term) (a : Ix (derivativeOrders n n))
    (b : Ix (derivativeOrders n n)) (hb : b.val = q.field) (hp : 0 ≤ p)
    (hpa : p ≤ ρ * polynomialWeightExponent ℓ a.val)
    (hpb : p ≤ ρ * polynomialWeightExponent ℓ b.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖FixedCollisionInput.first.pairing K q.fixed q.background (smoothPhaseDerivatives f q.field)
        (phaseBracketMul (2 * p) (smoothPhaseDerivatives h a.val))‖ ≤
        C * phaseCollisionNorm (hK.smoothGraphLinear n ρ ℓ f) *
          phaseCollisionNorm (hK.smoothGraphLinear n ρ ℓ h) := by
  obtain ⟨C, hC, hT⟩ := hK.exists_phaseParticlePairing_le p hp q.fixed q.background
  obtain ⟨A, hA, hA'⟩ := hK.exists_smoothWeightedDissipation_le b hpb
  obtain ⟨B, hB, hB'⟩ := hK.exists_smoothWeightedDissipation_le a hpa
  let R := A ^ (1 / 2 : ℝ)
  let T := B ^ (1 / 2 : ℝ)
  refine ⟨C.toReal * R.toReal * T.toReal, by positivity, fun f h => ?_⟩
  let u := hK.smoothGraphLinear n ρ ℓ f
  let v := hK.smoothGraphLinear n ρ ℓ h
  let F := smoothPhaseDerivatives f q.field
  let H := phaseBracketMul p (smoothPhaseDerivatives h a.val)
  have hF := contDiff_smoothPhaseDerivatives f.property.1 q.field
  have hH := contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives h.property.1 a.val)
  have hFc := hasCompactSupport_smoothPhaseDerivatives f.property.2 q.field
  have hHc := hasCompactSupport_phaseBracketMul p
    (hasCompactSupport_smoothPhaseDerivatives h.property.2 a.val)
  have h₁ := ENNReal.rpow_le_rpow (hA' u f.property.1
    ((hK.smoothGraphLinear_spec n ρ ℓ f).2 b p)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have h₂ := ENNReal.rpow_le_rpow (hB' v h.property.1
    ((hK.smoothGraphLinear_spec n ρ ℓ h).2 a p)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), phaseDissipation_root_eq_coordinates, hb] at h₁
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), phaseDissipation_root_eq_coordinates] at h₂
  have ht := (hT hF hH hFc hHc).trans
    ((mul_le_mul' (mul_le_mul' le_rfl h₁) h₂).trans_eq
      (show C * (R * ‖u.coordinates.snd‖ₑ) * (T * ‖v.coordinates.snd‖ₑ) =
        C * R * T * ‖u.coordinates.snd‖ₑ * ‖v.coordinates.snd‖ₑ by ac_rfl))
  change ‖FixedCollisionInput.first.pairing K q.fixed q.background F
    (phaseBracketMul p (phaseBracketMul p (smoothPhaseDerivatives h a.val)))‖ₑ ≤ _ at ht
  rw [phaseBracketMul_twice] at ht
  have hfin : C * R * T * ‖u.coordinates.snd‖ₑ * ‖v.coordinates.snd‖ₑ ≠ ⊤ := by
    unfold R T
    finiteness
  simpa only [ENNReal.toReal_mul, toReal_enorm, phaseCollisionNorm] using ENNReal.toReal_mono hfin
    ht

/-- Summed version of `exists_particleCoreTerm_le` over a list of Leibniz terms whose field
coordinates stay in the index set. -/
private theorem exists_particleCoreSum_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (a : Ix (derivativeOrders n n)) (hp : 0 ≤ p)
    (hpa : p ≤ ρ * polynomialWeightExponent ℓ a.val) (L : List Term)
    (hL : ∀ q ∈ L, q.field ∈ (derivativeOrders n n).indices ∧
      p ≤ ρ * polynomialWeightExponent ℓ q.field) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖(L.map fun q => FixedCollisionInput.first.pairing K q.fixed q.background
        (smoothPhaseDerivatives f q.field)
        (phaseBracketMul (2 * p) (smoothPhaseDerivatives h a.val))).sum‖ ≤
        C * phaseCollisionNorm (hK.smoothGraphLinear n ρ ℓ f) *
          phaseCollisionNorm (hK.smoothGraphLinear n ρ ℓ h) := by
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons q L ih =>
    obtain ⟨A, hA, hA'⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨hIndex, hWeight⟩ := hL q List.mem_cons_self
    obtain ⟨B, hB, hB'⟩ := exists_particleCoreTerm_le hK q a ⟨q.field, hIndex⟩ rfl hp hpa hWeight
    refine ⟨B + A, add_nonneg hB hA, fun f h => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans ((add_le_add (hB' f h) (hA' f h)).trans_eq (by rw [add_mul,
      add_mul]))

/-- The particle form in one energy coordinate `a` is bounded by the product of the graph collision
norms. With `ℓ ≥ N`, every Leibniz term has a weight exponent at least that of `a`. -/
private theorem exists_particleEnergyComponentCore_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖FixedCollisionInput.first.energyComponentCore hK a.val (ρ * polynomialWeightExponent ℓ a.val)
        f h‖ ≤ C * phaseCollisionNorm (hK.smoothGraphLinear n ρ ℓ f) *
          phaseCollisionNorm (hK.smoothGraphLinear n ρ ℓ h) := by
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  have hLen : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  let p := ρ * polynomialWeightExponent ℓ a.val
  let t : Term := ⟨0, [], []⟩
  let L := terms w t
  have hp : 0 ≤ p := by
    have h : (velocityOrder a.val : ℝ) ≤ n := by exact_mod_cast a.property.2
    exact mul_nonneg hρ (sub_nonneg.mpr (h.trans hℓ))
  have hTest (q : Term) (hq : q ∈ L) :
      q.field ∈ (derivativeOrders n n).indices ∧
        p ≤ ρ * polynomialWeightExponent ℓ q.field := by
    rw [show L = {t with field := t.field + phaseWordIndex w} :: lowerTerms w t from
      terms_eq_cons_lowerTerms w t, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simpa only [t, zero_add, hw] using
        (show a.val ∈ (derivativeOrders n n).indices ∧ p ≤ p from ⟨a.property, le_rfl⟩)
    · have h := lowerTerms_order_lt w t hq
      simp only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, hw,
        show velocityOrder (0 : PhaseMultiIndex 3 3) = 0 by simp [velocityOrder]] at h
      have hV : (velocityOrder q.field : ℝ) ≤ velocityOrder a.val := by exact_mod_cast h.2.le
      exact ⟨⟨h.1.le.trans (hLen ▸ a.property.1), h.2.le.trans a.property.2⟩,
        mul_le_mul_of_nonneg_left (sub_le_sub_left hV ℓ) hρ⟩
  obtain ⟨C, hC, hB⟩ := exists_particleCoreSum_le hK a hp le_rfl L hTest
  refine ⟨C, hC, fun f h => ?_⟩
  let H := (smoothCollisionCoreWeight (2 * p)) (smoothCollisionCoreDerivative a.val h)
  have hT := FixedCollisionInput.leibnizPairing_eq_tested hK .first w t f.property.1 H.property.1
    f.property.2 H.property.2
  rw [← hLen, hw] at hT
  simp only [t, smoothPhaseDerivatives_zero] at hT
  rw [FixedCollisionInput.energyComponentCore_apply, norm_neg]
  exact (le_of_eq (congrArg norm hT.symm)).trans (hB f h)

/-- The dissipation coordinate `a` of a smooth graph element is the integrated non-isotropic norm
`‖W^{ℓ−|β|} ∂^α_β f‖²_{X⁰}` of the corresponding weighted derivative. -/
private theorem smoothGraph_dissipation_component {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (ρ ℓ : ℝ) (a : Ix (derivativeOrders n n)) (f : S) :
    let u := hK.smoothGraphLinear n ρ ℓ f
    ‖u.coordinates.snd a‖ ^ 2 =
      (sliceDissipation K (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
        (smoothPhaseDerivatives f a.val))).toReal := by
  intro u
  let p := ρ * polynomialWeightExponent ℓ a.val
  let F := phaseBracketMul p (smoothPhaseDerivatives f a.val)
  let v := u.plainComponent a
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  have he := (hK.smoothGraphLinear_spec n ρ ℓ f).2 a p
  rw [mixedWeightedComponent_eq_mul] at he
  have hC : (u.toEnergy.components a : Phase → ℝ) =ᵐ[volume] F := by
    simpa only [p, F, sub_self, Real.rpow_zero, one_mul] using he
  have he' : v.toEnergy.representative =ᵐ[volume] F := by
    rw [← plainCollisionGraph_component_eq v i]
    exact hC
  have h₁ := plainCollisionGraph_norm_eq v
    (contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives f.property.1
      a.val)).continuous.measurable he'
  have h₂ : ‖v.coordinates.snd‖ ^ 2 = ‖u.coordinates.snd a‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_eq_single i
      (fun j _ hj => False.elim (hj (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders
        j.property)))) (by simp)
  rw [← h₂, ← toReal_enorm, h₁, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [p]

/-- The phase extension of one differentiated particle form, including
its coercivity with the same weighted derivative on both sides. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_particleEnergyComponentForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u, (1 / 20 : ℝ) * ‖u.coordinates.snd a‖ ^ 2 - C * ‖u.toEnergy‖ ^ 2 ≤ F u u) ∧
      ∀ f h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ h) =
        FixedCollisionInput.first.energyComponentCore hK a.val
          (ρ * polynomialWeightExponent ℓ a.val) f h := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  let L := hK.smoothGraphLinear n ρ ℓ
  have hL := hK.denseRange_smoothGraphLinear hsoft n hρ ℓ
  obtain ⟨B, hB, hT⟩ := exists_particleEnergyComponentCore_le hK hρ hℓ a
  have hBound (f h : S) :
      ‖FixedCollisionInput.first.energyComponentCore hK a.val p f h‖ ≤ B * ‖L f‖ * ‖L h‖ := by
    have hb (u : MixedDerivativeGraph K n ρ ℓ) : phaseCollisionNorm u ≤ ‖u‖ :=
      WithLp.norm_snd_le _ u.coordinates
    exact (hT f h).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hb (L f)) hB) (hb (L h))
      (norm_nonneg _) (by positivity))
  obtain ⟨F, _, hF⟩ := exists_extend_phaseCoreBilinear L L hL hL
    (FixedCollisionInput.first.energyComponentCore hK a.val p) hB hBound
  obtain ⟨C, hC, hDiag⟩ := hK.exists_phaseParticleDerivative_coercive hsoft hρ hℓ a
  refine ⟨C, hC, F, ?_, hF⟩
  let X := MixedDerivativeGraph K n ρ ℓ
  have hClosed : IsClosed {u : X | (1 / 20 : ℝ) * ‖u.coordinates.snd a‖ ^ 2 -
      C * ‖u.toEnergy‖ ^ 2 ≤ F u u} := by
    have hD : Continuous (fun u : X => u.coordinates.snd a) :=
      (PiLp.continuous_apply 2 _ a).comp ((WithLp.continuous_snd 2 _ _).comp
        PhaseDissipationSpace.coordinatesIsometry.continuous)
    exact isClosed_le (((hD.norm.pow 2).const_mul _).sub
      ((PhaseDissipationSpace.toEnergy.continuous.norm.pow 2).const_mul C))
      (F.continuous.clm_apply continuous_id)
  intro u
  refine hL.induction_on (p := fun u => (1 / 20 : ℝ) * ‖u.coordinates.snd a‖ ^ 2 -
    C * ‖u.toEnergy‖ ^ 2 ≤ F u u) u hClosed fun f => ?_
  rw [hF f f, FixedCollisionInput.energyComponentCore_apply, smoothGraph_dissipation_component]
  have h := hDiag (L f) f.property.1 f.property.2 (hK.smoothGraphLinear_spec n ρ ℓ f).2
  dsimp only at h
  rw [phaseBracketMul_twice] at h
  exact h

/-- The full first-linearized form on the weighted graph,
`∑_{|α|+|β|≤N} (W^{ℓ−|β|} ∂^α_β L₁ g, W^{ℓ−|β|} ∂^α_β h)`, extends continuously from the smooth core
and is a Gårding form: `F(u, u) ≥ (1/20) ‖u‖²_{B^N_ℓ} − C ‖u‖²_{H^N_ℓ}`. This combines Proposition
4.8 with the commutator estimate (5.2) and gives the coercive part of (5.3). -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_particleEnergyForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u, (1 / 20 : ℝ) * phaseCollisionNorm u ^ 2 - C * ‖u.toEnergy‖ ^ 2 ≤ F u u) ∧
      ∀ f h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.first.energyComponentCore hK a.val
          (ρ * polynomialWeightExponent ℓ a.val) f h := by
  choose C hC F hDiag hF using fun a : Ix (derivativeOrders n n) =>
    hK.exists_particleEnergyComponentForm hsoft hρ hℓ a
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ => hC a), ∑ a, F a, ?_,
    fun f h => by simp only [sum_apply, hF]⟩
  intro u
  simp only [sum_apply]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hDiag a u)
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, phaseCollisionNorm,
    PiLp.norm_sq_eq_of_L2] using h

end KineticTheory.Boltzmann.AMUXY.JFA

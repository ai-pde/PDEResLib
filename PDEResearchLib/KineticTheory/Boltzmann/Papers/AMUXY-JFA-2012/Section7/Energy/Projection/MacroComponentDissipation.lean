import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroTensor
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroMomentBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph

/-! # Dissipation of positive spatial derivatives of the macroscopic field

For a component with at least one spatial derivative, `|α| ≥ 1`, the weighted macroscopic part
`⟨v⟩^{p(a)} ∂^α_β (P g)` has collision norm at most `C ‖∇ₓ A‖_{H^{N-1}}`, where `A` collects the
macroscopic coefficients. That quantity is part of the dissipation `D_N` of Section 6.1. The
collision norm of a tensor `c(x) ψ(v)` is `‖c‖_{L²} |||ψ|||`.

## Main results

* `phaseCollisionVector_tensor`, `phaseCollisionVector_sum`: collision increments of tensors and
  sums.
* `collisionRoot_gaussianExpansion_le`: the collision norm of a finite Gaussian expansion.
* `IsPowerLawNonCutoff.exists_macroComponentCollisionNorm_le_gradient`.
-/

open Filter MeasureTheory MultiIndex PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "D" => phaseCollisionNorm

/-! ### Collision norms of tensors -/

/-- The spatial coefficient factors out of both collision increments of a tensor `c(x) ψ(v)`. -/
theorem AMUXY.JFA.phaseCollisionVector_tensor (c ψ : V → ℝ) (y : PhaseCollision) :
    phaseCollisionVector (fun z => c z.1 * ψ z.2) y =
      c y.1 • phaseCollisionVector (fun z => ψ z.2) y := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [phaseCollisionVector] <;> ring

/-- The collision norm of a tensor is the product `‖c‖_{L²} |||ψ|||` of the two norms. -/
private theorem AMUXY.JFA.eLpNorm_collisionVector_tensor (K : CollisionKernel 3) {c ψ : V → ℝ}
    (hc : Measurable c) (hψ : Measurable ψ) :
    eLpNorm (phaseCollisionVector (fun z => c z.1 * ψ z.2)) 2 (phaseCollisionMeasure K) =
      eLpNorm c 2 volume * nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  let q (y : (V × V) × Metric.sphere (0 : V) 1) :=
    phaseCollisionVector (fun z => ψ z.2) (0, y)
  have hq : Measurable q :=
    (measurable_phaseCollisionVector (hψ.comp measurable_snd)).comp
      (measurable_const.prodMk measurable_id)
  have he : nonIsotropicEnergy K ψ = ∫⁻ y, ‖q y‖ₑ ^ (2 : ℕ) ∂K.collisionMeasure :=
    sliceEnergy_eq_lintegral_collisionVector K (hψ.comp measurable_snd) 0
  have hs : eLpNorm (phaseCollisionVector (fun z => c z.1 * ψ z.2)) 2
      (phaseCollisionMeasure K) ^ (2 : ℕ) =
      eLpNorm c 2 volume ^ (2 : ℕ) * nonIsotropicEnergy K ψ := by
    rw [eLpNorm_two_sq, eLpNorm_two_sq, he, phaseCollisionMeasure,
      ← lintegral_prod_mul (hc.enorm.pow_const _).aemeasurable
        (hq.enorm.pow_const _).aemeasurable]
    apply lintegral_congr
    intro y
    rw [phaseCollisionVector_tensor, enorm_smul, mul_pow]
    rfl
  have hr := congrArg (fun d : ℝ≥0∞ => d ^ (1 / 2 : ℝ)) hs
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
  norm_num at hr
  exact hr

/-- Collision increments distribute over a finite sum of phase profiles. -/
theorem AMUXY.JFA.phaseCollisionVector_sum {ι : Type*} (f : ι → Phase → ℝ) (t : Finset ι) :
    phaseCollisionVector (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, phaseCollisionVector (f i) := by
  classical
  funext z
  rw [Finset.sum_apply]
  induction t using Finset.induction with
  | empty => simp [phaseCollisionVector]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    change phaseCollisionVector (f i + fun x => ∑ j ∈ t, f j x) z = _
    rw [phaseCollisionVector_add, ih]

/-- The collision norm of a finite Gaussian expansion is bounded by the sum of the spatial
coefficient norms times the fixed velocity norms. It combines the triangle inequality with
`eLpNorm_collisionVector_tensor`. -/
theorem AMUXY.JFA.collisionRoot_gaussianExpansion_le (K : CollisionKernel 3)
    (c : HydroIdx 3 → V → ℝ) (ψ : HydroIdx 3 → 𝓢(V, ℝ))
    (hc : ∀ i, Measurable (c i)) :
    sliceDissipation K (fun z => ∑ i, c i z.1 * ψ i z.2) ^ (1 / 2 : ℝ) ≤
      ∑ i, eLpNorm (c i) 2 volume * nonIsotropicEnergy K (ψ i) ^ (1 / 2 : ℝ) := by
  let f (i : HydroIdx 3) (z : Phase) := c i z.1 * ψ i z.2
  have hf (i : HydroIdx 3) : Measurable (f i) :=
    ((hc i).comp measurable_fst).mul ((ψ i).continuous.measurable.comp measurable_snd)
  have hMeas : Measurable (fun z => ∑ i, f i z) :=
    Finset.measurable_sum _ fun i _ => hf i
  rw [sliceDissipation_eq_eLpNorm_sq K hMeas, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  change eLpNorm (phaseCollisionVector (fun x => ∑ i, f i x)) 2 _ ≤ _
  rw [phaseCollisionVector_sum f Finset.univ]
  refine (eLpNorm_sum_le (fun i _ => (measurable_phaseCollisionVector (hf i)).aestronglyMeasurable)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ =>
    eLpNorm_collisionVector_tensor K (hc i) (ψ i).continuous.measurable

/-! ### The macroscopic dissipation bound -/

/-- At positive spatial order the weighted macroscopic component is controlled by the spatial
macroscopic dissipation `‖∇ₓ A‖_{H^{N-1}}` of (6.10). By `weightedMacroEnergy_component_eq_sum`, the
component is `∑ᵢ (∂^α cᵢ) ⊗ ⟨v⟩^p ∂^β ψᵢ`. The velocity factors are fixed Schwartz functions with
finite non-isotropic norm. Each spatial factor has `|α| ≥ 1` and is bounded by the gradient norm of
the coefficients. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_macroComponentCollisionNorm_le_gradient
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : I (derivativeOrders N M)) (ha : spatialPartIndex a.val ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K N M p,
      D ((weightedMacroPart hK hp u).plainComponent a) ≤
        C * (spatialMacroCoefficientGradient (spatialDissipationRestriction hK hp u)).toReal := by
  let ψ := weightedMacroVelocityProfile (p a.val) a.val
  let C : ℝ≥0∞ := ∑ i, nonIsotropicEnergy K (ψ i) ^ (1 / 2 : ℝ)
  obtain ⟨B, hB, hBound⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (by finiteness : B * _ ≠ ⊤) (hBound (ψ i)))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
  let r := spatialDissipationRestriction hK hp u
  let c := macroProfileCoefficient r.toEnergy a
  let f (z : Phase) := ∑ i, c i z.1 * ψ i z.2
  have hc (i : HydroIdx 3) : Measurable (c i : V → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    ((hc i).comp measurable_fst).mul ((ψ i).continuous.measurable.comp measurable_snd)
  have hRep : ((weightedMacroPart hK hp u).plainComponent a).toEnergy.representative
      =ᵐ[volume] f := by
    rw [← plainCollisionGraph_component_eq _ plainZeroIndex]
    change (((weightedMacroPart hK hp u).toEnergy.components a : Phase → ℝ)) =ᵐ[volume] _
    rw [← weightedMacroEnergy_toEnergy]
    refine (weightedMacroEnergy_component_ae hK hp u.toEnergy a).trans ?_
    rw [← spatialDissipationRestriction_toEnergy hK hp u, macroProfileDerivative_eq_sum]
    exact ae_of_all _ fun z => by
      change bracket z.2 ^ p a.val * (∑ i, c i z.1 * macroVelocityProfile a.val i z.2) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [weightedMacroVelocityProfile_apply]; ring
  have hb (i : HydroIdx 3) : eLpNorm (c i) 2 volume ≤ spatialMacroCoefficientGradient r := by
    rw [← Lp.enorm_def]
    exact enorm_spatialMacroMoment_le_gradient r _ (spatialPart_order_le a.property) ha i
  have hD := (collisionRoot_gaussianExpansion_le K (fun i => c i) ψ hc).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul' (hb i) le_rfl)
  rw [← Finset.mul_sum, mul_comm _ C] at hD
  have h := (plainCollisionGraph_norm_eq _ hf hRep).trans_le hD
  simpa only [phaseCollisionNorm, toReal_enorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hC (spatialMacroCoefficientGradient_ne_top r)) h

end KineticTheory.Boltzmann

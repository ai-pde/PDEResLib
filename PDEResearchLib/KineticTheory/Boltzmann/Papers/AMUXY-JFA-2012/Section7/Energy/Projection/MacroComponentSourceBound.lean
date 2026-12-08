import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.MicroscopicComponentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroMomentBounds

/-! # The weighted macroscopic transport bound K3

This file bounds the term `K₃ = -(W̃^{ℓ-|β|} ∂^α_β [P, v·∇ₓ] g, W̃^{ℓ-|β|} ∂^α_β g₂)` of (6.12) (pp.
1003–1004). The paper bounds it by `‖∇ₓ A‖²_{H^{N-1}} + ‖g₂‖²_{X^N} ≲ D_N` for `|α| ≤ N - 1`. In the
formalization the material source of the macroscopic component, paired with the weighted microscopic
test, is bounded by `C (‖∇ₓ A‖ + |||(I - P) r|||) |||v|||`, where `r` is the unweighted spatial
restriction. All velocity weights fall on fixed Gaussian profiles, which a Gaussian moment pairing
absorbs.

## Main results

* `IsPowerLawNonCutoff.exists_inner_phaseTensor_le_collisionNorm`: a Gaussian tensor tested against
  a collision component costs only its collision norm.
* `IsPowerLawNonCutoff.exists_weightedMacroMaterialSource_le`: the `K₃` bound.

## Proof outline

The material source is a finite sum of Gaussian tensors `q ⊗ ψ`. In the time source, `q` is a
spatial derivative of a conserved flux divergence. In the transport field, `q` is a spatial
derivative of a macroscopic coefficient of order `≥ 1`. Each tensor is paired with the test through
`exists_inner_phaseTensor_le_collisionNorm`. The fluxes are bounded by the macroscopic gradient and
the microscopic dissipation through the Section 6 flux bounds, and the coefficient derivatives by
the macroscopic gradient (`enorm_spatialMacroMoment_le_gradient`).
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "P" => PlainCollisionGraph
local notation "J" => plainFieldL2
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)

/-- A Gaussian profile paired with an order-zero collision component only needs the collision norm
of the test: `|⟨q ⊗ ψ, u⟩| ≤ C ‖q‖ |||u|||`. Move the weight `⟨v⟩^{-(s+γ/2)}` onto the profile,
apply Cauchy–Schwarz, and use `exists_phaseVelocityNorm_le_collisionRoot`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_inner_phaseTensor_le_collisionNorm
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ψ : 𝓢(V, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Z) (u : P K), ‖⟪phaseTensorL2 ψ q, J K u⟫‖ ≤ C * ‖q‖ * D u := by
  obtain ⟨C, hC, h⟩ := hK.exists_phaseVelocityNorm_le_collisionRoot
  let r := s + γ / 2
  let L := phaseTensorL2 (weightedSchwartzCLM (-r) ψ)
  refine ⟨‖L‖ * C.toReal, by positivity, fun q u => ?_⟩
  let f := u.toEnergy.representative
  let F := phaseBracketMul r f
  have hf := measurable_plainRepresentative u
  have hD := plainCollisionGraph_norm_eq u hf EventuallyEq.rfl
  have h₂ : eLpNorm F 2 volume ≤ C * ‖u.coordinates.snd‖ₑ := by
    rw [hD]
    exact h hf
  have hF : MemLp F 2 volume :=
    ⟨((continuous_bracket_rpow r).measurable.comp measurable_snd |>.mul hf).aestronglyMeasurable,
      h₂.trans_lt (ENNReal.mul_lt_top hC.lt_top enorm_lt_top)⟩
  let v := hF.toLp F
  have hp : ⟪phaseTensorL2 ψ q, J K u⟫ = ⟪L q, v⟫ := by
    rw [inner_phaseTensorL2]
    change _ = ⟪phaseTensorL2 (weightedSchwartzCLM (-r) ψ) q, v⟫
    rw [inner_phaseTensorL2]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with z hz
    change _ = q z.1 * weightedSchwartzCLM (-r) ψ z.2 * v z
    rw [hz, weightedSchwartzCLM_apply, plainFieldL2_representative]
    change _ = q z.1 * (bracket z.2 ^ (-r) * ψ z.2) * (bracket z.2 ^ r * f z)
    have he : bracket z.2 ^ (-r) * bracket z.2 ^ r = 1 := by
      rw [← Real.rpow_add (bracket_pos _), neg_add_cancel, Real.rpow_zero]
    linear_combination -(q z.1 * ψ z.2 * f z) * he
  have hv : ‖v‖ ≤ C.toReal * D u := by
    rw [← toReal_enorm, Lp.enorm_toLp, phaseCollisionNorm]
    simpa only [ENNReal.toReal_mul, toReal_enorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hC enorm_ne_top) h₂
  rw [hp, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (L q) v).trans
    ((mul_le_mul (L.le_opNorm q) hv (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Both parts of the macroscopic material source, when paired with the weighted test, use only the
unweighted macroscopic gradient and the microscopic dissipation. This is the bound for `K₃`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedMacroMaterialSource_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) (ha : (∑ i, spatialPartIndex a.val i) < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W K N M p) (v : P K),
      let r := spatialDissipationRestriction hK hp u
      ‖⟪weightedMacroMaterialSource hK hp a ha u, J K v⟫‖ ≤
        C * ((spatialMacroCoefficientGradient r).toReal + D (spatialMicroPart hK r)) * D v := by
  let ψ := weightedMacroVelocityProfile (p a.val) a.val
  choose B hB hT using fun i : HydroIdx 3 => hK.exists_inner_phaseTensor_le_collisionNorm (ψ i)
  choose C hC hFlux using fun i : HydroIdx 3 =>
    hK.exists_enorm_spatialFluxDivergenceCLM_le_gradient_micro (macroBasisSchwartz i) (N := N)
  choose E hE hX using fun i : HydroIdx 3 × Fin 3 =>
    hK.exists_inner_phaseTensor_le_collisionNorm (velocityCoordinateTest i.2 (ψ i.1))
  refine ⟨(∑ i, B i * (C i).toReal) + ∑ i : HydroIdx 3, ∑ j : Fin 3, E (i, j),
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hB i) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hE (i, j)),
    fun u v => ?_⟩
  intro r
  let M := (spatialMacroCoefficientGradient r).toReal + D (spatialMicroPart hK r)
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have hC' : ∀ i : HydroIdx 3,
      ‖-spatialFluxDivergenceCLM (macroBasisSchwartz i) ha r‖ ≤ (C i).toReal * M := by
    intro i
    rw [norm_neg]
    have hFin := ENNReal.mul_ne_top (hC i)
      (ENNReal.add_ne_top.mpr ⟨spatialMacroCoefficientGradient_ne_top r,
        enorm_ne_top (x := (spatialMicroPart hK r).coordinates.snd)⟩)
    simpa only [M, phaseCollisionNorm, ENNReal.toReal_mul,
      ENNReal.toReal_add (spatialMacroCoefficientGradient_ne_top r) enorm_ne_top, toReal_enorm]
      using ENNReal.toReal_mono hFin (hFlux i r (spatialPartIndex a.val) ha)
  have hE' (i : HydroIdx 3) (j : Fin 3) :
      ‖spatialEnergyMomentCLM (macroBasisSchwartz i) (macroTransportIndex a ha j)
        r.toEnergy‖ ≤ M := by
    let k := spatialPartIndex a.val + Pi.single j 1
    have hk : MultiIndex.order k ≤ N := by
      rw [show k = spatialPartIndex a.val + Pi.single j 1 from rfl, MultiIndex.order_add_single]
      exact ha
    have hne : k ≠ 0 := by
      intro h
      have he := congrFun h j
      simp [k, Pi.add_apply] at he
    have hh := enorm_spatialMacroMoment_le_gradient r k hk hne i
    exact (ENNReal.toReal_mono (spatialMacroCoefficientGradient_ne_top r) hh).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  have hR := spatialDissipationRestriction_toEnergy hK hp u
  let t (i : HydroIdx 3) := ⟪phaseTensorL2 (ψ i)
    (-spatialFluxDivergenceCLM (macroBasisSchwartz i) ha r), J K v⟫
  let x (i : HydroIdx 3) (j : Fin 3) := ⟪phaseTensorL2 (velocityCoordinateTest j (ψ i))
    (spatialEnergyMomentCLM (macroBasisSchwartz i) (macroTransportIndex a ha j) r.toEnergy), J K v⟫
  have ht : ‖∑ i, t i‖ ≤ (∑ i, B i * (C i).toReal) * M * D v := by
    refine (norm_sum_le _ _).trans ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hT i _ _).trans ?_
    rw [mul_assoc (B i) (C i).toReal M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC' i) (hB i)) (norm_nonneg _)
  have hx : ‖∑ i, ∑ j, x i j‖ ≤ (∑ i, ∑ j, E (i, j)) * M * D v := by
    refine (norm_sum_le _ _).trans ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (hX (i, j) _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE' i j) (hE (i, j))) (norm_nonneg _)
  have he : ⟪weightedMacroMaterialSource hK hp a ha u, J K v⟫ = (∑ i, t i) + ∑ i, ∑ j, x i j := by
    simp only [weightedMacroMaterialSource, add_apply, ContinuousLinearMap.comp_apply, ← hR,
      inner_add_left, weightedMacroTimeSource, weightedMacroTransportField, sum_apply, sum_inner]
    rfl
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ht hx).trans_eq (by
    change _ = (_ + _) * M * D v
    rw [add_mul, add_mul]))

end KineticTheory.Boltzmann

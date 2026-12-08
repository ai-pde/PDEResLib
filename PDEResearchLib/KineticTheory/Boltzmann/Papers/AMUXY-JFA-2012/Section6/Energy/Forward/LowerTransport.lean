import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialTransportLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.DirectionalSkew

/-!
# Transport into the weaker spatial pivot

In the weaker triple with pivot `L²(⟨v⟩^{−2} dx dv)`, the free transport of a spatial Sobolev
solution is `⟨v⟩^{−1} v·∇_x g = ∑ⱼ (vⱼ/⟨v⟩) ∂_{xⱼ} g`, which lies in `L²` because `|vⱼ|/⟨v⟩ ≤ 1` and
`∂_{xⱼ} g ∈ L²` for `N ≥ 1`. This file defines the corresponding skew form, shows that it vanishes
on the diagonal (the weight depends only on velocity, so the spatial integration by parts still
works), and identifies it with the physical transport on Schwartz tests.

## Main results

* `spatialOrderZeroCLM`: the order-zero component of the spatial graph.
* `lowerTransportMap`, `lowerTransportMap_apply_ae`: the weighted transport.
* `lowerTransportForm`, `lowerTransportForm_eq_integral`: the skew form.
* `lowerTransportForm_self`: exact skewness.
* `lowerTransportForm_eq_physical`: agreement with the physical transport derivative.
-/

open Filter LineDeriv MeasureTheory PDEResLib
open scoped ContDiff LineDeriv RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "P" => PlainCollisionGraph
local notation "L" => PhaseL2 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3

/-- The order-zero component map of the spatial solution graph. -/
def spatialOrderZeroCLM {K : CollisionKernel 3} (N : ℕ) : W K N →L[ℝ] P K :=
  PhaseDissipationSpace.plainComponentCLM ⟨0, (derivativeOrders N 0).zero_mem⟩

/-- The order-zero component has the same representative as the graph element. -/
theorem spatialOrderZeroCLM_representative {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    (spatialOrderZeroCLM N u).toEnergy.representative = u.toEnergy.representative := by
  rw [← plainCollisionGraph_component_eq (spatialOrderZeroCLM N u) plainZeroIndex]
  change _ = phaseComponentRepresentative _ u.toEnergy.components
    (⟨0, (derivativeOrders N 0).zero_mem⟩ : Ix (derivativeOrders N 0)).val
  rw [phaseComponentRepresentative_apply]
  funext z
  change u.toEnergy.components ⟨0, (derivativeOrders N 0).zero_mem⟩ z =
    (bracket z.2 ^ (0 : ℝ))⁻¹ * _
  rw [Real.rpow_zero, inv_one, one_mul]

/-- The first-order spatial multi-index `e_{xⱼ}` as an index of the spatial derivative set. -/
private def spatialOneIndex {N : ℕ} (hN : 1 ≤ N) (j : Fin 3) : Ix (derivativeOrders N 0) :=
  ⟨Pi.single (.inl j) 1, by
    constructor
    · simpa only [Finset.sum_pi_single', Finset.mem_univ, if_true] using hN
    · simp [velocityOrder, Pi.single_apply]⟩

/-- The component `∂_{xⱼ} u` of the spatial graph as a continuous linear map into `L²(ℝ⁶)`. -/
private def spatialOneCLM {K : CollisionKernel 3} {N : ℕ} (hN : 1 ≤ N) (j : Fin 3) :
    W K N →L[ℝ] L :=
  (PiLp.proj _ _ (spatialOneIndex hN j)).comp
    (PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap.comp PhaseDissipationSpace.toEnergy)

/-- The component `spatialOneCLM j u` is the weak derivative of `u` in the direction `xⱼ`. -/
private theorem spatialOne_hasWeakLineDeriv {K : CollisionKernel 3} {N : ℕ}
    (hN : 1 ≤ N) (j : Fin 3) (u : W K N) :
    HasWeakLineDeriv volume ⊤ u.toEnergy.representative (phaseDirection (.inl j))
      (spatialOneCLM hN j u : Phase → ℝ) := by
  let a := spatialOneIndex hN j
  have hD := (mem_phaseSobolevGraph_iff _ _).mp u.toEnergy.ofGraph.property
  have ha : (0 : A) + Pi.single (Sum.inl j) 1 ∈ (derivativeOrders N 0).indices := by
    rw [zero_add]
    exact a.property
  have h := hD 0 (.inl j) ha
  rw [zero_add, show (Pi.single (Sum.inl j) 1 : A) = a.val from rfl,
    phaseComponentRepresentative_apply] at h
  have he : unweightPhase ((w ∘ (fun _ : A => (0 : ℝ))) a.val) (u.toEnergy.components a) =
      (spatialOneCLM hN j u : Phase → ℝ) := by
    funext z
    change (bracket z.2 ^ (0 : ℝ))⁻¹ * u.toEnergy.components a z = _
    rw [Real.rpow_zero, inv_one, one_mul]
    rfl
  exact he ▸ h

/-- The bounded velocity factor `vⱼ / ⟨v⟩`. -/
private def scaledVelocity (j : Fin 3) (z : Phase) : ℝ :=
  bracket z.2 ^ (-1 : ℝ) * z.2 j

/-- The factor `vⱼ / ⟨v⟩` is measurable. -/
private theorem scaledVelocity_measurable (j : Fin 3) : Measurable (scaledVelocity j) :=
  ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
    ((EuclideanSpace.proj j).continuous.measurable.comp measurable_snd)

/-- `|vⱼ| / ⟨v⟩ ≤ 1`. -/
private theorem norm_scaledVelocity_le (j : Fin 3) (z : Phase) :
    ‖scaledVelocity j z‖ ≤ 1 := by
  rw [scaledVelocity, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
    Real.rpow_neg (bracket_pos _).le, Real.rpow_one, ← div_eq_inv_mul]
  exact (div_le_one₀ (bracket_pos _)).mpr ((PiLp.norm_apply_le z.2 j).trans (norm_le_bracket _))

/-- Multiplication by the inverse bracket places the free transport of a
spatial Sobolev solution in ordinary phase L² at order zero. -/
def lowerTransportMap {K : CollisionKernel 3} {N : ℕ} (hN : 1 ≤ N) : W K N →L[ℝ] L :=
  ∑ j : Fin 3, (phaseMultiplyL2 (scaledVelocity j) (scaledVelocity_measurable j)
    (norm_scaledVelocity_le j)).comp (spatialOneCLM hN j)

/-- The weighted transport is `∑ⱼ (vⱼ/⟨v⟩) ∂_{xⱼ} u` almost everywhere. -/
theorem lowerTransportMap_apply_ae {K : CollisionKernel 3} {N : ℕ} (hN : 1 ≤ N) (u : W K N) :
    (lowerTransportMap hN u : Phase → ℝ) =ᵐ[volume] fun z =>
      ∑ j : Fin 3, scaledVelocity j z * spatialOneCLM hN j u z := by
  simp only [lowerTransportMap, sum_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun j : Fin 3 =>
    phaseMultiplyL2 (scaledVelocity j) (scaledVelocity_measurable j)
      (norm_scaledVelocity_le j) (spatialOneCLM hN j u)),
    ae_all_iff.mpr (fun j : Fin 3 => phaseMultiplyL2_apply_ae (scaledVelocity j)
      (scaledVelocity_measurable j) (norm_scaledVelocity_le j) (spatialOneCLM hN j u))]
    with z hsum hm
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hm j

/-- The bilinear form `(u, v) ↦ ⟨J u, B v⟩` pulled back from the inner product. -/
private def lowerInnerPullback {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (J : E →L[ℝ] G) (B : F →L[ℝ] G) : E →L[ℝ] F →L[ℝ] ℝ :=
  (innerSL ℝ (E := G)).bilinearComp J B

/-- The lower skew form pairs a test with minus the weighted transport. -/
def lowerTransportForm {K : CollisionKernel 3} {N : ℕ} (hN : 1 ≤ N) :
    P K →L[ℝ] W K N →L[ℝ] ℝ :=
  -lowerInnerPullback (G := L) (plainFieldL2 K) (lowerTransportMap hN)

/-- The lower transport form is `−∫ v · ∑ⱼ (vⱼ/⟨v⟩) ∂_{xⱼ} u`. -/
theorem lowerTransportForm_eq_integral {K : CollisionKernel 3} {N : ℕ} (hN : 1 ≤ N)
    (u : W K N) (v : P K) :
    lowerTransportForm hN v u = -(∫ z, v.toEnergy.representative z *
      ∑ j : Fin 3, scaledVelocity j z * spatialOneCLM hN j u z) := by
  change -⟪plainFieldL2 K v, lowerTransportMap hN u⟫ = _
  rw [MeasureTheory.L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [lowerTransportMap_apply_ae hN u] with z hz
  change ⟪plainFieldL2 K v z, lowerTransportMap hN u z⟫ = _
  rw [Real.inner_apply, hz, ← plainFieldL2_representative v, mul_comm]

/-- The weight `⟨v⟩^{−1}` has zero spatial derivative. -/
private theorem fderiv_lowerBracket_spatial (z : Phase) (j : Fin 3) :
    fderiv ℝ (fun z : Phase => bracket z.2 ^ (-1 : ℝ)) z (phaseDirection (.inl j)) = 0 := by
  let S := ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)
  let f (v : Vel 3) := bracket v ^ (-1 : ℝ)
  have hf := (contDiff_bracket_rpow (E := Vel 3) (-1)).differentiable (by simp)
  change fderiv ℝ (f ∘ S) z (phaseDirection (.inl j)) = 0
  rw [fderiv_comp z (hf (S z)) S.differentiableAt, S.fderiv, ContinuousLinearMap.comp_apply]
  simp [S, phaseDirection]

/-- Multiplication by `⟨v⟩^{−1}` preserves `L²`. -/
private theorem memLp_lowerBracket_mul {f : Phase → ℝ} (hf : MemLp f 2 volume) :
    MemLp (phaseBracketMul (-1) f) 2 volume := by
  apply hf.norm.mono'
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).aestronglyMeasurable.mul hf.1)
  exact ae_of_all _ fun z => by
    change ‖bracket z.2 ^ (-1 : ℝ) * f z‖ ≤ ‖f z‖
    rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num))

/-- The weaker transport form is exactly skew on the included solution.
The cancellation uses the weak spatial derivative and a velocity-only
multiplier, so the lower pivot may contain a decaying velocity weight. -/
theorem lowerTransportForm_self {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (hN : 1 ≤ N) (u : W K N) :
    lowerTransportForm hN (plainGraphBracketMul hK (-1) (by norm_num) (spatialOrderZeroCLM N u)) u =
      0 := by
  let f := u.toEnergy.representative
  let v := plainGraphBracketMul hK (-1) (by norm_num) (spatialOrderZeroCLM N u)
  let F := phaseBracketMul (-1) f
  let B (j : Fin 3) := (spatialOneCLM hN j u : Phase → ℝ)
  have hf : MemLp f 2 volume := by
    change MemLp u.toEnergy.representative 2 volume
    rw [← spatialOrderZeroCLM_representative u, ← plainFieldL2_representative]
    exact Lp.memLp _
  have hF : MemLp F 2 volume := memLp_lowerBracket_mul hf
  have hR : v.toEnergy.representative =ᵐ[volume] F := by
    have h := plainGraphBracketMul_representative hK (-1) (by norm_num) (spatialOrderZeroCLM N u)
    rwa [spatialOrderZeroCLM_representative] at h
  have hFj (j : Fin 3) : MemLp (fun z : Phase => z.2 j * F z) 2 volume := by
    have e : (fun z : Phase => z.2 j * F z) = fun z => scaledVelocity j z * f z := by
      funext z
      dsimp [F, scaledVelocity, phaseBracketMul]
      ring
    rw [e]
    refine hf.norm.mono' ((scaledVelocity_measurable j).aestronglyMeasurable.mul hf.1) ?_
    exact ae_of_all _ fun z => by
      change ‖scaledVelocity j z * f z‖ ≤ ‖f z‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_scaledVelocity_le j z)
  have hD (j : Fin 3) : HasWeakLineDeriv volume ⊤ F (phaseDirection (.inl j))
      (phaseBracketMul (-1) (B j)) := by
    have hc : ContDiff ℝ ∞ (fun z : Phase => bracket z.2 ^ (-1 : ℝ)) :=
      (contDiff_bracket_rpow (-1)).comp contDiff_snd
    have h := (spatialOne_hasWeakLineDeriv hN j u).contDiff_smul hc
    change HasWeakLineDeriv volume ⊤ (fun z => bracket z.2 ^ (-1 : ℝ) * f z)
      (phaseDirection (.inl j)) (fun z => bracket z.2 ^ (-1 : ℝ) * B j z)
    simpa only [smul_eq_mul, fderiv_lowerBracket_spatial, zero_mul, add_zero] using h
  have hz (j : Fin 3) : (∫ z, F z * (scaledVelocity j z * B j z)) = 0 := by
    have h := integral_mul_directionalDerivative_eq_zero (hD j) hF
      (memLp_lowerBracket_mul (Lp.memLp (spatialOneCLM hN j u))) (hFj j)
      (fun z t => by simp [phaseDirection])
    convert h using 1
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp [F, phaseBracketMul, scaledVelocity]; ring
  rw [lowerTransportForm_eq_integral]
  have he : (∫ z, v.toEnergy.representative z * ∑ j : Fin 3, scaledVelocity j z * B j z) =
      ∫ z, ∑ j : Fin 3, F z * (scaledVelocity j z * B j z) := by
    apply integral_congr_ae
    filter_upwards [hR] with z hz
    rw [hz, Finset.mul_sum]
  change -(∫ z, v.toEnergy.representative z * ∑ j : Fin 3, scaledVelocity j z * B j z) = 0
  have hI (j : Fin 3) : Integrable (fun z => F z * (scaledVelocity j z * B j z)) volume :=
    hF.integrable_mul (memLp_mul_phaseMultiplier (scaledVelocity_measurable j)
      (norm_scaledVelocity_le j) (spatialOneCLM hN j u))
  rw [he, integral_finsetSum _ (fun j _ => hI j), Finset.sum_eq_zero (fun j _ => hz j), neg_zero]

/-- The velocity coordinate `vⱼ` has zero spatial derivative. -/
private theorem fderiv_lowerVelocityCoordinate (j : Fin 3) (z : Phase) :
    fderiv ℝ (fun z : Phase => z.2 j) z (phaseDirection (.inl j)) = 0 := by
  rw [fderiv_velocityCoordinate]
  simp

/-- The spatial derivative of `vⱼ ψ` is `vⱼ ∂_{xⱼ} ψ`. -/
private theorem schwartzVelocityCoordinate_derivative (j : Fin 3) (ψ : 𝓢(Phase, ℝ)) (z : Phase) :
    (∂_{(phaseDirection (.inl j) : Phase)} (schwartzVelocityCoordinate j ψ)) z =
      z.2 j * smoothPhaseDerivatives ψ (Pi.single (.inl j) 1) z := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (schwartzVelocityCoordinate j ψ : Phase → ℝ) =
      fun z => z.2 j * ψ z := funext (schwartzVelocityCoordinate_apply j ψ)
  rw [he]
  change fderiv ℝ ((fun z : Phase => z.2 j) * (ψ : Phase → ℝ)) z
    (phaseDirection (.inl j)) = _
  rw [fderiv_mul (by fun_prop) (ψ.differentiable z)]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_lowerVelocityCoordinate, mul_zero, add_zero]
  have hd := fderiv_smoothPhaseDerivatives (ψ.smooth ⊤) 0 (.inl j) z
  rw [smoothPhaseDerivatives_zero, zero_add] at hd
  rw [hd]

/-- The lower transport form on a Schwartz test agrees with the physical
transport derivative of its bracket-weighted test. -/
theorem lowerTransportForm_eq_physical {K : CollisionKernel 3} {N : ℕ} (hN : 1 ≤ N)
    (u : W K N) (v : P K) (ψ : 𝓢(Phase, ℝ))
    (hψ : v.toEnergy.representative =ᵐ[volume] ψ) :
    lowerTransportForm hN v u =
      ∫ z, u.toEnergy.representative z * schwartzPhaseTransport (bracketPhaseSchwartz (-1) ψ) z :=
  by
  let f := u.toEnergy.representative
  let ξ := bracketPhaseSchwartz (-1) ψ
  let Φ (j : Fin 3) := schwartzVelocityCoordinate j ξ
  let Ψ (j : Fin 3) : 𝓢(Phase, ℝ) := ∂_{(phaseDirection (.inl j) : Phase)} (Φ j)
  let B (j : Fin 3) := (spatialOneCLM hN j u : Phase → ℝ)
  have hf : MemLp f 2 volume := by
    change MemLp u.toEnergy.representative 2 volume
    rw [← spatialOrderZeroCLM_representative u, ← plainFieldL2_representative]
    exact Lp.memLp _
  have hΦ (j : Fin 3) (z : Phase) : Φ j z = ψ z * scaledVelocity j z := by
    rw [schwartzVelocityCoordinate_apply]
    change z.2 j * bracketPhaseSchwartz (-1) ψ z = _
    have he := congrFun (bracketPhaseSchwartz_apply (-1) ψ) z
    rw [he]
    dsimp [phaseBracketMul, scaledVelocity]
    ring
  have hi (j : Fin 3) : (∫ z, Φ j z * B j z) = -(∫ z, f z * Ψ j z) := by
    have h := (spatialOne_hasWeakLineDeriv hN j u).integral_lineDerivOp_smul_eq_neg hf
      (Lp.memLp (spatialOneCLM hN j u)) (Φ j)
    simp only [smul_eq_mul] at h
    have hh := congrArg Neg.neg h
    rw [neg_neg] at hh
    rw [← hh]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have he : (∫ z, v.toEnergy.representative z * ∑ j : Fin 3, scaledVelocity j z * B j z) =
      ∫ z, ∑ j : Fin 3, Φ j z * B j z := by
    apply integral_congr_ae
    filter_upwards [hψ] with z hz
    rw [hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hΦ]; ring
  rw [lowerTransportForm_eq_integral]
  change -(∫ z, v.toEnergy.representative z * ∑ j : Fin 3, scaledVelocity j z * B j z) = _
  have hI (j : Fin 3) : Integrable (fun z => Φ j z * B j z) volume :=
    ((Φ j).memLp 2 volume).integrable_mul (Lp.memLp (spatialOneCLM hN j u))
  have hJ (j : Fin 3) : Integrable (fun z => f z * Ψ j z) volume :=
    hf.integrable_mul ((Ψ j).memLp 2 volume)
  rw [he, integral_finsetSum _ (fun j _ => hI j)]
  simp_rw [hi]
  rw [← Finset.sum_neg_distrib]
  simp only [neg_neg]
  rw [← integral_finsetSum _ (fun j _ => hJ j)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (∑ j : Fin 3, f z * Ψ j z) = f z * schwartzPhaseTransport ξ z
    rw [schwartzPhaseTransport_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => congrArg (f z * ·)
      (schwartzVelocityCoordinate_derivative j ξ z))

end KineticTheory.Boltzmann.AMUXY.JFA

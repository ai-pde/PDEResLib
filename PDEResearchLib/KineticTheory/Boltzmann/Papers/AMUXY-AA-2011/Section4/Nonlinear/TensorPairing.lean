import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroCoreExpansion
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedVelocity
/-! # The weighted hard-potential collision form on tensor inputs -/
open Filter MeasureTheory MultiIndex PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
open NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "X" => smoothCollisionCore
local notation "L" => fun f : V → ℝ => eLpNorm f 2 volume
local notation "Z" => fun (K : CollisionKernel 3) (ψ : V → ℝ) =>
  nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ)
/-- Factoring out two scalars from the collision integral only uses the two linear input increments:
`T(c ψ, d φ, m)` tested with `h` is `c d` times the pairing for `ψ`, `φ`. -/
private theorem backgroundCollisionPairing_tensor
    (K : CollisionKernel 3) (m ψ φ h : V → ℝ) (c d : ℝ) :
    backgroundCollisionPairing K m (fun v => c * ψ v) (fun v => d * φ v) h =
      (c * d) * backgroundCollisionPairing K m ψ φ h := by
  unfold backgroundCollisionPairing
  have he : backgroundCollisionIntegrand m (fun v => c * ψ v) (fun v => d * φ v) h =
      fun y => (c * d) * backgroundCollisionIntegrand m ψ φ h y := by
    funext y
    unfold backgroundCollisionIntegrand perturbationInputDifference backgroundTestDifference
    ring
  rw [he, integral_const_mul]
  ring
/-- Testing all velocity slices with a fixed weighted velocity pairing leaves just the spatial
product `‖c d‖_{L²ₓ}` of the two coefficients. At each position the velocity pairing is `c(x) d(x)`
times the pairing of the profiles, by `backgroundCollisionPairing_tensor`, and the latter is bounded
by `exists_weightedBackgroundPairing_le_mixedDissipation`. Integrating in `x` against
`|||h(x, ·)|||` and
applying Cauchy–Schwarz gives the spatial factor `‖c d‖_{L²}`. -/
theorem exists_hardWeightedTensorPairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    {p : ℝ} (hp : 0 ≤ p) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c d ψ φ : S) (h : X),
      ‖phaseBackgroundPairing K (maxwellianDerivative E)
        (schwartzTensor c ψ) (schwartzTensor d φ) (phaseBracketMul p h)‖ₑ ≤
      C * ((L ψ + Z K ψ) * Z K (weightedSchwartzCLM p φ)) *
        L (fun x => c x * d x) * ‖(hK.smoothGraphLinear 0 0 0 h).coordinates.snd‖ₑ := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_weightedBackgroundPairing_le_mixedDissipation hβ p hp E
  refine ⟨C, hC, fun c d ψ φ h => ?_⟩
  let J := velocityDissipationProfile K h
  let F := weightedSchwartzCLM p φ
  let B := C * ((L ψ + Z K ψ) * Z K F)
  let m := maxwellianDerivative E
  have hJ : Measurable J :=
    (measurable_sliceEnergy K h.property.1.continuous.measurable).pow_const _
  have hHolder : (∫⁻ x, ‖c x * d x‖ₑ * J x) ≤ L (fun x => c x * d x) * eLpNorm J 2 volume := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (volume : Measure V))
      Real.HolderConjugate.two_two ((c.continuous.mul d.continuous).measurable.enorm.aemeasurable)
      hJ.aemeasurable
    have hC : L (fun x => c x * d x) = (∫⁻ x, ‖c x * d x‖ₑ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) := by
      change eLpNorm (fun x : V => c x * d x) 2 volume = _
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num
    have hJ' : eLpNorm J 2 volume = (∫⁻ x, J x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp
    rw [hC, hJ']
    exact H
  have hB : B ≠ ⊤ := by
    obtain ⟨A, hA, hE⟩ := hK.exists_schwartz_energy_le_weightedSobolev
    have hf (g : S) : Z K g ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top (by finiteness) (hE g))
    have hL (g : S) : L g ≠ ⊤ := (g.memLp 2 volume).eLpNorm_ne_top
    exact ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hL ψ, hf ψ⟩) (hf F))
  have hm : ∀ᵐ x ∂(volume : Measure V),
      ‖backgroundCollisionPairing K m (fun v => c x * ψ v) (fun v => d x * φ v)
        (fun v => phaseBracketMul p h (x, v))‖ₑ ≤ B * (‖c x * d x‖ₑ * J x) := by
    exact ae_of_all _ fun x => by
      let H := smoothVelocitySlice h h.property.1 h.property.2 x
      have he : (weightedSchwartzCLM p H : V → ℝ) = fun v => phaseBracketMul p h (x, v) := by
        funext v
        rw [weightedSchwartzCLM_apply, smoothVelocitySlice_apply]
        rfl
      rw [backgroundCollisionPairing_tensor, ← he, enorm_mul]
      have hd := (hBound ψ φ H).1
      dsimp only at hd
      rw [← add_mul] at hd
      exact (mul_le_mul' le_rfl hd).trans_eq (by
        simp only [B, F, J, velocityDissipationProfile]
        ac_rfl)
  calc
    _ ≤ ∫⁻ x : V, ‖backgroundCollisionPairing K m (fun v => c x * ψ v)
        (fun v => d x * φ v) (fun v => phaseBracketMul p h (x, v))‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, B * (‖c x * d x‖ₑ * J x) := lintegral_mono_ae hm
    _ ≤ B * (L (fun x => c x * d x) * eLpNorm J 2 volume) := by
      rw [lintegral_const_mul' _ _ hB]
      exact mul_le_mul' le_rfl hHolder
    _ = _ := by
      rw [eLpNorm_velocityDissipationProfile, ← plainCollisionGraph_norm_eq _
        h.property.1.continuous.measurable (hK.smoothGraphLinear_spec 0 0 0 h).1]
      simp only [B, F, mul_assoc]
end KineticTheory.Boltzmann.AMUXY.AA

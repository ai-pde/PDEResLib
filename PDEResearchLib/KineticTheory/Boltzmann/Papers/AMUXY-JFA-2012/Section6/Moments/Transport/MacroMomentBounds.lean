import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroPolynomial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.MicroscopicMomentNorm

/-!
# Bounds for the macroscopic moments and the conserved time source

Step (d) of the proof of Lemma 6.3 (p. 995) bounds
`‖∂_t ∂^α A‖ ≲ ‖∇_x ∂^α A‖ + ‖∇_x ∂^α g₂‖_{L²_{s+γ/2}}`: by the conservation laws the time
derivative is a flux divergence, whose macroscopic part involves only positive-order coefficients
and whose microscopic part is controlled by the collision norm. This file proves these bounds on the
spatial graph.

## Main results

* `enorm_spatialMacroMoment_le_gradient`: one macroscopic derivative by the gradient sum.
* `IsPowerLawNonCutoff.exists_enorm_spatialMomentCLM_macro_le_gradient`: macroscopic moments at
  positive order.
* `IsPowerLawNonCutoff.exists_enorm_spatialFluxDivergenceCLM_macro_le_gradient`: the macroscopic
  flux.
* `IsPowerLawNonCutoff.exists_enorm_spatialFluxDivergenceCLM_le_gradient_micro`: the full flux.
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "Ix" => PhaseDerivativeIndex
local notation "I" => HydroIdx 3
local notation "A" => Fin 3 → ℕ
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- A single normalized macroscopic derivative is bounded by the sum of
the positive-order macroscopic norms. -/
theorem AMUXY.JFA.enorm_spatialMacroMoment_le_gradient {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : A) (ha : order a ≤ N) (ha₀ : a ≠ 0) (i : I) :
    ‖spatialMomentCLM (macroBasisSchwartz i) ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩ u‖ₑ ≤
      spatialMacroCoefficientGradient u := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (spatialMomentCLM_apply_ae u _ ha)]
  have hm : a ∈ spatialPositiveOrders N := Finset.mem_erase.mpr ⟨ha₀, mem_ofOrderLE.mpr ha⟩
  unfold spatialMacroCoefficientGradient spatialDerivativeSum
  exact (Finset.single_le_sum (f := fun b => eLpNorm (spatialMacroCoefficient u i b) 2 volume)
    (fun _ _ => bot_le) hm).trans
    (Finset.single_le_sum (f := fun k : I => ∑ b ∈ spatialPositiveOrders N,
      eLpNorm (spatialMacroCoefficient u k b) 2 volume) (fun _ _ => bot_le) (Finset.mem_univ i))

/-- A moment of the macroscopic part is the finite combination of the normalized coefficients with
the moments `∫ ψᵢ ψ` of the basis profiles. -/
private theorem AMUXY.JFA.spatialMomentCLM_macro_sum {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ψ : S) {N : ℕ} (a : Ix (derivativeOrders N 0)) (u : W K N) :
    let c (i : I) := ∫ v, macroBasis 0 1 i v * ψ v
    spatialMomentCLM ψ a (spatialMacroPart hK u) =
      ∑ i, c i • spatialMomentCLM (macroBasisSchwartz i) a u := by
  intro c
  let f (i : I) := spatialMomentCLM (macroBasisSchwartz i) a u
  let p := spatialMacroPart hK u
  have hP := Measure.ae_ae_of_ae_prod (spatialMacroPart_component hK u a)
  have hA (i : I) := spatialEnergyMomentCLM_apply_ae a (macroBasisSchwartz i) u.toEnergy
  apply Lp.ext
  filter_upwards [spatialEnergyMomentCLM_apply_ae a ψ p.toEnergy, hP, ae_all_iff.mpr hA,
    Lp.coeFn_finsetSum Finset.univ (fun i => c i • f i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (f i))] with x hx hP' hA' hs hsm
  let m (i : I) := ∫ v, u.toEnergy.components a (x, v) * macroBasis 0 1 i v
  have hf (i : I) : f i x = m i := by
    change spatialEnergyMomentCLM (macroBasisSchwartz i) a u.toEnergy x = _
    simpa only [m, velocityMoment, macroBasisSchwartz_apply] using hA' i
  have hq : (∫ v, p.toEnergy.components a (x, v) * ψ v) =
      ∑ i, c i * m i := by
    have hp : (∫ v, p.toEnergy.components a (x, v) * ψ v) =
      ∫ v, (∑ i, m i * macroBasis 0 1 i v) * ψ v := integral_congr_ae
        (hP'.mono fun v hv => congrArg (· * ψ v) hv)
    rw [hp]
    simp only [Finset.sum_mul, mul_assoc]
    have hI (i : I) : Integrable (fun v => m i * (macroBasis 0 1 i v * ψ v)) volume := by
      have h := (((macroBasisSchwartz i).memLp 2 volume).integrable_mul (ψ.memLp 2
        volume)).const_mul (m i)
      simpa only [Pi.mul_apply, macroBasisSchwartz_apply] using h
    rw [integral_finsetSum _ (fun i _ => hI i)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul]
      exact mul_comm _ _
  change spatialEnergyMomentCLM ψ a p.toEnergy x = _
  rw [hx, hs]
  simp only [Finset.sum_apply, velocityMoment]
  rw [hq]
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (hsm i).symm
  change c i * m i = c i * f i x
  rw [hf]

/-- At positive spatial derivative order any macroscopic velocity
moment is controlled by the macroscopic gradient norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_spatialMomentCLM_macro_le_gradient
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ψ : S) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : order a ≤ N), a ≠ 0 →
      ‖spatialMomentCLM ψ ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩ (spatialMacroPart hK
        u)‖ₑ ≤
        C * spatialMacroCoefficientGradient u := by
  let c (i : I) := ∫ v, macroBasis 0 1 i v * ψ v
  refine ⟨∑ i, ‖c i‖ₑ, ENNReal.sum_ne_top.mpr (fun _ _ => enorm_ne_top), fun u a ha ha₀ => ?_⟩
  rw [spatialMomentCLM_macro_sum, Finset.sum_mul]
  exact (enorm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => enorm_smul_le.trans
      (mul_le_mul' le_rfl (enorm_spatialMacroMoment_le_gradient u a ha ha₀ i)))

/-- The conserved macroscopic flux uses positive-order coefficients
only, without any bound on the undifferentiated macroscopic modes. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_spatialFluxDivergenceCLM_macro_le_gradient
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ψ : S) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : order a < N),
      ‖spatialFluxDivergenceCLM ψ ha (spatialMacroPart hK u)‖ₑ ≤
        C * spatialMacroCoefficientGradient u := by
  choose C hC hBound using fun j : Fin 3 =>
    hK.exists_enorm_spatialMomentCLM_macro_le_gradient (velocityCoordinateTest j ψ) (N := N)
  refine ⟨∑ j, C j, ENNReal.sum_ne_top.mpr (fun j _ => hC j), fun u a ha => ?_⟩
  have hOrder (j : Fin 3) : order (a + Pi.single j 1) ≤ N := by
    classical
    simp [order, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
    exact Nat.succ_le_of_lt ha
  have hNe (j : Fin 3) : a + Pi.single j 1 ≠ 0 := by
    intro he
    have h := congrFun he j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h
    omega
  unfold spatialFluxDivergenceCLM
  simp only [sum_apply, Finset.sum_mul]
  exact (enorm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => hBound j u _ (hOrder j) (hNe j))

/-- The complete flux divergence on the spatial graph is controlled by
the macroscopic gradient and the microscopic collision norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_spatialFluxDivergenceCLM_le_gradient_micro
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ψ : S) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : order a < N),
      ‖spatialFluxDivergenceCLM ψ ha u‖ₑ ≤
        C * (spatialMacroCoefficientGradient u + ‖(spatialMicroPart hK u).coordinates.snd‖ₑ) := by
  obtain ⟨C, hC, hMacro⟩ := hK.exists_enorm_spatialFluxDivergenceCLM_macro_le_gradient ψ (N := N)
  obtain ⟨B, hB, hMicro⟩ := hK.exists_enorm_spatialFluxDivergenceCLM_micro_le ψ (N := N)
  refine ⟨C + B, ENNReal.add_ne_top.mpr ⟨hC, hB⟩, fun u a ha => ?_⟩
  let F := spatialFluxDivergenceCLM (K := K) ψ ha
  let p := spatialMacroPart hK u
  let m := spatialMicroPart hK u
  have he : p + m = u := by change p + (u - p) = u; abel
  change ‖F u‖ₑ ≤ _
  have hf : F u = F p + F m := (congrArg F he.symm).trans (map_add _ _ _)
  rw [hf, mul_add]
  exact enorm_add_le_of_le ((hMacro u a ha).trans (mul_le_mul' le_self_add le_rfl))
    ((hMicro u a ha).trans (mul_le_mul' le_add_self le_rfl))

end KineticTheory.Boltzmann

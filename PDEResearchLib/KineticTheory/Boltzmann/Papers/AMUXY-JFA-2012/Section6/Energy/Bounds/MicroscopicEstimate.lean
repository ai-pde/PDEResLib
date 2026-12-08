import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LocalForwardEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.NonlinearEnergy

/-!
# The integrated microscopic energy estimate (6.9)

Lemma 6.4 (p. 996): under the assumptions of Theorem 1.4, for `N ≥ 3`,
`d/dt E_N + ‖g₂‖²_{X^N} ≲ E_N^{1/2} D_N`. It is obtained from the energy identity (6.10), the
microscopic coercivity and the nonlinear bound (6.11). For the local solution, the energy identity
is only available as the forward inequality of `Energy/Forward`, so the estimate is proved in
integrated form.

## Main results

* `integrable_spatialMicroscopicDissipation`, `integrable_spatialMacroMicroDissipation`: time
  integrability of the dissipations.
* `exists_integrated_spatialMicroscopicEstimate`: the integrated form of (6.9).
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))
local notation "X" => smoothCollisionCore
local notation "I" => PhaseDerivativeIndex

/-- The microscopic part of the phase dissipation is integrable
in time for a local solution in the collision graph. -/
theorem integrable_spatialMicroscopicDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) :
    Integrable (fun t => spatialMicroscopicDissipation (u t)) μ := by
  let P := ContinuousLinearMap.id ℝ (W K N) - spatialMacroPartCLM hK N
  have hP : MemLp (fun t => P (u t)) 2 μ := P.comp_memLp' hu
  let D (t : ℝ) := phaseCollisionNorm (P (u t))
  have hD : MemLp D 2 μ := by
    refine MemLp.of_le_mul (F := W K N) hP (c := 1)
      (continuous_phaseCollisionNorm.comp_aestronglyMeasurable hP.1) ?_
    exact ae_of_all _ fun t => by
      change ‖‖(P (u t)).coordinates.snd‖‖ ≤ 1 * ‖(P (u t)).coordinates‖
      rw [norm_norm, one_mul]
      exact WithLp.norm_snd_le _ (P (u t)).coordinates
  have hD₂ : Integrable (fun t => D t ^ 2) μ := hD.integrable_sq
  exact hD₂.congr (ae_of_all _ fun t => phaseCollisionNorm_spatialMicroPart_sq hK (u t))

/-- The macroscopic and microscopic dissipation sum is integrable on
the local time interval. -/
theorem integrable_spatialMacroMicroDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) :
    Integrable (fun t => spatialMacroMicroDissipation (u t)) μ := by
  have h := memLp_spatialMacroCoefficientGradient_toReal hu
  have h₂ : Integrable (fun t => (spatialMacroCoefficientGradient (u t)).toReal ^ 2)
    μ := h.integrable_sq
  exact h₂.add (integrable_spatialMicroscopicDissipation hK hu)

/-- Lemma 6.4, (6.9) (p. 996), in integrated form: if `u` satisfies the forward energy inequality
`‖u(t)‖² + 2 ∫₀ᵗ ∑_α (L ∂^α u, ∂^α u) ≤ E₀ + 2 ∫₀ᵗ Γ(u, u, u)` and `‖u(t)‖ ≤ M`, then
`‖u(t)‖² + c ∫₀ᵗ ‖g₂‖²_{X^N} ≤ E₀ + D M ∫₀ᵗ D_N(u)`. It combines the microscopic coercivity with the
nonlinear bound (6.11). -/
theorem exists_integrated_spatialMicroscopicEstimate
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : I (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : I (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : I (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ u v w, ‖Γ u v w‖ ≤
      C * (‖u.toEnergy‖ * phaseCollisionNorm v + phaseCollisionNorm u * ‖v.toEnergy‖) *
        phaseCollisionNorm w) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧
      ∀ {T E₀ : ℝ} {u : ℝ → W K N}, MemLp u 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ‖(u t).toEnergy‖ ^ 2 +
          2 * (∫ τ in 0..t, ‖spatialLinearizedEnergyMap hK N (u τ)‖ ^ 2) ≤
        E₀ + 2 * (∫ τ in 0..t, Γ (u τ) (u τ) (u τ))) →
      ∀ {M : ℝ}, (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ^ 2 +
        c * (∫ τ in 0..t, spatialMicroscopicDissipation (u τ)) ≤
        E₀ + D * M * (∫ τ in 0..t, spatialMacroMicroDissipation (u τ)) := by
  obtain ⟨c, hc, hCoer⟩ := hK.exists_spatialMicroscopicCoercivity hsoft L₁ L₂ h₁ h₂
  obtain ⟨D, hD, hNonlinear⟩ := exists_spatialNonlinearEnergy_le hK hsoft hγ hN Γ hΓ hC hBound
  refine ⟨2 * c, 2 * D, by positivity, by positivity, fun {T E₀ u} hu he {M} hM => ?_⟩
  let μ := volume.restrict (Ioo 0 T)
  have hC₀ (v : W K N) : c * spatialMicroscopicDissipation v ≤ ‖spatialLinearizedEnergyMap hK N
    v‖ ^ 2 := by
    rw [norm_spatialLinearizedEnergyMap_sq, ← spatialLinearizedEnergy_eq_graphSum hK hsoft L₁ L₂
      h₁ h₂]
    exact hCoer v
  have hMicro : Integrable (fun t => spatialMicroscopicDissipation (u t)) μ :=
    integrable_spatialMicroscopicDissipation hK hu
  have hFull : Integrable (fun t => spatialMacroMicroDissipation (u t)) μ :=
    integrable_spatialMacroMicroDissipation hK hu
  have hLinear₀ : MemLp (fun t => spatialLinearizedEnergyMap hK N (u t)) 2 μ :=
    (spatialLinearizedEnergyMap hK N).comp_memLp' hu
  have hLinear : Integrable (fun t => ‖spatialLinearizedEnergyMap hK N (u t)‖ ^ 2)
    μ := hLinear₀.norm.integrable_sq
  have hΓc : Continuous (fun u => Γ u u u) :=
    (Γ.continuous.clm_apply continuous_id).clm_apply continuous_id
  have hN₀ : AEStronglyMeasurable (fun t => Γ (u t) (u t) (u t)) μ :=
    hΓc.comp_aestronglyMeasurable hu.1
  have hNonlinear' : Integrable (fun t => Γ (u t) (u t) (u t)) μ := by
    refine (hFull.const_mul (D * M)).mono' hN₀ ?_
    filter_upwards [hM] with t ht
    refine (hNonlinear (u t)).trans ?_
    have hDD : 0 ≤ spatialMacroMicroDissipation (u t) := by
      rw [spatialMacroMicroDissipation, ← phaseCollisionNorm_spatialMicroPart_sq hK]
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD) hDD
  filter_upwards [he, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hT
  have hν : volume.restrict (Ioc 0 t) ≤ μ :=
    Measure.restrict_mono (Ioc_subset_Ioo_right hT.2) le_rfl
  have hLin : c * (∫ τ in 0..t, spatialMicroscopicDissipation (u τ)) ≤
      ∫ τ in 0..t, ‖spatialLinearizedEnergyMap hK N (u τ)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.1.le, intervalIntegral.integral_of_le hT.1.le,
      ← integral_const_mul]
    exact integral_mono (hMicro.mono_measure hν |>.const_mul c) (hLinear.mono_measure hν)
      (fun τ => hC₀ (u τ))
  have hNon : (∫ τ in 0..t, Γ (u τ) (u τ) (u τ)) ≤
      D * M * (∫ τ in 0..t, spatialMacroMicroDissipation (u τ)) := by
    rw [intervalIntegral.integral_of_le hT.1.le, intervalIntegral.integral_of_le hT.1.le,
      ← integral_const_mul]
    refine integral_mono_ae (hNonlinear'.mono_measure hν)
      ((hFull.mono_measure hν).const_mul (D * M)) ?_
    filter_upwards [ae_mono hν hM] with τ hτ
    refine (le_abs_self _).trans ((hNonlinear (u τ)).trans ?_)
    have hDD : 0 ≤ spatialMacroMicroDissipation (u τ) := by
      rw [spatialMacroMicroDissipation, ← phaseCollisionNorm_spatialMicroPart_sq hK]
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hD) hDD
  linarith only [hLin, hNon, ht]

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Pairings.NonlinearDecomposition
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Pairings.MacroMacroPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Pairings.MixedSpatialPairing

/-!
# The nonlinear energy bound of (6.11)

Estimate (6.11) (p. 996): for `|α| ≤ N` and `N ≥ 3`, `|(∂^α_x Γ(g, g), ∂^α_x g)| ≲ E_N^{1/2} D_N`.
The paper writes `g = g₁ + g₂` and estimates the four terms `J¹¹, J¹², J²¹, J²²` (pp. 996–999). This
file assembles the decomposition of `Energy/Pairings` into the bound on the signed nonlinear work in
the forward energy inequality.

## Main results

* `spatialMacroMicroDissipation`: the dissipation `D_N`, with the ordinary norms of the
  differentiated macroscopic coefficients and the microscopic dissipation.
* `exists_spatialNonlinearEnergy_le`: the estimate (6.11).
-/

open MeasureTheory PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))
local notation "X" => smoothCollisionCore
local notation "I" => PhaseDerivativeIndex

/-- Dissipation for the unweighted spatial energy, with the finite sum
of the ordinary norms of the differentiated macroscopic coefficients. -/
def spatialMacroMicroDissipation {K : CollisionKernel 3} {N : ℕ} (u : W K N) : ℝ :=
  (spatialMacroCoefficientGradient u).toReal ^ 2 + spatialMicroscopicDissipation u

/-- The estimate (6.11) (p. 996), summed over `|α| ≤ N`: for `N ≥ 3`,
`|∑_{|α|≤N} (∂^α_x Γ(g, g), ∂^α_x g)| ≤ D ‖g‖_{H^N_x L²_v} D_N(g)`, where `D_N` is the macroscopic
gradient plus microscopic dissipation. This is the bound `≲ E_N^{1/2} D_N` of the paper. -/
theorem exists_spatialNonlinearEnergy_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : I (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ u v w, ‖Γ u v w‖ ≤
      C * (‖u.toEnergy‖ * phaseCollisionNorm v + phaseCollisionNorm u * ‖v.toEnergy‖) *
        phaseCollisionNorm w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : W K N, ‖Γ u u u‖ ≤ D * ‖u.toEnergy‖ * spatialMacroMicroDissipation u
      := by
  obtain ⟨C₁, hC₁, hMacro⟩ := hK.exists_spatialEnergyGraphPairing_macroMacro_le hsoft hγ hN
  obtain ⟨C₂, hC₂, hMixed⟩ := hK.exists_spatialEnergyGraphPairing_mixed_le hsoft hγ hN
  obtain ⟨C₃, hC₃, hMicro⟩ := hK.exists_spatialMicroscopicSelfEnergy_le Γ hC hBound
  obtain ⟨A, hA, hP⟩ := hK.exists_norm_spatialMacroPart_le (N := N)
  refine ⟨C₁ + 2 * C₂ * A + C₃, by positivity, fun u => ?_⟩
  let a := spatialMacroPart hK u
  let m := spatialMicroPart hK u
  let D := (spatialMacroCoefficientGradient u).toReal
  let M := phaseCollisionNorm m
  let U := ‖u.toEnergy‖
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := norm_nonneg _
  have hU : 0 ≤ U := norm_nonneg _
  have ha : ‖a.toEnergy‖ ≤ A * U := a.norm_toEnergy_le.trans (hP u)
  have h₁ : ‖Γ a a m‖ ≤ C₁ * U * D * M := by
    rw [spatialEnergyCollisionForm_eq_graphPairing hK hsoft hγ hN Γ hΓ]
    exact hMacro u m
  have hMix : C₂ * ‖a.toEnergy‖ * M * M ≤ C₂ * A * U * M ^ 2 := by
    calc
      _ ≤ C₂ * (A * U) * M * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha hC₂) hM) hM
      _ = _ := by ring
  have h₂ : ‖Γ a m m‖ ≤ C₂ * A * U * M ^ 2 := by
    rw [spatialEnergyCollisionForm_eq_graphPairing hK hsoft hγ hN Γ hΓ]
    exact (hMixed u m m).1.trans hMix
  have h₃ : ‖Γ m a m‖ ≤ C₂ * A * U * M ^ 2 := by
    rw [spatialEnergyCollisionForm_eq_graphPairing hK hsoft hγ hN Γ hΓ]
    exact (hMixed u m m).2.trans hMix
  have h₄ : ‖Γ m m m‖ ≤ C₃ * U * M ^ 2 := by
    rw [show M ^ 2 = spatialMicroscopicDissipation u from phaseCollisionNorm_spatialMicroPart_sq
      hK u]
    exact hMicro u
  have hY : D * M ≤ D ^ 2 + M ^ 2 := by nlinarith [sq_nonneg (D - M), sq_nonneg D, sq_nonneg M]
  rw [spatialNonlinearEnergy_macroMicro hK hsoft hγ hN Γ hΓ]
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans ?_
  rw [spatialMacroMicroDissipation, ← phaseCollisionNorm_spatialMicroPart_sq hK u]
  change C₁ * U * D * M + C₂ * A * U * M ^ 2 + C₂ * A * U * M ^ 2 + C₃ * U * M ^ 2 ≤
    (C₁ + 2 * C₂ * A + C₃) * U * (D ^ 2 + M ^ 2)
  calc
    _ ≤ C₁ * U * (D ^ 2 + M ^ 2) + C₂ * A * U * M ^ 2 + C₂ * A * U * M ^ 2 +
        C₃ * U * M ^ 2 := by
      rw [mul_assoc (C₁ * U)]
      linarith only [mul_le_mul_of_nonneg_left hY (mul_nonneg hC₁ hU)]
    _ ≤ _ := by
      have hX : 0 ≤ (2 * C₂ * A + C₃) * U * D ^ 2 := by positivity
      linarith only [hX]

end KineticTheory.Boltzmann.AMUXY.JFA

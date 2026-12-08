import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.CommutatorAlternatives
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.ContinuousForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-!
# Real norm bounds for the weighted collision commutator

This file restates Corollary 3.15 (p. 972) with real-valued velocity norms: the integer Sobolev
factor `H¹` is measured by the equivalent sum of the `L²` norms of the function and of its gradient.
This is the form used in the proof of Proposition 4.6.

## Main results

* `IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le`: Corollary 3.15 in real norms.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "W" => gaussianLocalized (1 / 60) (by norm_num)

/-- The `L²` norm of the Schwartz derivative is the `L²` norm of the Fréchet derivative. -/
private theorem AMUXY.JFA.enorm_toLp_fderiv (g : S) :
    ‖(SchwartzMap.fderivCLM ℝ V ℝ g).toLp 2 volume‖ₑ = eLpNorm (fderiv ℝ (g : V → ℝ)) 2 volume := by
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  exact ((SchwartzMap.fderivCLM ℝ V ℝ g).coeFn_toLp 2 volume).mono fun v hv =>
    hv.trans (SchwartzMap.fderivCLM_apply ℝ g v)

/-- Corollary 3.15 in real velocity norms. The integer Sobolev factor uses
the equivalent sum of the velocity (L^2) and gradient (L^2) norms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : S) := ‖WeightedVelocityL2.ofSchwartz (b / 2) f‖
    let H (g : S) := ‖(BesselPotentialSpace.ofSchwartz
      ((U g).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ s 2)‖
    let G (g : S) := ‖(SchwartzMap.fderivCLM ℝ V ℝ (W g)).toLp 2 volume‖ +
      ‖(W g).toLp 2 volume‖
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ ≤ C *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g) +
          min (‖(U f).toLp ⊤ volume‖ * H g) (‖(U f).toLp 2 volume‖ * G g)) *
        ‖(hK.schwartzToVelocityDissipation h).1.snd‖ := by
  intro β a L H G
  obtain ⟨C, hC, hc⟩ := hK.exists_enorm_collisionWeightCommutator_le ℓ hℓ
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f g h => ?_⟩
  let Lₑ (b : ℝ) (f : S) := WeightedVelocityL2.ofSchwartz (b / 2) f
  let hₑ := (hK.schwartzToVelocityDissipation h).1.snd
  let Uinf := (U f).toLp ⊤ volume
  let Utwo := (U f).toLp 2 volume
  let B := (BesselPotentialSpace.ofSchwartz
    ((U g).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ s 2)
  let G₁ := (SchwartzMap.fderivCLM ℝ V ℝ (W g)).toLp 2 volume
  let G₀ := (W g).toLp 2 volume
  have hG₁ : ‖G₁‖ₑ ≠ ⊤ := enorm_ne_top
  have hG₀ : ‖G₀‖ₑ ≠ ⊤ := enorm_ne_top
  have ht (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : S) : eLpNorm u p volume = ‖u.toLp p volume‖ₑ :=
    (eLpNorm_congr_ae (u.coeFn_toLp p volume)).symm.trans (Lp.enorm_def _).symm
  have hh := hc f g h
  dsimp only at hh
  simp only [← WeightedVelocityL2.enorm_ofSchwartz, ← hK.enorm_schwartzToVelocityDissipation_snd,
    ← enorm_toLp_fderiv, ht ⊤ (U f), ht 2 (U f), ht 2 (W g)] at hh
  have hreal := commutatorRealBound_of_enorm_le hC (enorm_ne_top (x := hₑ))
    (product_enorm_ne_top (Lₑ β f) (Lₑ (a + β) g))
    (product_enorm_ne_top (Lₑ 0 f) (Lₑ (a + β) g))
    (product_enorm_ne_top (Lₑ β f) (Lₑ a g)) (product_enorm_ne_top Uinf B)
    (ENNReal.mul_ne_top (enorm_ne_top (x := Utwo)) (ENNReal.add_ne_top.mpr ⟨hG₁, hG₀⟩))
    (by simpa only [Lₑ, hₑ, Uinf, Utwo, B, G₁, G₀] using hh)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add hG₁ hG₀] at hreal
  simpa only [ENNReal.toReal_mul, toReal_enorm, Lₑ, hₑ, Uinf, Utwo, B, G₁, G₀, L, H, G] using hreal

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.QuadraticMacroMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
/-! # Macroscopic input pairs in AA (4.4) -/
open MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "W" => fun K n => PhaseDissipationSpace K (I n 0)
  (fun _ => ContinuousWeight.bracketRpow (Vel 3) 0)
local notation "Ix" => PhaseDerivativeIndex
/-- The macro–macro part of the differentiated collision moment in Lemma 4.3
costs one undifferentiated macroscopic energy and one macroscopic gradient. -/
theorem exists_hardMacroCollisionMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K n) (a b : Ix (I n 0)),
      (∑ i, (a.val + b.val) i) ≤ n → ∀ j : MacroMomentIdx,
      let M := hK.fixedTestCollisionBilin (hhard.trilinear_range hK) (macroMomentSchwartz j)
      let Q := testedSpatialComponents M (spatialMacroPart hK u) (spatialMacroPart hK u) a b
      MemLp Q 2 volume ∧ eLpNorm Q 2 volume ≤
        C * (‖u.toEnergy‖ₑ * spatialMacroCoefficientGradient u) := by
  let B (j : MacroMomentIdx) :=
    hK.fixedTestCollisionBilin (hhard.trilinear_range hK) (macroMomentSchwartz j)
  choose C hC h using fun j => hK.exists_eLpNorm_testedSpatialComponents_macro_le hn (B j)
  refine ⟨∑ j, C j, ENNReal.sum_ne_top.2 (fun j _ => hC j), fun u a b hab j => ?_⟩
  obtain ⟨h₂, hB⟩ := h j u a b hab
  exact ⟨h₂, hB.trans (mul_le_mul' (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ j)) le_rfl)⟩
end KineticTheory.Boltzmann.AMUXY.AA

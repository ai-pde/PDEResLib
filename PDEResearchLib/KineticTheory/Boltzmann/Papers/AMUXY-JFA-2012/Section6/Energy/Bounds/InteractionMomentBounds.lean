import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.MomentumInteraction

/-!
# The differentiated moment factors in the interaction estimates

The interaction functional of Lemma 6.3 pairs the moments `r = (g₂, e*)` of the microscopic part
with gradients of the macroscopic coefficients `A = (a, b, c)`. When the full moment of `g` appears
instead of the moment of `g₂`, the difference is a moment of the macroscopic part `g₁`. This file
shows that in the cubic and momentum stress rows of (6.3) the macroscopic contribution vanishes, so
only the microscopic field enters, while the linear row also contains the momentum gradient of the
macroscopic field. The resulting factors are bounded by the microscopic dissipation, as in (6.5).

## Main results

* `IsPowerLawNonCutoff.exists_enorm_interactionMomentGradientBounds`: the moment gradient bounds.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => Fin 3 → ℕ
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)

/-- The moment of the full field minus the moment of its macroscopic part is the moment of its
microscopic part. -/
private theorem AMUXY.JFA.totalMoment_sub_macro {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) :
    spatialMomentCLM (macroMomentDual i) a u -
      spatialMomentCLM (macroMomentDual i) a (spatialMacroPart hK u) =
        spatialMomentCLM (macroMomentDual i) a (spatialMicroPart hK u) :=
  (map_sub _ _ _).symm

/-- The momentum stress combination of the moments only sees the microscopic part: the macroscopic
part `(a + b·v + c|v|²) μ^{1/2}` has vanishing stress moments. -/
private theorem AMUXY.JFA.totalStress_eq_micro {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N)
    (a : Ix (derivativeOrders N 0)) (i j : Fin 3) :
    macroMomentumStressL2 (fun k => spatialMomentCLM (macroMomentDual k) a u) i j =
      macroMomentumStressL2 (fun k => spatialMomentCLM (macroMomentDual k) a (spatialMicroPart hK
        u))
        i j := by
  have he := congrArg (fun f : MacroMomentIdx → Z => macroMomentumStressL2 f i j)
    (funext (totalMoment_sub_macro hK u a))
  rw [macroMomentumStressL2_sub, macroMomentumStressL2_spatialMomentCLM_macro_eq_zero,
    sub_zero] at he
  exact he

/-- If `r − p = m` and `‖m‖ ≤ C`, then `‖r‖ ≤ ‖p‖ + C`. -/
private theorem AMUXY.JFA.enorm_le_of_moment_sub_eq {r p m : Z} {C : ℝ≥0∞}
    (h : r - p = m) (hm : ‖m‖ₑ ≤ C) : ‖r‖ₑ ≤ ‖p‖ₑ + C := by
  rw [eq_add_of_sub_eq h]
  exact (enorm_add_le_of_le hm le_rfl).trans_eq (add_comm _ _)


section

attribute [local irreducible] spatialEnergyMomentCLM spatialMacroPolynomialCLM macroMomentumStressL2

/-- In the cubic and momentum stress rows the tested gradient comes
from the microscopic field. The linear row additionally contains the
momentum gradient of the macroscopic field. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_interactionMomentGradientBounds
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : (∑ k, a k) < N) (i j : Fin 3),
      let D := ‖(spatialMicroPart hK u).coordinates.snd‖ₑ
      ‖spatialMomentGradientCLM ha (macroMomentDual (.cubic j)) j u.toEnergy‖ₑ ≤ C * D ∧
      ‖spatialMomentGradientCLM ha (macroMomentDual (.linear j)) j u.toEnergy‖ₑ ≤
        ‖spatialMacroPolynomialGradient ha u.toEnergy (.mom j) j‖ₑ + C * D ∧
      ‖macroMomentumStressL2 (fun k => spatialMomentGradientCLM ha (macroMomentDual k) j u.toEnergy)
          i j‖ₑ ≤ C * D := by
  choose C hC hBound using fun k : MacroMomentIdx =>
    hK.exists_enorm_spatialMomentCLM_micro_le (macroMomentDual k) (N := N)
  let B := ∑ k, C k
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ => hC k
  refine ⟨6 * B, ENNReal.mul_ne_top (by norm_num) hB, fun u a ha i j => ?_⟩
  intro D
  let l : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex (a + Pi.single j 1),
    momentSpatialIndex_mem (spatialOrder_add_single_le ha j)⟩
  have hM (k : MacroMomentIdx) :
      ‖spatialMomentCLM (macroMomentDual k) l (spatialMicroPart hK u)‖ₑ ≤ B * D :=
    (hBound k l u).trans (mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => bot_le)
      (Finset.mem_univ k)) le_rfl)
  have hC' : B * D ≤ (6 * B) * D := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left' (by norm_num)
  obtain ⟨hCubic, hLinear⟩ := spatialMomentCLM_macro_cubic_linear hK u l j
  have ht₁ := totalMoment_sub_macro hK u l (.cubic j)
  have ht₂ := totalMoment_sub_macro hK u l (.linear j)
  rw [hCubic, sub_zero] at ht₁
  rw [hLinear] at ht₂
  refine ⟨?_, ?_, ?_⟩
  · change ‖spatialMomentCLM (macroMomentDual (.cubic j)) l u‖ₑ ≤ _
    rw [ht₁]
    exact (hM _).trans hC'
  · change ‖spatialMomentCLM (macroMomentDual (.linear j)) l u‖ₑ ≤
      ‖spatialMacroPolynomialCLM l (.mom j) u.toEnergy‖ₑ + _
    exact enorm_le_of_moment_sub_eq ht₂ ((hM (.linear j)).trans hC')
  · change ‖macroMomentumStressL2 (fun k => spatialMomentCLM (macroMomentDual k) l u) i j‖ₑ ≤ _
    have he := congrArg enorm (totalStress_eq_micro hK u l i j)
    exact he.le.trans ((enorm_macroMomentumStressL2_le _ i j hM).trans_eq (mul_assoc _ _ _).symm)

end

end KineticTheory.Boltzmann

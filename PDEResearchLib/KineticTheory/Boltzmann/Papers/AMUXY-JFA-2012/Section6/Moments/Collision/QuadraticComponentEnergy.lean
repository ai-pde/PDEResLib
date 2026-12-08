import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.CollisionMomentMap

/-!
# The macro–micro bound for each term of the quadratic moment (6.6)

Following the proof of (6.6) (pp. 993–994), each Leibniz term of `∂^α h` is split by `g = g₁ + g₂`
into four terms `H(ij)`. The term `H(11)` uses Lemma 6.1, the mixed and microscopic terms use (6.7).
This file combines the four bounds into
`‖∂^α h‖ ≲ ‖g‖_{H^N_x L²_v} (‖∇_x A‖_{H^{N−1}} + ‖g₂‖_{X^N})`.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_quadraticMomentComponentCLM_le`: the two norm allocations.
* `IsPowerLawNonCutoff.exists_enorm_quadraticMomentComponentCLM_self_le`: the bound for one
  quadratic term.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The two norm allocations for a component moment, in the spatial L² type. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_quadraticMomentComponentCLM_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : W K N) (a b : Ix (derivativeOrders N 0))
      (hab : (∑ j, (a.val + b.val) j) ≤ N) (i : MacroMomentIdx),
      let Q := hK.quadraticMomentComponentCLM hsoft hγ hN a b hab i u v
      ‖Q‖ₑ ≤ C * (‖u.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ) ∧
      ‖Q‖ₑ ≤ C * (‖u.coordinates.snd‖ₑ * ‖v.toEnergy‖ₑ) := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_fixedTestCollisionBilin_spatialComponents_le hsoft hγ hN
  refine ⟨C, hC, fun u v a b hab i => ?_⟩
  intro Q
  rw [Lp.enorm_def, eLpNorm_congr_ae (hK.quadraticMomentComponentCLM_ae hsoft hγ hN a b hab i u v)]
  exact (hBound u v a b hab i).2

/-- The macroscopic and microscopic parts are bounded in energy by the full energy. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialProjection_energy_norms
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W K N,
      ‖(spatialMacroPart hK u).toEnergy‖ₑ ≤ C * ‖u.toEnergy‖ₑ ∧
      ‖(spatialMicroPart hK u).toEnergy‖ₑ ≤ C * ‖u.toEnergy‖ₑ := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_norm_spatialMacroPart_le (N := N)
  refine ⟨ENNReal.ofReal (1 + C), ENNReal.ofReal_ne_top, fun u => ?_⟩
  have hA := (spatialMacroPart hK u).norm_toEnergy_le.trans (hBound u)
  have hM : ‖(spatialMicroPart hK u).toEnergy‖ ≤ (1 + C) * ‖u.toEnergy‖ := by
    change ‖PhaseDissipationSpace.toEnergy (u - spatialMacroPart hK u)‖ ≤ _
    rw [map_sub, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right hA _)
  have hA' := hA.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1 + C) (norm_nonneg _))
  constructor
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + C)]
    exact ENNReal.ofReal_le_ofReal hA'
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + C)]
    exact ENNReal.ofReal_le_ofReal hM

/-- Expansion of a bilinear diagonal: `B(a + m, a + m) = B(a, a) + B(a, m) + B(m, a) + B(m, m)`. -/
private theorem AMUXY.JFA.bilin_diagonal_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] Z) (a m : E) :
    B (a + m) (a + m) = B a a + B a m + B m a + B m m := by
  simp only [map_add, add_apply]
  abel

/-- One quadratic Leibniz term is bounded by ordinary spatial energy
times the sum of the macroscopic gradient and microscopic dissipation. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_quadraticMomentComponentCLM_self_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (i : MacroMomentIdx) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a b : Ix (derivativeOrders N 0))
      (hab : (∑ j, (a.val + b.val) j) ≤ N),
      ‖hK.quadraticMomentComponentCLM hsoft hγ hN a b hab i u u‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
          ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)) := by
  obtain ⟨P, hP, hProj⟩ := hK.exists_spatialProjection_energy_norms (N := N)
  obtain ⟨C, hC, hBound⟩ := hK.exists_enorm_quadraticMomentComponentCLM_le hsoft hγ hN
  let B := hK.fixedTestCollisionBilin hγ (macroMomentSchwartz i)
  obtain ⟨A, hA, hMacro⟩ := hK.exists_eLpNorm_testedSpatialComponents_macro_le hN B
  refine ⟨A + (C * P + C * P + C * P), by finiteness, fun u a b hab => ?_⟩
  let p := spatialMacroPart hK u
  let m := spatialMicroPart hK u
  let Q := hK.quadraticMomentComponentCLM hsoft hγ hN a b hab i
  let D := ‖m.coordinates.snd‖ₑ
  let E := ‖u.toEnergy‖ₑ
  let X := spatialMacroCoefficientGradient u
  have he : p + m = u := by
    change p + (u - p) = u
    abel
  have hpp : ‖Q p p‖ₑ ≤ A * (E * X) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (hK.quadraticMomentComponentCLM_ae hsoft hγ hN a b hab i p
      p)]
    exact (hMacro u a b hab).2
  have hpm : ‖Q p m‖ₑ ≤ (C * P) * (E * D) := by
    exact (hBound p m a b hab i).1.trans ((mul_le_mul' le_rfl
      (mul_le_mul' (hProj u).1 le_rfl)).trans_eq (by ac_rfl))
  have hmp : ‖Q m p‖ₑ ≤ (C * P) * (E * D) := by
    exact (hBound m p a b hab i).2.trans ((mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (hProj u).1)).trans_eq (by ac_rfl))
  have hmm : ‖Q m m‖ₑ ≤ (C * P) * (E * D) := by
    exact (hBound m m a b hab i).1.trans ((mul_le_mul' le_rfl
      (mul_le_mul' (hProj u).2 le_rfl)).trans_eq (by ac_rfl))
  change ‖Q u u‖ₑ ≤ _
  have hQ : Q u u = Q p p + Q p m + Q m p + Q m m :=
    (congrArg₂ (fun f g => Q f g) he.symm he.symm).trans (bilin_diagonal_add Q p m)
  rw [hQ]
  calc
    _ ≤ A * (E * X) + (C * P) * (E * D) + (C * P) * (E * D) + (C * P) * (E * D) :=
      enorm_add_le_of_le (enorm_add_le_of_le (enorm_add_le_of_le hpp hpm) hmp) hmm
    _ ≤ _ := by
      calc
        _ = A * (E * X) + (C * P + C * P + C * P) * (E * D) := by ring
        _ ≤ (A + (C * P + C * P + C * P)) * (E * X) +
            (A + (C * P + C * P + C * P)) * (E * D) :=
          add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
        _ = (A + (C * P + C * P + C * P)) * (E * X + E * D) := (mul_add _ _ _).symm
        _ = _ := by rw [← mul_add E]

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ComponentScaling
/-! # The nonlinear pairing in the equivalent norm of the velocity hierarchy -/
open PDEResLib
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "Ix" => PhaseDerivativeIndex
local notation "I" => derivativeOrders
local notation "S" => smoothCollisionCore
local notation "W" => PhaseDissipationSpace
local notation "N" => phaseCollisionNorm
local notation "G" => fixedDissipationCore
private theorem exists_unscaleDissipation_norm_le {K : CollisionKernel 3}
    {J : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3}
    (c : PhaseMultiIndex 3 3 → ℝ) (hc : ∀ a, 0 < c a) :
    let E := scaleDissipationEquiv (K := K) («I» := J) (w := w) c hc
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u, N (E.symm u) ≤ R * N u := by
  intro E
  let B := ∑ a : Ix J, (c a.val)⁻¹ ^ (2 : ℕ)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨√B, Real.sqrt_nonneg _, fun u => ?_⟩
  have hCoord (a : Ix J) : ‖(E.symm u).coordinates.snd a‖ ≤ (c a.val)⁻¹ * N u := by
    have h := scaleDissipation_component c hc (E.symm u) a
    change (E (E.symm u)).coordinates.snd a = _ at h
    rw [E.apply_symm_apply] at h
    have hEq := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg (hc _).le] at hEq
    have hle := PiLp.norm_apply_le u.coordinates.snd a
    unfold phaseCollisionNorm
    apply (le_inv_mul_iff₀ (hc _)).2
    rwa [← hEq]
  rw [show N (E.symm u) = ‖(E.symm u).coordinates.snd‖ from rfl, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hB, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hCoord a) 2
/-- Assemble the differentiated form with the same coefficients as the linear
energy and transport. The bound uses only the fixed-weight energy and graph. -/
theorem exists_scaledFixedCollisionForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ)
    (c : PhaseMultiIndex 3 3 → ℝ) (hc : ∀ a, 0 < c a) :
    let w : PhaseWeight 3 3 := fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ
    let Y := W K (I n n) (scalePhaseWeight c hc w)
    let core (f : S) := scaleDissipation c hc (G hK n ℓ f)
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Γ : Y →L[ℝ] Y →L[ℝ] Y →L[ℝ] ℝ,
      (∀ f g h, ‖Γ f g h‖ ≤ C * ‖f.toEnergy‖ * N g * N h) ∧
      ∀ f g h : S, Γ (core f) (core g) (core h) =
        ∑ a : Ix (I n n), c a.val ^ 2 * collisionFixedComponentCore hK a.val ℓ f g h := by
  intro w Y core
  let X := FixedDissipation K n ℓ
  let T := scaleDissipationEquiv (K := K) («I» := I n n) (w := w) c hc
  let E := scaleEnergyEquiv («I» := I n n) (w := w) c hc
  let U : Y →L[ℝ] X := T.symm.toContinuousLinearMap
  obtain ⟨R, hR, hN⟩ := exists_unscaleDissipation_norm_le (K := K) («J» := I n n) (w := w) c hc
  choose A hA F hF hCore using fun a : Ix (I n n) => exists_fixedCollisionComponent hK hhard hn hℓ a
  let D₀ := ∑ a : Ix (I n n), c a.val ^ 2 * A a
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hA a)
  letI : SeminormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : SeminormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let L : X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ := ∑ a, c a.val ^ 2 • F a
  have hL (f g h : X) : ‖L f g h‖ ≤ D₀ * ‖f.toEnergy‖ * N g * N h := by
    simp only [L, sum_apply, smul_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a, c a.val ^ 2 * (A a * ‖f.toEnergy‖ * N g * N h) := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hF a f g h) (sq_nonneg _)
      _ = _ := by
        simp only [D₀, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
  let A₃ : (X →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ Y X ℝ).flip U
  let A₂ : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] Y →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ Y X (Y →L[ℝ] ℝ)).flip U).comp
      (ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) (Y →L[ℝ] ℝ) A₃)
  let Γ := A₂.comp (L.comp U)
  let C := D₀ * ‖E.symm.toContinuousLinearMap‖ * R ^ 2
  refine ⟨C, by unfold C; positivity, Γ, fun f g h => ?_, fun f g h => ?_⟩
  · have hE (y : Y) : (U y).toEnergy = E.symm y.toEnergy := by
      apply E.injective
      rw [E.apply_symm_apply]
      change (T (T.symm y)).toEnergy = _
      rw [T.apply_symm_apply]
    have hEf : ‖(U f).toEnergy‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖f.toEnergy‖ := by
      rw [hE]
      exact E.symm.toContinuousLinearMap.le_opNorm _
    change ‖L (U f) (U g) (U h)‖ ≤ _
    refine (hL _ _ _).trans ?_
    calc
      _ ≤ D₀ * (‖E.symm.toContinuousLinearMap‖ * ‖f.toEnergy‖) * (R * N g) * (R * N h) := by
        have hg : 0 ≤ N g := norm_nonneg _
        have hh : 0 ≤ N h := norm_nonneg _
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hEf hD₀)
          (hN g) (norm_nonneg _) (by positivity)) (hN h) (norm_nonneg _) (by positivity)
      _ = _ := by unfold C; ring
  · change L (U (core f)) (U (core g)) (U (core h)) = _
    have hU (f : S) : U (core f) = G hK n ℓ f := T.symm_apply_apply _
    rw [hU, hU, hU]
    simp only [L, sum_apply, smul_apply, smul_eq_mul, hCore]
end KineticTheory.Boltzmann.AMUXY.AA

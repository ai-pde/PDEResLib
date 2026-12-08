import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.ParticleForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ComponentScaling
import PDEResearchLib.Toolkit.PDE.Continuation.EnergyHierarchy
/-! # Combining the velocity orders in the first linearized form -/
open MeasureTheory PDEResLib
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "Wbr" => ContinuousWeight.bracketRpow (Vel 3)
local notation "Aidx" => PhaseMultiIndex 3 3
/-- Absorb one coordinate of the lower-order remainder by Young's inequality. -/
private theorem triangular_young {ι : Type*} [Fintype ι] (r : ι → ℕ) (i : ι)
    {B ε : ℝ} (hε : 0 < ε) (d : ι → ℝ) :
    let m : ℝ := Fintype.card ι
    let a := ε / (m + 1)
    B * (∑ j, if r j < r i then d j else 0) * d i ≤
      ε * d i ^ 2 + ∑ j, if r j < r i then (B ^ 2 / a) * d j ^ 2 else 0 := by
  intro m a
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have ham : m * a ≤ ε := by
    dsimp only [a]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < m + 1)]
    linarith only [hε]
  have hOne (j : ι) : B * (if r j < r i then d j else 0) * d i ≤
      a * d i ^ 2 + (if r j < r i then (B ^ 2 / a) * d j ^ 2 else 0) := by
    split_ifs
    · apply le_of_mul_le_mul_right _ ha
      rw [add_mul, show B ^ 2 / a * d j ^ 2 * a = B ^ 2 * d j ^ 2 by field_simp]
      nlinarith only [sq_nonneg (a * d i - B * d j),
        sq_nonneg (a * d i), sq_nonneg (B * d j)]
    · simp only [mul_zero, zero_mul, add_zero]
      positivity
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hOne j
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
  exact hSum.trans (add_le_add (mul_le_mul_of_nonneg_right ham (sq_nonneg (d i))) le_rfl)
/-- A positive combination of the fixed-weight differentiated forms
controls the corresponding combination of the dissipations in Theorem 3.5. -/
theorem exists_particleFixedHierarchy {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    let F := fixedDissipationCore hK n ℓ
    ∃ η : Ix (I n n) → ℝ, (∀ a, 0 < η a) ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∃ L : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] ℝ,
        (∀ f h : S, L (F f) (F h) =
          ∑ a, η a * FixedCollisionInput.first.energyComponentCore hK a.val ℓ f h) ∧
        ∀ u, (1 / 80 : ℝ) * (∑ a, η a * ‖u.coordinates.snd a‖ ^ 2) -
          A * ‖u.toEnergy‖ ^ 2 ≤ L u u := by
  intro F
  choose A B hA hB P hCore hDiag using fun a : Ix (I n n) =>
    exists_particleFixedComponent hK hℓ a
  let r (a : Ix (I n n)) := velocityOrder a.val
  let m : ℝ := Fintype.card (Ix (I n n))
  let ε : ℝ := 1 / 40
  let α := ε / (m + 1)
  let C (i _ : Ix (I n n)) : ℝ := B i ^ 2 / α
  have hα : 0 < α := by unfold α ε m; positivity
  have hY (i : Ix (I n n)) (u : W K n ℓ) :
      B i * (∑ j, if r j < r i then ‖u.coordinates.snd j‖ else 0) * ‖u.coordinates.snd i‖ ≤
        ε * ‖u.coordinates.snd i‖ ^ 2 +
          ∑ j, if r j < r i then C i j * ‖u.coordinates.snd j‖ ^ 2 else 0 := by
    exact triangular_young r i (B := B i)
      (by norm_num [ε] : 0 < ε) (fun j => ‖u.coordinates.snd j‖)
  obtain ⟨η, hη, hTri⟩ := exists_pos_weights_triangular_le r C
    (fun _ _ => div_nonneg (sq_nonneg _) hα.le) (by norm_num : (0 : ℝ) < 1 / 80)
  refine ⟨η, hη, ∑ a, η a * A a,
    Finset.sum_nonneg (fun a _ => mul_nonneg (hη a).le (hA a)), ∑ a, η a • P a, ?_, ?_⟩
  · intro f h
    simp only [sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [show P a (F f) (F h) = _ from hCore a f h]
  · intro u
    let D (a : Ix (I n n)) := ‖u.coordinates.snd a‖ ^ 2
    have hAll (i : Ix (I n n)) :
        (1 / 40 : ℝ) * D i - A i * ‖u.toEnergy‖ ^ 2 -
          (∑ j, if r j < r i then C i j * D j else 0) ≤ P i u u := by
      have h₁ := hY i u
      have h₂ := hDiag i u
      change _ ≤ _ at h₂
      dsimp only [r, D, ε] at h₁ ⊢
      linarith only [h₁, h₂]
    have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hAll i) (hη i).le
    have hdSum : (∑ i, η i * ((1 / 40 : ℝ) * D i)) = 1 / 40 * ∑ i, η i * D i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have heSum : (∑ i, η i * (A i * ‖u.toEnergy‖ ^ 2)) =
        (∑ i, η i * A i) * ‖u.toEnergy‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib] at hSum
    rw [hdSum, heSum] at hSum
    simp only [sum_apply, smul_apply, smul_eq_mul]
    change 1 / 80 * (∑ i, η i * D i) - _ ≤ _
    linarith only [hSum, hTri D (fun _ => sq_nonneg _)]
/-- The hierarchy coefficients are realized in the pivot and collision norm.
The linearized operator keeps the paper's tested action in each coordinate. -/
theorem exists_scaledParticleForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ (c : Aidx → ℝ) (hc : ∀ a, 0 < c a),
      let wt := scalePhaseWeight c hc (fun _ => Wbr ℓ)
      let W' := PhaseDissipationSpace K (I n n) wt
      let F (f : S) := scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
      ∃ A : ℝ, 0 ≤ A ∧ ∃ L : W' →L[ℝ] W' →L[ℝ] ℝ,
        (∀ f h : S, L (F f) (F h) =
          ∑ a : Ix (I n n), c a.val ^ 2 *
            FixedCollisionInput.first.energyComponentCore hK a.val ℓ f h) ∧
        ∀ u, (1 / 80 : ℝ) * phaseCollisionNorm u ^ 2 - A * ‖u.toEnergy‖ ^ 2 ≤ L u u := by
  classical
  obtain ⟨η, hη, A, hA, L, hCore, hDiag⟩ := exists_particleFixedHierarchy hK (n := n) hℓ
  let c (a : Aidx) : ℝ := if ha : a ∈ (I n n).indices then Real.sqrt (η ⟨a, ha⟩) else 1
  have hc (a : Aidx) : 0 < c a := by
    unfold c
    split_ifs with ha
    · exact Real.sqrt_pos.2 (hη ⟨a, ha⟩)
    · exact one_pos
  have hcSq (a : Ix (I n n)) : c a.val ^ 2 = η a := by
    simp only [c, dif_pos a.property]
    exact Real.sq_sqrt (hη a).le
  let E := scaleEnergyEquiv («I» := I n n) (w := fun _ => Wbr ℓ) c hc
  let S₀ := scaleDissipationEquiv (K := K) («I» := I n n) (w := fun _ => Wbr ℓ) c hc
  let W' := PhaseDissipationSpace K (I n n) (scalePhaseWeight c hc (fun _ => Wbr ℓ))
  let Q : (W K n ℓ →L[ℝ] ℝ) →L[ℝ] W' →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ W' (W K n ℓ) ℝ).flip S₀.symm.toContinuousLinearMap
  let L' := Q.comp (L.comp S₀.symm.toContinuousLinearMap)
  refine ⟨c, hc, A * ‖E.symm.toContinuousLinearMap‖ ^ 2, by positivity, L', ?_, ?_⟩
  · intro f h
    change L (S₀.symm (S₀ (fixedDissipationCore hK n ℓ f)))
      (S₀.symm (S₀ (fixedDissipationCore hK n ℓ h))) = _
    rw [S₀.symm_apply_apply, S₀.symm_apply_apply, hCore]
    simp only [hcSq]
  · intro u
    let v := S₀.symm u
    have hv : S₀ v = u := S₀.apply_symm_apply _
    have hD : phaseCollisionNorm u ^ 2 = ∑ a : Ix (I n n), η a * ‖v.coordinates.snd a‖ ^ 2 := by
      rw [← hv, phaseCollisionNorm, PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro a _
      change ‖(scaleDissipation c hc v).coordinates.snd a‖ ^ 2 = _
      rw [scaleDissipation_component, norm_smul, Real.norm_of_nonneg (hc a.val).le, mul_pow, hcSq]
    have hE : ‖v.toEnergy‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖u.toEnergy‖ := by
      have he : E v.toEnergy = u.toEnergy := congrArg (fun z : W' => z.toEnergy) hv
      have h := E.symm.toContinuousLinearMap.le_opNorm u.toEnergy
      rw [← he, ContinuousLinearEquiv.coe_coe, E.symm_apply_apply, he] at h
      exact h
    have hErr := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hE 2) hA
    rw [mul_pow, ← mul_assoc] at hErr
    rw [hD]
    exact (sub_le_sub_left hErr _).trans (hDiag v)
end KineticTheory.Boltzmann.AMUXY.AA

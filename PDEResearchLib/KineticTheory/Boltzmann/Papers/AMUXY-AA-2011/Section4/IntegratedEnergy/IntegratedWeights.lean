import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.SpatialWork
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Interaction.MacroscopicEstimate
import PDEResearchLib.Toolkit.PDE.Continuation.EnergyHierarchy
/-! # Summing the fixed-weight component inequalities in (4.10) -/
open Filter MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "W" => FixedDissipation
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
/-- Triangular absorption for the weighted work. The remaining errors are paid by the spatial
inequality or carry the small energy factor. -/
theorem exists_summedFixedWork_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (B : (a : Ix (I n n)) → FixedComponentForms hK ℓ ℓ a) :
    ∃ (η : Ix (I n n) → ℝ) (c C : ℝ), (∀ a, 0 < η a) ∧ 0 < c ∧ 0 ≤ C ∧ ∀ u : W K n ℓ,
      let R := spatialDissipationRestriction hK (fun _ _ => hℓ) u
      (∑ a, η a * fixedSelectedWork hK hℓ a (B a) u) +
        c * (∑ a, fixedSelectedDissipation hK hℓ a u) ≤ C *
        (spatialDissipationSum hK R ^ 2 + ‖u.toEnergy‖ * fixedEnergyEnvelope hK hℓ u) := by
  choose C hC hB using fun a => exists_fixedSelectedWork_le hK hhard hℓ hn a (B a)
  let A := ∑ a, C a
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => hC a
  obtain ⟨η, hη, hAbs⟩ := exists_pos_weights_energy_combination
    (fun a : Ix (I n n) => velocityOrder a.val) (fun _ _ => A) (fun _ _ => hA)
    (θ := 1 / 80) (by norm_num)
  let L := ∑ a, (η a)⁻¹
  have hL : 0 ≤ L := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hη a).le
  refine ⟨η, 1 / (80 * (1 + L)), (∑ a, η a) * A, hη, by positivity,
    mul_nonneg (Finset.sum_nonneg fun a _ => (hη a).le) hA, fun u => ?_⟩
  intro R
  let d (a : Ix (I n n)) := fixedSelectedDissipation hK hℓ a u
  let H := ∑ a, η a * d a
  let F := spatialDissipationSum hK R ^ 2 + ‖u.toEnergy‖ * fixedEnergyEnvelope hK hℓ u
  have hd (a) : 0 ≤ d a := sq_nonneg _
  have hF : 0 ≤ F := add_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _)
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => hd a)))
  have hBound := hAbs (fun a => fixedSelectedWork hK hℓ a (B a) u) (fun _ => 0) d
    (A * F) (1 / 40) hd (fun a => by
      have hLa : 0 ≤ ∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0 :=
        Finset.sum_nonneg fun b _ => by split_ifs <;> first | exact hd b | exact le_rfl
      have he := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := C) (fun b _ => hC b) (Finset.mem_univ a)) (add_nonneg hLa hF)
      have h := hB a u
      dsimp only at h
      rw [add_assoc] at h
      change _ ≤ C a *
        ((∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0) + F) at h
      refine (h.trans he).trans_eq ?_
      change A * ((∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0) + F) = _
      rw [mul_add, Finset.mul_sum, add_comm]
      simp only [mul_ite, mul_zero, zero_add])
  have hH : 0 ≤ H := Finset.sum_nonneg fun a _ => mul_nonneg (hη a).le (hd a)
  have hD : (∑ a, d a) ≤ L * H := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (le_inv_mul_iff₀ (hη a)).2 ?_
    exact Finset.single_le_sum (fun a _ => mul_nonneg (hη a).le (hd a)) (Finset.mem_univ a)
  have h' : 1 / (80 * (1 + L)) * (∑ a, d a) ≤ (1 / 80 : ℝ) * H := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hD, hH]
  norm_num at hBound
  linarith only [h', hBound]
/-- Sum time-integrated component identities, allowing arbitrary scalar energy weights. -/
theorem sum_component_energy_eq {ι : Type*} [Fintype ι] {T : ℝ} (η : ι → ℝ)
    {E : ι → ℝ → ℝ} {E₀ : ι → ℝ} {F : ι → ℝ → ℝ}
    (hF : ∀ a, IntegrableOn (F a) (Ioo 0 T))
    (he : ∀ a, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      E a t = E₀ a + 2 * ∫ s in 0..t, F a s) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∑ a, η a * E a t) = (∑ a, η a * E₀ a) + 2 * ∫ s in 0..t, ∑ a, η a * F a s := by
  filter_upwards [ae_all_iff.2 he, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    (intervalIntegrable_of_integrableOn_prefix htI (hF a)).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, ht, mul_add, Finset.sum_add_distrib,
    mul_left_comm (η _) 2, ← Finset.mul_sum]
end KineticTheory.Boltzmann.AMUXY.AA

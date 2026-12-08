import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DerivativeProduct
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.WeightRatios

/-! # Relative derivatives of slowly varying velocity weights

This file studies the slowly varying weight `⟨εv⟩^σ` used to conjugate the energy in the
construction of the weighted Riesz lift. Its derivatives satisfy `|∂^a ⟨εv⟩^σ| ≤ C ε^{|a|} ⟨εv⟩^σ`.
So after dividing by the weight itself, every relative derivative of positive order is `O(ε)` and
Lipschitz.

## Main definitions and results

* `scaledPhaseWeight`: `z ↦ ⟨ε v⟩^σ`.
* `exists_norm_iteratedFDeriv_scaledPhaseWeight_le`: the derivative bounds.
* `scaledRelativeDerivative`: `⟨εv⟩^{-σ} ∂^a ⟨εv⟩^σ`.
* `exists_scaledRelativeDerivative_bounds`: it is `O(ε^{|a|})` with Lipschitz constant `O(ε^{|a|})`.

## Proof outline

The derivative bounds come from those of `x ↦ ⟨x⟩^σ` (`exists_norm_iteratedFDeriv_bracket_rpow_le`)
and the chain rule for `v ↦ εv`, which contributes `ε` per derivative. For the relative derivative,
`∂^a ⟨εv⟩^σ` is bounded by `C ε^{|a|} ⟨εv⟩^σ`, and multiplying by `⟨εv⟩^{-σ}` cancels the weight.
Its Lipschitz constant comes from one more derivative of each factor.
-/

open PDEResLib
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3

/-! ### The scaled weight and its derivatives -/

/-- The bracket power `⟨ε v⟩^σ` with a scaled velocity argument, as a function on phase space. -/
def scaledPhaseWeight (ε σ : ℝ) (z : Phase) : ℝ :=
  bracket (ε • z.2) ^ σ

/-- The scaled weight is smooth. -/
theorem contDiff_scaledPhaseWeight (ε σ : ℝ) : ContDiff ℝ ∞ (scaledPhaseWeight ε σ) := by
  change ContDiff ℝ ∞ ((fun v : Vel 3 => bracket v ^ σ) ∘ fun z : Phase => ε • z.2)
  exact (contDiff_bracket_rpow σ).comp (by fun_prop)

/-- The scaled weight is positive. -/
theorem scaledPhaseWeight_pos (ε σ : ℝ) (z : Phase) : 0 < scaledPhaseWeight ε σ z :=
  bracket_rpow_pos _ _

/-- `⟨εv⟩^σ ⟨εv⟩^{-σ} = 1`. -/
theorem scaledPhaseWeight_mul_neg (ε σ : ℝ) (z : Phase) :
    scaledPhaseWeight ε σ z * scaledPhaseWeight ε (-σ) z = 1 := by
  rw [scaledPhaseWeight, scaledPhaseWeight, ← Real.rpow_add (bracket_pos _)]
  simp

/-- Iterated derivatives of a scaled bracket power keep its weight and gain one factor of the scale
per derivative: `|D^i ⟨εv⟩^σ| ≤ C ε^i ⟨εv⟩^σ`. It follows from the bound `|D^i ⟨x⟩^σ| ≤ C ⟨x⟩^σ`
(`exists_norm_iteratedFDeriv_bracket_rpow_le`) and the chain rule for the linear map `z ↦ ε z.2`. -/
theorem exists_norm_iteratedFDeriv_scaledPhaseWeight_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ∀ i ≤ k, ∀ z : Phase,
      ‖iteratedFDeriv ℝ i (scaledPhaseWeight ε σ) z‖ ≤ C * ε ^ i * scaledPhaseWeight ε σ z := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_bracket_rpow_le (E := Vel 3) k σ
  refine ⟨max C 0, le_max_right _ _, fun {ε} hε i hi z => ?_⟩
  let L := ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)
  have hL (x : Phase) : ‖L x‖ ≤ ‖x‖ := norm_snd_le x
  let W (x : Vel 3) := bracket x ^ σ
  have hW : ContDiff ℝ ∞ W := contDiff_bracket_rpow σ
  change ‖iteratedFDeriv ℝ i ((fun x => W (ε • x)) ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right
    (show ContDiff ℝ ∞ (fun x => W (ε • x)) from hW.comp (by fun_prop))
    z (by exact_mod_cast le_top : (i : ℕ∞) ≤ ∞)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i (fun x => W (ε • x)) (L z)‖ * ∏ _ : Fin i, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i (fun x => W (ε • x)) (L z)‖ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (L.opNorm_le_bound zero_le_one (by simpa only [one_mul] using
          hL)))
    _ = ε ^ i * ‖iteratedFDeriv ℝ i W (ε • L z)‖ := by
      have hWi : ContDiff ℝ i W := hW.of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
      rw [iteratedFDeriv_comp_const_smul ε hWi, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hε _)]
    _ ≤ max C 0 * ε ^ i * scaledPhaseWeight ε σ z := by
      calc
        _ ≤ ε ^ i * (C * W (ε • L z)) :=
          mul_le_mul_of_nonneg_left (hC i hi (ε • L z)) (pow_nonneg hε _)
        _ ≤ ε ^ i * (max C 0 * W (ε • L z)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (bracket_rpow_pos _ _).le) (pow_nonneg hε _)
        _ = _ := by change _ = max C 0 * ε ^ i * W (ε • L z); ring

/-! ### Relative derivatives -/

/-- Divide each derivative of the scaled weight by the undifferentiated multiplier:
`⟨εv⟩^{-σ} ∂^a ⟨εv⟩^σ`. -/
def scaledRelativeDerivative (ε σ : ℝ) (a : A) (z : Phase) : ℝ :=
  scaledPhaseWeight ε (-σ) z * smoothPhaseDerivatives (scaledPhaseWeight ε σ) a z

/-- The relative derivative of order zero is `1`. -/
@[simp] theorem scaledRelativeDerivative_zero (ε σ : ℝ) (z : Phase) :
    scaledRelativeDerivative ε σ 0 z = 1 := by
  rw [scaledRelativeDerivative, smoothPhaseDerivatives_zero, mul_comm, scaledPhaseWeight_mul_neg]

/-- The derivative of `∂^a f` is bounded by the iterated derivative of order `|a| + 1`. -/
private theorem norm_fderiv_smoothPhaseDerivatives_le {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : A) (z : Phase) :
    ‖fderiv ℝ (smoothPhaseDerivatives f a) z‖ ≤ ‖iteratedFDeriv ℝ ((∑ i, a i) + 1) f z‖ := by
  obtain ⟨q, hq, he⟩ := exists_smoothPhaseDerivatives_iterated hf a
  rw [he]
  have hd := hf.differentiable_iteratedFDeriv (m := (∑ i, a i)) (by
    exact_mod_cast ENat.coe_lt_top _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [fderiv_continuousMultilinear_apply_const_apply hd.differentiableAt]
  have h : iteratedFDeriv ℝ ((∑ i, a i) + 1) f z (Fin.cons v q) =
      (fderiv ℝ (iteratedFDeriv ℝ (∑ i, a i) f) z v) q := by
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  rw [← h]
  refine (ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _
    (b := Fin.cons ‖v‖ fun _ => 1) (fun j => ?_)).trans_eq ?_
  · exact Fin.cases (by simp) (fun j => by simpa using hq j) j
  · rw [Fin.prod_univ_succ]
    simp

/-- The normalized coefficients and their Lipschitz constants are bounded by the scale to the order
of their derivative. The constant does not depend on `ε ∈ [0, 1]`. -/
theorem exists_scaledRelativeDerivative_bounds (σ : ℝ) (a : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      (∀ z, ‖scaledRelativeDerivative ε σ a z‖ ≤ C * ε ^ (∑ i, a i)) ∧
      (∀ z y, ‖scaledRelativeDerivative ε σ a z - scaledRelativeDerivative ε σ a y‖ ≤
        C * ε ^ (∑ i, a i) * ‖z - y‖) := by
  let k := ∑ i, a i
  obtain ⟨C, hC, hC'⟩ := exists_norm_iteratedFDeriv_scaledPhaseWeight_le (k + 1) σ
  obtain ⟨D, hD, hD'⟩ := exists_norm_iteratedFDeriv_scaledPhaseWeight_le 1 (-σ)
  refine ⟨C + D * C + C, by positivity, fun {ε} hε hε' => ?_⟩
  let f := scaledPhaseWeight ε σ
  let g := scaledPhaseWeight ε (-σ)
  let F := smoothPhaseDerivatives f a
  let hf := contDiff_scaledPhaseWeight ε σ
  let hg := contDiff_scaledPhaseWeight ε (-σ)
  have hF := contDiff_smoothPhaseDerivatives hf a
  have hfg (z : Phase) : g z * f z = 1 := by rw [mul_comm]; exact scaledPhaseWeight_mul_neg _ _ _
  obtain ⟨q, hq, hEq⟩ := exists_smoothPhaseDerivatives_iterated hf a
  have h₀ (z : Phase) : ‖F z‖ ≤ C * ε ^ k * f z := by
    dsimp only [F]
    rw [hEq]
    exact ((ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ (b := fun _ => 1) hq).trans_eq
      (by simp [k])).trans (hC' hε k (Nat.le_succ _) z)
  have h₁ (z : Phase) : ‖fderiv ℝ F z‖ ≤ C * ε ^ k * f z := by
    refine (norm_fderiv_smoothPhaseDerivatives_le hf a z).trans
      ((hC' hε (k + 1) le_rfl z).trans ?_)
    rw [pow_succ, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg hε _)) hε')
      (scaledPhaseWeight_pos ε σ z).le
  have h₂ (z : Phase) : ‖fderiv ℝ g z‖ ≤ D * g z := by
    have h := hD' hε 1 le_rfl z
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hD hε') (scaledPhaseWeight_pos _ _ _).le)
  have hR (z : Phase) : ‖scaledRelativeDerivative ε σ a z‖ ≤ C * ε ^ k := by
    change ‖g z * F z‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (scaledPhaseWeight_pos _ _ _).le]
    exact (mul_le_mul_of_nonneg_left (h₀ z) (scaledPhaseWeight_pos _ _ _).le).trans_eq (by
      rw [show g z * (C * ε ^ k * f z) = C * ε ^ k * (g z * f z) by ring, hfg z, mul_one])
  have hCbig : C ≤ C + D * C + C := by linarith [mul_nonneg hD hC]
  refine ⟨fun z => (hR z).trans (mul_le_mul_of_nonneg_right hCbig (pow_nonneg hε _)), ?_⟩
  have hdiff : Differentiable ℝ (g * F) :=
    hg.differentiable (by simp) |>.mul (hF.differentiable (by simp))
  have hDb (z : Phase) : ‖fderiv ℝ (g * F) z‖ ≤ (C + D * C + C) * ε ^ k := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    rw [fderiv_mul (hg.differentiable (by simp) z) (hF.differentiable (by simp) z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Real.norm_of_nonneg (scaledPhaseWeight_pos ε (-σ) z).le]
    have hA := (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) d).trans
      (mul_le_mul_of_nonneg_right (h₁ z) (norm_nonneg d))
    have hB := (ContinuousLinearMap.le_opNorm (fderiv ℝ g z) d).trans
      (mul_le_mul_of_nonneg_right (h₂ z) (norm_nonneg d))
    calc
      _ ≤ g z * (C * ε ^ k * f z * ‖d‖) + C * ε ^ k * f z * (D * g z * ‖d‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (scaledPhaseWeight_pos _ _ _).le)
          (mul_le_mul (h₀ z) hB (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC (pow_nonneg hε _)) (scaledPhaseWeight_pos _ _ _).le))
      _ = (C + D * C) * ε ^ k * ‖d‖ := by
        rw [show g z * (C * ε ^ k * f z * ‖d‖) + C * ε ^ k * f z * (D * g z * ‖d‖) =
          (C + D * C) * ε ^ k * ‖d‖ * (g z * f z) by ring, hfg z, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (pow_nonneg hε _)) (norm_nonneg _)
  intro z y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hdiff x) (fun x _ => hDb x)
    (convex_univ : Convex ℝ (Set.univ : Set Phase)) (Set.mem_univ y) (Set.mem_univ z)

end KineticTheory.Boltzmann.AMUXY.JFA

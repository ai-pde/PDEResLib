import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.ConjugatedMatrix
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.VariationalDifferences
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.SmoothEnergyCore

/-! # The conjugated energy form on the weighted Hilbert graph

This file constructs the bilinear form `B(u, w) = ⟨⟨εv⟩^{-1} u, ⟨εv⟩ w⟩_H` on the weighted energy,
extended from the core by its coefficient matrix (`ConjugatedMatrix.lean`). For small `ε` it has
three properties that the construction of the weighted Riesz lift needs.

## Main definitions and results

* `scaledWeightCore`: multiplication of a core test by `⟨εv⟩^σ`.
* `exists_conjugatedPhaseEnergy`: some `0 < ε ≤ 1` and a form `B` that is coercive,
  `B(u, u) ≥ ‖u‖²/2`. It has first-order translation defects, and on the core it equals the
  conjugated inner product.

Coercivity follows from `abs_weightedComponentForm_sub_inner_le` because the matrix is the identity
up to `O(ε)`. The translation defect follows from the Lipschitz bound and
`exists_weightedComponentForm_translation_bound`.

## Proof outline

`B` is `weightedComponentForm` with the matrix `conjugatedPhaseMatrix p ε`. By
`exists_conjugatedPhaseMatrix_bounds` its entries are within `C ε` of the identity and Lipschitz
with constant `C`. With `ε` small enough that `(#I)² C ε ≤ 1/2`,
`abs_weightedComponentForm_sub_inner_le` gives `B(u, u) ≥ ‖u‖²/2`. The Lipschitz bound and
`exists_weightedComponentForm_translation_bound` give the translation defect.
`conjugatedPhaseMatrix_integral_eq` identifies the core values.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

local notation "J" => PhaseDerivativeIndex I
local notation "X" => PhaseSobolevSpace I (w ∘ p)
local notation "S" => smoothCollisionCore

/-- Multiplying a compact smooth field by the scaled bracket `⟨εv⟩^σ` preserves the core. -/
def scaledWeightCore (ε σ : ℝ) (f : S) : S :=
  ⟨scaledPhaseWeight ε σ * f, (contDiff_scaledPhaseWeight ε σ).mul f.property.1,
    f.property.2.mul_left⟩

/-- Compute the `k`-th component pairing of `⟨εv⟩^{-1} f` and `⟨εv⟩ g` through the product matrices.
-/
private theorem conjugatedMatrix_entry_integral {ε : ℝ} (f g : S) :
    let u := smoothEnergyLinear I p f
    let v := smoothEnergyLinear I p g
    let U := smoothEnergyLinear I p (scaledWeightCore ε (-1) f)
    let V' := smoothEnergyLinear I p (scaledWeightCore ε 1 g)
    let Q (σ : ℝ) (k a : J) := scaledProductMatrix p ε σ k.val a.val
    let H (k a b : J) (z : Phase) := Q (-1) k a z * Q 1 k b z *
      u.components a z * v.components b z
    (∀ k a b, Integrable (H k a b) volume) → ∀ k : J,
      (∫ z, U.components k z * V'.components k z) = ∑ a, ∑ b, ∫ z, H k a b z := by
  intro u v U V' Q H hH k
  have hSum (a : J) : (∑ b : J, ∫ z, H k a b z) =
      ∫ z, ∑ b : J, H k a b z := (integral_finsetSum Finset.univ (fun b _ => hH k a b)).symm
  rw [show (∑ a : J, ∑ b : J, ∫ z, H k a b z) = ∑ a : J, ∫ z, ∑ b : J, H k a b z from
    Finset.sum_congr rfl (fun a _ => hSum a)]
  rw [← integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ (fun b _ => hH
    k a b))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (smoothEnergyLinear_spec I p f).2,
    ae_all_iff.mpr (smoothEnergyLinear_spec I p g).2,
    (smoothEnergyLinear_spec I p (scaledWeightCore ε (-1) f)).2 k,
    (smoothEnergyLinear_spec I p (scaledWeightCore ε 1 g)).2 k] with z hf hg hU hV
  simp only [hU, hV, H, hf, hg, u, v, U, V', phaseBracketMul]
  have he : (∑ a : J, ∑ b : J, Q (-1) k a z * Q 1 k b z *
      (bracket z.2 ^ p a.val * smoothPhaseDerivatives f a.val z) *
      (bracket z.2 ^ p b.val * smoothPhaseDerivatives g b.val z)) =
    (∑ a : J, Q (-1) k a z * (bracket z.2 ^ p a.val * smoothPhaseDerivatives f a.val z)) *
    (∑ b : J, Q 1 k b z * (bracket z.2 ^ p b.val * smoothPhaseDerivatives g b.val z)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, scaledProductMatrix_sum_eq p ε (-1) f.property.1,
    scaledProductMatrix_sum_eq p ε 1 g.property.1]
  simp only [neg_neg]
  let A₁ := bracket z.2 ^ p k.val * smoothPhaseDerivatives (scaledPhaseWeight ε (-1) * f) k.val z
  let A₂ := bracket z.2 ^ p k.val * smoothPhaseDerivatives (scaledPhaseWeight ε 1 * g) k.val z
  change A₁ * A₂ = scaledPhaseWeight ε 1 z * A₁ * (scaledPhaseWeight ε (-1) z * A₂)
  linear_combination -(A₁ * A₂) * scaledPhaseWeight_mul_neg ε 1 z

/-- On the core, the component form with the conjugated matrix is the inner product of `⟨εv⟩^{-1} f`
and `⟨εv⟩ g`. -/
private theorem conjugatedPhaseMatrix_integral_eq {ε C : ℝ}
    (hB : ∀ a b : J, Measurable (conjugatedPhaseMatrix p ε a b))
    (hBound : ∀ a b : J, ∀ z, ‖conjugatedPhaseMatrix p ε a b z‖ ≤ C)
    (hQ : ∀ a b : J, ∀ σ ∈ ({-1, 1} : Set ℝ), ∀ z,
      ‖scaledProductMatrix p ε σ a.val b.val z‖ ≤ C) (f g : S) :
    weightedComponentForm (conjugatedPhaseMatrix p ε) hB C hBound
      (smoothEnergyLinear I p f) (smoothEnergyLinear I p g) =
      ⟪smoothEnergyLinear I p (scaledWeightCore ε (-1) f),
        smoothEnergyLinear I p (scaledWeightCore ε 1 g)⟫ := by
  classical
  let u := smoothEnergyLinear I p f
  let v := smoothEnergyLinear I p g
  let U := smoothEnergyLinear I p (scaledWeightCore ε (-1) f)
  let V' := smoothEnergyLinear I p (scaledWeightCore ε 1 g)
  let Q (σ : ℝ) (k a : J) := scaledProductMatrix p ε σ k.val a.val
  let H (k a b : J) (z : Phase) := Q (-1) k a z * Q 1 k b z * u.components a z * v.components b z
  have hMeas (σ : ℝ) (k a : J) : Measurable (Q σ k a) := by
    classical
    by_cases h : a.val ≤ k.val
    · obtain ⟨r, hr⟩ := exists_phaseProductCoefficient_eq k.val a.val h
      have he : Q σ k a = fun z => bracket z.2 ^ (p k.val - p a.val) *
          (r * scaledRelativeDerivative ε σ (k.val - a.val) z) := by
        funext z
        simp only [Q, scaledProductMatrix, hr]
      rw [he]
      have hR : Continuous (scaledRelativeDerivative ε σ (k.val - a.val)) :=
        (contDiff_scaledPhaseWeight ε (-σ)).continuous.mul
          (contDiff_smoothPhaseDerivatives (contDiff_scaledPhaseWeight ε σ) _).continuous
      have hW : Continuous (fun z : Phase => bracket z.2 ^ (p k.val - p a.val)) :=
        (contDiff_bracket_rpow _).continuous.comp continuous_snd
      exact (hW.mul (continuous_const.mul hR)).measurable
    · have he : Q σ k a = 0 := by
        funext z
        simp only [Q, scaledProductMatrix, phaseProductCoefficient_eq_zero _ h, mul_zero,
          Pi.zero_apply]
      rw [he]
      exact measurable_const
  have hH (k a b : J) : Integrable (H k a b) := by
    refine integrable_weightedComponentPairing a b ((hMeas (-1) k a).mul (hMeas 1 k b))
      (C := C * C) (fun z => ?_) u v
    change ‖Q (-1) k a z * Q 1 k b z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hQ k a (-1) (by simp) z) (hQ k b 1 (by simp) z) (norm_nonneg _)
      ((norm_nonneg _).trans (hQ k a (-1) (by simp) z))
  have hL (a b : J) :
      (∫ z, conjugatedPhaseMatrix p ε a b z * u.components a z * v.components b z) =
        ∑ k : J, ∫ z, H k a b z := by
    rw [← integral_finsetSum Finset.univ (fun k _ => hH k a b)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [conjugatedPhaseMatrix, Finset.sum_mul, H, Q]
  have hR (k : J) : (∫ z, U.components k z * V'.components k z) =
      ∑ a : J, ∑ b : J, ∫ z, H k a b z := by
    exact conjugatedMatrix_entry_integral (I := I) (p := p) (ε := ε) f g hH k
  rw [weightedComponentForm_apply, phaseInner_eq_sum_integral]
  change (∑ a : J, ∑ b : J, ∫ z, conjugatedPhaseMatrix p ε a b z * u.components a z * v.components
    b z) =
    ∑ k : J, ∫ z, U.components k z * V'.components k z
  simp only [hL, hR]
  calc
    _ = ∑ a : J, ∑ k : J, ∑ b : J, ∫ z, H k a b z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A sufficiently slow bracket gives a coercive conjugation of the energy. The form has a
first-order translation defect, and its core values are the inner products with opposite weight
multipliers. -/
theorem exists_conjugatedPhaseEnergy (hp : Antitone p) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ B : X →L[ℝ] X →L[ℝ] ℝ,
      (∀ u : X, (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ B u u) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : X) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
          (hneg : ‖(-d).2‖ ≤ 1 / 2),
        |B (phaseEnergyTranslate d hd u) v - B u (phaseEnergyTranslate (-d) hneg v)| ≤
          C * ‖d‖ * ‖u‖ * ‖v‖) ∧
      ∀ f g : S, B (smoothEnergyLinear I p f) (smoothEnergyLinear I p g) =
        ⟪smoothEnergyLinear I p (scaledWeightCore ε (-1) f),
          smoothEnergyLinear I p (scaledWeightCore ε 1 g)⟫ := by
  classical
  obtain ⟨C, hC, h⟩ := exists_conjugatedPhaseMatrix_bounds I hp
  let n : ℝ := Fintype.card J
  let D := n ^ 2 * C + 1
  have hD : 0 < D := by positivity
  let ε : ℝ := (2 * D)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hε' : ε ≤ 1 := by
    apply inv_le_one_of_one_le₀
    dsimp only [D]
    nlinarith [mul_nonneg (sq_nonneg n) hC]
  have hSmall : n ^ 2 * C * ε ≤ (1 / 2 : ℝ) := by
    rw [show ε = 1 / (2 * D) from one_div _ |>.symm, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    dsimp only [D]
    ring_nf
    linarith
  let M (a b : J) := conjugatedPhaseMatrix p ε a b
  obtain ⟨hDiff, hLip⟩ := h hε.le hε'
  have hMeas (a b : J) : Measurable (M a b) :=
    (LipschitzWith.of_dist_le_mul (K := C.toNNReal) (f := M a b) fun z y => by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hC] using hLip a b z y).continuous.measurable
  choose K₁ hK₁ hQ₁ using fun a b : J => exists_scaledProductMatrix_bounds hp (-1) a.val b.val
  choose K₂ hK₂ hQ₂ using fun a b : J => exists_scaledProductMatrix_bounds hp 1 a.val b.val
  let A₀ := C + 1 + ∑ a : J, ∑ b : J, (K₁ a b + K₂ a b)
  have hA : 0 ≤ A₀ := by
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => add_nonneg (hK₁ a b) (hK₂ a b))
  have hMat (a b : J) (z : Phase) : ‖M a b z‖ ≤ A₀ := by
    let δ : ℝ := if a = b then 1 else 0
    have hδ : ‖δ‖ ≤ 1 := by by_cases hab : a = b <;> simp [δ, hab]
    rw [← sub_add_cancel (M a b z) δ]
    refine (norm_add_le _ _).trans ((add_le_add
      ((hDiff a b z).trans (mul_le_of_le_one_right hC hε')) hδ).trans ?_)
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => add_nonneg (hK₁ a b) (hK₂ a b))
  let B := weightedComponentForm (p := p) M hMeas A₀ hMat
  refine ⟨ε, hε, hε', B, ?_,
    exists_weightedComponentForm_translation_bound M hMeas hA hC hMat hLip, ?_⟩
  · intro u
    have hB := abs_weightedComponentForm_sub_inner_le M hMeas hMat
      (mul_nonneg hC hε.le) hDiff u u
    rw [show inner ℝ u u = ‖u‖ ^ 2 from real_inner_self_eq_norm_sq _] at hB
    have hd := neg_le_of_abs_le ((hB.trans_eq (by dsimp only [n]; ring)).trans
      (mul_le_mul_of_nonneg_right hSmall (sq_nonneg ‖u‖)))
    change -(1 / 2 * ‖u‖ ^ 2) ≤ B u u - ‖u‖ ^ 2 at hd
    linarith
  · intro f g
    apply conjugatedPhaseMatrix_integral_eq hMeas hMat _ f g
    intro a b σ hσ z
    have hQ (C' : ℝ) (hC' : 0 ≤ C')
        (hB' : ‖scaledProductMatrix p ε σ a.val b.val z - (if a.val = b.val then 1 else 0)‖ ≤ C' *
          ε)
        (hle : C' ≤ K₁ a b + K₂ a b) : ‖scaledProductMatrix p ε σ a.val b.val z‖ ≤ A₀ := by
      let δ : ℝ := if a.val = b.val then 1 else 0
      have hδ : ‖δ‖ ≤ 1 := by by_cases hab : a.val = b.val <;> simp [δ, hab]
      rw [← sub_add_cancel (scaledProductMatrix p ε σ a.val b.val z) δ]
      refine (norm_add_le _ _).trans ((add_le_add
        (hB'.trans (mul_le_of_le_one_right hC' hε')) hδ).trans ?_)
      have hsum : K₁ a b + K₂ a b ≤ ∑ a : J, ∑ b : J, (K₁ a b + K₂ a b) :=
        (Finset.single_le_sum (fun j _ => add_nonneg (hK₁ a j) (hK₂ a j))
          (Finset.mem_univ b)).trans (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (hK₁ i j) (hK₂ i j))
            (Finset.mem_univ a))
      dsimp only [A₀]
      linarith [hle.trans hsum]
    rcases hσ with rfl | rfl
    · exact hQ _ (hK₁ a b) ((hQ₁ a b hε.le hε').1 z) (le_add_of_nonneg_right (hK₂ a b))
    · exact hQ _ (hK₂ a b) ((hQ₂ a b hε.le hε').1 z) (le_add_of_nonneg_left (hK₁ a b))

end KineticTheory.Boltzmann.AMUXY.JFA

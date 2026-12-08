import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Uniqueness

/-! # Exponentially weighted solutions of the framework problem in (E1) -/

open MeasureTheory PDEResLib Set Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- `(fun t : ℝ => Real.exp (rate * t))` belongs to $L^\infty$ with respect to `volume.restrict
(Ioo 0 T)`. -/
theorem memLp_exp_time {T rate : ℝ} :
    MemLp (fun t : ℝ => Real.exp (rate * t)) ⊤ (volume.restrict (Ioo 0 T)) := by
  refine memLp_top_of_bound (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable (Real.exp (|rate| * T)) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self rate) ht.1.le).trans
    (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg rate))

section

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open TimeDependent

/-- Apply the weighted framework estimate with a horizon-independent background
budget. The norm bound on the weighted source is kept separate for (E2). -/
theorem forward_energyBound_le_of_integral_budgets (P : LinearEvolutionData V W H)
    (u₀ : H) {F : ℝ → StrongDual ℝ W} {N B : ℝ}
    (hSkew : P.skewConst = 0)
    (hN : (∫ t in Ioo 0 P.T, P.gardingCoeff t) ≤ N)
    (hB : (∫ t in Ioo 0 P.T, ‖F t‖ ^ 2) ≤ B) :
    P.energyBound u₀ F ≤ (‖u₀‖ ^ 2 + B / P.gardingConst) * Real.exp (2 * N) := by
  have hcoef : P.backwardRate 0 0 = ∫ t in Ioo 0 P.T, P.gardingCoeff t := by
    simp [LinearEvolutionData.backwardRate, hSkew]
  rw [LinearEvolutionData.energyBound, hcoef]
  have hI : 0 ≤ ∫ t in Ioo 0 P.T, ‖F t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have ha := add_le_add (le_refl (‖u₀‖ ^ 2)) (div_le_div_of_nonneg_right hB P.gardingConst_pos.le)
  have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN (by norm_num : 0 ≤ (2 : ℝ)))
  exact mul_le_mul ha hb (Real.exp_nonneg _) (add_nonneg (sq_nonneg _)
    (div_nonneg (hI.trans hB) P.gardingConst_pos.le))

omit [CompleteSpace W] in
/-- Put the time weight on the Gaussian supremum in the second mixed term.
The full perturbation then enters that contribution through its unweighted dissipation. -/
theorem forward_mixed_source_integral_bound_of_gaussian_sup {T rate C ρ S : ℝ}
    {F : ℝ → StrongDual ℝ W} {d g q : ℝ → ℝ}
    (hC : 0 ≤ C)
    (hF : MemLp (fun t => Real.exp (rate * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hd : MemLp d 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp (fun t => Real.exp (rate * t) * g t) 2 (volume.restrict (Ioo 0 T)))
    (hD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ d t)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Real.exp (rate * t) * q t ≤ S)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖F t‖ ≤ C * (ρ * g t + q t * d t)) :
    (∫ t in Ioo 0 T, (Real.exp (rate * t) * ‖F t‖) ^ 2) ≤
      (2 * C ^ 2 * ρ ^ 2) * (∫ t in Ioo 0 T, (Real.exp (rate * t) * g t) ^ 2) +
      (2 * C ^ 2 * S ^ 2) * (∫ t in Ioo 0 T, d t ^ 2) := by
  let x (t : ℝ) := Real.exp (rate * t) * g t
  have hF₂ := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hd₂ := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  have hg₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  simp only [Real.norm_eq_abs, sq_abs] at hd₂ hg₂
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hF₂
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg₂.const_mul _) (hd₂.const_mul _)]
  apply integral_mono_ae hF₂ ((hg₂.const_mul _).add (hd₂.const_mul _))
  filter_upwards [hD, hS, hbound] with t hdt hst ht
  let z := Real.exp (rate * t) * ‖F t‖
  let a := C * ρ * x t
  let b := C * S * d t
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ht' := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (rate * t))
  have hs' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hst hdt) hC
  have hab : z ≤ a + b := by
    dsimp only [z, a, b, x]
    nlinarith only [ht', hs']
  have h := (pow_le_pow_left₀ hz hab 2).trans
    (show (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 by nlinarith only [sq_nonneg (a - b)])
  exact h.trans_eq (by simp only [a, b, x, Pi.add_apply]; ring)

/-- Absorb the Gaussian supremum contribution using the full solution's
unweighted dissipation budget. The two estimates refer to the same time horizon. -/
theorem forward_absorb_gaussian_sup {E D G I A b η : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hG : G ≤ A * D) (hSmallE : 4 * η ≤ 1) (hSmallD : 4 * η * A ≤ b)
    (hSup : E ≤ I + η * (G + E)) (hDiss : b * D ≤ I + η * (G + E)) :
    E + b * D ≤ 4 * I := by
  have h₁ := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * η by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hSmallE hE
  have h₃ := mul_le_mul_of_nonneg_right hSmallD hD
  nlinarith only [hSup, hDiss, h₁, h₂, h₃]

/-- The agreements required to represent the lower-weight tests of (S1)
in the exponentially weighted forward problem. -/
def ForwardWeakerTestRepresentation {Vminus Hminus : Type*}
    [NormedAddCommGroup Vminus] [NormedSpace ℝ Vminus] [CompleteSpace Vminus]
    [NormedAddCommGroup Hminus] [InnerProductSpace ℝ Hminus] [CompleteSpace Hminus]
    (P : LinearEvolutionData V W H) (R : WeakerTriple W Vminus Hminus P.T)
    (D : Set Vminus) : Prop :=
  ∀ φ ∈ D, ∃ ψ : V,
    (∀ w, ⟪P.incWH w, P.ι ψ⟫_ℝ = ⟪R.inc (R.incW w), R.inc φ⟫_ℝ) ∧
    (∀ w, P.skewForm ψ (P.incWH w) = R.skewForm φ w) ∧
    ∀ᵐ t ∂P.μ, ∀ w, P.gardingForm t w ψ = R.gardingForm t w φ

end

end KineticTheory.Boltzmann.AMSY

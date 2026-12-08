import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianHessian
import PDEResearchLib.Toolkit.Calculus.Differentiation.TaylorSegment

/-! # The even differentiated Gaussian factor in Proposition 4.5

In the proof of Proposition 4.5 of [AMUXY12] the term `T(f, ∂^{β₁} μ^{1/2}, ∂^{β₂} μ^{1/2})`
contains the product `μ_{1*} μ'_2 - μ'_{1*} μ_2` of two Maxwellian derivatives. Reflecting the
collision displacement `d` produces the even second difference

  `(m₁(x + d) m₂(y + d) + m₁(x - d) m₂(y - d)) / 2 - m₁(x) m₂(y)`,

whose first-order Taylor term cancels. This file bounds it by
`A min(|d|², 1) exp(-(|x|² + |y|²)/80)` when `|d| ≤ |x - y|`, using the second-order Taylor
formula on the segment and a Gaussian envelope for the Hessian of `m₁ ⊗ m₂`.

## Main definitions

* `evenCrossBackground m₁ m₂ x y d`: the even second difference above.

## Main results

* `exists_evenCrossBackground_le`: the second-order bound for Maxwellian derivatives `m₁, m₂`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "P" => V × V
local notation "S" => 𝓢(V, ℝ)
local notation "G" => backgroundGaussian

/-- Composition with a linear map of norm at most one does not increase the norm of the
iterated derivatives. -/
private theorem norm_iteratedFDeriv_comp_projection_le (p : P) (L : P →L[ℝ] V)
    (hL : ‖L‖ ≤ 1) (u : S) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (u ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ i u (L p)‖ := by
  rw [L.iteratedFDeriv_comp_right (u.smooth ⊤) p
    (by exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- The product `F(x, y) = m₁(x) m₂(y)` of two Maxwellian derivatives is `C²` on `ℝ³ × ℝ³`, and
`F` and its Hessian are bounded by `A G_{3/16}(x) G_{3/16}(y)`. -/
private theorem exists_gaussianCross_hessian_bounds (E₁ E₂ : List V) :
    let F (p : P) := maxwellianDerivative E₁ p.1 * maxwellianDerivative E₂ p.2
    ∃ A : ℝ, 0 ≤ A ∧ ContDiff ℝ 2 F ∧ ∀ p : P,
      ‖F p‖ ≤ A * (G (3 / 16) p.1 * G (3 / 16) p.2) ∧
      ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ A * (G (3 / 16) p.1 * G (3 / 16) p.2) := by
  intro F
  obtain ⟨A, hA, ha⟩ := exists_maxwellianDerivative_hessian_bounds E₁
  obtain ⟨B, hB, hb⟩ := exists_maxwellianDerivative_hessian_bounds E₂
  let L := ContinuousLinearMap.fst ℝ V V
  let R := ContinuousLinearMap.snd ℝ V V
  let M₁ := maxwellianDerivative E₁
  let M₂ := maxwellianDerivative E₂
  have h₁ : ContDiff ℝ 2 (M₁ ∘ L) := (M₁.smooth 2).comp L.contDiff
  have h₂ : ContDiff ℝ 2 (M₂ ∘ R) := (M₂.smooth 2).comp R.contDiff
  refine ⟨4 * (A * B), by positivity, h₁.mul h₂, fun p => ?_⟩
  have hL (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (M₁ ∘ L) p‖ ≤ A * G (3 / 16) p.1 :=
    (norm_iteratedFDeriv_comp_projection_le p L (ContinuousLinearMap.norm_fst_le ..) M₁ i).trans
      (ha i hi p.1)
  have hR (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (M₂ ∘ R) p‖ ≤ B * G (3 / 16) p.2 :=
    (norm_iteratedFDeriv_comp_projection_le p R (ContinuousLinearMap.norm_snd_le ..) M₂ i).trans
      (hb i hi p.2)
  constructor
  · have ha₀ := ha 0 (by decide) p.1
    have hb₀ := hb 0 (by decide) p.2
    rw [norm_iteratedFDeriv_zero] at ha₀ hb₀
    unfold F
    rw [norm_mul]
    refine (mul_le_mul ha₀ hb₀ (norm_nonneg _) (mul_nonneg hA (Real.exp_nonneg _))).trans ?_
    unfold backgroundGaussian
    nlinarith only [mul_nonneg (mul_nonneg hA hB)
      (mul_nonneg (Real.exp_nonneg (-(3 / 16 * ‖p.1‖ ^ 2)))
        (Real.exp_nonneg (-(3 / 16 * ‖p.2‖ ^ 2))))]
  · have he : ‖fderiv ℝ (fderiv ℝ F) p‖ = ‖iteratedFDeriv ℝ 2 F p‖ := by
      rw [← show ‖iteratedFDeriv ℝ 1 (fderiv ℝ F) p‖ = ‖iteratedFDeriv ℝ 2 F p‖
        from norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [he]
    refine (norm_iteratedFDeriv_mul_le h₁ h₂ p (n := 2) (by norm_num)).trans ?_
    have hsum : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (M₁ ∘ L) p‖ * ‖iteratedFDeriv ℝ (2 - i) (M₂ ∘ R) p‖) ≤
        ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) *
          (A * G (3 / 16) p.1) * (B * G (3 / 16) p.2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ 2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      have hC : 0 ≤ ((2 : ℕ).choose i : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hL i hi') hC)
        (hR (2 - i) (Nat.sub_le 2 i)) (norm_nonneg _)
        (mul_nonneg hC (mul_nonneg hA (Real.exp_nonneg _)))
    refine hsum.trans_eq ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_ofNat, zero_add, Nat.cast_one, one_mul]
    ring

/-- A common shift `t d` with `|t| ≤ 1` and `|d| ≤ |x - y|` keeps the product of Gaussians below a
fixed Gaussian of the unshifted velocities: since `|x + td|² + |y + td|² ≥ (|x|² + |y|²)/10`, one
has `G_{3/16}(x + td) G_{3/16}(y + td) ≤ exp(-(|x|² + |y|²)/80)`. -/
private theorem gaussianCross_shift_le (x y d : V) (hd : ‖d‖ ≤ ‖x - y‖) (t : ℝ)
    (ht : |t| ≤ 1) :
    G (3 / 16) (x + t • d) * G (3 / 16) (y + t • d) ≤
      Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80) := by
  let u := x + t • d
  let v := y + t • d
  have hdiff : u - v = x - y := by unfold u v; abel
  have huv : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith only [h, sq_nonneg (‖u‖ - ‖v‖)]
  have hD := (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans (hdiff ▸ huv)
  have htd : ‖t • d‖ ≤ ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hx : ‖x‖ ≤ ‖u‖ + ‖d‖ := by
    rw [show x = u - t • d by unfold u; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right htd _)
  have hy : ‖y‖ ≤ ‖v‖ + ‖d‖ := by
    rw [show y = v - t • d by unfold v; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right htd _)
  have hxs := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hys := pow_le_pow_left₀ (norm_nonneg _) hy 2
  unfold backgroundGaussian
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -(3 / 16 * ‖u‖ ^ 2) + -(3 / 16 * ‖v‖ ^ 2) ≤ -(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80
  nlinarith only [hD, hxs, hys, sq_nonneg (‖u‖ - ‖d‖), sq_nonneg (‖v‖ - ‖d‖),
    sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- The even factor after reflecting the common collision displacement:
`(m₁(x + d) m₂(y + d) + m₁(x - d) m₂(y - d)) / 2 - m₁(x) m₂(y)`. -/
def evenCrossBackground (m₁ m₂ : V → ℝ) (x y d : V) : ℝ :=
  (m₁ (x + d) * m₂ (y + d) + m₁ (x - d) * m₂ (y - d)) / 2 - m₁ x * m₂ y

/-- The second-order Taylor estimate for the even differentiated factor.
The segment stays in a Gaussian envelope at the two undisplaced velocities. -/
theorem exists_evenCrossBackground_le (E₁ E₂ : List V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y d : V, ‖d‖ ≤ ‖x - y‖ →
      ‖evenCrossBackground (maxwellianDerivative E₁) (maxwellianDerivative E₂) x y d‖ ≤
        A * min (‖d‖ ^ 2) 1 * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80) := by
  obtain ⟨A, hA, hF, hG⟩ := exists_gaussianCross_hessian_bounds E₁ E₂
  refine ⟨2 * A, by positivity, fun x y d hd => ?_⟩
  let F (p : P) := maxwellianDerivative E₁ p.1 * maxwellianDerivative E₂ p.2
  let p : P := (x, y)
  let u : P := (d, d)
  let G₀ := Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / 80)
  have hG₀ : 0 ≤ G₀ := Real.exp_nonneg _
  have hseg (t : ℝ) (ht : |t| ≤ 1) :
      ‖F (p + t • u)‖ ≤ A * G₀ ∧
      ‖fderiv ℝ (fderiv ℝ F) (p + t • u)‖ ≤ A * G₀ := by
    have hg := mul_le_mul_of_nonneg_left (gaussianCross_shift_le x y d hd t ht) hA
    exact ⟨(hG (p + t • u)).1.trans hg, (hG (p + t • u)).2.trans hg⟩
  change ‖(F (p + u) + F (p - u)) / 2 - F p‖ ≤ 2 * A * min (‖d‖ ^ 2) 1 * G₀
  by_cases hd₀ : ‖d‖ ≤ 1
  · have htaylor (q : P) (hq : q = u ∨ q = -u) :
        ‖F (p + q) - F p - fderiv ℝ F p q‖ ≤ ‖d‖ ^ 2 * (A * G₀) := by
      have hdq : ‖q‖ = ‖d‖ := by rcases hq with rfl | rfl <;> simp [u, Prod.norm_def]
      have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          ‖fderiv ℝ (fderiv ℝ F) (p + t • q)‖ ≤ A * G₀ := by
        rcases hq with rfl | rfl
        · exact (hseg t (by rw [abs_of_nonneg ht.1]; exact ht.2)).2
        · rw [smul_neg, ← neg_smul]
          exact (hseg (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)).2
      have ht := enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv hF p q
      have hI : (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ F) (p + t • q)‖ₑ) ≤
          ENNReal.ofReal (A * G₀) := by
        calc
          _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (A * G₀) := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hnorm t ht)
          _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]; simp
      have ht' := ht.trans (mul_le_mul_right hI _)
      rw [hdq, ← ENNReal.ofReal_mul (sq_nonneg _)] at ht'
      have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'
      simpa only [toReal_enorm, ENNReal.toReal_ofReal
        (mul_nonneg (sq_nonneg _) (mul_nonneg hA hG₀))] using hb
    have he : (F (p + u) + F (p - u)) / 2 - F p = (1 / 2 : ℝ) *
        ((F (p + u) - F p - fderiv ℝ F p u) + (F (p + -u) - F p - fderiv ℝ F p (-u))) := by
      rw [map_neg, ← sub_eq_add_neg]
      ring
    rw [he, norm_mul, Real.norm_of_nonneg (by norm_num), min_eq_left ((sq_le_one_iff₀ (norm_nonneg
      _)).2 hd₀)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (htaylor u (Or.inl rfl)) (htaylor (-u) (Or.inr rfl)))) (by norm_num)).trans ?_
    nlinarith only [mul_nonneg (mul_nonneg hA hG₀) (sq_nonneg ‖d‖)]
  · have hd₁ : 1 ≤ ‖d‖ := le_of_not_ge hd₀
    rw [min_eq_right ((one_le_sq_iff₀ (norm_nonneg _)).2 hd₁), mul_one]
    have h₁ : ‖F (p + u)‖ ≤ A * G₀ := by simpa only [one_smul] using (hseg 1 (by norm_num)).1
    have h₂ : ‖F (p - u)‖ ≤ A * G₀ := by
      simpa only [neg_one_smul, sub_eq_add_neg] using (hseg (-1) (by norm_num)).1
    have h₀ : ‖F p‖ ≤ A * G₀ := by simpa only [zero_smul, add_zero] using (hseg 0 (by norm_num)).1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have ht := div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      (show 0 ≤ (2 : ℝ) by norm_num)
    linarith only [ht, h₀]

end KineticTheory.Boltzmann.AMUXY.JFA

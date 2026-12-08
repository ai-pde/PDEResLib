import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.PhaseH1Energy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionExtension

/-! # The lower-derivative error in the weighted linearized estimate

In the weighted coercivity estimate of Proposition 4.8 in [AMUXY12] for `β ≠ 0`, the error terms
involve `|||W^ℓ ∂_{β₁} g|||` with `|β₁| < |β|`. On the mixed derivative graph used for the energy
spaces of Sections 5–7, such a lower-order dissipation is controlled by the graph norm whenever one
more velocity derivative of the same field is still available in the graph: by
`PhaseH1Energy`, `∫ |||⟨v⟩^p ∂^a f(x, ·)|||² dx` is bounded by the `L²` norms of `⟨v⟩^p ∂^a f`
and of its first velocity derivatives.

## Main results

* `AMUXY.JFA.eLpNorm_phaseDirectionalDerivative_weight_le`:
  `‖∂_{v_e}(⟨v⟩^p f)‖_{L²} ≤ ‖⟨v⟩^p ∂_{v_e} f‖_{L²} + |p| ‖⟨v⟩^p f‖_{L²}` for a unit vector `e`.
* `IsPowerLawNonCutoff.exists_lowerDerivativeDissipation_le`: in the soft range, if `a` and all
  `a + e_{v_j}` are graph indices whose weights are at least `p`, then
  `∫ |||⟨v⟩^p ∂^a f(x, ·)|||² dx ≤ C ‖u‖²` for a smooth representative `f` of the graph element `u`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The derivative of the bracket weight: `|D(⟨v⟩^p) e| ≤ |p| ⟨v⟩^p |e|`. -/
private theorem AMUXY.JFA.enorm_fderiv_bracket_rpow_le (p : ℝ) (v e : V) :
    ‖fderiv ℝ (fun w : V => bracket w ^ p) v e‖ₑ ≤
      ENNReal.ofReal |p| * ENNReal.ofReal (bracket v ^ p) * ‖e‖ₑ := by
  have h₀ : bracket v ^ (p - 1) ≤ bracket v ^ p := bracket_rpow_mono (by linarith)
  have h₁ : |⟪v, e⟫| / bracket v ≤ ‖e‖ :=
    (div_le_iff₀ (bracket_pos _)).mpr ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  rw [← ofReal_norm e, ← ofReal_norm (fderiv ℝ (fun w : V => bracket w ^ p) v e),
    ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _)), fderiv_bracket_rpow,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (bracket_rpow_pos _ _),
    abs_of_pos (bracket_pos _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)) h₁
    (div_nonneg (abs_nonneg _) (bracket_pos _).le)
    (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _)))

/-- Product rule for a velocity derivative of the weighted field `⟨v⟩^p f`. -/
private theorem AMUXY.JFA.phaseDirectionalDerivative_phaseBracketMul (p : ℝ) (e : V)
    {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (z : Phase) :
    phaseDirectionalDerivative (0, e) (phaseBracketMul p f) z =
      phaseBracketMul p (phaseDirectionalDerivative (0, e) f) z +
        fderiv ℝ (fun w : V => bracket w ^ p) z.2 e * f z := by
  let P : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  have hW : HasFDerivAt (fun z : Phase => bracket z.2 ^ p)
      ((fderiv ℝ (fun w : V => bracket w ^ p) z.2).comp P) z :=
    (((contDiff_bracket_rpow p).differentiable (by simp) z.2).hasFDerivAt).comp z P.hasFDerivAt
  have h := (hW.mul (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (phaseBracketMul p f) z = _ at h
  unfold phaseDirectionalDerivative
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    show P (0, e) = e from rfl, phaseBracketMul]
  ring

/-- A weighted first velocity derivative is controlled by the differentiated
field and the derivative of its bracket weight:
`‖∂_{(0, e)}(⟨v⟩^p f)‖_{L²} ≤ ‖⟨v⟩^p ∂_{(0, e)} f‖_{L²} + |p| ‖⟨v⟩^p f‖_{L²}` for `|e| = 1`. -/
theorem AMUXY.JFA.eLpNorm_phaseDirectionalDerivative_weight_le {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : ℝ) (e : V) (he : ‖e‖ = 1) :
    eLpNorm (phaseDirectionalDerivative (0, e) (phaseBracketMul p f)) 2 volume ≤
      eLpNorm (phaseBracketMul p (phaseDirectionalDerivative (0, e) f)) 2 volume +
        ENNReal.ofReal |p| * eLpNorm (phaseBracketMul p f) 2 volume := by
  let F := phaseBracketMul p (phaseDirectionalDerivative (0, e) f)
  let G (z : Phase) := fderiv ℝ (fun w : V => bracket w ^ p) z.2 e * f z
  have hF : Measurable F :=
    (contDiff_phaseBracketMul p (contDiff_phaseDirectionalDerivative hf _)).continuous.measurable
  have hG : Measurable G := by
    have h := (contDiff_bracket_rpow (E := V) p).continuous_fderiv (by simp)
    exact ((h.clm_apply continuous_const).measurable.comp measurable_snd).mul
      hf.continuous.measurable
  have hEq : phaseDirectionalDerivative (0, e) (phaseBracketMul p f) = F + G :=
    funext fun z => phaseDirectionalDerivative_phaseBracketMul p e hf z
  rw [hEq]
  refine (eLpNorm_add_le hF.aestronglyMeasurable hG.aestronglyMeasurable (by norm_num)).trans ?_
  refine add_le_add le_rfl ?_
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (contDiff_phaseBracketMul p
    hf).continuous.aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  unfold G
  rw [enorm_mul, phaseBracketMul, enorm_mul]
  have h := enorm_fderiv_bracket_rpow_le p z.2 e
  rw [← ofReal_norm e, he, ENNReal.ofReal_one, mul_one] at h
  rw [← mul_assoc, ← ofReal_norm (bracket z.2 ^ p), Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_mul' h le_rfl

/-- When one velocity derivative remains in the graph budget, the
lower weighted collision energy is controlled by the ordinary energy. The hypotheses say that
`a` and `a + e_{v_j}` (`j = 1, 2, 3`) are indices of the graph and that `p` is below their graph
weights `ρ (ℓ - |β|)`; the conclusion bounds `∫ |||⟨v⟩^p ∂^a f(x, ·)|||² dx` by `C ‖u‖²`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lowerDerivativeDissipation_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} {a : A} (a₀ : I (derivativeOrders n n)) (ha₀ : a₀.val = a)
    (a₁ : Fin 3 → I (derivativeOrders n n))
    (ha₁ : ∀ j, (a₁ j).val = a + Pi.single (Sum.inr j) 1)
    (hp₀ : p ≤ ρ * polynomialWeightExponent ℓ a₀.val)
    (hp₁ : ∀ j, p ≤ ρ * polynomialWeightExponent ℓ (a₁ j).val) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : MixedDerivativeGraph K n ρ ℓ) {f : Phase → ℝ},
      ContDiff ℝ ∞ f → HasCompactSupport f → IsSmoothGraphRepresentative u f →
      sliceDissipation K (phaseBracketMul p (smoothPhaseDerivatives f a)) ≤ C * ‖u.toEnergy‖ₑ ^ 2
        := by
  obtain ⟨C, hC, h⟩ := hK.exists_sliceDissipation_le_phaseH1 hsoft
  let B := 1 + ENNReal.ofReal |p|
  refine ⟨C * (1 + 3 * B ^ 2), by unfold B; finiteness, fun u {f} hf hfc he => ?_⟩
  let F := smoothPhaseDerivatives f a
  have hF := contDiff_smoothPhaseDerivatives hf a
  have hFc := hasCompactSupport_smoothPhaseDerivatives hfc a
  have h₀ : eLpNorm (phaseBracketMul p F) 2 volume ≤ ‖u.toEnergy‖ₑ := by
    simpa only [F, ha₀] using
      enorm_phaseBracketMul_smoothPhaseDerivatives_le u f a₀ (he a₀ p) hp₀
  have hD (j : Fin 3) : eLpNorm (phaseDirectionalDerivative (0, b j) (phaseBracketMul p F))
      2 volume ≤ B * ‖u.toEnergy‖ₑ := by
    have hStep := phaseDirectionalDerivative_coordinate_eq hf a (Sum.inr j)
    rw [show (phaseDirection (Sum.inr j) : Phase) = (0, b j) by
      simp [phaseDirection, EuclideanSpace.basisFun_apply]] at hStep
    have hb := eLpNorm_phaseDirectionalDerivative_weight_le hF p (b j) (by simp)
    have hp' := enorm_phaseBracketMul_smoothPhaseDerivatives_le u f (a₁ j) (he (a₁ j) p) (hp₁ j)
    rw [ha₁ j, ← hStep] at hp'
    rw [hStep] at hb
    rw [hStep] at hp'
    exact hb.trans ((add_le_add hp' (mul_le_mul' le_rfl h₀)).trans_eq (by
      simp only [B, add_mul, one_mul]))
  refine (h (contDiff_phaseBracketMul p hF) (hasCompactSupport_phaseBracketMul p hFc)).trans
    ((mul_le_mul' le_rfl (add_le_add (pow_le_pow_left' h₀ 2)
      (Finset.sum_le_sum fun j _ => pow_le_pow_left' (hD j) 2))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  simp only [Nat.cast_ofNat, add_mul, one_mul, mul_assoc]

end KineticTheory.Boltzmann

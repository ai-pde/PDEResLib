import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.Energy.Class
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff

/-!
# Weak solutions belong to the De Giorgi classes

Weak subsolutions of `−∇·(A ∇u) + b·∇u ≤ 0` belong to the class `DG⁺₂`, supersolutions to `DG⁻₂`,
and solutions to `DG₂`.

## Main definitions

* `deGiorgiConst C₀ lam Lam κ`: the constant of the class.

## Main results

* `exists_memDeGiorgiPlus_of_isWeakSubsolution`, `exists_memDeGiorgiMinus_of_isWeakSupersolution`:
  membership in the one-sided classes.
* `exists_memDeGiorgi_of_isWeakSolution`: weak solutions are in the De Giorgi class.

## Implementation notes

The drift is not scale invariant, so its bound `B` enters through `κ ≥ B R` for every ball of radius
`R` contained in `Ω`. For `b = 0` one takes `B = κ = 0` and there is no restriction on `Ω`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- The constant of the De Giorgi class of an elliptic equation; `C₀` is the constant of the cutoff
functions. -/
def deGiorgiConst (C₀ lam Lam κ : ℝ) : ℝ :=
  2 / lam * (4 * Lam ^ 2 / lam * C₀ ^ 2 + κ ^ 2 / lam)

/-- The constant of the De Giorgi class is nonnegative. -/
theorem deGiorgiConst_nonneg {C₀ lam Lam κ : ℝ} (hlam : 0 < lam) :
    0 ≤ deGiorgiConst C₀ lam Lam κ := by
  unfold deGiorgiConst
  positivity

variable {d : ℕ+} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
  {lam Lam B κ : ℝ}

/-- The Caccioppoli inequality on one ball, for a given cutoff function. -/
private theorem caccioppoli_ball {C₀ R ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsWeakSubsolution Ω A b 0 0 u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) (hB0 : 0 ≤ B)
    (hκ : B * R ≤ κ) (hR : ball x₀ R ⊆ Ω) (hρ : 0 < ρ) (hρR : ρ < R) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηR : tsupport η ⊆ ball x₀ R) (hη1 : ∀ x ∈ ball x₀ ρ, η x = 1)
    (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ C₀ / (R - ρ)) (k : ℝ) :
    ∫⁻ y in ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (‖weakFDeriv volume Ω u y‖ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (deGiorgiConst C₀ lam Lam κ * (R - ρ) ^ (-2 : ℝ)) *
        ∫⁻ y in ball x₀ R, ENNReal.ofReal (max (u y - k) 0 ^ (2 : ℝ)) := by
  set U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ R, isOpen_ball⟩
  have hU : U ≤ Ω := hR
  have hlam := hA.lam_pos
  have hd : 0 < R - ρ := sub_pos.2 hρR
  have hE := (h.mono hU).lintegral_energy_estimate measure_ball_lt_top.ne (hA.mono hU)
    (hb.mono_measure (Measure.restrict_mono hU le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hU hB) hη hηc hηR (fun x ↦ (hηI x).1) k
  have hsub : ball x₀ ρ ⊆ ball x₀ R := ball_subset_ball hρR.le
  have hum : AEMeasurable u (volume.restrict (ball x₀ ρ)) :=
    (h.1.memLp.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hsub.trans hR) le_rfl)).aemeasurable
  have hS : NullMeasurableSet {y | k < u y} (volume.restrict (ball x₀ ρ)) :=
    nullMeasurableSet_lt aemeasurable_const hum
  -- the left side is controlled by the energy
  have h1 : ∫⁻ y in ball x₀ ρ ∩ {y | k < u y},
      ENNReal.ofReal (‖weakFDeriv volume Ω u y‖ ^ (2 : ℝ)) ≤ ENNReal.ofReal (2 / lam) *
        ∫⁻ x in U, ENNReal.ofReal (lam / 2 * (η x ^ 2 *
          ‖{y | k < u y}.indicator (weakFDeriv volume U u) x‖ ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, inter_comm,
      ← Measure.restrict_restrict₀ hS, ← lintegral_indicator₀ hS]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hsub (weakFDeriv_ae_eq_of_le h.1 hU)] with x hx hDx
    by_cases hxk : x ∈ {y | k < u y}
    · rw [indicator_of_mem hxk, indicator_of_mem hxk, hη1 x hx, hDx,
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
    · rw [indicator_of_notMem hxk]
      exact zero_le
  -- the right side of the energy estimate is controlled by the gradient bound of the cutoff
  have h2 : ∫⁻ x in U, ENNReal.ofReal ((4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 +
      B ^ 2 / lam * η x ^ 2) * max (u x - k) 0 ^ 2) ≤
      ENNReal.ofReal ((4 * Lam ^ 2 / lam * C₀ ^ 2 + κ ^ 2 / lam) / (R - ρ) ^ 2) *
        ∫⁻ y in ball x₀ R, ENNReal.ofReal (max (u y - k) 0 ^ (2 : ℝ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have e1 : ‖fderiv ℝ η x‖ ^ 2 ≤ C₀ ^ 2 / (R - ρ) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDη x) 2
    have e2 : B ^ 2 * η x ^ 2 ≤ κ ^ 2 / (R - ρ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg hB0 (hηI x).1) hd.le) ?_ 2
      calc B * η x * (R - ρ) ≤ B * 1 * R := by
            gcongr
            · exact (hηI x).2
            · linarith
        _ ≤ κ := by rwa [mul_one]
    calc 4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2
        = 4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 * η x ^ 2 / lam := by ring
      _ ≤ 4 * Lam ^ 2 / lam * (C₀ ^ 2 / (R - ρ) ^ 2) + κ ^ 2 / (R - ρ) ^ 2 / lam := by gcongr
      _ = _ := by ring
  refine (h1.trans (mul_le_mul_right (hE.trans h2) _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hd.le, Real.rpow_two]
  congr 2
  unfold deGiorgiConst
  ring

/-- **Weak subsolutions are in `DG⁺₂`**, with a constant depending only on the dimension, the
ellipticity constants and a bound `κ` of `B R` over the balls of radius `R` in `Ω`. -/
theorem exists_memDeGiorgiPlus_of_isWeakSubsolution (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (lam Lam B κ : ℝ), IsWeakSubsolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), ball x R ⊆ Ω → B * R ≤ κ) →
      MemDeGiorgiPlus 2 (deGiorgiConst C₀ lam Lam κ) Ω u := by
  obtain ⟨C₀, -, hC⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  refine ⟨C₀, fun Ω A b u lam Lam B κ h hA hb hB hB0 hκ x₀ R hR ρ hρ hρR k ↦ ?_⟩
  obtain ⟨η, hη, hηc, hηR, hη1, hηI, hDη⟩ := hC x₀ hρ.le hρR
  exact caccioppoli_ball h hA hb hB hB0 (hκ x₀ R hR) hR hρ hρR hη hηc hηR hη1 hηI hDη k

/-- `u` is in `DG⁻_p` if `−u` is in `DG⁺_p`. -/
theorem memDeGiorgiMinus_of_neg {p γ : ℝ} (hu : MemWkp volume Ω 2 1 u)
    (h : MemDeGiorgiPlus p γ Ω (-u)) : MemDeGiorgiMinus p γ Ω u := by
  refine memDeGiorgiMinus_iff.2 ((memDeGiorgiPlus_iff.1 h).congr (ae_of_all _ fun _ ↦ rfl) ?_)
  filter_upwards [(hu.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq] with x hx
  have hx' : weakFDeriv volume Ω (-u) x = -weakFDeriv volume Ω u x := hx
  rw [hx', norm_neg]

/-- **Weak supersolutions are in `DG⁻₂`**, with the constant of the class of subsolutions. -/
theorem exists_memDeGiorgiMinus_of_isWeakSupersolution (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (lam Lam B κ : ℝ), IsWeakSupersolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), ball x R ⊆ Ω → B * R ≤ κ) →
      MemDeGiorgiMinus 2 (deGiorgiConst C₀ lam Lam κ) Ω u := by
  obtain ⟨C₀, hC⟩ := exists_memDeGiorgiPlus_of_isWeakSubsolution d
  refine ⟨C₀, fun Ω A b u lam Lam B κ h hA hb hB hB0 hκ ↦ memDeGiorgiMinus_of_neg h.1 ?_⟩
  exact hC Ω A b (-u) lam Lam B κ (by simpa using h.neg) hA hb hB hB0 hκ

/-- **Weak solutions are in the De Giorgi class `DG₂`**, with a constant depending only on the
dimension, the ellipticity constants and a bound `κ` of `B R` over the balls of radius `R` in
`Ω`. -/
theorem exists_memDeGiorgi_of_isWeakSolution (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (lam Lam B κ : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), ball x R ⊆ Ω → B * R ≤ κ) →
      MemDeGiorgi 2 (deGiorgiConst C₀ lam Lam κ) Ω u := by
  obtain ⟨C₀, hC⟩ := exists_memDeGiorgiPlus_of_isWeakSubsolution d
  refine ⟨C₀, fun Ω A b u lam Lam B κ h hA hb hB hB0 hκ ↦
    ⟨hC Ω A b u lam Lam B κ h.isWeakSubsolution hA hb hB hB0 hκ,
      memDeGiorgiMinus_of_neg h.1 ?_⟩⟩
  exact hC Ω A b (-u) lam Lam B κ (by simpa using h.isWeakSupersolution.neg) hA hb hB hB0 hκ

end EllipticRegularity

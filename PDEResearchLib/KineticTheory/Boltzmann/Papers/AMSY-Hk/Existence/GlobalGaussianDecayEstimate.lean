import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianMild
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianMacro
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous

/-! # Time-weighted estimate of the Gaussian Duhamel term -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `0 < a` and `0 ≤ t`, then `(∫ r in (0 : ℝ)..t, Real.exp (-a * (t - r)))` is bounded above
by `a⁻¹`. -/
private theorem integral_decaying_exponential_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, Real.exp (-a * (t - r))) ≤ a⁻¹ := by
  have h (r : ℝ) : HasDerivAt (fun z => Real.exp (-a * (t - z)) / a)
      (Real.exp (-a * (t - r))) r := by
    have h₁ := (((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-a)).exp.div_const a
    refine h₁.congr_deriv ?_
    change Real.exp (-a * (t - r)) * (-a * (0 - 1)) / a = _
    rw [show -a * (0 - 1) = a by ring, mul_div_cancel_right₀ _ ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, one_div]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le ha.le)

/-- The time-weighted Duhamel term in the microscopic Gaussian space is bounded
by the time-weighted supremum of the polynomial source, uniformly in the horizon. -/
theorem exp_mul_norm_projected_duhamel_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : C0Semigroup ℂ X) (P : X →L[ℂ] X) (A : Y →L[ℂ] X)
    {rate lam t B : ℝ} (ht : 0 ≤ t) (hlam : lam < rate)
    (hS : ∀ r ≥ 0, ‖P.comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (f : ℝ → Y)
    (hB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖f r‖ ≤ B)
    (hi : IntervalIntegrable (fun r => S (t - r) (A (f r))) volume 0 t) :
    Real.exp (lam * t) * ‖P (∫ r in (0 : ℝ)..t, S (t - r) (A (f r)))‖ ≤
      2 * ‖A‖ * max 0 B / (rate - lam) := by
  let H (r : ℝ) := P (S (t - r) (A (f r)))
  let C := 2 * ‖A‖ * max 0 B
  let d := rate - lam
  have hd : 0 < d := sub_pos.mpr hlam
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [← P.intervalIntegral_comp_comm hi, ← Real.norm_of_nonneg (Real.exp_pos _).le,
    ← norm_smul, ← intervalIntegral.integral_smul]
  have hmajor : IntervalIntegrable (fun r => C * Real.exp (-d * (t - r))) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ hmajor).trans ?_
  · apply (ae_restrict_iff' measurableSet_Ioc).1
    filter_upwards [hB, ae_restrict_mem measurableSet_Ioc] with r hBr hr
    have h := (P.comp (S (t - r))).le_of_opNorm_le (hS _ (sub_nonneg.mpr hr.2)) (A (f r))
    change ‖H r‖ ≤ _ at h
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    change Real.exp (lam * t) * ‖H r‖ ≤ _
    calc
      _ ≤ Real.exp (lam * t) * (2 * Real.exp (-rate * (t - r)) * (‖A‖ * ‖f r‖)) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left (A.le_opNorm (f r)) (by positivity)))
          (Real.exp_pos _).le
      _ = (2 * ‖A‖ * (Real.exp (lam * r) * ‖f r‖)) * Real.exp (-d * (t - r)) := by
        have hex : Real.exp (lam * t) * Real.exp (-rate * (t - r)) =
            Real.exp (lam * r) * Real.exp (-d * (t - r)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp [d]
          ring
        calc
          _ = 2 * ‖A‖ * (Real.exp (lam * t) * Real.exp (-rate * (t - r))) * ‖f r‖ := by ring
          _ = _ := by rw [hex]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBr.trans (le_max_right _ _)) (by positivity))
        (Real.exp_pos _).le
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_decaying_exponential_le hd ht) hC).trans_eq
      (div_eq_mul_inv C d).symm

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The decay estimate of the Gaussian summand in the splitting proof.
The macroscopic part is recovered from the zero hydrodynamic moments of the total solution. -/
theorem exp_mul_norm_gaussianPart_le {m₀ : ℝ≥0} {k t rate lam B : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (S : C0Semigroup ℂ GaussianSpatialSpace) (ht : 0 ≤ t) (hlam : lam < rate)
    (A : WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace)
    (hS : ∀ r ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
        gaussianSpatialMacroProj).comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (f₁ : ℝ → WeightedJet 0 m₀ k) (f₂ : GaussianSpatialSpace)
    (hZero : (f₁ t + gaussianSpatialEmbedding m₀ k f₂).HasZeroHydroMoments)
    (hB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖f₁ r‖ ≤ B)
    (htB : Real.exp (lam * t) * ‖f₁ t‖ ≤ B)
    (hi : IntervalIntegrable (fun r => S (t - r) (A (f₁ r))) volume 0 t)
    (he : f₂ = ∫ r in (0 : ℝ)..t, S (t - r) (A (f₁ r))) :
    Real.exp (lam * t) * ‖f₂‖ ≤
      (2 * ‖A‖ / (rate - lam) + ‖weightedMacroPart hk‖) * max 0 B := by
  let P := gaussianSpatialMacroProj
  let Q : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace := 1 - P
  have hQ := exp_mul_norm_projected_duhamel_le S Q A ht hlam hS f₁ hB hi
  have hQ' : Real.exp (lam * t) * ‖Q f₂‖ ≤ 2 * ‖A‖ * max 0 B / (rate - lam) :=
    (congrArg (fun z => Real.exp (lam * t) * ‖Q z‖) he).le.trans hQ
  have hP : Real.exp (lam * t) * ‖P f₂‖ ≤ ‖weightedMacroPart hk‖ * max 0 B := by
    calc
      _ ≤ Real.exp (lam * t) * (‖weightedMacroPart hk‖ * ‖f₁ t‖) :=
        mul_le_mul_of_nonneg_left (norm_gaussianSpatialMacroProj_le_polynomial hk
          (f₁ t) f₂ hZero) (Real.exp_pos _).le
      _ = ‖weightedMacroPart hk‖ * (Real.exp (lam * t) * ‖f₁ t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (htB.trans (le_max_right _ _)) (norm_nonneg _)
  have hdecomp : f₂ = Q f₂ + P f₂ := by
    simp only [Q, sub_apply, ContinuousLinearMap.one_apply, sub_add_cancel]
  calc
    _ ≤ Real.exp (lam * t) * (‖Q f₂‖ + ‖P f₂‖) :=
      mul_le_mul_of_nonneg_left ((congrArg norm hdecomp).le.trans (norm_add_le _ _))
        (Real.exp_pos _).le
    _ = Real.exp (lam * t) * ‖Q f₂‖ + Real.exp (lam * t) * ‖P f₂‖ := mul_add _ _ _
    _ ≤ _ := (add_le_add hQ' hP).trans_eq (by ring)


/-- A decay bound for the full Gaussian semigroup controls the bounded-source
Duhamel term, with no hydrodynamic condition on the source. -/
theorem norm_duhamel_le_of_decay {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : C0Semigroup ℂ X) (A : Y →L[ℂ] X) {rate t B : ℝ} (ht : 0 ≤ t) (hRate : 0 < rate)
    (hS : S.IsBound 1 (-rate)) (f : ℝ → Y)
    (hB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖f r‖ ≤ B)
    (hi : IntervalIntegrable (fun r => S (t - r) (A (f r))) volume 0 t) :
    ‖S.mild 0 (fun r => A (f r)) t‖ ≤ 2 * ‖A‖ * max 0 B / rate := by
  have hP : ∀ r ≥ 0, ‖(1 : X →L[ℂ] X).comp (S r)‖ ≤ 2 * Real.exp (-rate * r) := by
    intro r hr
    have hh := hS r hr
    have he : (1 : X →L[ℂ] X).comp (S r) = S r := by ext x; simp
    rw [he]
    rw [one_mul] at hh
    exact hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have hB' : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (0 * r) * ‖f r‖ ≤ B := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using hB
  have h := exp_mul_norm_projected_duhamel_le S (1 : X →L[ℂ] X) A ht hRate hP f hB' hi
  simpa only [C0Semigroup.mild, map_zero, zero_add, zero_mul, Real.exp_zero, one_mul,
    sub_zero, ContinuousLinearMap.one_apply] using h

end KineticTheory.Boltzmann.AMSY

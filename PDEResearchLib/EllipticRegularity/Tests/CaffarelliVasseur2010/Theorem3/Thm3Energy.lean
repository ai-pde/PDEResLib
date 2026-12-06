import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Equation

/-!
# Theorem 3, helpers: `L²` decay and `L¹` bounds for the velocity on cubes

* `eLpNorm_le_initial` — `‖θ(t)‖₂ ≤ ‖θ(0)‖₂`, from the level-set energy inequalities at level `0`
  for `θ` and `−θ`;
* `norm_le_sum_abs` — `|x| ≤ ∑ⱼ |xⱼ|` on `ℝᴺ`;
* `lintegral_cube_velocity_le` — for `u = A R θ`: `∫_Q |u(t)| ≤ (∑ⱼₖ |Aⱼₖ|) |Q|^{1/2} ‖θ(t)‖₂`
  (Cauchy–Schwarz and the `L²` bound of the Riesz transforms).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `θ² = (θ₊)² + (θ₋)²`. -/
theorem sq_eq_max_sq_add (x : ℝ) : x ^ 2 = max (x - 0) 0 ^ 2 + max (-x - 0) 0 ^ 2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- **`L²` decay**: `∫ θ(t)² ≤ ∫ θ(0)²` for `t > 0`. -/
theorem lintegral_sq_le_initial {c : ℝ} {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hLSE : LevelSetEnergy c θ) (hLSE' : LevelSetEnergy c (fun t x => -θ t x)) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (θ t x ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (θ 0 x ^ 2) := by
  have hm : ∀ s, Measurable (θ s) := fun s => hθm.comp (measurable_const.prodMk measurable_id)
  have h1 := le_trans le_self_add ((hLSE 0 le_rfl).1 t ht)
  have h2 := le_trans le_self_add ((hLSE' 0 le_rfl).1 t ht)
  have e : ∀ s, ∫⁻ x, ENNReal.ofReal (θ s x ^ 2) =
      (∫⁻ x, ENNReal.ofReal (max (θ s x - 0) 0 ^ 2)) +
        ∫⁻ x, ENNReal.ofReal (max (-θ s x - 0) 0 ^ 2) := fun s => by
    rw [← lintegral_add_left]
    · refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← sq_eq_max_sq_add]
    · exact ((((hm s).sub_const 0).max measurable_const).pow_const 2).ennreal_ofReal
  rw [e t, e 0]
  exact add_le_add h1 h2

theorem eLpNorm_two_eq_lintegral (f : E → ℝ) :
    eLpNorm f 2 volume = (∫⁻ x, ENNReal.ofReal (f x ^ 2)) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
    Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **`L²` decay**: `‖θ(t)‖₂ ≤ ‖θ(0)‖₂` for `t > 0`. -/
theorem eLpNorm_le_initial {c : ℝ} {θ : ℝ → E → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hLSE : LevelSetEnergy c θ) (hLSE' : LevelSetEnergy c (fun t x => -θ t x)) {t : ℝ}
    (ht : 0 < t) : eLpNorm (θ t) 2 volume ≤ eLpNorm (θ 0) 2 volume := by
  rw [eLpNorm_two_eq_lintegral, eLpNorm_two_eq_lintegral]
  exact ENNReal.rpow_le_rpow (lintegral_sq_le_initial hθm hLSE hLSE' ht) (by norm_num)

/-- `|x| ≤ ∑ⱼ |xⱼ|`. -/
theorem norm_le_sum_abs (x : E) : ‖x‖ ≤ ∑ j, |x j| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ j, ‖x j‖ ^ 2 = ∑ j, |x j| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ (∑ j, |x j|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _

/-- **The velocity on a cube**: `∫_Q |u(t)| ≤ (∑ⱼₖ |Aⱼₖ|) |Q|^{1/2} ‖θ(t)‖₂`. -/
theorem lintegral_velocity_le {A : Matrix (Fin N) (Fin N) ℝ} {θ : ℝ → E → ℝ} {u : ℝ → E → E}
    (hu : IsQGVelocity A θ u) (t : ℝ) (Q : Set E) :
    ∫⁻ x in Q, ‖u t x‖ₑ ≤
      (∑ j, ∑ k, ‖A j k‖ₑ) * (volume Q ^ (1 / (2 : ℝ)) * eLpNorm (θ t) 2 volume) := by
  obtain ⟨g, hg, hug⟩ := hu t
  have hgn : eLpNorm (g : E → ℂ) 2 volume = eLpNorm (θ t) 2 volume :=
    eLpNorm_congr_norm_ae (hg.mono fun x hx => by rw [hx, Complex.norm_real])
  -- each Riesz transform on `Q`
  have hR : ∀ k, ∫⁻ x in Q, ‖(BMO.riesz k g : E → ℂ) x‖ₑ ≤
      volume Q ^ (1 / (2 : ℝ)) * eLpNorm (θ t) 2 volume := fun k => by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Q) (p := 1) (q := 2)
      (by norm_num) (Lp.aestronglyMeasurable (BMO.riesz k g)).restrict
    rw [Measure.restrict_apply_univ,
      show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / (2 : ℝ) by norm_num] at h
    refine h.trans ?_
    rw [mul_comm]
    gcongr
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [← hgn]
    have h1 := FourierMultiplierL2.norm_multiplier_le (BMO.rieszSymbol k) g
    have hb : (BMO.rieszSymbol (n := N) k).bound = 1 := rfl
    rw [hb, one_mul, Lp.norm_def, Lp.norm_def] at h1
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
    exact ENNReal.ofReal_le_ofReal h1
  -- the pointwise bound
  have hpt : ∀ᵐ x, ‖u t x‖ₑ ≤ ∑ j, ∑ k, ‖A j k‖ₑ * ‖(BMO.riesz k g : E → ℂ) x‖ₑ := by
    filter_upwards [ae_all_iff.2 hug] with x hx
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖u t x‖ ≤ ENNReal.ofReal (∑ j, ∑ k, ‖A j k‖ * ‖(BMO.riesz k g : E → ℂ) x‖) := by
          refine ENNReal.ofReal_le_ofReal ((norm_le_sum_abs _).trans (Finset.sum_le_sum fun j _ => ?_))
          rw [hx j]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
      _ = ∑ j, ∑ k, ‖A j k‖ₑ * ‖(BMO.riesz k g : E → ℂ) x‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  calc ∫⁻ x in Q, ‖u t x‖ₑ ≤ ∫⁻ x in Q, ∑ j, ∑ k, ‖A j k‖ₑ * ‖(BMO.riesz k g : E → ℂ) x‖ₑ :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = ∑ j, ∑ k, ‖A j k‖ₑ * ∫⁻ x in Q, ‖(BMO.riesz k g : E → ℂ) x‖ₑ := by
        rw [lintegral_finsetSum' _ fun j _ => ?_]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum' _ fun k _ =>
            ((Lp.aestronglyMeasurable (BMO.riesz k g)).enorm.const_mul _).restrict]
          exact Finset.sum_congr rfl fun k _ =>
            lintegral_const_mul'' _ (Lp.aestronglyMeasurable (BMO.riesz k g)).enorm.restrict
        · exact Finset.aemeasurable_fun_sum _ fun k _ =>
            ((Lp.aestronglyMeasurable (BMO.riesz k g)).enorm.const_mul _).restrict
    _ ≤ ∑ j, ∑ k, ‖A j k‖ₑ * (volume Q ^ (1 / (2 : ℝ)) * eLpNorm (θ t) 2 volume) := by
        gcongr with j _ k _; exact hR k
    _ = _ := by rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]

end CaffarelliVasseur2010

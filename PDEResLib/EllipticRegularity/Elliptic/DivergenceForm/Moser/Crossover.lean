import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Supersolution
import PDEResLib.Toolkit.FunctionSpaces.BMO.JohnNirenberg
import PDEResLib.Toolkit.FunctionSpaces.BMO.VMO.Sobolev

/-!
# The crossover from negative to positive powers

The logarithm of a positive supersolution has bounded mean oscillation, with a bound that depends
only on the dimension and the coefficients. By the John–Nirenberg inequality, the averages of `u^p`
and `u^{−p}` over a cube are then comparable for a small power `p > 0`.

## Main results

* `Moser.exists_meanOsc_le_of_lintegral_le`: Poincaré's inequality on cubes, for gradients in `L²`.
* `Moser.exists_seminormOn_log_le`: `log u` has **bounded mean oscillation**.
* `Moser.exists_lintegral_rpow_mul_lintegral_rpow_neg_le`: the **crossover estimate**
  `(⨍_Q u^p) (⨍_Q u^{−p}) ≤ C`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* F. John, L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math., 1961.
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib BMO

namespace Moser

/-- **The mean oscillation on a cube of half-side `r`** is at most `C √K` if
`∫_Q |Df|² ≤ K r⁻² |Q|`. -/
theorem exists_meanOsc_le_of_lintegral_le (d : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)} {r K : ℝ},
      0 < r → 0 ≤ K → MemWkp volume (cubeOpens c r) 2 1 f →
      ∫⁻ y in cube c r, ‖weakFDeriv volume (cubeOpens c r) f y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (K * r ^ (-2 : ℝ)) * volume (cube c r) →
      meanOsc f (cube c r) ≤ ENNReal.ofReal (C * √K) := by
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sub_setAverage_le
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ℝ (by simp)
  rw [finrank_euclideanSpace_fin] at h
  refine ⟨2 * (C * √(d : ℕ) ^ (d : ℕ)), by positivity, fun {f c r K} hr hK hf hE ↦ ?_⟩
  have hdiam : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ‖x - y‖ ≤ √(d : ℕ) * (2 * r) := fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    linarith [dist_le_of_mem_cube hr.le hx, dist_le_of_mem_cube hr.le hy,
      dist_triangle_right x y c]
  set V := volume (cube c r) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos c hr).ne'
  have hVt : V ≠ ⊤ := volume_cube_ne_top c r
  have h1 := h (cubeOpens c r) (convex_cube c r) _ hdiam (cube c r) subset_rfl hV0 2 one_le_two f hf
  set G := eLpNorm (weakFDeriv volume (cubeOpens c r) f) 2 (volume.restrict (cube c r)) with hG
  have hDm : AEStronglyMeasurable (weakFDeriv volume (cubeOpens c r) f)
    (volume.restrict (cube c r)) := (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in cube c r, f y)
      (volume.restrict (cube c r)) := hf.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const
  have h2 : ∫⁻ x in cube c r, ‖f x - ⨍ y in cube c r, f y‖ₑ ≤
      eLpNorm (fun x ↦ f x - ⨍ y in cube c r, f y) 2 (volume.restrict (cube c r)) *
        V ^ (1 / 2 : ℝ) := by
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hm
    rw [eLpNorm_one_eq_lintegral_eNorm hm, Measure.restrict_apply_univ] at h3
    refine h3.trans_eq ?_
    norm_num [hV]
  have hGle : G ≤ ENNReal.ofReal (√K * r⁻¹) * V ^ (1 / 2 : ℝ) := by
    have h3 : G = (∫⁻ y in cube c r, ‖weakFDeriv volume (cubeOpens c r) f y‖ₑ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) := by
      rw [hG, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hDm]
      simp
    rw [h3]
    refine (ENNReal.rpow_le_rpow hE (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 2
    rw [Real.mul_rpow hK (by positivity), ← Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_neg_one]
  have hD : ENNReal.ofReal (C * (√(d : ℕ) * (2 * r)) ^ (d : ℕ)) =
      ENNReal.ofReal (C * √(d : ℕ) ^ (d : ℕ)) * V := by
    rw [hV, volume_cube c hr.le, ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
  have hVd : V ^ (1 / ((d : ℕ) : ℝ)) = ENNReal.ofReal (2 * r) := by
    rw [hV, volume_cube c hr.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd.ne',
      Real.rpow_one]
  rw [meanOsc, setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in cube c r, ‖f x - ⨍ y in cube c r, f y‖ₑ
      ≤ ENNReal.ofReal (C * (√(d : ℕ) * (2 * r)) ^ (d : ℕ)) * V ^ (-(1 - 1 / ((d : ℕ) : ℝ))) *
          (ENNReal.ofReal (√K * r⁻¹) * V ^ (1 / 2 : ℝ)) * V ^ (1 / 2 : ℝ) :=
        h2.trans (mul_le_mul' (h1.trans (mul_le_mul' le_rfl hGle)) le_rfl)
    _ = ENNReal.ofReal (C * √(d : ℕ) ^ (d : ℕ)) * ENNReal.ofReal (√K * r⁻¹) *
          (V ^ (1 : ℝ) * V ^ (-(1 - 1 / ((d : ℕ) : ℝ)))) * (V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) := by
        rw [hD, ENNReal.rpow_one]
        ring
    _ = ENNReal.ofReal (C * √(d : ℕ) ^ (d : ℕ)) * ENNReal.ofReal (√K * r⁻¹) *
          ENNReal.ofReal (2 * r) * V := by
        rw [← ENNReal.rpow_add _ _ hV0 hVt, ← ENNReal.rpow_add _ _ hV0 hVt,
          show (1 : ℝ) + -(1 - 1 / ((d : ℕ) : ℝ)) = 1 / ((d : ℕ) : ℝ) by ring, hVd,
          add_halves, ENNReal.rpow_one]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

/-- **The logarithm of a supersolution has bounded mean oscillation**: if `u ≥ a > 0` is a
supersolution in the ball of radius `3 d h` around `x`, then the oscillation of `log u` over the
cubes contained in the cube of half-side `h` around `x` is bounded by a constant `M`. -/
theorem exists_seminormOn_log_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B h a : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x (3 * d * h), isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x (3 * d * h), isOpen_ball⟩ lam Lam B A b → B * (3 * d * h) ≤ κ →
      0 < a → (∀ᵐ y ∂volume.restrict (ball x (3 * d * h)), a ≤ u y) → 0 < h →
      MemBMOOn (cube x h) (fun y ↦ Real.log (u y)) ∧
        seminormOn (cube x h) (fun y ↦ Real.log (u y)) ≤ ENNReal.ofReal M := by
  obtain ⟨C₁, hC₁, hosc⟩ := exists_meanOsc_le_of_lintegral_le d
  obtain ⟨C₂, hC₂, hlog⟩ := exists_lintegral_weakFDeriv_log_le d hlam Lam κ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast d.pos
  have hd : (0 : ℝ) < d := by linarith
  have hsd : √(d : ℕ) ≤ d := Real.sqrt_le_self_iff.2 (Or.inr hd1)
  set K := C₂ * 4 * (2 * d) ^ (d : ℕ) with hK
  refine ⟨C₁ * √K + 1, by positivity, fun {A b u B h a x} hu hA hκ ha hua hh ↦ ?_⟩
  have hR : 0 < 3 * d * h := by positivity
  have hbound (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hsub : cube c r ⊆ cube x h) :
      IntegrableOn (fun y ↦ Real.log (u y)) (cube c r) ∧
        meanOsc (fun y ↦ Real.log (u y)) (cube c r) ≤ ENNReal.ofReal (C₁ * √K + 1) := by
    have hc : dist c x ≤ d * h := by
      refine (dist_le_of_mem_cube hh.le (hsub fun i ↦ ?_)).trans
        (mul_le_mul_of_nonneg_right hsd hh.le)
      simpa using hr
    have hrh : r ≤ h := by
      have h1 := measure_mono (μ := volume) hsub
      rw [volume_cube c hr.le, volume_cube x hh.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) d.pos.ne').1 h1
      linarith
    have hdr : d * r ≤ d * h := by gcongr
    have hdr0 : 0 < d * r := by positivity
    -- the balls around the cube
    have h1 : ball c (2 * (d * r)) ⊆ ball x (3 * d * h) := ball_subset_ball' (by linarith)
    have h2 : cube c r ⊆ ball c (3 / 2 * (d * r)) := fun y hy ↦ by
      have := dist_le_of_mem_cube hr.le hy
      have h3 := mul_le_mul_of_nonneg_right hsd hr.le
      rw [mem_ball]
      linarith
    have h3 : ball c (3 / 2 * (d * r)) ⊆ ball c (2 * (d * r)) := ball_subset_ball (by linarith)
    have hle : (⟨ball c (2 * (d * r)), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
      ⟨ball x (3 * d * h), isOpen_ball⟩ := h1
    have hleQ : cubeOpens c r ≤ ⟨ball c (2 * (d * r)), isOpen_ball⟩ := h2.trans h3
    obtain ⟨h4, h5⟩ := hlog (hu.mono hle) (hA.mono hle)
      ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans hκ) ha
      (ae_restrict_of_ae_restrict_of_subset h1 hua) (ρ := 3 / 2 * (d * r)) (by positivity)
      (by linarith)
    have h6 : MemWkp volume (cubeOpens c r) 2 1 fun y ↦ Real.log (u y) := h4.mono_set hleQ
    have : IsFiniteMeasure
        (volume.restrict (cubeOpens c r : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
    refine ⟨h6.memLp.integrable one_le_two, (hosc hr (by positivity : 0 ≤ K) h6 ?_).trans
      (ENNReal.ofReal_le_ofReal (by linarith))⟩
    calc ∫⁻ y in cube c r,
          ‖weakFDeriv volume (cubeOpens c r) (fun y ↦ Real.log (u y)) y‖ₑ ^ (2 : ℝ)
        = ∫⁻ y in cube c r, ‖weakFDeriv volume ⟨ball c (2 * (d * r)), isOpen_ball⟩
            (fun y ↦ Real.log (u y)) y‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [weakFDeriv_ae_eq_of_le h4 hleQ] with y hy
          rw [hy]
      _ ≤ _ := lintegral_mono_set h2
      _ ≤ _ := h5
      _ ≤ ENNReal.ofReal (C₂ * (2 * (d * r) - 3 / 2 * (d * r)) ^ (-2 : ℝ)) *
            volume (cube c (2 * (d * r))) := by
          gcongr
          exact ball_subset_cube _ _
      _ ≤ _ := by
          have e1 : 2 * (d * r) - 3 / 2 * (d * r) = d * r / 2 := by ring
          rw [e1, volume_cube c (by positivity), volume_cube c hr.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hr.le, Real.rpow_two, Real.rpow_two,
            hK, show 2 * (2 * (d * r)) = 2 * d * (2 * r) by ring, mul_pow (2 * (d : ℝ))]
          have e2 : ((d * r / 2) ^ 2)⁻¹ ≤ 4 * (r ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : r ^ 2 ≤ (d * r) ^ 2 := by
              gcongr
              exact le_mul_of_one_le_left hr.le hd1
            linarith
          calc C₂ * ((d * r / 2) ^ 2)⁻¹ * ((2 * d) ^ (d : ℕ) * (2 * r) ^ (d : ℕ))
              ≤ C₂ * (4 * (r ^ 2)⁻¹) * ((2 * d) ^ (d : ℕ) * (2 * r) ^ (d : ℕ)) := by gcongr
            _ = _ := by ring
  have hsem := seminormOn_le_of_forall (Ω := cube x h) fun c r hr hc ↦ (hbound c r hr hc).2
  exact ⟨⟨fun c r hr hc ↦ (hbound c r hr hc).1, hsem.trans_lt ENNReal.ofReal_lt_top⟩, hsem⟩

/-- **The crossover estimate**: there are `0 < p < 1` and `C` such that
`(⨍_Q u^p) (⨍_Q u^{−p}) ≤ C` for every supersolution `u ≥ a > 0` in the ball of radius `3 d h`
around `x`, where `Q` is the cube of half-side `h` around `x`. -/
theorem exists_lintegral_rpow_mul_lintegral_rpow_neg_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ p C : ℝ, 0 < p ∧ p < 1 ∧ 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B h a : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x (3 * d * h), isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x (3 * d * h), isOpen_ball⟩ lam Lam B A b → B * (3 * d * h) ≤ κ →
      0 < a → (∀ᵐ y ∂volume.restrict (ball x (3 * d * h)), a ≤ u y) → 0 < h →
      (⨍⁻ y in cube x h, ENNReal.ofReal (u y) ^ p ∂volume) *
        (⨍⁻ y in cube x h, ENNReal.ofReal (u y) ^ (-p) ∂volume) ≤ ENNReal.ofReal C := by
  obtain ⟨M, hM, hbmo⟩ := exists_seminormOn_log_le d hlam Lam κ
  obtain ⟨c₀, C, hc₀, hC, hJN⟩ := laverage_exp_mul_laverage_exp_neg_le (d : ℕ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast d.pos
  have hd : (0 : ℝ) < d := by linarith
  refine ⟨c₀ / (M + c₀), C ^ 2, by positivity, (div_lt_one (by positivity)).2 (by linarith),
    by positivity, fun {A b u B h a x} hu hA hκ ha hua hh ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbmo hu hA hκ ha hua hh
  have h3 := hJN _ x h (M + c₀) hh (by positivity) h1
    (h2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hsub : cube x h ⊆ ball x (3 * d * h) := fun y hy ↦ by
    have h4 := dist_le_of_mem_cube hh.le hy
    have h5 : √(d : ℕ) ≤ d := Real.sqrt_le_self_iff.2 (Or.inr hd1)
    have h6 := mul_le_mul_of_nonneg_right h5 hh.le
    have h7 : 0 < d * h := by positivity
    rw [mem_ball]
    linarith
  have hexp (q : ℝ) : ∀ᵐ y ∂volume.restrict (cube x h),
      ENNReal.ofReal (Real.exp (q * Real.log (u y))) = ENNReal.ofReal (u y) ^ q := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hua] with y hy
    have h0 : 0 < u y := ha.trans_le hy
    rw [ENNReal.ofReal_rpow_of_pos h0, Real.rpow_def_of_pos h0, mul_comm q]
  rw [setLAverage_eq, setLAverage_eq] at h3 ⊢
  rw [← lintegral_congr_ae (hexp _), ← lintegral_congr_ae (hexp _)]
  refine le_of_eq_of_le ?_ h3
  congr 3
  · funext y
    congr 2
    ring
  · funext y
    congr 2
    ring

end Moser

end EllipticRegularity

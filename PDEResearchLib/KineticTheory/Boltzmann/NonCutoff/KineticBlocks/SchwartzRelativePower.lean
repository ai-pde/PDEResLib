import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.LocalizedPowers

/-!
# Integrability of relative powers against Schwartz products
-/

open MeasureTheory Metric Set
open scoped SchwartzMap

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
/-- `fun x => (1 + ‖x‖) ^ n * ‖f x‖` is integrable. -/
private theorem integrable_one_add_norm_pow_mul_schwartz (f : 𝓢(E, ℝ)) (n : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ n * ‖f x‖) := by
  have hi := (f.integrable.norm.add (f.integrable_pow_mul volume n)).const_mul (2 ^ n)
  refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hp : (1 + ‖x‖) ^ n ≤ (2 : ℝ) ^ n * (1 + ‖x‖ ^ n) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
           _ ≤ _ := le_mul_of_one_le_right (by positivity) (by
             have := pow_nonneg (norm_nonneg x) n
             linarith)
    · calc _ ≤ (2 * ‖x‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
           _ = _ := mul_pow _ _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_right hp (norm_nonneg (f x))
  exact h.trans_eq (by simp only [Pi.add_apply]; ring)

/-- The locally integrable power of a relative distance times two Schwartz
functions is integrable on the product space. No upper restriction on the
power is needed for this Schwartz statement. -/
theorem integrable_schwartz_mul_schwartz_relative_rpow
    (f g : 𝓢(E, ℝ)) {γ : ℝ} (hγ : -(Module.finrank ℝ E : ℝ) < γ) :
    Integrable (fun p : E × E => f p.2 * g p.1 * ‖p.1 - p.2‖ ^ γ)
      (volume.prod volume) := by
  let U (z : E) := ‖z‖ ^ γ
  let A := (ball (0 : E) 1).indicator U
  have hA : Integrable A := by
    let c : E → ℂ := (ball (0 : E) 1).indicator (fun _ => 1)
    have hci : Measurable c := measurable_const.indicator measurableSet_ball
    have hb (z : E) : ‖c z‖ ≤ 1 := by
      by_cases hz : z ∈ ball (0 : E) 1 <;> simp [c, hz]
    have hs : Function.support c ⊆ ball (0 : E) 1 := support_indicator_subset
    refine (integrable_norm_rpow_mul_of_support_subset_ball hγ hci hb hs).re.congr
      (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ ball (0 : E) 1 <;> simp [A, U, c, hz]
  have hshift := measurePreserving_prod_sub_swap (volume : Measure E) volume
  have ha := hshift.integrable_comp_of_integrable (f.integrable.mul_prod hA)
  have hnear : Integrable (fun p : E × E => f p.2 * g p.1 * A (p.1 - p.2))
      (volume.prod volume) := by
    refine (ha.mul_bdd (g.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => SchwartzMap.norm_le_seminorm ℝ g p.1)).congr
        (ae_of_all _ fun p => ?_)
    change f p.2 * A (p.1 - p.2) * g p.1 = f p.2 * g p.1 * A (p.1 - p.2)
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt γ
  have hfar : Integrable (fun p : E × E => f p.2 * g p.1 *
      ((ball (0 : E) 1)ᶜ.indicator U) (p.1 - p.2)) (volume.prod volume) := by
    refine ((integrable_one_add_norm_pow_mul_schwartz g n).mul_prod
      (integrable_one_add_norm_pow_mul_schwartz f n)).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hm : Measurable U := measurable_norm.pow_const _
      exact (((f.continuous.measurable.comp measurable_snd).mul
        (g.continuous.measurable.comp measurable_fst)).mul
          ((hm.indicator measurableSet_ball.compl).comp
            (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · by_cases hp : p.1 - p.2 ∈ ball (0 : E) 1
      · have hn : p.1 - p.2 ∉ (ball (0 : E) 1)ᶜ := by simpa using hp
        rw [indicator_of_notMem hn]
        simp only [mul_zero, norm_zero]
        positivity
      have hp' : 1 ≤ ‖p.1 - p.2‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hp)
      have hb : ‖p.1 - p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) :=
        (norm_sub_le _ _).trans (by nlinarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)])
      have hr : ‖p.1 - p.2‖ ^ γ ≤ ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ n := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow_of_exponent_le hp' hn.le).trans
          (Real.rpow_le_rpow (norm_nonneg _) hb (Nat.cast_nonneg _))
      simp only [U] at *
      rw [indicator_of_mem (mem_compl hp), norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
      rw [mul_pow]
      ring
  refine (hnear.add hfar).congr (ae_of_all _ fun p => ?_)
  by_cases hp : p.1 - p.2 ∈ ball (0 : E) 1
  · simp [A, U, hp]
  · simp [A, U, hp]

end PDEResLib

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-!
# Fixed-block angular limits with a smooth kinetic profile

Compact frequency localization of the kinetic factor supplies the
velocity moment needed by the signed weak-form truncation theorem.
-/

open MeasureTheory Filter
open scoped SchwartzMap NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The signed angular limit with a Schwartz test and an integrable kinetic moment. -/
theorem HasAngularTailBound.tendsto_signedWeakCollision_angularTruncation_schwartz_test
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) {g H : Vel d → ℝ}
    (hg : AEMeasurable g) (hH : AEMeasurable H) (T : 𝓢(Vel d, ℂ))
    (hmoment : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (Φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ g H T)
      (𝓝[>] 0) (𝓝 (signedWeakCollision K Φ g H T)) := by
  let D := SchwartzMap.fderivCLM ℝ (Vel d) ℂ T
  let D₂ := SchwartzMap.fderivCLM ℝ (Vel d) (Vel d →L[ℝ] ℂ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hL : LipschitzWith L (fderiv ℝ T) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · exact D.differentiable
    · intro v
      change ‖D₂ v‖₊ ≤ L
      exact_mod_cast (SchwartzMap.norm_le_seminorm ℝ D₂ v)
  exact h.tendsto_signedWeakCollision_angularTruncation hd hs hΦ
    hg hH T.differentiable
    (SchwartzMap.norm_le_seminorm ℝ T) (SchwartzMap.norm_le_seminorm ℝ D) hL hmoment

/-- Angular truncations converge for a real radial Schwartz kinetic
profile, integrable incoming factors, and a Schwartz test function. -/
theorem HasAngularTailBound.tendsto_signedWeakCollision_angularTruncation_of_schwartz
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (P : 𝓢(Vel d, ℂ))
    (hP : ∀ z, (Φ ‖z‖ : ℂ) = P z)
    {g H : Vel d → ℝ} (hg : Integrable g) (hH : Integrable H) (T : 𝓢(Vel d, ℂ)) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) Φ g H T)
      (𝓝[>] 0) (𝓝 (signedWeakCollision K Φ g H T)) := by
  refine h.tendsto_signedWeakCollision_angularTruncation_schwartz_test
    hd hs hΦ hg.aemeasurable hH.aemeasurable T ?_
  let M := 2 * (SchwartzMap.seminorm ℝ 0 0 P + SchwartzMap.seminorm ℝ 2 0 P)
  have hbound (z : Vel d) :
      ‖P z‖ * (‖z‖ + ‖z‖ ^ (2 * s)) ≤ M := by
    have hzero := SchwartzMap.norm_le_seminorm ℝ P z
    have htwo : ‖z‖ ^ 2 * ‖P z‖ ≤ SchwartzMap.seminorm ℝ 2 0 P := by
      simpa only [norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 2 0 P z
    have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 P := apply_nonneg _ _
    have h2 : 0 ≤ SchwartzMap.seminorm ℝ 2 0 P := apply_nonneg _ _
    by_cases hz : ‖z‖ ≤ 1
    · have he := Real.rpow_le_one (norm_nonneg z) hz (by positivity : 0 ≤ 2 * s)
      calc
        _ ≤ ‖P z‖ * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hz he) (norm_nonneg _)
        _ ≤ M := by dsimp [M]; linarith
    · have h1 : 1 ≤ ‖z‖ := le_of_not_ge hz
      have he := Real.rpow_le_rpow_of_exponent_le h1 (show 2 * s ≤ 2 by linarith)
      rw [Real.rpow_two] at he
      have he₁ : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
      calc
        _ ≤ ‖P z‖ * (‖z‖ ^ 2 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add he₁ he) (norm_nonneg _)
        _ ≤ M := by dsimp [M]; nlinarith
  refine ((hH.norm.mul_prod hg.norm).const_mul M).mono' ?_ ?_
  · have hz : Measurable (fun v : Vel d × Vel d => ‖v.1 - v.2‖) :=
      (measurable_fst.sub measurable_snd).norm
    exact ((hg.aemeasurable.comp_snd.mul hH.aemeasurable.comp_fst).mul
      ((hΦ.comp hz).aemeasurable.mul (hz.add (hz.pow_const (2 * s))).aemeasurable)
      ).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, norm_mul, norm_mul, ← Complex.norm_real (Φ ‖x.1 - x.2‖), hP,
      Real.norm_of_nonneg (by positivity :
        0 ≤ ‖x.1 - x.2‖ + ‖x.1 - x.2‖ ^ (2 * s))]
    exact (mul_le_mul_of_nonneg_left (hbound (x.1 - x.2)) (by positivity)).trans_eq (by
      simp only [Real.norm_eq_abs]
      ac_rfl)

end KineticTheory.Boltzmann.NonCutoff

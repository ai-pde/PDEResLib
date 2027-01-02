import PDEResLib.EllipticRegularity.Kinetic.Equation.Truncation
import PDEResLib.EllipticRegularity.Kinetic.Regularity.Gain

/-!
# The energy estimate for solutions of kinetic equations

The velocity gradient of a solution is bounded in the half ball by the norm of the solution and of
the source. The energy estimate for nonnegative subsolutions is applied to the truncations `(f +
X)₊` and `(−f + X)₊`, where `X` is the size of `f`.

## Main results

* `exists_eLpNorm_grad_le`: the bound of the gradient.
* `exists_eLpNorm_le_of_ae_bound`: the norm in `L²` of a bounded function on a subset of the unit
  ball.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U : Set (Phase d)} {lam Lam : ℝ}

/-- The norm of a bounded function in `L²` of a subset of the unit ball. -/
theorem exists_eLpNorm_le_of_ae_bound (d : ℕ) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ (B : Set (Phase d)) (u : Phase d → ℝ) (M : ℝ), B ⊆ ball 0 1 →
      AEStronglyMeasurable u (volume.restrict B) → (∀ᵐ z ∂volume.restrict B, ‖u z‖ ≤ M) →
      eLpNorm u 2 (volume.restrict B) ≤ ENNReal.ofReal (v * M) := by
  have ht : volume (ball (0 : Phase d) 1) ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  refine ⟨_, ENNReal.toReal_nonneg (a := volume (ball (0 : Phase d) 1) ^ (2 : ℝ≥0∞).toReal⁻¹),
    fun B u M hB hm hu ↦ (eLpNorm_le_of_ae_bound hm hu).trans ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht,
    Measure.restrict_apply_univ]
  gcongr

/-- The energy estimate for the truncation `(f + X)₊` of a subsolution. -/
private theorem exists_eLpNorm_indicator_grad_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (M X : ℝ),
      0 ≤ M → 0 ≤ X → IsEllipticSub (ball 0 1) lam Lam f H S (fun _ ↦ M) →
      eLpNorm f 2 (volume.restrict (closedBall 0 (3 / 4))) ≤ ENNReal.ofReal X →
      eLpNorm ({z | -X < f z}.indicator H) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
        ENNReal.ofReal (C * (X + M)) := by
  obtain ⟨C, hC, hE⟩ := exists_eLpNorm_grad_le_of_isEllipticSub d hlam Lam 1
  obtain ⟨v, hv, hbd⟩ := exists_eLpNorm_le_of_ae_bound d
  refine ⟨C / (3 / 4 - 5 / 8) * (1 + v), by positivity, fun f H S M X hM hX hf hfX ↦ ?_⟩
  have hU : ball (0 : Phase d) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h34 : (3 / 4 : ℝ) < 1 := by norm_num
  have mf := (memLp_ball_of_lt hf.sub.memLp h34).aestronglyMeasurable
  have ht := hf.posPart_sub_const isOpen_ball hlam.le (-X)
  have h1 : eLpNorm (fun z ↦ max (f z - -X) 0) 2 (volume.restrict (ball 0 (3 / 4))) ≤
      ENNReal.ofReal X + ENNReal.ofReal (v * X) := by
    refine (eLpNorm_mono (g := f + fun _ ↦ X) (memLp_ball_of_lt ht.sub.memLp
      h34).aestronglyMeasurable fun z ↦ ?_).trans ((eLpNorm_add_le one_le_two).trans (add_le_add
        ((eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans hfX)
          (hbd _ _ X hU aestronglyMeasurable_const (by simp [abs_of_nonneg hX]))))
    rw [Real.norm_of_nonneg (le_max_right _ _), sub_neg_eq_add]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h2 : eLpNorm ({z | -X < f z}.indicator fun _ ↦ M) 2 (volume.restrict (ball 0 (3 / 4))) ≤
      ENNReal.ofReal (v * M) :=
    hbd _ _ M hU (aestronglyMeasurable_const.indicator₀
      (nullMeasurableSet_lt aemeasurable_const mf.aemeasurable)) (.of_forall fun z ↦
        (norm_indicator_le_norm_self _ z).trans (Real.norm_of_nonneg hM).le)
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono (closedBall_subset_ball (by norm_num))
    le_rfl)).trans ((hE (5 / 8) (3 / 4) _ _ _ _ (by norm_num) (by norm_num) h34.le (ht.mono hU)
      (.of_forall fun z ↦ le_max_right _ _) (indicator_nonneg fun _ _ ↦ hM)).trans ?_)
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right ((add_le_add h1 h2).trans ?_) _
  rw [← ENNReal.ofReal_add hX (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The energy estimate for solutions**: the velocity gradient in the half ball is bounded by the
norm of the solution and the source. -/
theorem exists_eLpNorm_grad_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (M X : ℝ),
      0 ≤ M → 0 < X → IsEllipticSub (ball 0 1) lam Lam f H S (fun _ ↦ M) →
      IsEllipticSub (ball 0 1) lam Lam (-f) (-H) (-S) (fun _ ↦ M) →
      eLpNorm f 2 (volume.restrict (closedBall 0 (3 / 4))) ≤ ENNReal.ofReal X →
      eLpNorm H 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal (C * (X + M)) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_indicator_grad_le d hlam Lam
  refine ⟨2 * C, by positivity, fun f H S M X hM hX hf hf' hfX ↦ ?_⟩
  have h1 := h f H S M X hM hX.le hf hfX
  have h2 := h (-f) (-H) (-S) M X hM hX.le hf' (by rwa [eLpNorm_neg])
  have hKU : closedBall (0 : Phase d) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have m := hf.sub.memLp _ hKU (isCompact_closedBall _ _)
  have mH := hf.sub.memLp_grad _ hKU (isCompact_closedBall _ _)
  have e := mH.aestronglyMeasurable.indicator₀
    (nullMeasurableSet_lt (f := fun _ ↦ -X) aemeasurable_const m.aemeasurable).compl
  rw [← indicator_self_add_compl {z | -X < f z} H, mul_assoc, two_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add h1 ((eLpNorm_mono e fun z ↦ ?_).trans h2))
  by_cases hz : -X < f z
  · simp [hz]
  · simp [hz, show f z < X by linarith]

end EllipticRegularity.Kinetic

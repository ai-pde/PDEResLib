import PDEResLib.EllipticRegularity.Kinetic.Equation.WeakSolutions
import PDEResLib.EllipticRegularity.Kinetic.Harnack.SmallPowers
import PDEResLib.EllipticRegularity.Kinetic.Harnack.WeakHarnack

/-!
# The Harnack inequality for kinetic equations

The weak Harnack inequality bounds the integral of a small power of a nonnegative solution over a
ball of earlier times by its values on `Q_{1/2}`, and the local bound by small powers bounds the
solution on a smaller ball by this integral. The estimate is stated in the coordinates of the
Galilean scaling `T_{z,s}`, that is, for all points and all scales.

## Main results

* `exists_harnack_of_isEllipticSub`: the **Harnack inequality** for functions `h ≥ 0` such that `h`
  and `-h` are subsolutions.
* `IsWeakSolution.exists_harnack`: the same for weak solutions of the equation with coefficients.

## References

* F. Golse, C. Imbert, C. Mouhot, A. Vasseur, *Harnack inequality for kinetic Fokker–Planck
  equations with rough coefficients and application to the Landau equation*, Ann. Sc. Norm. Super.
  Pisa, 2019.
* J. Guerand, C. Mouhot, *Quantitative De Giorgi methods in kinetic theory*, J. Éc. polytech. Math.
  9 (2022).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

/-- **The Harnack inequality**: the values of a nonnegative solution at earlier times are bounded by
those at later times and the bound of the source, at every point and every scale. -/
theorem exists_harnack_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R C : ℝ, 10 ≤ R ∧ 0 < C ∧ ∀ (U : Set (Phase d)) (h : Phase d → ℝ)
      (H S H' S' : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ) (z : Phase d) (s : ℝ), 0 ≤ A →
      IsEllipticSub U lam Lam h H S (fun _ ↦ A) → IsEllipticSub U lam Lam (-h) H' S' (fun _ ↦ A) →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ h y) → 0 < s → s ≤ 1 →
      MapsTo ((kinetic d).map z s) (ball 0 R) U →
      ∀ᵐ y ∂volume.restrict (ball (pastCenter d) (1 / 8)), ∀ᵐ y' ∂volume.restrict (cyl 0 (1 / 2)),
        h ((kinetic d).map z s y) ≤ C * (h ((kinetic d).map z s y') + s ^ 2 * A) := by
  obtain ⟨R, ε, C, hR, hε, hε1, hC, hweak⟩ := exists_weakHarnack_of_isEllipticSub_neg d hlam hLam
  obtain ⟨C', hC', hloc⟩ := exists_ae_le_lintegral_rpow_of_isEllipticSub d hlam hLam (pastCenter d)
    (R := 1 / 4) (by norm_num) hε (by linarith)
  refine ⟨R, C' * (C + 1), hR, by positivity,
    fun U h H S H' S' A z s hA hh hh' h0 hs hs1 hU ↦ ?_⟩
  have hV : ball (pastCenter d) (1 / 4) ⊆ ball 0 R :=
    (ball_subset_ball (by norm_num)).trans (ball_pastCenter_subset_ball d (by linarith))
  have h0T := (kinetic d).ae_restrict_comp_map hs hU h0
  have hA' : 0 ≤ s ^ 2 * A := by positivity
  have h1 := hloc _ _ _ _ hA' ((hh.comp_map hLam hs hs1 hU).mono hV)
  have h2 := hweak _ _ _ _ hA' (hh'.comp_map hLam hs hs1 hU) h0T
  rw [show ∫⁻ y in ball (pastCenter d) (1 / 4), ENNReal.ofReal
      (max ((h ∘ (kinetic d).map z s) y) 0 ^ ε) = ∫⁻ y in ball (pastCenter d) (1 / 4),
        ENNReal.ofReal ((h ∘ (kinetic d).map z s) y ^ ε) from
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hV h0T).mono fun y hy ↦ by
      simp only [Function.comp_apply, max_eq_left hy]), show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]
    at h1
  filter_upwards [h1] with y hy
  filter_upwards [h2, ae_restrict_of_ae_restrict_of_subset
    (cyl_zero_half_subset_ball d (by linarith)) h0T] with y' hy' h3
  have h4 : 0 ≤ h ((kinetic d).map z s y') + s ^ 2 * A := add_nonneg h3 hA'
  have h5 := hy.trans (mul_le_mul_right (add_le_add_left hy' _) _)
  rw [← ENNReal.ofReal_add (mul_nonneg hC.le h4) hA', ← ENNReal.ofReal_mul hC'.le] at h5
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC'.le
  linarith

/-- **The Harnack inequality for weak solutions** `f ≥ 0` of
`(∂ₜ + v · ∇ₓ) f = ∇ᵥ · (A ∇ᵥ f) + b · ∇ᵥ f + g` with measurable elliptic coefficients, a bounded
drift and a bounded source. -/
theorem IsWeakSolution.exists_harnack (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R C : ℝ, 10 ≤ R ∧ 0 < C ∧ ∀ (U : Set (Phase d)) (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) (b H : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ)
      (M : ℝ) (z : Phase d) (s : ℝ), 0 ≤ M → IsEllipticCoeff U lam Lam A b →
      AEStronglyMeasurable g (volume.restrict U) → (∀ᵐ y ∂volume.restrict U, |g y| ≤ M) →
      IsWeakSolution U A b g f H → (∀ᵐ y ∂volume.restrict U, 0 ≤ f y) → 0 < s → s ≤ 1 →
      MapsTo ((kinetic d).map z s) (ball 0 R) U →
      ∀ᵐ y ∂volume.restrict (ball (pastCenter d) (1 / 8)), ∀ᵐ y' ∂volume.restrict (cyl 0 (1 / 2)),
        f ((kinetic d).map z s y) ≤ C * (f ((kinetic d).map z s y') + s ^ 2 * M) := by
  obtain ⟨R, C, hR, hC, h⟩ := exists_harnack_of_isEllipticSub d hlam hLam
  exact ⟨R, C, hR, hC, fun U A b H g f M z s hM hA hg hgM hf ↦ h U f _ _ _ _ M z s hM
    (hf.isEllipticSub hA hg hgM) (hf.neg.isEllipticSub hA hg.neg (by simpa using hgM))⟩

end EllipticRegularity.Kinetic

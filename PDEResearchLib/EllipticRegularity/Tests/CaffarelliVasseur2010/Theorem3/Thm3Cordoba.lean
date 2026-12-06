import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Equation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TaylorSubtractedExtensionGlobal
import PDEResearchLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform

/-!
# Helpers for the Córdoba–Córdoba inequality

* `thm3_abs_secondDiff_le` — `|2G(x) − G(x + y) − G(x − y)| ≤ 2B|y|²` when `∇G` is `B`-Lipschitz;
* `thm3_integrable_mul_kernel` — `F(y) |y|^{−N−1}` is integrable when `|F(y)| ≤ A min(|y|², 1)`;
* `thm3_convex_remainder` — for convex differentiable `φ`,
  `0 ≤ φ(b) − φ(a) − φ'(a)(b − a) ≤ (φ'(b) − φ'(a))(b − a)`.
-/

open MeasureTheory Metric

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- First-order Taylor bound: `|G(x + y) − G(x) − ∇G(x) y| ≤ B|y|²` when `∇G` is `B`-Lipschitz. -/
theorem thm3_abs_taylor_le {G : E → ℝ} (hG : Differentiable ℝ G) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ p q, ‖fderiv ℝ G p - fderiv ℝ G q‖ ≤ B * ‖p - q‖) (x y : E) :
    |G (x + y) - G x - fderiv ℝ G x y| ≤ B * ‖y‖ ^ 2 := by
  set L := fderiv ℝ G x
  have hd : ∀ z, HasFDerivAt (fun z => G z - L z) (fderiv ℝ G z - L) z :=
    fun z => (hG z).hasFDerivAt.sub L.hasFDerivAt
  have key := (convex_segment x (x + y)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => G z - L z) (C := B * ‖y‖) (fun z _ => (hd z).differentiableAt)
    (fun z hz => by
      rw [(hd z).fderiv]
      refine (hL z x).trans (mul_le_mul_of_nonneg_left ?_ hB)
      rw [segment_eq_image'] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2)
    (left_mem_segment ℝ x (x + y)) (right_mem_segment ℝ x (x + y))
  rw [add_sub_cancel_left, map_add] at key
  rw [sq, ← mul_assoc]
  calc |G (x + y) - G x - L y| = ‖G (x + y) - (L x + L y) - (G x - L x)‖ := by
        rw [Real.norm_eq_abs]; ring_nf
    _ ≤ _ := key

/-- Second differences: `|2G(x) − G(x + y) − G(x − y)| ≤ 2B|y|²` when `∇G` is `B`-Lipschitz. -/
theorem thm3_abs_secondDiff_le {G : E → ℝ} (hG : Differentiable ℝ G) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ p q, ‖fderiv ℝ G p - fderiv ℝ G q‖ ≤ B * ‖p - q‖) (x y : E) :
    |2 * G x - G (x + y) - G (x - y)| ≤ 2 * B * ‖y‖ ^ 2 := by
  have h1 := thm3_abs_taylor_le hG hB hL x y
  have h2 := thm3_abs_taylor_le hG hB hL x (-y)
  rw [← sub_eq_add_neg, map_neg, norm_neg] at h2
  calc |2 * G x - G (x + y) - G (x - y)|
      = |-((G (x + y) - G x - fderiv ℝ G x y) + (G (x - y) - G x - -fderiv ℝ G x y))| := by
        congr 1; ring
    _ ≤ |G (x + y) - G x - fderiv ℝ G x y| + |G (x - y) - G x - -fderiv ℝ G x y| := by
        rw [abs_neg]; exact abs_add_le _ _
    _ ≤ 2 * B * ‖y‖ ^ 2 := by linarith

/-- A `C²` function with `‖∇²f‖ ≤ B` has a `B`-Lipschitz gradient. -/
theorem thm3_fderiv_lipschitz {f : E → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (p q : E) :
    ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ B * ‖p - q‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z)
    (fun z _ => hf2 z) (Set.mem_univ q) (Set.mem_univ p)

/-- A `C¹` function with `‖∇f‖ ≤ B` is `B`-Lipschitz. -/
theorem thm3_abs_sub_le {f : E → ℝ} (hf : Differentiable ℝ f) {B : ℝ}
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (p q : E) : |f p - f q| ≤ B * ‖p - q‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hf1 z)
    (Set.mem_univ q) (Set.mem_univ p)

/-- `F(y) |y|^{−N−1}` is integrable on `ℝᴺ` (`N ≥ 1`) when `|F(y)| ≤ A |y|²` and `|F(y)| ≤ A`. -/
theorem thm3_integrable_mul_kernel (hN : 1 ≤ N) {F : E → ℝ} (hF : AEStronglyMeasurable F volume)
    {A : ℝ} (h1 : ∀ y, |F y| ≤ A * ‖y‖ ^ 2) (h2 : ∀ y, |F y| ≤ A) :
    Integrable (fun y => F y * ‖y‖ ^ (-((N : ℝ) + 1))) := by
  haveI := PDEResLib.TaylorSubtractedExtension.nontrivial_euclideanSpace hN
  have hA : 0 ≤ A := (abs_nonneg _).trans (h2 0)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hball : IntegrableOn (fun y : E => ‖y‖ ^ (-((N : ℝ) - 1))) (ball 0 1) :=
    RieszPotentialFT.integrableOn_norm_rpow_neg_ball (by simp) one_pos
  have hout : IntegrableOn (fun y : E => ‖y‖ ^ (-((N : ℝ) + 1))) (closedBall 0 (1 / 2))ᶜ :=
    PDEResLib.TaylorSubtractedExtension.integrableOn_norm_rpow_compl_closedBall
      hN (by linarith) (by norm_num)
  refine Integrable.mono' (((hball.integrable_indicator measurableSet_ball).add
    (hout.integrable_indicator measurableSet_closedBall.compl)).const_mul A)
    (hF.mul (measurable_norm.pow_const _).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  have hK : 0 ≤ ‖y‖ ^ (-((N : ℝ) + 1)) := Real.rpow_nonneg (norm_nonneg _) _
  have hI1 : 0 ≤ (ball (0 : E) 1).indicator (fun y : E => ‖y‖ ^ (-((N : ℝ) - 1))) y :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hI2 : 0 ≤ (closedBall (0 : E) (1 / 2))ᶜ.indicator (fun y : E => ‖y‖ ^ (-((N : ℝ) + 1))) y :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg hK]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · rw [Set.indicator_of_mem (by simpa using hy)]
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [norm_zero, Real.zero_rpow (by linarith), mul_zero]
      exact mul_nonneg hA (add_nonneg (Real.rpow_nonneg le_rfl _) hI2)
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have : ‖y‖ ^ 2 * ‖y‖ ^ (-((N : ℝ) + 1)) = ‖y‖ ^ (-((N : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; push_cast; ring
    calc |F y| * ‖y‖ ^ (-((N : ℝ) + 1)) ≤ A * ‖y‖ ^ 2 * ‖y‖ ^ (-((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (h1 y) hK
      _ = A * ‖y‖ ^ (-((N : ℝ) - 1)) := by rw [mul_assoc, this]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI2) hA
  · rw [Set.indicator_of_mem (show y ∈ (closedBall (0 : E) (1 / 2))ᶜ by
      simp only [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; linarith)]
    calc |F y| * ‖y‖ ^ (-((N : ℝ) + 1)) ≤ A * ‖y‖ ^ (-((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (h2 y) hK
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hI1) hA

/-- Tangent-line bounds for a convex differentiable `φ`:
`0 ≤ φ(b) − φ(a) − φ'(a)(b − a) ≤ (φ'(b) − φ'(a))(b − a)`. -/
theorem thm3_convex_remainder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hd : Differentiable ℝ φ)
    (a b : ℝ) : 0 ≤ φ b - φ a - deriv φ a * (b - a) ∧
      φ b - φ a - deriv φ a * (b - a) ≤ (deriv φ b - deriv φ a) * (b - a) := by
  have hmono := hφ.monotoneOn_deriv (fun x _ => hd x)
  rcases lt_trichotomy a b with hab | rfl | hab
  · obtain ⟨c, hc, hc'⟩ :=
      exists_deriv_eq_slope φ hab hd.continuous.continuousOn hd.differentiableOn
    have h1 := hmono trivial trivial hc.1.le
    have h2 := hmono trivial trivial hc.2.le
    have heq : φ b - φ a = deriv φ c * (b - a) := by
      rw [hc', div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
    constructor <;> nlinarith
  · simp
  · obtain ⟨c, hc, hc'⟩ :=
      exists_deriv_eq_slope φ hab hd.continuous.continuousOn hd.differentiableOn
    have h1 := hmono trivial trivial hc.1.le
    have h2 := hmono trivial trivial hc.2.le
    have heq : φ b - φ a = deriv φ c * (b - a) := by
      rw [hc', div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 hab.ne')]; ring
    constructor <;> nlinarith

end CaffarelliVasseur2010

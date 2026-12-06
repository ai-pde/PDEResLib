import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelKernel
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem3.Thm3Cordoba
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonIntegral

/-!
# Appendix B, Duhamel formula: `Λ` on test functions and the Poisson semigroup

For `ψ ∈ C_c^∞(ℝᴺ)`, `N ≥ 1`:

* `exists_secondDiff_bound` — `|2ψ(y) − ψ(y+h) − ψ(y−h)| ≤ A min(|h|², 1)`;
* `abs_fracLap_le`, `integrable_fracLap` — `Λψ` is bounded and integrable (decay `|y|^{−N−1}`);
* `tendsto_poissonConv_sub` — **normalisation**: `(P_ε ∗ ψ − ψ)/ε → −Λψ` pointwise as `ε → 0⁺`,
  with the uniform bound `abs_poissonConv_sub_le` (`lapConst N` is the Poisson-kernel constant);
* `integral_dtP_mul` — **`P_τ` is the semigroup of `Λ`**: `∂_τP_τ ∗ ψ = −P_τ ∗ Λψ`
  (semigroup law + normalisation + uniqueness of the derivative);
* `integral_poissonKernel_mul_fderiv` — integration by parts `P_τ ∗ ∂_vψ = (∂_vP_τ) ∗ ψ`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

open PDEResLib.Laplace (halfSpacePoissonKernel halfSpacePoissonKernel_conv
  halfSpacePoissonKernel_neg halfSpacePoissonKernel_nonneg integrable_halfSpacePoissonKernel
  integral_halfSpacePoissonKernel measurable_halfSpacePoissonKernel_uncurry)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "PK" => halfSpacePoissonKernel E

/-! ### Test functions -/

section Test

variable {ψ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- A test function is bounded. -/
theorem testFn_bound (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ M, 0 ≤ M ∧ ∀ y, |ψ y| ≤ M := by
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun y => hM y⟩

/-- The gradient of a test function is bounded. -/
theorem testFn_fderiv_bound (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ M, 0 ≤ M ∧ ∀ y, ‖fderiv ℝ ψ y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- A test function is integrable. -/
theorem testFn_integrable (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable ψ :=
  hψ.continuous.integrable_of_hasCompactSupport hψc

/-- The gradient of a test function is integrable. -/
theorem testFn_integrable_fderiv (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fderiv ℝ ψ) :=
  (hψ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hψc.fderiv ℝ)

/-- **Second differences** of a test function: `|2ψ(y) − ψ(y+h) − ψ(y−h)| ≤ A |h|²` and `≤ A`. -/
theorem exists_secondDiff_bound (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ A, 0 ≤ A ∧ ∀ y h, |2 * ψ y - ψ (y + h) - ψ (y - h)| ≤ A * ‖h‖ ^ 2 ∧
      |2 * ψ y - ψ (y + h) - ψ (y - h)| ≤ A := by
  obtain ⟨M, hM0, hM⟩ := testFn_bound hψ hψc
  have h2 : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  obtain ⟨B, hB⟩ := (h2.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hψc.fderiv ℝ).fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨max (2 * B) (4 * M), by positivity, fun y h => ⟨?_, ?_⟩⟩
  · have := thm3_abs_secondDiff_le (hψ.differentiable (by simp)) hB0
      (thm3_fderiv_lipschitz (contDiff_infty.1 hψ 2) hB) y h
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have := hM y; have := hM (y + h); have := hM (y - h)
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_le] at *; constructor <;> linarith

/-- The kernel integrand of `Λψ` is integrable. -/
theorem integrable_secondDiff_kernel (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (y : E) :
    Integrable (fun h : E => (2 * ψ y - ψ (y + h) - ψ (y - h)) * ‖h‖ ^ (-((N : ℝ) + 1))) := by
  obtain ⟨A, -, hA⟩ := exists_secondDiff_bound hψ hψc
  exact thm3_integrable_mul_kernel hN (by fun_prop) (fun h => (hA y h).1) (fun h => (hA y h).2)

/-- The dominating kernel `G(h) = A min(|h|², 1) |h|^{−N−1}`. -/
theorem exists_secondDiff_dominant (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ G : E → ℝ, Integrable G ∧ (∀ h, 0 ≤ G h) ∧
      ∀ y h, |2 * ψ y - ψ (y + h) - ψ (y - h)| * ‖h‖ ^ (-((N : ℝ) + 1)) ≤ G h := by
  obtain ⟨A, hA0, hA⟩ := exists_secondDiff_bound hψ hψc
  refine ⟨fun h => A * min (‖h‖ ^ 2) 1 * ‖h‖ ^ (-((N : ℝ) + 1)), ?_, fun h => by positivity,
    fun y h => ?_⟩
  · refine thm3_integrable_mul_kernel hN (A := A) (by fun_prop) (fun h => ?_) (fun h => ?_)
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hA0
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hA0 (min_le_right _ _)
  · exact mul_le_mul_of_nonneg_right (by
      rcases le_total (‖h‖ ^ 2) 1 with h1 | h1
      · rw [min_eq_left h1]; exact (hA y h).1
      · rw [min_eq_right h1, mul_one]; exact (hA y h).2) (Real.rpow_nonneg (norm_nonneg _) _)

/-- `Λψ` is bounded. -/
theorem exists_fracLap_bound (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ B, 0 ≤ B ∧ ∃ G : E → ℝ, Integrable G ∧ (∀ h, 0 ≤ G h) ∧
      (∀ y h, |2 * ψ y - ψ (y + h) - ψ (y - h)| * ‖h‖ ^ (-((N : ℝ) + 1)) ≤ G h) ∧
      B = lapConst N / 2 * ∫ h, G h ∧ ∀ y, |fracLap ψ y| ≤ B := by
  obtain ⟨G, hG, hG0, hGb⟩ := exists_secondDiff_dominant hN hψ hψc
  have hc := lapConst_pos N
  refine ⟨lapConst N / 2 * ∫ h, G h, mul_nonneg (by positivity) (integral_nonneg hG0), G, hG, hG0,
    hGb, rfl, fun y => ?_⟩
  rw [fracLap, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hG (ae_of_all _ fun h => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hGb y h

/-- `Λψ` is measurable. -/
theorem measurable_fracLap (hψ : ContDiff ℝ ∞ ψ) : Measurable (fracLap ψ) := by
  have hm : Measurable (fun p : E × E =>
      (2 * ψ p.1 - ψ (p.1 + p.2) - ψ (p.1 - p.2)) * ‖p.2‖ ^ (-((N : ℝ) + 1))) := by
    have := hψ.continuous.measurable; fun_prop
  have := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  exact this.measurable.const_mul _

/-- **Decay**: `|Λψ(y)| ≤ c_N ‖ψ‖₁ (|y|/2)^{−N−1}` outside twice the support. -/
theorem abs_fracLap_le_far (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hR : tsupport ψ ⊆ Metric.closedBall 0 R) {y : E} (hy : 2 * R ≤ ‖y‖) (hy0 : 0 < ‖y‖) :
    |fracLap ψ y| ≤ lapConst N * (∫ x, |ψ x|) * (‖y‖ / 2) ^ (-((N : ℝ) + 1)) := by
  have hψi := testFn_integrable hψ hψc
  have hc := lapConst_pos N
  have hy0' : ψ y = 0 := by
    by_contra h
    have := hR (subset_tsupport _ h)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    have hR0 : 0 < R := by linarith
    linarith
  set K := (‖y‖ / 2) ^ (-((N : ℝ) + 1))
  have hfar : ∀ h : E, |ψ (y + h)| * ‖h‖ ^ (-((N : ℝ) + 1)) ≤ |ψ (y + h)| * K := by
    intro h
    by_cases hψh : ψ (y + h) = 0
    · simp [hψh]
    have := hR (subset_tsupport _ hψh)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    have h1 : ‖y‖ / 2 ≤ ‖h‖ := by
      have := norm_sub_norm_le y (-h)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith [norm_le_insert' (y + h) h]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h1
      (by linarith)) (abs_nonneg _)
  have hfar' : ∀ h : E, |ψ (y - h)| * ‖h‖ ^ (-((N : ℝ) + 1)) ≤ |ψ (y - h)| * K := by
    intro h; have := hfar (-h); rwa [norm_neg, ← sub_eq_add_neg] at this
  have hbd : Integrable (fun h : E => (|ψ (y + h)| + |ψ (y - h)|) * K) :=
    ((hψi.abs.comp_add_left y).add (hψi.abs.comp_sub_left y)).mul_const K
  rw [fracLap, abs_mul, abs_of_pos (by positivity)]
  calc lapConst N / 2 * |∫ h, (2 * ψ y - ψ (y + h) - ψ (y - h)) * ‖h‖ ^ (-((N : ℝ) + 1))|
      ≤ lapConst N / 2 * ∫ h, (|ψ (y + h)| + |ψ (y - h)|) * K := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hbd (ae_of_all _ fun h => ?_)
        rw [hy0', Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          add_mul]
        calc |2 * 0 - ψ (y + h) - ψ (y - h)| * ‖h‖ ^ (-((N : ℝ) + 1))
            ≤ (|ψ (y + h)| + |ψ (y - h)|) * ‖h‖ ^ (-((N : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
              rw [mul_zero, zero_sub, ← neg_add', abs_neg]; exact abs_add_le _ _
          _ ≤ _ := by rw [add_mul]; exact add_le_add (hfar h) (hfar' h)
    _ = lapConst N * (∫ x, |ψ x|) * K := by
        rw [integral_mul_const, integral_add (hψi.abs.comp_add_left y) (hψi.abs.comp_sub_left y),
          integral_add_left_eq_self (fun x => |ψ x|) y,
          integral_sub_left_eq_self (fun x => |ψ x|) volume y]
        ring

/-- **`Λψ ∈ L¹`** for a test function. -/
theorem integrable_fracLap (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fracLap ψ) := by
  obtain ⟨B, hB0, -, -, -, -, -, hB⟩ := exists_fracLap_bound hN hψ hψc
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hψc.isCompact.isBounded
  set R := max R₀ 1
  have hR : tsupport ψ ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR1 : 1 ≤ R := le_max_right _ _
  set I := ∫ x, |ψ x|
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  set s := ((N : ℝ) + 1) / 2
  have hc := lapConst_pos N
  set D := B * (1 + 4 * R ^ 2) ^ s + lapConst N * I * 2 ^ ((N : ℝ) + 1) * 2 ^ s
  refine Integrable.mono' ((integrable_one_add_sq_rpow N).const_mul D)
    (measurable_fracLap hψ).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  have hρ : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hW : 0 ≤ (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by positivity
  rcases lt_or_ge ‖y‖ (2 * R) with hy | hy
  · -- near: `|Λψ| ≤ B ≤ B (1 + 4R²)^s (1 + |y|²)^{−s}`
    have h1 : 1 ≤ (1 + 4 * R ^ 2) ^ s * (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
      rw [neg_div, Real.rpow_neg hρ.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg y]) (by positivity)
    calc |fracLap ψ y| ≤ B := hB y
      _ ≤ B * ((1 + 4 * R ^ 2) ^ s * (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2)) :=
          le_mul_of_one_le_right hB0 h1
      _ ≤ D * (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hW
  · -- far: `|Λψ| ≤ c_N I (|y|/2)^{−N−1} ≤ c_N I 2^{N+1} 2^s (1 + |y|²)^{−s}`
    have hy1 : 1 ≤ ‖y‖ := by linarith
    have hy0 : 0 < ‖y‖ := by linarith
    have h1 := abs_fracLap_le_far hψ hψc hR hy hy0
    have h2 : (‖y‖ / 2) ^ (-((N : ℝ) + 1)) =
        2 ^ ((N : ℝ) + 1) * (‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
      rw [Real.div_rpow hy0.le (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hy0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
      ring_nf
    have h3 : (‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) ≤ 2 ^ s * (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
      have : (‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) ≤ (2⁻¹ * (1 + ‖y‖ ^ 2)) ^ (-((N : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      rwa [Real.mul_rpow (by norm_num) hρ.le, Real.inv_rpow (by norm_num), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, ← neg_div] at this
    calc |fracLap ψ y| ≤ lapConst N * I * (‖y‖ / 2) ^ (-((N : ℝ) + 1)) := h1
      _ ≤ lapConst N * I * 2 ^ ((N : ℝ) + 1) * 2 ^ s * (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
          rw [h2, mul_assoc (lapConst N * I * 2 ^ ((N : ℝ) + 1)), mul_assoc (lapConst N * I)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity)
      _ ≤ D * (1 + ‖y‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hW

/-! ### Normalisation: `Λ` is the generator of the Poisson semigroup -/

/-- `P_ε ∗ (bounded)` is integrable against the kernel. -/
theorem integrable_poissonKernel_mul_bdd {ε : ℝ} (hε : 0 < ε) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    Integrable (fun h => PK ε h * v h) :=
  (integrable_halfSpacePoissonKernel hε).mul_bdd hv
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-- `(|h|²)^{−(N+1)/2} = |h|^{−N−1}`. -/
theorem norm_sq_rpow_eq (h : E) :
    (‖h‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) = ‖h‖ ^ (-((N : ℝ) + 1)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring

/-- `(P_ε ∗ ψ − ψ)(y) = −ε (c_N/2) ∫ (2ψ(y) − ψ(y+h) − ψ(y−h)) (|h|² + ε²)^{−(N+1)/2} dh`. -/
theorem poissonConv_sub_eq (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {ε : ℝ}
    (hε : 0 < ε) (y : E) :
    (∫ h, PK ε h * ψ (y - h)) - ψ y = -(ε * (lapConst N / 2)) *
      ∫ h, (2 * ψ y - ψ (y + h) - ψ (y - h)) * (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
  obtain ⟨M, hM0, hM⟩ := testFn_bound hψ hψc
  have hc := hψ.continuous
  have i1 : Integrable (fun h => PK ε h * ψ (y - h)) :=
    integrable_poissonKernel_mul_bdd hε (by fun_prop) (fun h => hM _)
  have i2 : Integrable (fun h => PK ε h * ψ (y + h)) :=
    integrable_poissonKernel_mul_bdd hε (by fun_prop) (fun h => hM _)
  have i0 : Integrable (fun h => PK ε h * (2 * ψ y)) :=
    (integrable_halfSpacePoissonKernel hε).mul_const _
  have h1 : ∫ h, PK ε h * ψ (y + h) = ∫ h, PK ε h * ψ (y - h) := by
    rw [← integral_neg_eq_self (fun h => PK ε h * ψ (y + h))]
    simp only [halfSpacePoissonKernel_neg, ← sub_eq_add_neg]
  have h0 : ∫ h, PK ε h * (2 * ψ y) = 2 * ψ y := by
    rw [integral_mul_const, integral_halfSpacePoissonKernel hε, one_mul]
  have hD : ∫ h, PK ε h * (2 * ψ y - ψ (y + h) - ψ (y - h)) =
      2 * ψ y - 2 * ∫ h, PK ε h * ψ (y - h) := by
    have e : ∀ h, PK ε h * (2 * ψ y - ψ (y + h) - ψ (y - h)) =
        (PK ε h * (2 * ψ y) - PK ε h * ψ (y + h)) - PK ε h * ψ (y - h) := fun h => by ring
    simp_rw [e]
    rw [integral_sub ?_ i1, integral_sub i0 i2, h0, h1]
    · ring
    · exact i0.sub i2
  have hK : (fun h => PK ε h * (2 * ψ y - ψ (y + h) - ψ (y - h))) = fun h =>
      (ε * lapConst N) * ((2 * ψ y - ψ (y + h) - ψ (y - h)) *
        (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2)) := by
    funext h; rw [poissonKernel_eq_rpow]; ring
  rw [hK, integral_const_mul] at hD
  linear_combination (1 / 2 : ℝ) * hD

/-- Uniform bound for the difference quotients `(P_ε ∗ ψ − ψ)/ε`. -/
theorem abs_poissonConv_sub_le (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ B, 0 ≤ B ∧ ∀ ε, 0 < ε → ∀ y, |((∫ h, PK ε h * ψ (y - h)) - ψ y) / ε| ≤ B := by
  obtain ⟨B, hB0, G, hG, hG0, hGb, hBG, -⟩ := exists_fracLap_bound hN hψ hψc
  refine ⟨B, hB0, fun ε hε y => ?_⟩
  have hc := lapConst_pos N
  have e : ((∫ h, PK ε h * ψ (y - h)) - ψ y) / ε = -(lapConst N / 2) *
      ∫ h, (2 * ψ y - ψ (y + h) - ψ (y - h)) * (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
    rw [poissonConv_sub_eq hψ hψc hε]; field_simp
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity), hBG]
  refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hG (ae_of_all _ fun h => ?_)))
    (by positivity)
  have hK0 : 0 ≤ (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2) := Real.rpow_nonneg (by positivity) _
  show |(2 * ψ y - ψ (y + h) - ψ (y - h)) * (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2)| ≤ G h
  rw [abs_mul, abs_of_nonneg hK0]
  refine le_trans ?_ (hGb y h)
  rcases eq_or_ne h 0 with rfl | hh
  · rw [show 2 * ψ y - ψ (y + 0) - ψ (y - 0) = 0 by rw [add_zero, sub_zero]; ring]; simp
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← norm_sq_rpow_eq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
    (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)

/-- **Normalisation**: `(P_ε ∗ ψ − ψ)/ε → −Λψ` as `ε → 0⁺` (`Λ` is the generator of `P`). -/
theorem tendsto_poissonConv_sub (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (y : E) :
    Tendsto (fun ε => ((∫ h, PK ε h * ψ (y - h)) - ψ y) / ε) (𝓝[>] 0) (𝓝 (-fracLap ψ y)) := by
  set D : E → ℝ := fun h => 2 * ψ y - ψ (y + h) - ψ (y - h)
  have heq : (fun ε => ((∫ h, PK ε h * ψ (y - h)) - ψ y) / ε) =ᶠ[𝓝[>] 0]
      fun ε => -(lapConst N / 2) * ∫ h, D h * (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [D]
    rw [poissonConv_sub_eq hψ hψc hε]
    field_simp [(show (0 : ℝ) < ε from hε).ne']
  refine Tendsto.congr' heq.symm ?_
  rw [show -fracLap ψ y = -(lapConst N / 2) * ∫ h, D h * ‖h‖ ^ (-((N : ℝ) + 1)) by
    rw [fracLap]; ring]
  have hbd : Integrable (fun h => |D h| * ‖h‖ ^ (-((N : ℝ) + 1))) := by
    refine (integrable_secondDiff_kernel hN hψ hψc y).abs.congr (ae_of_all _ fun h => ?_)
    simp only [D, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hDc : Continuous D := by have := hψ.continuous; fun_prop
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ε h => D h * (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2))
    (fun h => |D h| * ‖h‖ ^ (-((N : ℝ) + 1))) (Eventually.of_forall fun ε =>
      (hDc.measurable.mul (by fun_prop : Measurable fun h : E =>
        (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2))).aestronglyMeasurable) ?_ hbd ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun h => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _ :
      (0 : ℝ) ≤ (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2))]
    rcases eq_or_ne h 0 with rfl | hh
    · rw [show D 0 = 0 by simp only [D, add_zero, sub_zero]; ring]; simp
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← norm_sq_rpow_eq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
      (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  · refine ae_of_all _ fun h => ?_
    rcases eq_or_ne h 0 with rfl | hh
    · rw [show D 0 = 0 by simp only [D, add_zero, sub_zero]; ring]; simp
    refine Tendsto.const_mul _ ?_
    rw [← norm_sq_rpow_eq]
    have hc : ContinuousAt (fun ε : ℝ => (‖h‖ ^ 2 + ε ^ 2) ^ (-((N : ℝ) + 1) / 2)) 0 :=
      ((continuous_const.add (continuous_pow 2)).continuousAt).rpow_const
        (Or.inl (by simp [hh]))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this

/-- **Semigroup law against a test function**: `P_{τ+ε} ∗ ψ = P_τ ∗ (P_ε ∗ ψ)`. -/
theorem poissonKernel_add_conv (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (x : E) :
    ∫ z, PK (τ + ε) z * ψ (x - z) = ∫ z, PK τ z * ∫ h, PK ε h * ψ (x - z - h) := by
  obtain ⟨M, hM0, hM⟩ := testFn_bound hψ hψc
  have hc := hψ.continuous
  have hin : ∀ z : E, ∫ h, PK ε h * ψ (x - z - h) = ∫ w, PK ε (w - z) * ψ (x - w) := by
    intro z
    rw [← integral_sub_right_eq_self (fun h => PK ε h * ψ (x - z - h)) z]
    simp only [sub_sub_sub_cancel_right]
  simp_rw [hin, ← integral_const_mul]
  have hI : Integrable (Function.uncurry fun z w : E => PK τ z * (PK ε (w - z) * ψ (x - w)))
      (volume.prod volume) := by
    have h1 := ((integrable_halfSpacePoissonKernel («E» := E) hτ).convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_halfSpacePoissonKernel («E» := E) hε)
      (μ := volume)).swap
    have h2 := h1.mul_bdd (c := M) (g := fun p : E × E => ψ (x - p.2)) (by
      exact (hc.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM _)
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, ContinuousLinearMap.mul_apply',
      Function.uncurry]
    ring
  rw [integral_integral_swap hI]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  have := halfSpacePoissonKernel_conv («E» := E) hε hτ w
  rw [add_comm τ ε, ← this, ← integral_mul_const]
  congr 1; funext z; ring

/-- **`P_τ` is the semigroup of `Λ`**: `∫ ∂_τP_τ(z) ψ(x − z) dz = −∫ P_τ(z) Λψ(x − z) dz`. -/
theorem integral_dtP_mul (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {τ : ℝ}
    (hτ : 0 < τ) (x : E) :
    ∫ z, dtP τ z * ψ (x - z) = -∫ z, PK τ z * fracLap ψ (x - z) := by
  obtain ⟨M, hM0, hM⟩ := testFn_bound hψ hψc
  obtain ⟨B, hB0, hB⟩ := abs_poissonConv_sub_le hN hψ hψc
  have hc := hψ.continuous
  set u : ℝ → ℝ := fun τ' => ∫ z, PK τ' z * ψ (x - z)
  have hd := hasDerivAt_integral_poissonKernel_shift (0 : E) (F := fun z => ψ (x - z))
    (by fun_prop) (fun z => hM _) hτ
  simp only [smul_zero, add_zero, inner_zero_right] at hd
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun ε hε => ne_of_gt hε))
  set Q : ℝ → E → ℝ := fun ε y => ((∫ h, PK ε h * ψ (y - h)) - ψ y) / ε
  have hslope : ∀ ε, 0 < ε → ε⁻¹ • (u (τ + ε) - u τ) = ∫ z, PK τ z * Q ε (x - z) := by
    intro ε hε
    simp only [u, Q, smul_eq_mul]
    rw [poissonKernel_add_conv hψ hψc hτ hε, ← integral_sub, ← integral_const_mul]
    · congr 1; funext z; field_simp
    · refine integrable_poissonKernel_mul_bdd hτ ?_ (fun z => ?_) (M := M)
      · have hm : Measurable (fun p : E × E => PK ε p.2 * ψ (x - p.1 - p.2)) := by
          have := hc.measurable
          exact (measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk
              measurable_snd)).mul
            (by fun_prop)
        exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
      · have : |∫ h, PK ε h * ψ (x - z - h)| ≤ ∫ h, PK ε h * M := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((integrable_halfSpacePoissonKernel hε).mul_const
            M) (ae_of_all _ fun h => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfSpacePoissonKernel_nonneg
            hε.le _)]
          exact mul_le_mul_of_nonneg_left (hM _) (halfSpacePoissonKernel_nonneg hε.le _)
        rwa [integral_mul_const, integral_halfSpacePoissonKernel hε, one_mul] at this
    · exact integrable_poissonKernel_mul_bdd hτ (by fun_prop) (fun z => hM _)
  have h2 : Tendsto (fun ε => ε⁻¹ • (u (τ + ε) - u τ)) (𝓝[>] 0)
      (𝓝 (∫ z, PK τ z * -fracLap ψ (x - z))) := by
    refine Tendsto.congr' (EventuallyEq.symm ?_) (tendsto_integral_filter_of_dominated_convergence
      (fun z => PK τ z * B) ?_ ?_ ((integrable_halfSpacePoissonKernel hτ).mul_const B)
      (ae_of_all _ fun z => (tendsto_poissonConv_sub hN hψ hψc (x - z)).const_mul _))
    · filter_upwards [self_mem_nhdsWithin] with ε hε using hslope ε hε
    · refine Eventually.of_forall fun ε => ?_
      have hm : Measurable (fun p : E × E => PK ε p.2 * ψ (x - p.1 - p.2)) := by
        have := hc.measurable
        exact (measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk
            measurable_snd)).mul
          (by fun_prop)
      have hm2 := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      refine ((measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk
        measurable_id)).mul ?_).aestronglyMeasurable
      show Measurable fun z => ((∫ h, PK ε h * ψ (x - z - h)) - ψ (x - z)) / ε
      have := hc.measurable
      exact (hm2.sub (by fun_prop)).div_const _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfSpacePoissonKernel_nonneg hτ.le _)]
      exact mul_le_mul_of_nonneg_left (hB ε hε _) (halfSpacePoissonKernel_nonneg hτ.le _)
  have := tendsto_nhds_unique h1 h2
  rw [this, ← integral_neg]
  simp only [mul_neg]

/-- **Integration by parts**: `∫ P_τ(z) ∂_vψ(x − z) dz = ∫ ⟨∇P_τ(z), v⟩ ψ(x − z) dz`. -/
theorem integral_poissonKernel_mul_fderiv (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {τ : ℝ} (hτ : 0 < τ) (x v : E) :
    ∫ z, PK τ z * fderiv ℝ ψ (x - z) v = ∫ z, ⟪gradP τ z, v⟫ * ψ (x - z) := by
  obtain ⟨M, hM0, hM⟩ := testFn_bound hψ hψc
  obtain ⟨M1, hM10, hM1⟩ := testFn_fderiv_bound hψ hψc
  have hc := hψ.continuous
  have hdψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hg : ∀ z, HasFDerivAt (fun z => ψ (x - z))
      ((fderiv ℝ ψ (x - z)).comp (-ContinuousLinearMap.id ℝ E)) z := fun z =>
    (hdψ (x - z)).hasFDerivAt.comp z (((hasFDerivAt_id z).const_sub x).congr_fderiv (by simp))
  have hf : ∀ z, HasFDerivAt (PK τ) (innerSL ℝ (gradP τ z)) z := hasFDerivAt_poissonKernel hτ
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := PK τ) (g := fun z => ψ (x - z)) ?_ ?_ ?_ (fun z _ => (hf z).differentiableAt)
    (fun z _ => (hg z).differentiableAt)
  · simp only [(hf _).fderiv, (hg _).fderiv, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply, map_neg, mul_neg,
      integral_neg, neg_inj] at key
    exact key
  · simp only [(hf _).fderiv, innerSL_apply_apply]
    refine Integrable.mono' (((integrable_gradP (N := N) hτ).norm.mul_const ‖v‖).mul_const M)
      (by have := hc.measurable; unfold gradP; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (abs_real_inner_le_norm _ _) (hM _) (abs_nonneg _) (by positivity)
  · simp only [(hg _).fderiv, ContinuousLinearMap.comp_apply, FunLike.coe_neg, Pi.neg_apply,
      ContinuousLinearMap.id_apply, map_neg, mul_neg]
    refine (integrable_poissonKernel_mul_bdd hτ (M := M1 * ‖v‖) ?_ (fun z => ?_)).neg
    · exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.sub continuous_id) |>.aestronglyMeasurable
    · exact (ContinuousLinearMap.le_opNorm _ _).trans' (le_of_eq (Real.norm_eq_abs _).symm) |>.trans
        (mul_le_mul_of_nonneg_right (hM1 _) (norm_nonneg _))
  · exact integrable_poissonKernel_mul_bdd hτ (by fun_prop) (fun z => hM _)

end Test

end CaffarelliVasseur2010

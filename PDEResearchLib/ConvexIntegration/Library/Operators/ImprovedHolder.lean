import PDEResearchLib.ConvexIntegration.Library.Torus.LpReal
import PDEResearchLib.ConvexIntegration.Library.Operators.FastOscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The improved Hölder inequality (Lemma 2.1 of Modena–Székelyhidi)

For a `C¹` periodic `f`, a continuous periodic `g`, a real exponent `1 ≤ p < ∞` and `n ∈ ℕ`,

  `‖f · g(n ·)‖_{L^p(𝕋)} ≤ ‖f‖_{L^p} ‖g‖_{L^p} + (2 p ‖f‖_∞^{p−1} ‖Df‖_∞ / n)^{1/p} ‖g‖_{L^p}`

(`Torus.eLpNorm_mul_nsmul_le`): the fast oscillation `g(n x)` decouples from the slowly varying
`f` up to an error of order `n^{−1/p}`. The proof applies the fast-oscillation estimate
(`abs_integral_mul_nsmul_sub_le`) to `F = |f|^p` and `G = |g|^p`, using that `|f|^p` is Lipschitz
with constant `p ‖f‖_∞^{p−1} ‖Df‖_∞` (`abs_rpow_sub_abs_rpow_le`).
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Torus

/-- `t ↦ t^p` is Lipschitz on `[0, M]` with constant `p M^{p−1}`, `p ≥ 1`; applied to absolute
values: `| |a|^p − |b|^p | ≤ p M^{p−1} |a − b|` for `|a|, |b| ≤ M`. -/
theorem abs_rpow_sub_abs_rpow_le {p M a b : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (ha : |a| ≤ M)
    (hb : |b| ≤ M) : abs ((abs a) ^ p - (abs b) ^ p) ≤ p * M ^ (p - 1) * |a - b| := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) M, DifferentiableAt ℝ (fun t : ℝ => t ^ p) t := fun t _ =>
    (Real.hasDerivAt_rpow_const (Or.inr hp)).differentiableAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) M, ‖deriv (fun t : ℝ => t ^ p) t‖ ≤ p * M ^ (p - 1) := by
    intro t ht
    rw [(Real.hasDerivAt_rpow_const (Or.inr hp)).deriv, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < p), abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hderiv hbound (convex_Icc 0 M)
    ⟨abs_nonneg b, hb⟩ ⟨abs_nonneg a, ha⟩
  simp only [Real.norm_eq_abs] at h
  calc abs ((abs a) ^ p - (abs b) ^ p) ≤ p * M ^ (p - 1) * abs (abs a - abs b) := h
    _ ≤ p * M ^ (p - 1) * |a - b| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Improved Hölder inequality** (Lemma 2.1): for `C¹` periodic `f`, continuous periodic `g`,
real `p ≥ 1` and `n ≠ 0`,
`‖f g(n·)‖_{L^p} ≤ ‖f‖_{L^p} ‖g‖_{L^p} + (2 p ‖f‖_∞^{p−1} ‖Df‖_∞ / n)^{1/p} ‖g‖_{L^p}`. -/
theorem eLpNorm_mul_nsmul_le {f g : (ι → ℝ) → ℝ} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f)
    (hg : IsPeriodic g) (hgc : Continuous g) {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (fun x => f x * g ((n : ℝ) • x)) (ENNReal.ofReal p) (vol ι)
      ≤ eLpNorm f (ENNReal.ofReal p) (vol ι) * eLpNorm g (ENNReal.ofReal p) (vol ι)
        + ENNReal.ofReal (2 * (p * supNorm f ^ (p - 1) * supNorm (fderiv ℝ f)) / n) ^ (1 / p)
          * eLpNorm g (ENNReal.ofReal p) (vol ι) := by
  have hp0 : 0 < p := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set M := supNorm f with hMdef
  set D := supNorm (fderiv ℝ f) with hDdef
  have hM0 : 0 ≤ M := supNorm_nonneg f
  have hD0 : 0 ≤ D := supNorm_nonneg _
  have hfM : ∀ x, |f x| ≤ M := fun x => by
    simpa [Real.norm_eq_abs] using hf.norm_le_supNorm hfc.continuous x
  -- the slowly varying factor `F = |f|^p` and its Lipschitz constant
  set L := p * M ^ (p - 1) * D with hLdef
  have hL0 : 0 ≤ L := by positivity
  set F : (ι → ℝ) → ℝ := fun x => |f x| ^ p with hFdef
  set G : (ι → ℝ) → ℝ := fun x => |g x| ^ p with hGdef
  have hFc : Continuous F := hfc.continuous.abs.rpow_const fun _ => Or.inr hp0.le
  have hGc : Continuous G := hgc.abs.rpow_const fun _ => Or.inr hp0.le
  have hGp : IsPeriodic G := (hg.norm).comp' fun v => v ^ p
  have hG0 : ∀ x, 0 ≤ G x := fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hLip : ∀ x y, |F x - F y| ≤ L * ‖x - y‖ := by
    intro x y
    calc |F x - F y| ≤ p * M ^ (p - 1) * |f x - f y| :=
          abs_rpow_sub_abs_rpow_le hp hM0 (hfM x) (hfM y)
      _ ≤ p * M ^ (p - 1) * (D * ‖x - y‖) := by
          gcongr
          exact hf.abs_sub_le_supNorm_fderiv_mul hfc x y
      _ = L * ‖x - y‖ := by rw [hLdef]; ring
  -- the fast-oscillation estimate for `F G(n ·)`
  have hFO := abs_integral_mul_nsmul_sub_le hFc hL0 hLip hGp hGc hn
  have hGabs : (∫ x, |G x| ∂vol ι) = ∫ x, G x ∂vol ι :=
    integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (hG0 x))
  rw [hGabs] at hFO
  set X := ∫ x, F x * G ((n : ℝ) • x) ∂vol ι with hXdef
  set Y := ∫ x, F x ∂vol ι with hYdef
  set Z := ∫ x, G x ∂vol ι with hZdef
  have hZ0 : 0 ≤ Z := integral_nonneg hG0
  have hY0 : 0 ≤ Y := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hXle : X ≤ Y * Z + 2 * L / n * Z := by
    have := (abs_sub_le_iff.1 hFO).1
    linarith
  -- translate the seminorms into real integrals
  have hprod : (fun x => |f x * g ((n : ℝ) • x)| ^ p) = fun x => F x * G ((n : ℝ) • x) := by
    funext x
    simp only [hFdef, hGdef, abs_mul]
    exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
  have e1 : eLpNorm (fun x => f x * g ((n : ℝ) • x)) (ENNReal.ofReal p) (vol ι)
      = (ENNReal.ofReal X) ^ (1 / p) := by
    rw [eLpNorm_ofReal_eq (h := fun x => f x * g ((n : ℝ) • x))
      (hfc.continuous.mul (hgc.comp (continuous_const_smul _))) hp, hprod]
  have e2 : eLpNorm f (ENNReal.ofReal p) (vol ι) = (ENNReal.ofReal Y) ^ (1 / p) :=
    eLpNorm_ofReal_eq hfc.continuous hp
  have e3 : eLpNorm g (ENNReal.ofReal p) (vol ι) = (ENNReal.ofReal Z) ^ (1 / p) :=
    eLpNorm_ofReal_eq hgc hp
  rw [e1, e2, e3]
  have hinv0 : 0 ≤ 1 / p := by positivity
  have hinv1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  calc (ENNReal.ofReal X) ^ (1 / p)
      ≤ (ENNReal.ofReal (Y * Z + 2 * L / n * Z)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hXle) hinv0
    _ = (ENNReal.ofReal Y * ENNReal.ofReal Z + ENNReal.ofReal (2 * L / n) * ENNReal.ofReal Z)
          ^ (1 / p) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hY0,
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ (ENNReal.ofReal Y * ENNReal.ofReal Z) ^ (1 / p)
          + (ENNReal.ofReal (2 * L / n) * ENNReal.ofReal Z) ^ (1 / p) :=
        ENNReal.rpow_add_le_add_rpow _ _ hinv0 hinv1
    _ = (ENNReal.ofReal Y) ^ (1 / p) * (ENNReal.ofReal Z) ^ (1 / p)
          + ENNReal.ofReal (2 * L / n) ^ (1 / p) * (ENNReal.ofReal Z) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hinv0, ENNReal.mul_rpow_of_nonneg _ _ hinv0]

end Torus

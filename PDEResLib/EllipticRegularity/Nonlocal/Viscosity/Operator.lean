import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Calculus of the nonlocal extremal operators

Basic facts about `𝓜^±_σ` and the viscosity inequalities of `Basic.lean`:

* the integrands `m^±(t)` (`pucciMinusFn`, `pucciPlusFn`): monotonicity,
  `m⁻(s + t) ≤ m⁻(s) + m⁺(t)`;
* the **junk lemma** `integral_le_of_le_add`: a bound `∫ F ≤ A + B` from `F ≤ G + H`, valid also
  when `F` is not integrable (the Bochner integral is then `0`);
* invariances of the viscosity inequalities, for general operators (`IsNonlocalUpperSub`,
  `IsNonlocalLowerSuper`) and for the extremal ones: negation (`Sub ↔ Super` of `−u`), positive
  multiples, added constants, translation–dilation `u(a + r ·)` (the right-hand side scales by
  `r^σ`);
* the **second-order Taylor bound** `|δ(φ, x, y)| ≤ C |y|²` for `C²` functions, and integrability of
  the kernel integrands at test functions;
* the **truncation lemma** `IsNonlocalPucciSuper.max_zero`: `v⁺` is a supersolution where `v ≥ 0`,
  with the right-hand side increased by the nonlocal effect of `v⁻`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009).
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The integrands -/

/-- `m⁻(t) = λ t⁺ − Λ t⁻`. -/
def pucciMinusFn (lam Lam t : ℝ) : ℝ := lam * max t 0 - Lam * max (-t) 0

/-- `m⁺(t) = Λ t⁺ − λ t⁻`. -/
def pucciPlusFn (lam Lam t : ℝ) : ℝ := Lam * max t 0 - lam * max (-t) 0

/-- The kernel `|y|^{−d−σ}`. -/
def nlKernel (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ (-((d : ℝ) + σ))

/-- `𝓜⁻` in terms of the integrand `m⁻`. -/
theorem nonlocalPucciMinus_eq (σ lam Lam : ℝ) (v : E → ℝ) (x : E) :
    nonlocalPucciMinus σ lam Lam v x =
      (2 - σ) * ∫ y, pucciMinusFn lam Lam (secondDiff v x y) * nlKernel d σ y := rfl

/-- `𝓜⁺` in terms of the integrand `m⁺`. -/
theorem nonlocalPucciPlus_eq (σ lam Lam : ℝ) (v : E → ℝ) (x : E) :
    nonlocalPucciPlus σ lam Lam v x =
      (2 - σ) * ∫ y, pucciPlusFn lam Lam (secondDiff v x y) * nlKernel d σ y := rfl

/-- The kernel is nonnegative. -/
theorem nlKernel_nonneg (σ : ℝ) (y : E) : 0 ≤ nlKernel d σ y := Real.rpow_nonneg (norm_nonneg _) _

/-- The kernel is even. -/
theorem nlKernel_neg (σ : ℝ) (y : E) : nlKernel d σ (-y) = nlKernel d σ y := by
  simp [nlKernel]

/-- The kernel is homogeneous: `|r y|^{−d−σ} = r^{−d−σ} |y|^{−d−σ}`. -/
theorem nlKernel_smul (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (y : E) :
    nlKernel d σ (r • y) = r ^ (-((d : ℝ) + σ)) * nlKernel d σ y := by
  simp only [nlKernel, norm_smul, Real.norm_of_nonneg hr]
  exact Real.mul_rpow hr (norm_nonneg _)

/-- The kernel is measurable. -/
theorem measurable_nlKernel (σ : ℝ) : Measurable (nlKernel d σ) :=
  (measurable_norm.pow_const _)

/-- `m⁻` is continuous. -/
theorem pucciMinusFn_continuous {lam Lam : ℝ} : Continuous (pucciMinusFn lam Lam) := by
  unfold pucciMinusFn; fun_prop

/-- `m⁺` is continuous. -/
theorem pucciPlusFn_continuous {lam Lam : ℝ} : Continuous (pucciPlusFn lam Lam) := by
  unfold pucciPlusFn; fun_prop

/-- `m⁻(−t) = −m⁺(t)`. -/
theorem pucciMinusFn_neg (lam Lam t : ℝ) : pucciMinusFn lam Lam (-t) = -pucciPlusFn lam Lam t := by
  simp only [pucciMinusFn, pucciPlusFn, neg_neg]; ring

/-- `m⁺(−t) = −m⁻(t)`. -/
theorem pucciPlusFn_neg (lam Lam t : ℝ) : pucciPlusFn lam Lam (-t) = -pucciMinusFn lam Lam t := by
  simp only [pucciMinusFn, pucciPlusFn, neg_neg]; ring

/-- `m⁻` is monotone. -/
theorem pucciMinusFn_mono {lam Lam : ℝ} (hl : 0 ≤ lam) (hL : 0 ≤ Lam) : Monotone
    (pucciMinusFn lam Lam) :=
  fun s t hst ↦ by
    unfold pucciMinusFn
    gcongr

/-- `m⁺` is monotone. -/
theorem pucciPlusFn_mono {lam Lam : ℝ} (hl : 0 ≤ lam) (hL : 0 ≤ Lam) : Monotone
    (pucciPlusFn lam Lam) :=
  fun s t hst ↦ by
    unfold pucciPlusFn
    gcongr

/-- `m⁻(s + t) ≤ m⁻(s) + m⁺(t)` (for `0 ≤ λ ≤ Λ`). -/
theorem pucciMinusFn_add_le {lam Lam : ℝ} (hlL : lam ≤ Lam) (s t : ℝ) :
    pucciMinusFn lam Lam (s + t) ≤ pucciMinusFn lam Lam s + pucciPlusFn lam Lam t := by
  unfold pucciMinusFn pucciPlusFn
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
    rcases le_total 0 (s + t) with hst | hst <;>
    simp only [max_eq_left, max_eq_right, hs, ht, hst, neg_nonneg, neg_nonpos] <;> nlinarith

/-- `m⁻(a + b) ≥ m⁻(a) + λ b` for `b ≥ 0` (`λ ≤ Λ`). -/
theorem pucciMinusFn_add_nonneg {lam Lam : ℝ} (hlL : lam ≤ Lam) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    pucciMinusFn lam Lam a + lam * b ≤ pucciMinusFn lam Lam (a + b) := by
  unfold pucciMinusFn
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 (a + b) with hab | hab <;>
    simp only [max_eq_left, max_eq_right, ha, hab, neg_nonneg, neg_nonpos] <;> nlinarith

/-- `m⁻(a − b) ≥ λ a − Λ b` for `a, b ≥ 0`. -/
theorem le_pucciMinusFn_sub {lam Lam a b : ℝ} (hlL : lam ≤ Lam) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lam * a - Lam * b ≤ pucciMinusFn lam Lam (a - b) := by
  unfold pucciMinusFn
  rcases le_total b a with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith

/-- `m⁻(c t) = c m⁻(t)` for `c ≥ 0`. -/
theorem pucciMinusFn_mul {lam Lam c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    pucciMinusFn lam Lam (c * t) = c * pucciMinusFn lam Lam t := by
  unfold pucciMinusFn
  have h1 : max (c * t) 0 = c * max t 0 := by rw [mul_max_of_nonneg _ _ hc, mul_zero]
  have h2 : max (-(c * t)) 0 = c * max (-t) 0 := by
    rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_neg]
  rw [h1, h2]; ring

/-- `m⁺(c t) = c m⁺(t)` for `c ≥ 0`. -/
theorem pucciPlusFn_mul {lam Lam c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    pucciPlusFn lam Lam (c * t) = c * pucciPlusFn lam Lam t := by
  rw [← neg_neg t, mul_neg, pucciPlusFn_neg, pucciPlusFn_neg, pucciMinusFn_mul hc, mul_neg]

/-- `|m⁻(t)| ≤ Λ |t|`. -/
theorem abs_pucciMinusFn_le {lam Lam : ℝ} (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (t : ℝ) :
    |pucciMinusFn lam Lam t| ≤ Lam * |t| := by
  unfold pucciMinusFn
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, abs_of_nonpos (by nlinarith)]
    nlinarith

/-- `|m⁺(t)| ≤ Λ |t|`. -/
theorem abs_pucciPlusFn_le {lam Lam : ℝ} (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (t : ℝ) :
    |pucciPlusFn lam Lam t| ≤ Lam * |t| := by
  rw [← neg_neg t, pucciPlusFn_neg, abs_neg, abs_neg]
  exact abs_pucciMinusFn_le hl hlL _

/-- `m⁻(t) ≤ λ t⁺`. -/
theorem pucciMinusFn_le_pos {lam Lam : ℝ} (hL : 0 ≤ Lam) (t : ℝ) :
    pucciMinusFn lam Lam t ≤ lam * max t 0 := by
  unfold pucciMinusFn; nlinarith [le_max_right (-t) 0]

/-- `m⁺(t) = Λ t` for `t ≥ 0`. -/
theorem pucciPlusFn_of_nonneg {lam Lam t : ℝ} (ht : 0 ≤ t) : pucciPlusFn lam Lam t = Lam * t := by
  simp [pucciPlusFn, max_eq_left ht, max_eq_right (neg_nonpos.2 ht)]

/-- The value of `m⁺` at nonpositive numbers. -/
theorem pucciPlusFn_of_nonpos {lam Lam t : ℝ} (ht : t ≤ 0) : pucciPlusFn lam Lam t = lam * t := by
  rw [pucciPlusFn, max_eq_right ht, max_eq_left (neg_nonneg.2 ht)]; ring

/-- `m⁻(t) = λ t` for `t ≥ 0`. -/
theorem pucciMinusFn_of_nonneg {lam Lam t : ℝ} (ht : 0 ≤ t) : pucciMinusFn lam Lam t = lam * t := by
  simp [pucciMinusFn, max_eq_left ht, max_eq_right (neg_nonpos.2 ht)]

/-! ### The junk lemma -/

/-- **Bound through a sum, junk-proof.** If `F ≤ G + H`, `G⁺` and `H` are integrable, `∫ G ≤ A`,
`∫ H ≤ B` and `A + B ≥ 0`, then `∫ F ≤ A + B`. (If `F` is integrable then so is `G`; otherwise the
Bochner integral of `F` is `0`.) -/
theorem integral_le_of_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G H : α → ℝ}
    (hG : AEStronglyMeasurable G μ) (hGp : Integrable (fun x ↦ max (G x) 0) μ)
    (hH : Integrable H μ) (hle : ∀ᵐ x ∂μ, F x ≤ G x + H x) {A B : ℝ}
    (hGA : ∫ x, G x ∂μ ≤ A) (hHB : ∫ x, H x ∂μ ≤ B) (hAB : 0 ≤ A + B) :
    ∫ x, F x ∂μ ≤ A + B := by
  by_cases hF : Integrable F μ
  · have hGi : Integrable G μ := by
      refine (hGp.add (hF.abs.add hH.abs)).mono' hG (hle.mono fun x hx ↦ abs_le.2 ?_)
      simp only [Pi.add_apply]
      constructor <;> linarith [le_max_left (G x) 0, le_max_right (G x) 0, neg_abs_le (F x),
        le_abs_self (H x), abs_nonneg (F x), abs_nonneg (H x)]
    calc ∫ x, F x ∂μ ≤ ∫ x, (G x + H x) ∂μ := integral_mono_ae hF (hGi.add hH) hle
      _ = ∫ x, G x ∂μ + ∫ x, H x ∂μ := integral_add hGi hH
      _ ≤ A + B := add_le_add hGA hHB
  · rw [integral_undef hF]; exact hAB

/-! ### Second differences and the operators under simple transformations -/

/-- The second difference commutes with pointwise negation. -/
theorem secondDiff_neg (v : E → ℝ) (x y : E) :
    secondDiff (fun z ↦ -v z) x y = -secondDiff v x y := by
  simp only [secondDiff]; ring

/-- Second differences are additive. -/
theorem secondDiff_add (v w : E → ℝ) (x y : E) :
    secondDiff (fun z ↦ v z + w z) x y = secondDiff v x y + secondDiff w x y := by
  simp only [secondDiff]; ring

/-- Second differences of a difference. -/
theorem secondDiff_sub (v w : E → ℝ) (x y : E) :
    secondDiff (fun z ↦ v z - w z) x y = secondDiff v x y - secondDiff w x y := by
  simp only [secondDiff]; ring

/-- Second differences ignore constants. -/
theorem secondDiff_add_const (v : E → ℝ) (c : ℝ) (x y : E) :
    secondDiff (fun z ↦ v z + c) x y = secondDiff v x y := by
  simp only [secondDiff]; ring

/-- Second differences are homogeneous. -/
theorem secondDiff_const_mul (v : E → ℝ) (a : ℝ) (x y : E) :
    secondDiff (fun z ↦ a * v z) x y = a * secondDiff v x y := by
  simp only [secondDiff]; ring

/-- Second differences under `z ↦ a + r z`. -/
theorem secondDiff_comp_affine (v : E → ℝ) (a : E) (r : ℝ) (x y : E) :
    secondDiff (fun z ↦ v (a + r • z)) x y = secondDiff v (a + r • x) (r • y) := by
  simp only [secondDiff]
  rw [show a + r • (x + y) = a + r • x + r • y by rw [smul_add, add_assoc],
    show a + r • (x - y) = a + r • x - r • y by rw [smul_sub, add_sub_assoc]]

/-- `𝓜⁻(−v) = −𝓜⁺ v`. -/
theorem nonlocalPucciMinus_neg (σ lam Lam : ℝ) (v : E → ℝ) (x : E) :
    nonlocalPucciMinus σ lam Lam (fun z ↦ -v z) x = -nonlocalPucciPlus σ lam Lam v x := by
  rw [nonlocalPucciMinus_eq, nonlocalPucciPlus_eq, ← mul_neg, ← integral_neg]
  simp_rw [secondDiff_neg, pucciMinusFn_neg, neg_mul]

/-- `𝓜⁺(−v) = −𝓜⁻ v`. -/
theorem nonlocalPucciPlus_neg (σ lam Lam : ℝ) (v : E → ℝ) (x : E) :
    nonlocalPucciPlus σ lam Lam (fun z ↦ -v z) x = -nonlocalPucciMinus σ lam Lam v x := by
  rw [nonlocalPucciMinus_eq, nonlocalPucciPlus_eq, ← mul_neg, ← integral_neg]
  simp_rw [secondDiff_neg, pucciPlusFn_neg, neg_mul]

/-- `𝓜⁻(v + c) = 𝓜⁻ v`. -/
theorem nonlocalPucciMinus_add_const (σ lam Lam : ℝ) (v : E → ℝ) (c : ℝ) (x : E) :
    nonlocalPucciMinus σ lam Lam (fun z ↦ v z + c) x = nonlocalPucciMinus σ lam Lam v x := by
  simp only [nonlocalPucciMinus_eq, secondDiff_add_const]

/-- `𝓜⁻(a v) = a 𝓜⁻ v` for `a ≥ 0`. -/
theorem nonlocalPucciMinus_const_mul (σ lam Lam : ℝ) (v : E → ℝ) {a : ℝ} (ha : 0 ≤ a) (x : E) :
    nonlocalPucciMinus σ lam Lam (fun z ↦ a * v z) x = a * nonlocalPucciMinus σ lam Lam v x := by
  simp only [nonlocalPucciMinus_eq, secondDiff_const_mul, pucciMinusFn_mul ha, mul_assoc,
    integral_const_mul]
  ring

/-- Change of variables `y = r y'` in integrals of functions of second differences against a
kernel. -/
theorem integral_secondDiff_comp_affine_kernel (m : ℝ → ℝ) (v k : E → ℝ) (σ : ℝ) (a x : E) {r : ℝ}
    (hr : 0 < r) :
    ∫ y, m (secondDiff (fun z ↦ v (a + r • z)) x y) * (r ^ ((d : ℝ) + σ) * k (r • y)) =
      r ^ σ * ∫ y, m (secondDiff v (a + r • x) y) * k y := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y ↦ m (secondDiff v (a + r • x) y) * k y) r (hR := hr.le)
  simp only [secondDiff_comp_affine, mul_left_comm _ (r ^ ((d : ℝ) + σ))]
  rw [integral_const_mul, h, finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_add hr,
    Real.rpow_natCast]
  field_simp

/-- Change of variables `y = r y'` in the kernel integral: homogeneity of degree `σ`. -/
theorem integral_secondDiff_comp_affine (m : ℝ → ℝ) (σ : ℝ) (v : E → ℝ) (a : E) {r : ℝ}
    (hr : 0 < r) (x : E) :
    ∫ y, m (secondDiff (fun z ↦ v (a + r • z)) x y) * nlKernel d σ y =
      r ^ σ * ∫ y, m (secondDiff v (a + r • x) y) * nlKernel d σ y := by
  rw [← integral_secondDiff_comp_affine_kernel m v _ σ a x hr]
  simp only [nlKernel_smul σ hr.le, ← mul_assoc (r ^ ((d : ℝ) + σ)), ← Real.rpow_add hr,
    add_neg_cancel, Real.rpow_zero, one_mul]

/-- `𝓜⁻ (v(a + r ·))(x) = r^σ 𝓜⁻ v(a + r x)`. -/
theorem nonlocalPucciMinus_comp_affine (σ lam Lam : ℝ) (v : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r)
    (x : E) : nonlocalPucciMinus σ lam Lam (fun z ↦ v (a + r • z)) x =
      r ^ σ * nonlocalPucciMinus σ lam Lam v (a + r • x) := by
  rw [nonlocalPucciMinus_eq, integral_secondDiff_comp_affine _ σ v a hr, nonlocalPucciMinus_eq]
  ring

/-- `𝓜⁺ (v(a + r ·))(x) = r^σ 𝓜⁺ v(a + r x)`. -/
theorem nonlocalPucciPlus_comp_affine (σ lam Lam : ℝ) (v : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r)
    (x : E) : nonlocalPucciPlus σ lam Lam (fun z ↦ v (a + r • z)) x =
      r ^ σ * nonlocalPucciPlus σ lam Lam v (a + r • x) := by
  rw [nonlocalPucciPlus_eq, integral_secondDiff_comp_affine _ σ v a hr, nonlocalPucciPlus_eq]
  ring

/-- `𝓜⁺ (A v + c) = A 𝓜⁺ v` for `A ≥ 0`. -/
theorem nonlocalPucciPlus_const_mul_add (σ lam Lam : ℝ) (v : E → ℝ) {A : ℝ} (hA : 0 ≤ A) (c : ℝ)
    (x : E) : nonlocalPucciPlus σ lam Lam (fun y ↦ A * v y + c) x =
      A * nonlocalPucciPlus σ lam Lam v x := by
  rw [nonlocalPucciPlus_eq, nonlocalPucciPlus_eq]
  simp only [secondDiff_add_const (fun y ↦ A * v y), secondDiff_const_mul, pucciPlusFn_mul hA,
    mul_assoc, integral_const_mul]
  ring

/-! ### Weighted integrability -/

/-- The nonlocal weight is strictly positive at every displacement. -/
theorem weight_pos (σ : ℝ) (y : E) : 0 < (1 + ‖y‖) ^ (-((d : ℝ) + σ)) := by
  have : 0 < 1 + ‖y‖ := by positivity
  exact Real.rpow_pos_of_pos this _

/-- The weight `(1 + |y|)^q` is continuous. -/
theorem continuous_weight (q : ℝ) : Continuous fun y : E ↦ (1 + ‖y‖) ^ q := by
  refine (continuous_const.add continuous_norm).rpow_const fun y ↦ Or.inl ?_
  have : 0 < 1 + ‖y‖ := by positivity
  exact this.ne'

/-- Unfolding `IntegrableWeighted`. -/
theorem IntegrableWeighted.integrable {σ : ℝ} {u : E → ℝ} (hu : IntegrableWeighted σ u) :
    Integrable (fun y ↦ u y * (1 + ‖y‖) ^ (-((d : ℝ) + σ))) := hu

/-- Weighted integrability of `−u`. -/
theorem IntegrableWeighted.neg {σ : ℝ} {u : E → ℝ} (hu : IntegrableWeighted σ u) :
    IntegrableWeighted σ (fun z ↦ -u z) :=
  (hu.integrable.neg).congr (.of_forall fun y ↦ by simp [neg_mul])

/-- Weighted integrability of `a u`. -/
theorem IntegrableWeighted.const_mul {σ : ℝ} {u : E → ℝ} (hu : IntegrableWeighted σ u) (a : ℝ) :
    IntegrableWeighted σ (fun z ↦ a * u z) :=
  (hu.integrable.const_mul a).congr (.of_forall fun y ↦ by simp [mul_assoc])

/-- Constants are weighted-integrable (`σ > 0`). -/
theorem integrableWeighted_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IntegrableWeighted σ (fun _ : E ↦ c) :=
  (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul c

/-- Weighted integrability of sums. -/
theorem IntegrableWeighted.add {σ : ℝ} {u v : E → ℝ} (hu : IntegrableWeighted σ u)
    (hv : IntegrableWeighted σ v) : IntegrableWeighted σ (fun z ↦ u z + v z) :=
  (hu.integrable.add hv.integrable).congr (.of_forall fun y ↦ by simp [add_mul])

/-- Weighted integrability of differences. -/
theorem IntegrableWeighted.sub {σ : ℝ} {u v : E → ℝ} (hu : IntegrableWeighted σ u)
    (hv : IntegrableWeighted σ v) : IntegrableWeighted σ fun y ↦ u y - v y := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- A weighted-integrable function is a.e.-strongly measurable. -/
theorem IntegrableWeighted.aestronglyMeasurable {σ : ℝ} {u : E → ℝ} (hu : IntegrableWeighted σ u) :
    AEStronglyMeasurable u volume := by
  have hw : Continuous fun y : E ↦ ((1 + ‖y‖) ^ (-((d : ℝ) + σ)))⁻¹ :=
    (continuous_weight _).inv₀ fun y ↦ (weight_pos σ y).ne'
  refine (hu.integrable.aestronglyMeasurable.mul hw.aestronglyMeasurable).congr
    (.of_forall fun y ↦ ?_)
  change u y * (1 + ‖y‖) ^ (-((d : ℝ) + σ)) * ((1 + ‖y‖) ^ (-((d : ℝ) + σ)))⁻¹ = u y
  rw [mul_assoc, mul_inv_cancel₀ (weight_pos σ y).ne', mul_one]

/-- Weighted integrability under domination `|v| ≤ |u|`. -/
theorem IntegrableWeighted.mono {σ : ℝ} {u v : E → ℝ} (hu : IntegrableWeighted σ u)
    (hv : AEStronglyMeasurable v volume) (h : ∀ y, |v y| ≤ |u y|) : IntegrableWeighted σ v := by
  refine hu.integrable.norm.mono' (hv.mul (continuous_weight _).aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h y) (abs_nonneg _)

/-- Weighted integrability of the absolute value. -/
theorem IntegrableWeighted.abs {σ : ℝ} {v : E → ℝ} (hv : IntegrableWeighted σ v) :
    IntegrableWeighted σ fun y ↦ |v y| :=
  hv.mono (continuous_abs.comp_aestronglyMeasurable hv.aestronglyMeasurable) fun y ↦
    (abs_abs (v y)).le

/-- A bounded measurable function is weighted-integrable (`σ > 0`). -/
theorem integrableWeighted_of_bounded {σ : ℝ} (hσ : 0 < σ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) {B : ℝ} (hB : ∀ x, |v x| ≤ B) : IntegrableWeighted σ v :=
  (integrableWeighted_const hσ B).mono hv fun x ↦ (hB x).trans (le_abs_self B)

/-- **Comparable bases, negative powers**: `a ≤ c b` gives `b^{−q} ≤ c^q a^{−q}` for `q ≥ 0`. -/
theorem rpow_neg_le_of_le_mul {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hq : 0 ≤ q)
    (h : a ≤ c * b) : b ^ (-q) ≤ c ^ q * a ^ (-q) := by
  calc b ^ (-q) = c ^ q * (c * b) ^ (-q) := by
        rw [Real.mul_rpow hc.le hb.le, ← mul_assoc, ← Real.rpow_add hc, add_neg_cancel,
          Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha h (neg_nonpos.2 hq))
        (Real.rpow_nonneg hc.le q)

/-- Balls under `z ↦ a + r z`. -/
theorem add_smul_mem_ball {r s : ℝ} (hr : 0 < r) (a : E) {z : E}
    (hz : z ∈ ball (0 : E) s) : a + r • z ∈ ball a (r * s) := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hr

/-- Balls under the inverse of `z ↦ a + r z`. -/
theorem inv_smul_sub_mem_ball {r s : ℝ} (hr : 0 < r) {a x : E} (hx : x ∈ ball a (r * s)) :
    r⁻¹ • (x - a) ∈ ball (0 : E) s := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
  exact mem_ball_iff_norm.1 hx

/-- `(1 + |z|)^{−q} ≤ c^q (1 + |a + r z|)^{−q}` with `c = max (1 + |a|) r`. -/
theorem weight_le_comp_affine {q : ℝ} (hq : 0 ≤ q) (a : E) {r : ℝ} (hr : 0 < r) (z : E) :
    (1 + ‖z‖) ^ (-q) ≤ max (1 + ‖a‖) r ^ q * (1 + ‖a + r • z‖) ^ (-q) := by
  refine rpow_neg_le_of_le_mul (by positivity) (by positivity) (lt_max_of_lt_right hr) hq ?_
  have h : ‖a + r • z‖ ≤ ‖a‖ + r * ‖z‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr.le])
  nlinarith [norm_nonneg z, le_max_left (1 + ‖a‖) r, le_max_right (1 + ‖a‖) r]

/-- Composition with `z ↦ a + r z`, `r ≠ 0`, preserves a.e.-strong measurability. -/
private theorem aestronglyMeasurable_comp_affine {u : E → ℝ} (hu : AEStronglyMeasurable u volume)
    (a : E) {r : ℝ} (hr : r ≠ 0) : AEStronglyMeasurable (fun z ↦ u (a + r • z)) volume :=
  (hu.comp_measurePreserving (measurePreserving_add_left volume a)).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hr)

/-- Weighted integrability is preserved by `u ↦ u(a + r ·)`, `r > 0`. -/
theorem IntegrableWeighted.comp_affine {σ : ℝ} (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (a : E) {r : ℝ} (hr : 0 < r) :
    IntegrableWeighted σ (fun z ↦ u (a + r • z)) := by
  have hcomp : Integrable (fun z : E ↦ u (a + r • z) * (1 + ‖a + r • z‖) ^ (-((d : ℝ) + σ))) :=
    (hu.integrable.comp_add_left a).comp_smul (μ := volume) hr.ne'
  refine (hcomp.norm.const_mul (max (1 + ‖a‖) r ^ ((d : ℝ) + σ))).mono'
    ((aestronglyMeasurable_comp_affine hu.aestronglyMeasurable a hr.ne').mul
      (continuous_weight _).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (weight_pos σ z).le,
    Real.norm_of_nonneg (weight_pos σ _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_le_comp_affine (by positivity) a hr z) (norm_nonneg _)

/-! ### Invariances of the viscosity inequalities -/

section Invariance

/-- The negative of a test configuration for `−u`. -/
theorem neg_piecewise_neg (N : Set E) [DecidablePred (· ∈ N)] (φ u : E → ℝ) :
    (fun y ↦ -N.piecewise φ (fun x ↦ -u x) y) = N.piecewise (fun y ↦ -φ y) u := by
  funext y
  by_cases hy : y ∈ N <;> simp [hy]

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `−u` is a supersolution of the reflected operator `v ↦ −I(−v)` if `u` is a subsolution. -/
theorem IsNonlocalUpperSub.neg (h : IsNonlocalUpperSub σ I f Ω u) :
    IsNonlocalLowerSuper σ (fun v x ↦ -I (fun y ↦ -v y) x) (fun x ↦ -f x) Ω (fun x ↦ -u x) :=
  ⟨h.1.neg, fun x hx c hc ↦ (h.2.1 x hx (-c) (lt_neg_of_lt_neg hc)).mono fun y hy ↦
    lt_neg_of_lt_neg hy, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ by
    simpa only [neg_piecewise_neg] using neg_le_neg (h.2.2 x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg
      (by simpa only [abs_neg] using hM) (by simp [hφx]) fun y hy ↦ le_neg_of_le_neg (hφu y hy))⟩

/-- `−u` is a subsolution of the reflected operator `v ↦ −I(−v)` if `u` is a supersolution. -/
theorem IsNonlocalLowerSuper.neg (h : IsNonlocalLowerSuper σ I f Ω u) :
    IsNonlocalUpperSub σ (fun v x ↦ -I (fun y ↦ -v y) x) (fun x ↦ -f x) Ω (fun x ↦ -u x) :=
  ⟨h.1.neg, fun x hx c hc ↦ (h.2.1 x hx (-c) (neg_lt_of_neg_lt hc)).mono fun y hy ↦
    neg_lt_of_neg_lt hy, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ by
    simpa only [neg_piecewise_neg] using neg_le_neg (h.2.2 x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg
      (by simpa only [abs_neg] using hM) (by simp [hφx]) fun y hy ↦ neg_le_of_neg_le (hφu y hy))⟩

/-- **Constants can be added to subsolutions** of equations `I u ≥ f`, if `I` does not change under
the addition of constants. -/
theorem IsNonlocalUpperSub.add_const (hσ : 0 < σ) (hI : ∀ (v : E → ℝ) (c : ℝ) (x : E),
    I (fun y ↦ v y + c) x = I v x) (hv : IsNonlocalUpperSub σ I f Ω u) (c : ℝ) :
    IsNonlocalUpperSub σ I f Ω fun x ↦ u x + c := by
  classical
  refine ⟨hv.1.add (integrableWeighted_const hσ c),
    hv.2.1.add continuousOn_const.upperSemicontinuousOn,
    fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hle ↦ ?_⟩
  have h1 := hv.2.2 x hx N hN hxN hNΩ (fun y ↦ φ y - c) (hφ.sub contDiffOn_const)
    ⟨M + |c|, fun y hy ↦ (abs_sub _ _).trans (by linarith [hM y hy])⟩ (by linarith)
    fun y hy ↦ by linarith [hle y hy]
  rw [← hI _ c] at h1
  convert h1 using 2
  funext y
  by_cases hy : y ∈ N <;> simp [hy]

/-- **Positive multiples of subsolutions**: `J` is an operator with `J (a v) = a I v`. -/
theorem IsNonlocalUpperSub.const_mul (h : IsNonlocalUpperSub σ I f Ω u) {a : ℝ} (ha : 0 < a)
    {J : (E → ℝ) → E → ℝ} (hI : ∀ (v : E → ℝ) (x : E), J (fun y ↦ a * v y) x = a * I v x) :
    IsNonlocalUpperSub σ J (fun x ↦ a * f x) Ω fun x ↦ a * u x := by
  classical
  refine ⟨h.1.const_mul a, fun x hx c hc ↦ ?_, fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hle ↦ ?_⟩
  · have h1 : u x < a⁻¹ * c := by rwa [lt_inv_mul_iff₀ ha]
    exact (h.2.1 x hx _ h1).mono fun y hy ↦ (lt_inv_mul_iff₀ ha).1 hy
  · have h1 := h.2.2 x hx N hN hxN hNΩ (fun y ↦ a⁻¹ * φ y) (contDiffOn_const.mul hφ)
      ⟨a⁻¹ * M, fun y hy ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.2 ha)]
        exact mul_le_mul_of_nonneg_left (hM y hy) (inv_pos.2 ha).le⟩
      (by rw [hφx, inv_mul_cancel_left₀ ha.ne']) fun y hy ↦ (le_inv_mul_iff₀ ha).2 (hle y hy)
    have e : N.piecewise φ (fun x ↦ a * u x) =
        fun y ↦ a * N.piecewise (fun y ↦ a⁻¹ * φ y) u y := by
      funext y
      by_cases hy : y ∈ N <;> simp [hy, mul_inv_cancel_left₀ ha.ne']
    rw [e, hI]
    exact mul_le_mul_of_nonneg_left h1 ha.le

/-- **Dilations of subsolutions**: `J` is the operator `I` in the dilated variables. For `J = I` the
operator is homogeneous of order `σ`. -/
theorem IsNonlocalUpperSub.comp_affine {σ : ℝ} {f u : E → ℝ} {I : (E → ℝ) → E → ℝ}
    {Ω : Set E} (hσ : 0 ≤ σ) (hu : IsNonlocalUpperSub σ I f Ω u) (a : E) {r : ℝ}
    (hr : 0 < r) {J : (E → ℝ) → E → ℝ}
    (hI : ∀ (v : E → ℝ) (z : E), J (fun y ↦ v (a + r • y)) z = r ^ σ * I v (a + r • z))
    {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalUpperSub σ J (fun z ↦ r ^ σ * f (a + r • z)) Ω' fun z ↦ u (a + r • z) := by
  classical
  refine ⟨hu.1.comp_affine hσ a hr,
    hu.2.1.comp (by fun_prop : ContinuousOn (fun y : E ↦ a + r • y) Ω') hΩ,
    fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hφu ↦ ?_⟩
  set S : E → E := fun y ↦ r⁻¹ • (y - a)
  have hSa (y : E) : S (a + r • y) = y := by simp [S, inv_smul_smul₀ hr.ne']
  have haS (y : E) : a + r • S y = y := by simp [S, smul_inv_smul₀ hr.ne']
  have hc : ContDiff ℝ 2 S := by fun_prop
  have h1 := hu.2.2 (a + r • x) (hΩ x hx) (S ⁻¹' N) (hN.preimage hc.continuous)
    (by rwa [mem_preimage, hSa]) (fun y hy ↦ by simpa only [haS] using hΩ _ (hNΩ hy))
    (fun y ↦ φ (S y)) (hφ.comp hc.contDiffOn fun y hy ↦ hy) ⟨M, fun y hy ↦ hM _ hy⟩
    (by simpa only [hSa] using hφx) fun y hy ↦ by simpa only [haS] using hφu _ hy
  have h2 : N.piecewise φ (fun z ↦ u (a + r • z)) =
      fun y ↦ (S ⁻¹' N).piecewise (fun y ↦ φ (S y)) u (a + r • y) := by
    funext y
    by_cases hy : y ∈ N <;> simp [hy, hSa]
  rw [h2, hI]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Dilations of supersolutions**: `J` is the operator `I` in the dilated variables. For `J = I`
the operator is homogeneous of order `σ`. -/
theorem IsNonlocalLowerSuper.comp_affine {σ : ℝ} {f u : E → ℝ} {I : (E → ℝ) → E → ℝ}
    {Ω : Set E} (hσ : 0 ≤ σ) (hu : IsNonlocalLowerSuper σ I f Ω u) (a : E) {r : ℝ}
    (hr : 0 < r) {J : (E → ℝ) → E → ℝ}
    (hI : ∀ (v : E → ℝ) (z : E), J (fun y ↦ v (a + r • y)) z = r ^ σ * I v (a + r • z))
    {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalLowerSuper σ J (fun z ↦ r ^ σ * f (a + r • z)) Ω' fun z ↦ u (a + r • z) := by
  have h1 := (hu.neg.comp_affine hσ a hr (J := fun v x ↦ -J (fun y ↦ -v y) x) (fun v z ↦ by
    rw [hI (fun y ↦ -v y) z, mul_neg]) hΩ).neg
  simpa using h1

/-- Continuous subsolutions of the extremal inequality are the semicontinuous ones which are
continuous. -/
theorem isNonlocalPucciSub_iff : IsNonlocalPucciSub σ lam Lam f Ω u ↔
    IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) f Ω u ∧ ContinuousOn u Ω :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.1.upperSemicontinuousOn, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩⟩

/-- `𝓜⁺ u ≥ f` gives `𝓜⁻(−u) ≤ −f`. -/
theorem IsNonlocalPucciSub.neg {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : IsNonlocalPucciSub σ lam Lam f Ω u) :
    IsNonlocalPucciSuper σ lam Lam (fun x ↦ -f x) Ω (fun z ↦ -u z) := by
  classical
  obtain ⟨hw, hc, h⟩ := hu
  refine ⟨hw.neg, hc.neg, fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦ ?_⟩
  have h1 := h x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg (by simpa using hφM) (by simp [hφx])
    (fun y hy ↦ by linarith [hφu y hy])
  rw [← neg_piecewise_neg, nonlocalPucciPlus_neg] at h1
  linarith

/-- `𝓜⁻ u ≤ f` gives `𝓜⁺(−u) ≥ −f`. -/
theorem IsNonlocalPucciSuper.neg {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : IsNonlocalPucciSuper σ lam Lam f Ω u) :
    IsNonlocalPucciSub σ lam Lam (fun x ↦ -f x) Ω (fun z ↦ -u z) := by
  classical
  obtain ⟨hw, hc, h⟩ := hu
  refine ⟨hw.neg, hc.neg, fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦ ?_⟩
  have h1 := h x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg (by simpa using hφM) (by simp [hφx])
    (fun y hy ↦ by linarith [hφu y hy])
  rw [← neg_piecewise_neg, nonlocalPucciMinus_neg] at h1
  linarith

/-- Supersolutions on smaller sets with larger right-hand sides. -/
theorem IsNonlocalPucciSuper.mono {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ} {g : E → ℝ}
    {Ω' : Set E}
    (hu : IsNonlocalPucciSuper σ lam Lam f Ω u) (hΩ : Ω' ⊆ Ω) (hfg : ∀ x ∈ Ω', f x ≤ g x) :
    IsNonlocalPucciSuper σ lam Lam g Ω' u :=
  ⟨hu.1, hu.2.1.mono hΩ, fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦
    (hu.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ) φ hφ hφM hφx hφu).trans (hfg x hx)⟩

/-- Subsolutions on smaller sets with smaller right-hand sides. -/
theorem IsNonlocalPucciSub.mono {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ} {g : E → ℝ}
    {Ω' : Set E}
    (hu : IsNonlocalPucciSub σ lam Lam f Ω u) (hΩ : Ω' ⊆ Ω) (hfg : ∀ x ∈ Ω', g x ≤ f x) :
    IsNonlocalPucciSub σ lam Lam g Ω' u :=
  ⟨hu.1, hu.2.1.mono hΩ, fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦
    (hfg x hx).trans (hu.2.2 x (hΩ hx) N hN hxN (hNΩ.trans hΩ) φ hφ hφM hφx hφu)⟩

/-- Supersolutions are stable under adding constants. -/
theorem IsNonlocalPucciSuper.add_const {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ}
    (hσ : 0 < σ) (hu : IsNonlocalPucciSuper σ lam Lam f Ω u)
    (c : ℝ) : IsNonlocalPucciSuper σ lam Lam f Ω (fun z ↦ u z + c) := by
  obtain ⟨h1, h2⟩ := isNonlocalPucciSub_iff.1 hu.neg
  have h3 := (isNonlocalPucciSub_iff.2 ⟨h1.add_const hσ (fun v c x ↦ by
    simp only [nonlocalPucciPlus, secondDiff_add_const]) (-c), h2.add continuousOn_const⟩).neg
  simpa only [neg_add, neg_neg] using h3

/-- Subsolutions are stable under positive multiples. -/
theorem IsNonlocalPucciSub.const_mul {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ} {a : ℝ}
    (ha : 0 < a) (hu : IsNonlocalPucciSub σ lam Lam f Ω u) :
    IsNonlocalPucciSub σ lam Lam (fun x ↦ a * f x) Ω (fun z ↦ a * u z) := by
  obtain ⟨h1, h2⟩ := isNonlocalPucciSub_iff.1 hu
  exact isNonlocalPucciSub_iff.2 ⟨h1.const_mul ha fun v x ↦ by
    simpa using nonlocalPucciPlus_const_mul_add σ lam Lam v ha.le 0 x, continuousOn_const.mul h2⟩

/-- Supersolutions are stable under positive multiples. -/
theorem IsNonlocalPucciSuper.const_mul {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hu : IsNonlocalPucciSuper σ lam Lam f Ω u) :
    IsNonlocalPucciSuper σ lam Lam (fun x ↦ a * f x) Ω (fun z ↦ a * u z) := by
  simpa using (hu.neg.const_mul ha).neg

/-- Translation–dilation of subsolutions. -/
theorem IsNonlocalPucciSub.comp_affine {σ lam Lam : ℝ} {f : E → ℝ} {u : E → ℝ} (hσ : 0 ≤ σ)
    {a : E} {r R : ℝ} (hr : 0 < r)
    (hu : IsNonlocalPucciSub σ lam Lam f (ball a (r * R)) u) :
    IsNonlocalPucciSub σ lam Lam (fun z ↦ r ^ σ * f (a + r • z)) (ball 0 R)
      (fun z ↦ u (a + r • z)) := by
  obtain ⟨h1, h2⟩ := isNonlocalPucciSub_iff.1 hu
  have hm (z : E) (hz : z ∈ ball (0 : E) R) := add_smul_mem_ball hr a hz
  exact isNonlocalPucciSub_iff.2 ⟨h1.comp_affine hσ a hr
    (fun v z ↦ nonlocalPucciPlus_comp_affine σ lam Lam v a hr z) hm, h2.comp (by fun_prop) hm⟩

/-- **Translation–dilation**: if `𝓜⁻ u ≤ f` in `B_{rR}(a)`, then `𝓜⁻ u(a + r ·) ≤ r^σ f(a + r ·)`
in `B_R`. -/
theorem IsNonlocalPucciSuper.comp_affine {σ lam Lam : ℝ} {f : E → ℝ} {u : E → ℝ} (hσ : 0 ≤ σ)
    {a : E} {r R : ℝ} (hr : 0 < r)
    (hu : IsNonlocalPucciSuper σ lam Lam f (ball a (r * R)) u) :
    IsNonlocalPucciSuper σ lam Lam (fun z ↦ r ^ σ * f (a + r • z)) (ball 0 R)
      (fun z ↦ u (a + r • z)) := by
  simpa using (hu.neg.comp_affine hσ hr).neg

/-- Supersolutions with constant right-hand side under `u ↦ b u(a + r ·)`. -/
theorem IsNonlocalPucciSuper.const_mul_comp_affine {σ lam Lam C C' : ℝ} {Ω : Set E} {u : E → ℝ}
    (hσ : 0 ≤ σ) (hu : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C) Ω u) {a : E} {b r R : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hΩ : ball a (r * R) ⊆ Ω) (hC : b * (r ^ σ * C) ≤ C') :
    IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C') (ball 0 R) (fun z ↦ b * u (a + r • z)) :=
  (((hu.mono hΩ fun _ _ ↦ le_rfl).comp_affine hσ hr).const_mul hb).mono subset_rfl fun _ _ ↦ hC

/-- Subsolutions with constant right-hand side under `u ↦ b u(a + r ·)`. -/
theorem IsNonlocalPucciSub.const_mul_comp_affine {σ lam Lam C C' : ℝ} {Ω : Set E} {u : E → ℝ}
    (hσ : 0 ≤ σ) (hu : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C) Ω u) {a : E} {b r R : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hΩ : ball a (r * R) ⊆ Ω) (hC : b * (r ^ σ * C) ≤ C') :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C') (ball 0 R) (fun z ↦ b * u (a + r • z)) := by
  simpa using ((hu.neg.mono subset_rfl fun _ _ ↦ (neg_neg C).le).const_mul_comp_affine hσ hr hb hΩ
    hC).neg

end Invariance

/-! ### The second-order Taylor bound -/

/-- Continuous functions are bounded on balls. -/
theorem _root_.Continuous.exists_abs_le_ball {φ : E → ℝ} (hφ : Continuous φ) (x : E) (η : ℝ) :
    ∃ M, ∀ y ∈ ball x η, |φ y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x η).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩

/-- **Second differences from the Lipschitz constant of the derivative**: if `φ` is differentiable
on a convex set `s` with `|Dφ(z) − Dφ(w)| ≤ C |z − w|`, then `|δ(φ, x, y)| ≤ C |y|²` for `x`,
`x + y`, `x − y` in `s`. (Mean value inequality for `z ↦ φ(z + y) − φ(z)` on the segment from
`x − y` to `x`.) -/
theorem abs_secondDiff_le_of_norm_fderiv_sub_le {φ : E → ℝ} {s : Set E} (hs : Convex ℝ s) {C : ℝ}
    (hφ : ∀ z ∈ s, DifferentiableAt ℝ φ z)
    (hC : ∀ z ∈ s, ∀ w ∈ s, ‖fderiv ℝ φ z - fderiv ℝ φ w‖ ≤ C * ‖z - w‖) {x y : E} (hx : x ∈ s)
    (h1 : x + y ∈ s) (h2 : x - y ∈ s) : |secondDiff φ x y| ≤ C * ‖y‖ ^ 2 := by
  have hseg (p : E) (hp : p ∈ segment ℝ (x - y) x) : p ∈ s ∧ p + y ∈ s := by
    refine ⟨hs.segment_subset h2 hx hp, hs.segment_subset hx h1 ?_⟩
    have := (mem_segment_translate ℝ y).2 hp
    rwa [add_sub_cancel, add_comm y x, add_comm y p] at this
  have h := (convex_segment (𝕜 := ℝ) (x - y) x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun p ↦ φ (p + y) - φ p) (C := C * ‖y‖) (fun p hp ↦ (((hasFDerivAt_comp_add_right y).2
      (hφ _ (hseg p hp).2).hasFDerivAt).sub (hφ _ (hseg p hp).1).hasFDerivAt).hasFDerivWithinAt)
    (fun p hp ↦ by simpa using hC _ (hseg p hp).2 _ (hseg p hp).1)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel, sub_add_cancel, Real.norm_eq_abs] at h
  rw [show secondDiff φ x y = φ (x + y) - φ x - (φ x - φ (x - y)) by rw [secondDiff]; ring]
  exact h.trans_eq (by ring)

/-- **Second-order Taylor bound, locally uniform in the base point**: for `φ` of class `C²` on an
open `N ∋ x₀`, `|δ(φ, x, y)| ≤ C |y|²` for `x` near `x₀` and small `y`. -/
theorem exists_abs_secondDiff_le_of_mem_ball {φ : E → ℝ} {N : Set E} (hN : IsOpen N) {x₀ : E}
    (hx₀ : x₀ ∈ N) (hφ : ContDiffOn ℝ 2 φ N) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ball x₀ (2 * η) ⊆ N ∧
      ∀ x ∈ ball x₀ η, ∀ y : E, ‖y‖ < η → |secondDiff φ x y| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨K, t, ht, hK⟩ := ((hφ.contDiffAt (hN.mem_nhds hx₀)).fderiv_right (m := 1)
    (by norm_num)).exists_lipschitzOnWith
  obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hN.mem_nhds hx₀))
  refine ⟨K, η₀ / 2, K.2, by positivity, fun z hz ↦ (hball ?_).2, fun x hx y hy ↦ ?_⟩
  · rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hz
  rw [mem_ball_iff_norm] at hx
  refine abs_secondDiff_le_of_norm_fderiv_sub_le (convex_ball x₀ η₀) (fun z hz ↦
    (hφ.contDiffAt (hN.mem_nhds (hball hz).2)).differentiableAt (by norm_num))
    (fun z hz w hw ↦ hK.norm_sub_le (hball hz).1 (hball hw).1) ?_ ?_ ?_ <;>
    rw [mem_ball_iff_norm]
  · linarith
  · rw [add_sub_right_comm]; linarith [norm_add_le (x - x₀) y]
  · rw [sub_right_comm]; linarith [norm_sub_le (x - x₀) y]

/-- **Second-order Taylor bound**: a `C²` function on an open `N ∋ x` has `|δ(φ, x, y)| ≤ C |y|²`
for small `y`. -/
theorem exists_abs_secondDiff_le {φ : E → ℝ} {N : Set E} (hN : IsOpen N) {x : E} (hx : x ∈ N)
    (hφ : ContDiffOn ℝ 2 φ N) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ y : E, ‖y‖ < η → |secondDiff φ x y| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, η, hC, hη, -, h⟩ := exists_abs_secondDiff_le_of_mem_ball hN hx hφ
  exact ⟨C, η, hC, hη, h x (mem_ball_self hη)⟩

/-- The second-order Taylor bound for a test configuration: `V = φ` on an open `N ∋ x`, `V = u`
outside, with `φ` of class `C²` on `N`, has `|δ(V, x, y)| ≤ C |y|²` for small `y`. -/
theorem exists_abs_secondDiff_piecewise_le {φ : E → ℝ} {N : Set E} (hN : IsOpen N) {x : E}
    (hx : x ∈ N) (hφ : ContDiffOn ℝ 2 φ N) (u : E → ℝ) [DecidablePred (· ∈ N)] :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ y : E, ‖y‖ < η →
      |secondDiff (N.piecewise φ u) x y| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, η, hC, hη, hηN, h⟩ := exists_abs_secondDiff_le_of_mem_ball hN hx hφ
  refine ⟨C, η, hC, hη, fun y hy ↦ ?_⟩
  have h1 : x + y ∈ N := hηN (by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith)
  have h2 : x - y ∈ N := hηN (by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]; linarith)
  simpa only [secondDiff, piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_mem _ _ _ h2,
    piecewise_eq_of_mem _ _ _ hx] using h x (mem_ball_self hη) y hy

/-- The trivial bound `|δ(v, x, y)| ≤ |v(x + y)| + |v(x − y)| + 2 |v(x)|`. -/
theorem abs_secondDiff_le (v : E → ℝ) (x y : E) :
    |secondDiff v x y| ≤ |v (x + y)| + |v (x - y)| + 2 * |v x| := by
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
  rw [abs_mul, abs_two]

/-- Second differences of a bounded function are bounded. -/
theorem abs_secondDiff_le_four_mul {A : ℝ} {u : E → ℝ} (hu : ∀ x, |u x| ≤ A) (x y : E) :
    |secondDiff u x y| ≤ 4 * A :=
  (abs_secondDiff_le u x y).trans (by linarith [hu (x + y), hu (x - y), hu x])

/-! ### Integrability of the kernel integrands -/

/-- On `|y| ≥ η`, the kernel is dominated by the weight at any `z` with `|z| ≤ |x| + |y|`. -/
theorem nlKernel_le_weight {σ : ℝ} (hσ : 0 ≤ σ) {η : ℝ} (hη : 0 < η) (x : E) {y z : E}
    (hy : η ≤ ‖y‖) (hz : ‖z‖ ≤ ‖x‖ + ‖y‖) :
    nlKernel d σ y ≤ ((1 + ‖x‖ + η) / η) ^ ((d : ℝ) + σ) * (1 + ‖z‖) ^ (-((d : ℝ) + σ)) := by
  have hy0 : 0 < ‖y‖ := hη.trans_le hy
  refine rpow_neg_le_of_le_mul (by positivity) hy0 (by positivity) (by positivity) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1 + ‖x‖),
    mul_le_mul_of_nonneg_right hz hη.le]

/-- Far from the origin, `u(x ± y) |y|^{−d−σ}` is integrable for weighted-integrable `u`. -/
theorem IntegrableWeighted.integrableOn_compl_ball {σ : ℝ} (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x : E) {η : ℝ} (hη : 0 < η) (s : ℝ) (hs : |s| = 1) :
    IntegrableOn (fun y ↦ u (x + s • y) * nlKernel d σ y) (ball 0 η)ᶜ := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hcomp : Integrable (fun y : E ↦ u (x + s • y) * (1 + ‖x + s • y‖) ^ (-((d : ℝ) + σ))) :=
    (hu.integrable.comp_add_left x).comp_smul (μ := volume) hs0
  refine (hcomp.norm.const_mul (((1 + ‖x‖ + η) / η) ^ ((d : ℝ) + σ))).integrableOn.mono'
    ((aestronglyMeasurable_comp_affine hu.aestronglyMeasurable x hs0).mul
      (measurable_nlKernel σ).aestronglyMeasurable).restrict
    (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
  have hz : ‖x + s • y‖ ≤ ‖x‖ + ‖y‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul])
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (nlKernel_nonneg σ y),
    Real.norm_of_nonneg (weight_pos σ _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (nlKernel_le_weight hσ hη x (by simpa using hy) hz)
    (norm_nonneg _)

/-- Near the origin, `f |y|^{−d−σ}` is integrable when `|f| ≤ C |y|²` and `σ < 2`. -/
theorem integrableOn_ball_of_le_sq (hd : 0 < d) {σ : ℝ} (hσ : σ < 2) {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume) {C η : ℝ} (hC : 0 ≤ C)
    (hle : ∀ y : E, ‖y‖ < η → |f y| ≤ C * ‖y‖ ^ 2) :
    IntegrableOn (fun y ↦ f y * nlKernel d σ y) (ball 0 η) := by
  refine integrableOn_ball_of_norm_le_rpow (α := (d : ℝ) + σ - 2) (C := C)
    (by rw [finrank_euclideanSpace_fin]; exact hd) (by rw [finrank_euclideanSpace_fin]; linarith)
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
    (hf.mul (measurable_nlKernel σ).aestronglyMeasurable)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y)]
  refine (mul_le_mul_of_nonneg_right (hle y (mem_ball_zero_iff.1 hy))
    (nlKernel_nonneg σ y)).trans ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · simpa using mul_nonneg hC (Real.rpow_nonneg le_rfl _)
  · rw [mul_assoc, nlKernel, ← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 hy0)]
    exact le_of_eq (by push_cast; ring_nf)

/-- **Integrability from near and far bounds**: `|f| ≤ C |y|²` on `B_η` and `|f| ≤ B` outside, with
`B |y|^{−d−σ}` integrable outside `B_η`. -/
theorem integrable_kernel_of_bounds (hd : 0 < d) {σ : ℝ} (hσ : σ < 2) {f B : E → ℝ}
    (hf : AEStronglyMeasurable f volume) {C η : ℝ} (hC : 0 ≤ C)
    (hnear : ∀ y : E, ‖y‖ < η → |f y| ≤ C * ‖y‖ ^ 2) (hfar : ∀ y : E, η ≤ ‖y‖ → |f y| ≤ B y)
    (hB : IntegrableOn (fun y ↦ B y * nlKernel d σ y) (ball 0 η)ᶜ) :
    Integrable (fun y ↦ f y * nlKernel d σ y) := by
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) η)]
  refine (integrableOn_ball_of_le_sq hd hσ hf hC hnear).union
    (hB.mono' (hf.mul (measurable_nlKernel σ).aestronglyMeasurable).restrict
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y)]
  exact mul_le_mul_of_nonneg_right (hfar y (by simpa using hy)) (nlKernel_nonneg σ y)

/-- The far bound for second differences of a weighted-integrable function. -/
theorem IntegrableWeighted.integrableOn_compl_ball_bound {σ : ℝ} (hσ : 0 < σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x : E) {η : ℝ} (hη : 0 < η) (M : ℝ) :
    IntegrableOn (fun y ↦ (|u (x + y)| + |u (x - y)| + M) * nlKernel d σ y) (ball 0 η)ᶜ := by
  have h1 := (hu.integrableOn_compl_ball hσ.le x hη 1 (by simp)).norm
  have h2 := (hu.integrableOn_compl_ball hσ.le x hη (-1) (by simp)).norm
  have h3 := ((integrableWeighted_const hσ M).integrableOn_compl_ball hσ.le x hη 1 (by simp))
  refine MeasureTheory.IntegrableOn.congr_fun (MeasureTheory.Integrable.add
    (MeasureTheory.Integrable.add h1 h2) h3) (fun y _ ↦ ?_) measurableSet_ball.compl
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg, Pi.add_apply, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (nlKernel_nonneg σ y)]
  ring

/-- Measurability of `y ↦ δ(V, x, y)`. -/
theorem aestronglyMeasurable_secondDiff {V : E → ℝ} (hV : AEStronglyMeasurable V volume) (x : E) :
    AEStronglyMeasurable (fun y ↦ secondDiff V x y) volume := by
  have h1 : AEStronglyMeasurable (fun y : E ↦ V (x + y)) volume :=
    hV.comp_measurePreserving (measurePreserving_add_left volume x)
  have h2 : AEStronglyMeasurable (fun y : E ↦ V (x - y)) volume :=
    hV.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact (h1.add h2).sub aestronglyMeasurable_const

/-- Measurability of a test configuration `φ` on `N`, `u` outside. -/
theorem aestronglyMeasurable_piecewise {N : Set E} (hN : MeasurableSet N) {φ u : E → ℝ}
    (hφ : ContinuousOn φ N) (hu : AEStronglyMeasurable u volume) [DecidablePred (· ∈ N)] :
    AEStronglyMeasurable (N.piecewise φ u) volume :=
  AEStronglyMeasurable.piecewise hN.nullMeasurableSet
    (hφ.aestronglyMeasurable hN)
    hu.restrict

/-- **Integrability at a test function**: for `V = φ` on `B_η(x)`, `V = u` outside, with `φ`
`C²` and bounded on `B_η(x)` and `u` weighted-integrable, `m(δ(V, x, ·)) |·|^{−d−σ}` is integrable
for any continuous `m` with `|m(t)| ≤ L |t|`. -/
theorem integrable_testFn (hd : 0 < d) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2) {m : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hm : ∀ t, |m t| ≤ L * |t|) (hmc : Continuous m) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) {x : E} {η : ℝ} (hη : 0 < η) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball x η)) {M : ℝ} (hφM : ∀ y ∈ ball x η, |φ y| ≤ M)
    [DecidablePred (· ∈ ball x η)] :
    Integrable (fun y ↦ m (secondDiff ((ball x η).piecewise φ u) x y) * nlKernel d σ y) := by
  have hx := mem_ball_self (x := x) hη
  obtain ⟨C, ρ, hC, hρ, hT⟩ := exists_abs_secondDiff_piecewise_le isOpen_ball hx hφ u
  set V := (ball x η).piecewise φ u
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφM x hx)
  have hVle (z : E) : |V z| ≤ |u z| + M := by
    by_cases hz : z ∈ ball x η
    · simp only [V, piecewise_eq_of_mem _ _ _ hz]; linarith [hφM z hz, abs_nonneg (u z)]
    · simp only [V, piecewise_eq_of_notMem _ _ _ hz]; linarith
  refine integrable_kernel_of_bounds hd hσ (hmc.comp_aestronglyMeasurable
    (aestronglyMeasurable_secondDiff (aestronglyMeasurable_piecewise isOpen_ball.measurableSet
      hφ.continuousOn hu.aestronglyMeasurable) x)) (by positivity : 0 ≤ L * C)
    (fun y hy ↦ (hm _).trans ?_) (fun y _ ↦ (hm _).trans ?_)
    (B := fun y ↦ L * (|u (x + y)| + |u (x - y)| + (2 * M + 2 * |V x|)))
    (MeasureTheory.IntegrableOn.congr_fun
      ((hu.integrableOn_compl_ball_bound hσ0 x hρ (2 * M + 2 * |V x|)).const_mul L)
      (fun y _ ↦ by ring) measurableSet_ball.compl)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hT y hy) hL
  · refine mul_le_mul_of_nonneg_left ((abs_secondDiff_le V x y).trans ?_) hL
    linarith [hVle (x + y), hVle (x - y)]

/-- The kernel integrand is integrable at a point where the function itself is `C²`. -/
theorem integrable_comp_secondDiff_of_contDiffAt (hd : 0 < d) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2)
    {m : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hm : ∀ t, |m t| ≤ L * |t|) (hmc : Continuous m) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) {x : E} (hx : ContDiffAt ℝ 2 u x) :
    Integrable (fun y ↦ m (secondDiff u x y) * nlKernel d σ y) := by
  classical
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.1 (hx.eventually (by simp))
  have hc : ContDiffOn ℝ 2 u (ball x η) := fun y hy ↦ (hη' y hy).contDiffWithinAt
  have hsub : closedBall x (η / 2) ⊆ ball x η := closedBall_subset_ball (half_lt_self hη)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (η / 2)).exists_bound_of_continuousOn
    (hc.continuousOn.mono hsub)
  simpa only [Set.piecewise_same] using integrable_testFn hd hσ0 hσ hL hm hmc hu (half_pos hη)
    (hc.mono (ball_subset_closedBall.trans hsub)) fun y hy ↦ hM y (ball_subset_closedBall hy)

/-! ### The truncation lemma -/

/-- A nonnegative function with finite lintegral of `f(x + ·) |·|^{−d−σ}` gives an integrable
kernel integrand, and the integral is the `toReal` of the lintegral. -/
theorem integrable_of_lintegral_kernel_lt_top {σ : ℝ} {e : E → ℝ}
    (he : AEStronglyMeasurable e volume)
    (he0 : ∀ z, 0 ≤ e z) (x : E)
    (hI : ∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y) ≠ ⊤) :
    Integrable (fun y ↦ e (x + y) * nlKernel d σ y) ∧
      ∫ y, e (x + y) * nlKernel d σ y =
        (∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y)).toReal := by
  have hm : AEStronglyMeasurable (fun y ↦ e (x + y) * nlKernel d σ y) volume :=
    (he.comp_measurePreserving (measurePreserving_add_left volume x)).mul
      (measurable_nlKernel σ).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun y ↦ e (x + y) * nlKernel d σ y :=
    .of_forall fun y ↦ mul_nonneg (he0 _) (nlKernel_nonneg σ y)
  exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 hI.lt_top⟩,
    integral_eq_lintegral_of_nonneg_ae hnn hm⟩

/-- At a zero `x` of a nonnegative `e`, the kernel integral of `δ(e, x, ·)` is twice the one of
`e(x + ·)`. -/
theorem integrable_secondDiff_of_lintegral_kernel_lt_top {σ : ℝ} {e : E → ℝ}
    (he : AEStronglyMeasurable e volume) (he0 : ∀ z, 0 ≤ e z) {x : E} (hx : e x = 0)
    (hI : ∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y) ≠ ⊤) :
    Integrable (fun y ↦ secondDiff e x y * nlKernel d σ y) ∧
      ∫ y, secondDiff e x y * nlKernel d σ y =
        2 * (∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y)).toReal := by
  obtain ⟨h1, h1'⟩ := integrable_of_lintegral_kernel_lt_top he he0 x hI
  have h2 : Integrable fun y ↦ e (x - y) * nlKernel d σ y := by
    simpa [nlKernel_neg, ← sub_eq_add_neg] using h1.comp_neg
  have h2' : ∫ y, e (x - y) * nlKernel d σ y = ∫ y, e (x + y) * nlKernel d σ y := by
    rw [← integral_neg_eq_self (fun y ↦ e (x + y) * nlKernel d σ y)]
    simp [nlKernel_neg, ← sub_eq_add_neg]
  simp only [secondDiff, hx, mul_zero, sub_zero, add_mul]
  exact ⟨h1.add h2, by rw [integral_add h1 h2, h2', h1', two_mul]⟩

/-- At a test function `φ` touching a weighted-integrable `u` from below at `x`, the positive part
of the second difference is integrable against the kernel; `φ` need not be bounded. -/
theorem integrable_posPart_secondDiff_piecewise (hd : 0 < d) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2)
    {u φ : E → ℝ} (hu : IntegrableWeighted σ u) {N : Set E} (hN : IsOpen N) {x : E} (hx : x ∈ N)
    (hφ : ContDiffOn ℝ 2 φ N) (hφx : φ x = u x) (hφu : ∀ y ∈ N, φ y ≤ u y)
    [DecidablePred (· ∈ N)] :
    Integrable fun y ↦ max (secondDiff (N.piecewise φ u) x y) 0 * nlKernel d σ y := by
  obtain ⟨C, η, hC, hη, hT⟩ := exists_abs_secondDiff_piecewise_le hN hx hφ u
  have hle (z : E) : N.piecewise φ u z ≤ u z := by
    by_cases hz : z ∈ N <;> simp [hz, hφu z]
  refine integrable_kernel_of_bounds hd hσ ((continuous_id.max continuous_const)
    |>.comp_aestronglyMeasurable (aestronglyMeasurable_secondDiff (aestronglyMeasurable_piecewise
      hN.measurableSet hφ.continuousOn hu.aestronglyMeasurable) x)) hC
    (fun y hy ↦ ?_) (fun y _ ↦ ?_) (hu.integrableOn_compl_ball_bound hσ0 x hη (2 * |u x|))
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hT y hy)) (by positivity)
  · rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rw [secondDiff, piecewise_eq_of_mem _ _ _ hx, hφx]
    linarith [hle (x + y), hle (x - y), le_abs_self (u (x + y)), le_abs_self (u (x - y)),
      neg_abs_le (u x)]

/-- **Truncation lemma.** If `𝓜⁻ v ≤ K` in `Ω` and `v ≥ 0` on `U ⊇ Ω`, then `𝓜⁻ v⁺ ≤ K + T` in `Ω`,
where `T` bounds the effect of `v⁻` (which vanishes on `U`):
`2 (2 − σ) Λ ∫ v⁻(x + y) |y|^{−d−σ} dy ≤ T` for `x ∈ Ω`. -/
theorem IsNonlocalPucciSuper.max_zero (hd : 0 < d) {σ lam Lam K T : ℝ} (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 < lam) (hlL : lam ≤ Lam) {Ω U : Set E} {v : E → ℝ}
    (hv : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ K) Ω v) (hΩU : Ω ⊆ U)
    (hv0 : ∀ y ∈ U, 0 ≤ v y) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (htail : ∀ x ∈ Ω, ENNReal.ofReal (2 * (2 - σ) * Lam) *
      ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤ ENNReal.ofReal T) :
    IsNonlocalPucciSuper σ lam Lam (fun _ ↦ K + T) Ω (fun y ↦ max (v y) 0) := by
  classical
  obtain ⟨hw, hc, h⟩ := hv
  have hvm := hw.aestronglyMeasurable
  have h2σ : 0 < 2 - σ := by linarith
  have hL : 0 < Lam := hl.trans_le hlL
  refine ⟨hw.mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable hvm)
    (fun y ↦ abs_max_le_max_abs_abs.trans (by simp)),
    (continuous_id.max continuous_const).comp_continuousOn hc,
    fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦ ?_⟩
  have hvN (y : E) (hy : y ∈ N) : max (v y) 0 = v y := max_eq_left (hv0 y (hΩU (hNΩ hy)))
  have hφx' : φ x = v x := hφx.trans (hvN x hxN)
  have hφu' (y : E) (hy : y ∈ N) : φ y ≤ v y := (hφu y hy).trans_eq (hvN y hy)
  have hG := h x hx N hN hxN hNΩ φ hφ hφM hφx' hφu'
  set V := N.piecewise φ v with hV
  set e : E → ℝ := fun z ↦ max (-v z) 0 with he
  have he0 (z : E) : 0 ≤ e z := le_max_right _ _
  have heN (z : E) (hz : z ∈ N) : e z = 0 :=
    max_eq_right (neg_nonpos.2 (hv0 z (hΩU (hNΩ hz))))
  have hW : N.piecewise φ (fun y ↦ max (v y) 0) = fun z ↦ V z + e z := by
    funext z
    by_cases hz : z ∈ N
    · simp only [V, piecewise_eq_of_mem _ _ _ hz, heN z hz, add_zero]
    · simp only [V, piecewise_eq_of_notMem _ _ _ hz, e]
      rcases le_total 0 (v z) with h | h <;> simp [h]
  -- the tail integrals
  have hI := htail x hx
  have hIfin : ∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hI)
  obtain ⟨hint, hinteq⟩ := integrable_secondDiff_of_lintegral_kernel_lt_top
    ((continuous_neg.max continuous_const).comp_aestronglyMeasurable hvm) he0 (heN x hxN) hIfin
  have hHB : ∫ y, Lam * (secondDiff e x y * nlKernel d σ y) ≤ T / (2 - σ) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hT] at this
    rw [integral_const_mul, hinteq, le_div_iff₀ h2σ]
    linarith
  -- the positive part at the test function, and the junk lemma
  have hGm : AEStronglyMeasurable
      (fun y ↦ pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y) volume :=
    (pucciMinusFn_continuous.comp_aestronglyMeasurable (aestronglyMeasurable_secondDiff
      (aestronglyMeasurable_piecewise hN.measurableSet hφ.continuousOn hvm) x)).mul
      (measurable_nlKernel σ).aestronglyMeasurable
  have hGp : Integrable fun y ↦
      max (pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y) 0 := by
    refine ((integrable_posPart_secondDiff_piecewise hd hσ0 hσ hw hN hxN hφ hφx' hφu').const_mul
      lam).mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable hGm)
      (.of_forall fun y ↦ ?_)
    have hk := nlKernel_nonneg σ y
    rw [Real.norm_of_nonneg (le_max_right _ _), ← mul_assoc]
    exact max_le (mul_le_mul_of_nonneg_right (pucciMinusFn_le_pos hL.le _) hk) (by positivity)
  have := integral_le_of_le_add (F := fun y ↦
      pucciMinusFn lam Lam (secondDiff (fun z ↦ V z + e z) x y) * nlKernel d σ y)
    hGm hGp (hint.const_mul Lam) (.of_forall fun y ↦ ?_)
    (A := K / (2 - σ)) (by rw [le_div_iff₀ h2σ, mul_comm]; exact hG) hHB (by positivity)
  · rw [hW, nonlocalPucciMinus_eq, ← le_div_iff₀' h2σ, add_div]
    exact this
  · have hδ : 0 ≤ secondDiff e x y := by
      simpa [secondDiff, heN x hxN] using add_nonneg (he0 (x + y)) (he0 (x - y))
    rw [secondDiff_add, ← mul_assoc, ← add_mul, ← pucciPlusFn_of_nonneg (lam := lam) hδ]
    exact mul_le_mul_of_nonneg_right (pucciMinusFn_add_le hlL _ _) (nlKernel_nonneg σ y)

end EllipticRegularity

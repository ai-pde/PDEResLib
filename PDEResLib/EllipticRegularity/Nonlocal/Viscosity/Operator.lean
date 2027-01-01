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
* invariances of the viscosity inequalities: negation (`Sub ↔ Super` of `−u`), positive multiples,
  added constants, translation–dilation `u(a + r ·)` (the right-hand side scales by `r^σ`);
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
    have h1 : max s 0 ≤ max t 0 := max_le_max hst le_rfl
    have h2 : max (-t) 0 ≤ max (-s) 0 := max_le_max (neg_le_neg hst) le_rfl
    nlinarith

/-- `m⁺` is monotone. -/
theorem pucciPlusFn_mono {lam Lam : ℝ} (hl : 0 ≤ lam) (hL : 0 ≤ Lam) : Monotone
    (pucciPlusFn lam Lam) :=
  fun s t hst ↦ by
    unfold pucciPlusFn
    have h1 : max s 0 ≤ max t 0 := max_le_max hst le_rfl
    have h2 : max (-t) 0 ≤ max (-s) 0 := max_le_max (neg_le_neg hst) le_rfl
    nlinarith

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
  unfold pucciPlusFn
  have h1 : max (c * t) 0 = c * max t 0 := by rw [mul_max_of_nonneg _ _ hc, mul_zero]
  have h2 : max (-(c * t)) 0 = c * max (-t) 0 := by
    rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_neg]
  rw [h1, h2]; ring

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
      refine (hGp.add (hF.abs.add hH.abs)).mono' hG ?_
      filter_upwards [hle] with x hx
      rw [Real.norm_eq_abs]
      rcases le_total 0 (G x) with h | h
      · rw [abs_of_nonneg h]
        have : 0 ≤ |F x| + |H x| := by positivity
        simp only [Pi.add_apply]; linarith [le_max_left (G x) 0]
      · rw [abs_of_nonpos h]
        simp only [Pi.add_apply]
        linarith [neg_abs_le (F x), le_abs_self (H x), le_max_right (G x) 0]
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

/-- Change of variables `y = r y'` in the kernel integral: homogeneity of degree `σ`. -/
theorem integral_secondDiff_comp_affine (m : ℝ → ℝ) (σ : ℝ) (v : E → ℝ) (a : E) {r : ℝ}
    (hr : 0 < r) (x : E) :
    ∫ y, m (secondDiff (fun z ↦ v (a + r • z)) x y) * nlKernel d σ y =
      r ^ σ * ∫ y, m (secondDiff v (a + r • x) y) * nlKernel d σ y := by
  have hk : ∀ y : E, nlKernel d σ y = r ^ ((d : ℝ) + σ) * nlKernel d σ (r • y) := fun y ↦ by
    rw [nlKernel_smul σ hr.le, ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
      one_mul]
  have hfun : (fun y ↦ m (secondDiff (fun z ↦ v (a + r • z)) x y) * nlKernel d σ y) =
      fun y ↦ r ^ ((d : ℝ) + σ) * (m (secondDiff v (a + r • x) (r • y)) * nlKernel d σ
          (r • y)) := by
    funext y; rw [secondDiff_comp_affine, hk y]; ring
  rw [hfun, integral_const_mul]
  rw [Measure.integral_comp_smul volume
      (fun y ↦ m (secondDiff v (a + r • x) y) * nlKernel d σ y) r,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_of_pos (by positivity), Real.rpow_add hr, Real.rpow_natCast, mul_comm ((r ^ d)),
    mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- `𝓜⁻ (v(a + r ·))(x) = r^σ 𝓜⁻ v(a + r x)`. -/
theorem nonlocalPucciMinus_comp_affine (σ lam Lam : ℝ) (v : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r)
    (x : E) : nonlocalPucciMinus σ lam Lam (fun z ↦ v (a + r • z)) x =
      r ^ σ * nonlocalPucciMinus σ lam Lam v (a + r • x) := by
  rw [nonlocalPucciMinus_eq, integral_secondDiff_comp_affine _ σ v a hr, nonlocalPucciMinus_eq]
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

/-- `(1 + |z|)^{−q} ≤ c^q (1 + |a + r z|)^{−q}` with `c = max (1 + |a|) r`. -/
theorem weight_le_comp_affine {q : ℝ} (hq : 0 ≤ q) (a : E) {r : ℝ} (hr : 0 < r) (z : E) :
    (1 + ‖z‖) ^ (-q) ≤ max (1 + ‖a‖) r ^ q * (1 + ‖a + r • z‖) ^ (-q) := by
  have hc : 0 < max (1 + ‖a‖) r := lt_max_of_lt_right hr
  have hTz : ‖a + r • z‖ ≤ ‖a‖ + r * ‖z‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hr.le])
  have h1 : 1 + ‖a + r • z‖ ≤ max (1 + ‖a‖) r * (1 + ‖z‖) := by
    have h2 : 1 + ‖a‖ ≤ max (1 + ‖a‖) r := le_max_left _ _
    have h3 : r ≤ max (1 + ‖a‖) r := le_max_right _ _
    nlinarith [norm_nonneg z]
  have h0 : 0 < 1 + ‖a + r • z‖ := by positivity
  have h2 := Real.rpow_le_rpow_of_nonpos h0 h1 (neg_nonpos.2 hq)
  rw [Real.mul_rpow hc.le (by positivity)] at h2
  have h3 : max (1 + ‖a‖) r ^ q * max (1 + ‖a‖) r ^ (-q) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  calc (1 + ‖z‖) ^ (-q) = max (1 + ‖a‖) r ^ q * (max (1 + ‖a‖) r ^ (-q) * (1 + ‖z‖) ^ (-q)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Weighted integrability is preserved by `u ↦ u(a + r ·)`, `r > 0`. -/
theorem IntegrableWeighted.comp_affine {σ : ℝ} (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (a : E) {r : ℝ} (hr : 0 < r) :
    IntegrableWeighted σ (fun z ↦ u (a + r • z)) := by
  have hq : (0 : ℝ) ≤ (d : ℝ) + σ := by positivity
  have hcomp : Integrable (fun z : E ↦ u (a + r • z) * (1 + ‖a + r • z‖) ^ (-((d : ℝ) + σ))) := by
    have h1 := hu.integrable.comp_add_left a
    exact h1.comp_smul (μ := volume) hr.ne'
  have hcont : Continuous fun z : E ↦
      (1 + ‖z‖) ^ (-((d : ℝ) + σ)) / (1 + ‖a + r • z‖) ^ (-((d : ℝ) + σ)) :=
    Continuous.div (continuous_weight _) ((continuous_weight _).comp
      (by fun_prop : Continuous fun z : E ↦ a + r • z)) fun z ↦ (weight_pos σ _).ne'
  have hmeas : AEStronglyMeasurable
      (fun z : E ↦ u (a + r • z) * (1 + ‖z‖) ^ (-((d : ℝ) + σ))) volume := by
    refine (hcomp.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
      (.of_forall fun z ↦ ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, mul_div_cancel₀ _ (weight_pos σ _).ne']
  refine (hcomp.norm.const_mul (max (1 + ‖a‖) r ^ ((d : ℝ) + σ))).mono' hmeas
    (.of_forall fun z ↦ ?_)
  have h1 : ‖u (a + r • z) * (1 + ‖z‖) ^ (-((d : ℝ) + σ))‖ =
      |u (a + r • z)| * (1 + ‖z‖) ^ (-((d : ℝ) + σ)) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (weight_pos σ z)]
  have h2 : ‖u (a + r • z) * (1 + ‖a + r • z‖) ^ (-((d : ℝ) + σ))‖ =
      |u (a + r • z)| * (1 + ‖a + r • z‖) ^ (-((d : ℝ) + σ)) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (weight_pos σ _)]
  rw [h1, h2]
  calc |u (a + r • z)| * (1 + ‖z‖) ^ (-((d : ℝ) + σ))
      ≤ |u (a + r • z)| * (max (1 + ‖a‖) r ^ ((d : ℝ) + σ) *
          (1 + ‖a + r • z‖) ^ (-((d : ℝ) + σ))) :=
        mul_le_mul_of_nonneg_left (weight_le_comp_affine hq a hr z) (abs_nonneg _)
    _ = _ := by ring

/-! ### Invariances of the viscosity inequalities -/

section Invariance

/-- `𝓜⁺ u ≥ f` gives `𝓜⁻(−u) ≤ −f`. -/
theorem IsNonlocalPucciSub.neg {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : IsNonlocalPucciSub σ lam Lam f Ω u) :
    IsNonlocalPucciSuper σ lam Lam (fun x ↦ -f x) Ω (fun z ↦ -u z) := by
  classical
  obtain ⟨hw, hc, h⟩ := hu
  refine ⟨hw.neg, hc.neg, fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦ ?_⟩
  have h1 := h x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg (by simpa using hφM) (by simp [hφx])
    (fun y hy ↦ by linarith [hφu y hy])
  have h2 : N.piecewise φ (fun z ↦ -u z) = fun z ↦ -(N.piecewise (fun y ↦ -φ y) u z) := by
    funext z; by_cases hz : z ∈ N <;> simp [hz]
  rw [h2, nonlocalPucciMinus_neg]; linarith

/-- `𝓜⁻ u ≤ f` gives `𝓜⁺(−u) ≥ −f`. -/
theorem IsNonlocalPucciSuper.neg {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : IsNonlocalPucciSuper σ lam Lam f Ω u) :
    IsNonlocalPucciSub σ lam Lam (fun x ↦ -f x) Ω (fun z ↦ -u z) := by
  classical
  obtain ⟨hw, hc, h⟩ := hu
  refine ⟨hw.neg, hc.neg, fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦ ?_⟩
  have h1 := h x hx N hN hxN hNΩ (fun y ↦ -φ y) hφ.neg (by simpa using hφM) (by simp [hφx])
    (fun y hy ↦ by linarith [hφu y hy])
  have h2 : N.piecewise φ (fun z ↦ -u z) = fun z ↦ -(N.piecewise (fun y ↦ -φ y) u z) := by
    funext z; by_cases hz : z ∈ N <;> simp [hz]
  rw [h2, nonlocalPucciPlus_neg]; linarith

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
  classical
  obtain ⟨hw, hc, h⟩ := hu
  refine ⟨hw.add (integrableWeighted_const hσ c), hc.add continuousOn_const,
    fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hφu ↦ ?_⟩
  have h1 := h x hx N hN hxN hNΩ (fun y ↦ φ y - c) (hφ.sub contDiffOn_const)
    ⟨M + |c|, fun y hy ↦ (abs_sub _ _).trans (add_le_add_left (hM y hy) _)⟩ (by simp [hφx])
    (fun y hy ↦ by linarith [hφu y hy])
  have h2 : N.piecewise φ (fun z ↦ u z + c) = fun z ↦ N.piecewise (fun y ↦ φ y - c) u z + c := by
    funext z; by_cases hz : z ∈ N <;> simp [hz]
  rwa [h2, nonlocalPucciMinus_add_const]

/-- Supersolutions are stable under positive multiples. -/
theorem IsNonlocalPucciSuper.const_mul {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hu : IsNonlocalPucciSuper σ lam Lam f Ω u) :
    IsNonlocalPucciSuper σ lam Lam (fun x ↦ a * f x) Ω (fun z ↦ a * u z) := by
  classical
  obtain ⟨hw, hc, h⟩ := hu
  refine ⟨hw.const_mul a, continuousOn_const.mul hc,
    fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hφu ↦ ?_⟩
  have h1 := h x hx N hN hxN hNΩ (fun y ↦ a⁻¹ * φ y) (contDiffOn_const.mul hφ)
    ⟨|a⁻¹| * M, fun y hy ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM y hy) (abs_nonneg _)⟩
    (by simp [hφx, ha.ne']) (fun y hy ↦ by
      rw [inv_mul_le_iff₀ ha]; exact hφu y hy)
  have h2 : N.piecewise φ (fun z ↦ a * u z) =
      fun z ↦ a * N.piecewise (fun y ↦ a⁻¹ * φ y) u z := by
    funext z; by_cases hz : z ∈ N <;> simp [hz, ha.ne']
  rw [h2, nonlocalPucciMinus_const_mul _ _ _ _ ha.le]
  exact mul_le_mul_of_nonneg_left h1 ha.le

/-- **Translation–dilation**: if `𝓜⁻ u ≤ f` in `B_{rR}(a)`, then `𝓜⁻ u(a + r ·) ≤ r^σ f(a + r ·)`
in `B_R`. -/
theorem IsNonlocalPucciSuper.comp_affine {σ lam Lam : ℝ} {f : E → ℝ} {u : E → ℝ} (hσ : 0 ≤ σ)
    {a : E} {r R : ℝ} (hr : 0 < r)
    (hu : IsNonlocalPucciSuper σ lam Lam f (ball a (r * R)) u) :
    IsNonlocalPucciSuper σ lam Lam (fun z ↦ r ^ σ * f (a + r • z)) (ball 0 R)
      (fun z ↦ u (a + r • z)) := by
  classical
  obtain ⟨hw, hc, h⟩ := hu
  have hmaps : MapsTo (fun z : E ↦ a + r • z) (ball 0 R) (ball a (r * R)) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mem_ball_zero_iff] at hz
    exact mul_lt_mul_of_pos_left hz hr
  refine ⟨hw.comp_affine hσ a hr, hc.comp (by fun_prop) hmaps,
    fun z hz Ñ hÑ hzÑ hÑΩ φ hφ ⟨M, hM⟩ hφz hφu ↦ ?_⟩
  set S : E → E := fun y ↦ r⁻¹ • (y - a) with hS
  have hSa : ∀ w : E, S (a + r • w) = w := fun w ↦ by
    simp [S, smul_smul, inv_mul_cancel₀ hr.ne']
  have haS : ∀ y : E, a + r • S y = y := fun y ↦ by
    simp [S, smul_smul, mul_inv_cancel₀ hr.ne']
  have hScont : Continuous S := by fun_prop
  set N : Set E := S ⁻¹' Ñ
  have hN : IsOpen N := hÑ.preimage hScont
  have hxN : a + r • z ∈ N := by simp only [N, mem_preimage, hSa]; exact hzÑ
  have hNΩ : N ⊆ ball a (r * R) := fun y hy ↦ by
    rw [← haS y]; exact hmaps (hÑΩ hy)
  have h1 := h (a + r • z) (hmaps hz) N hN hxN hNΩ (fun y ↦ φ (S y))
    (hφ.comp ((by fun_prop : ContDiff ℝ 2 fun y : E ↦ r⁻¹ • (y - a)).contDiffOn)
      fun y hy ↦ hy) ⟨M, fun y hy ↦ hM _ hy⟩
    (by simp only [hSa]; exact hφz) (fun y hy ↦ by
      have := hφu (S y) hy
      simp only at this
      rwa [haS] at this)
  have h2 : Ñ.piecewise φ (fun z ↦ u (a + r • z)) =
      fun w ↦ N.piecewise (fun y ↦ φ (S y)) u (a + r • w) := by
    funext w
    by_cases hw : w ∈ Ñ
    · have : a + r • w ∈ N := by simp only [N, mem_preimage, hSa]; exact hw
      simp [hw, this, hSa]
    · have : a + r • w ∉ N := by simp only [N, mem_preimage, hSa]; exact hw
      simp [hw, this]
  rw [h2, nonlocalPucciMinus_comp_affine _ _ _ _ _ hr]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le _)

/-- Subsolutions are stable under positive multiples. -/
theorem IsNonlocalPucciSub.const_mul {σ lam Lam : ℝ} {f : E → ℝ} {Ω : Set E} {u : E → ℝ} {a : ℝ}
    (ha : 0 < a) (hu : IsNonlocalPucciSub σ lam Lam f Ω u) :
    IsNonlocalPucciSub σ lam Lam (fun x ↦ a * f x) Ω (fun z ↦ a * u z) := by
  have := (hu.neg.const_mul ha).neg
  simpa using this

/-- Translation–dilation of subsolutions. -/
theorem IsNonlocalPucciSub.comp_affine {σ lam Lam : ℝ} {f : E → ℝ} {u : E → ℝ} (hσ : 0 ≤ σ)
    {a : E} {r R : ℝ} (hr : 0 < r)
    (hu : IsNonlocalPucciSub σ lam Lam f (ball a (r * R)) u) :
    IsNonlocalPucciSub σ lam Lam (fun z ↦ r ^ σ * f (a + r • z)) (ball 0 R)
      (fun z ↦ u (a + r • z)) := by
  have := (hu.neg.comp_affine hσ hr).neg
  simpa using this

end Invariance

/-! ### The second-order Taylor bound -/

/-- Continuous functions are bounded on balls. -/
theorem _root_.Continuous.exists_abs_le_ball {φ : E → ℝ} (hφ : Continuous φ) (x : E) (η : ℝ) :
    ∃ M, ∀ y ∈ ball x η, |φ y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x η).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩

/-- **Second-order Taylor bound, locally uniform in the base point**: for `φ` of class `C²` on an
open `N ∋ x₀`, `|δ(φ, x, y)| ≤ C |y|²` for `x` near `x₀` and small `y`. (The derivative is Lipschitz
near `x₀`; apply the mean value inequality to `s ↦ φ(x + s y) + φ(x − s y)`.) -/
theorem exists_abs_secondDiff_le_of_mem_ball {φ : E → ℝ} {N : Set E} (hN : IsOpen N) {x₀ : E}
    (hx₀ : x₀ ∈ N) (hφ : ContDiffOn ℝ 2 φ N) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ball x₀ (2 * η) ⊆ N ∧
      ∀ x ∈ ball x₀ η, ∀ y : E, ‖y‖ < η → |secondDiff φ x y| ≤ C * ‖y‖ ^ 2 := by
  have hφx : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hN.mem_nhds hx₀)
  obtain ⟨K, t, ht, hK⟩ := (hφx.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hN.mem_nhds hx₀))
  refine ⟨2 * K, η₀ / 2, by positivity, by positivity, fun z hz ↦ (hball ?_).2,
    fun x hx y hy ↦ ?_⟩
  · rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hz
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • y ∈ t ∩ N ∧ x - s • y ∈ t ∩ N := fun s hs ↦ by
    have hsy : ‖s • y‖ < η₀ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hy
    rw [mem_ball] at hx
    refine ⟨hball ?_, hball ?_⟩
    · have h1 : dist (x + s • y) x < η₀ / 2 := by rwa [dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball]
      linarith [dist_triangle (x + s • y) x x₀]
    · have h1 : dist (x - s • y) x < η₀ / 2 := by
        rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      rw [mem_ball]
      linarith [dist_triangle (x - s • y) x x₀]
  have hdiff : ∀ z ∈ N, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.contDiffAt (hN.mem_nhds hz)).differentiableAt (by norm_num)
  set g : ℝ → ℝ := fun s ↦ φ (x + s • y) + φ (x - s • y)
  set g' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (x + s • y) y - fderiv ℝ φ (x - s • y) y
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc 0 1) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • y) (-y) s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_sub x
    have d1 := (hdiff _ (hmem s hs).1.2).hasFDerivAt.comp_hasDerivAt s h1
    have d2 := (hdiff _ (hmem s hs).2.2).hasFDerivAt.comp_hasDerivAt s h2
    have := (d1.add d2).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have e : g' s = fderiv ℝ φ (x + s • y) y + fderiv ℝ φ (x - s • y) (-y) := by
      simp [g', map_neg, sub_eq_add_neg]
    rw [e]; exact this
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ 2 * K * ‖y‖ ^ 2 := fun s hs ↦ by
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hL := hK.dist_le_mul _ (hmem s hs').1.1 _ (hmem s hs').2.1
    rw [dist_eq_norm, dist_eq_norm, show x + s • y - (x - s • y) = (2 * s) • y by
      rw [mul_smul]; abel_nf; simp [two_smul]] at hL
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at hL
    calc ‖g' s‖ = ‖(fderiv ℝ φ (x + s • y) - fderiv ℝ φ (x - s • y)) y‖ := by
          simp [g']
      _ ≤ ‖fderiv ℝ φ (x + s • y) - fderiv ℝ φ (x - s • y)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (2 * s * ‖y‖) * ‖y‖ := by gcongr
      _ ≤ K * (2 * 1 * ‖y‖) * ‖y‖ := by gcongr; exact hs.2.le
      _ = 2 * K * ‖y‖ ^ 2 := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hg : g 1 - g 0 = secondDiff φ x y := by
    simp only [g, secondDiff, one_smul, zero_smul, add_zero, sub_zero]; ring
  rwa [hg, Real.norm_eq_abs] at this

/-- **Second-order Taylor bound**: a `C²` function on an open `N ∋ x` has `|δ(φ, x, y)| ≤ C |y|²`
for small `y`. -/
theorem exists_abs_secondDiff_le {φ : E → ℝ} {N : Set E} (hN : IsOpen N) {x : E} (hx : x ∈ N)
    (hφ : ContDiffOn ℝ 2 φ N) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ y : E, ‖y‖ < η → |secondDiff φ x y| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, η, hC, hη, -, h⟩ := exists_abs_secondDiff_le_of_mem_ball hN hx hφ
  exact ⟨C, η, hC, hη, h x (mem_ball_self hη)⟩

/-! ### Integrability of the kernel integrands -/

/-- On `|y| ≥ η`, the kernel is dominated by the weight at any `z` with `|z| ≤ |x| + |y|`. -/
theorem nlKernel_le_weight {σ : ℝ} (hσ : 0 ≤ σ) {η : ℝ} (hη : 0 < η) (x : E) {y z : E}
    (hy : η ≤ ‖y‖) (hz : ‖z‖ ≤ ‖x‖ + ‖y‖) :
    nlKernel d σ y ≤ ((1 + ‖x‖ + η) / η) ^ ((d : ℝ) + σ) * (1 + ‖z‖) ^ (-((d : ℝ) + σ)) := by
  set c := (1 + ‖x‖ + η) / η
  have hc : 0 < c := by positivity
  have hy0 : 0 < ‖y‖ := hη.trans_le hy
  have h1 : 1 + ‖z‖ ≤ c * ‖y‖ := by
    have : (1 + ‖x‖) ≤ (1 + ‖x‖) / η * ‖y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]; nlinarith [norm_nonneg x]
    have hc' : c * ‖y‖ = (1 + ‖x‖) / η * ‖y‖ + ‖y‖ := by
      simp only [c]; field_simp
    linarith
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -((d : ℝ) + σ) ≤ 0)
  rw [Real.mul_rpow hc.le hy0.le] at h2
  have h3 : c ^ ((d : ℝ) + σ) * c ^ (-((d : ℝ) + σ)) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  calc nlKernel d σ y = c ^ ((d : ℝ) + σ) * (c ^ (-((d : ℝ) + σ)) * ‖y‖ ^ (-((d : ℝ) + σ))) := by
        rw [← mul_assoc, h3, one_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Far from the origin, `u(x ± y) |y|^{−d−σ}` is integrable for weighted-integrable `u`. -/
theorem IntegrableWeighted.integrableOn_compl_ball {σ : ℝ} (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x : E) {η : ℝ} (hη : 0 < η) (s : ℝ) (hs : |s| = 1) :
    IntegrableOn (fun y ↦ u (x + s • y) * nlKernel d σ y) (ball 0 η)ᶜ := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hcomp : Integrable (fun y : E ↦ u (x + s • y) * (1 + ‖x + s • y‖) ^ (-((d : ℝ) + σ))) :=
    (hu.integrable.comp_add_left x).comp_smul (μ := volume) hs0
  have hmeas : AEStronglyMeasurable (fun y : E ↦ u (x + s • y) * nlKernel d σ y) volume := by
    have hw : Continuous fun y : E ↦ ((1 + ‖x + s • y‖) ^ (-((d : ℝ) + σ)))⁻¹ :=
      ((continuous_weight _).comp (by fun_prop : Continuous fun y : E ↦ x + s • y)).inv₀
        fun y ↦ (weight_pos σ _).ne'
    have hm : AEStronglyMeasurable (fun y : E ↦ u (x + s • y)) volume := by
      refine (hcomp.aestronglyMeasurable.mul hw.aestronglyMeasurable).congr
        (.of_forall fun y ↦ ?_)
      simp only [Pi.mul_apply]
      rw [mul_assoc, mul_inv_cancel₀ (weight_pos σ _).ne', mul_one]
    exact hm.mul (measurable_nlKernel σ).aestronglyMeasurable
  refine (hcomp.norm.const_mul (((1 + ‖x‖ + η) / η) ^ ((d : ℝ) + σ))).integrableOn.mono'
    hmeas.restrict ((ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall fun y hy ↦ ?_))
  have hy : η ≤ ‖y‖ := by simpa using hy
  have hz : ‖x + s • y‖ ≤ ‖x‖ + ‖y‖ := (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul])
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y), norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (weight_pos σ _)]
  calc |u (x + s • y)| * nlKernel d σ y ≤ |u (x + s • y)| * (((1 + ‖x‖ + η) / η) ^ ((d : ℝ) + σ) *
        (1 + ‖x + s • y‖) ^ (-((d : ℝ) + σ))) :=
        mul_le_mul_of_nonneg_left (nlKernel_le_weight hσ hη x hy hz) (abs_nonneg _)
    _ = _ := by ring

/-- Near the origin, `f |y|^{−d−σ}` is integrable when `|f| ≤ C |y|²` and `σ < 2`. -/
theorem integrableOn_ball_of_le_sq (hd : 0 < d) {σ : ℝ} (hσ : σ < 2) {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume) {C η : ℝ} (hC : 0 ≤ C)
    (hle : ∀ y : E, ‖y‖ < η → |f y| ≤ C * ‖y‖ ^ 2) :
    IntegrableOn (fun y ↦ f y * nlKernel d σ y) (ball 0 η) := by
  refine integrableOn_ball_of_norm_le_rpow (α := (d : ℝ) + σ - 2) (C := C)
    (by rw [finrank_euclideanSpace_fin]; exact hd) (by rw [finrank_euclideanSpace_fin]; linarith)
    ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun y hy ↦ ?_))
    (hf.mul (measurable_nlKernel σ).aestronglyMeasurable)
  rw [mem_ball_zero_iff] at hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y)]
  refine (mul_le_mul_of_nonneg_right (hle y hy) (nlKernel_nonneg σ y)).trans ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [norm_zero]
    rw [zero_pow two_ne_zero, mul_zero, zero_mul]
    exact mul_nonneg hC (Real.rpow_nonneg le_rfl _)
  · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    rw [mul_assoc, nlKernel, ← Real.rpow_natCast, ← Real.rpow_add hy']
    norm_num
    exact le_of_eq (by ring_nf)

/-- **Integrability from near and far bounds**: `|f| ≤ C |y|²` on `B_η` and `|f| ≤ B` outside, with
`B |y|^{−d−σ}` integrable outside `B_η`. -/
theorem integrable_kernel_of_bounds (hd : 0 < d) {σ : ℝ} (hσ : σ < 2) {f B : E → ℝ}
    (hf : AEStronglyMeasurable f volume) {C η : ℝ} (hC : 0 ≤ C)
    (hnear : ∀ y : E, ‖y‖ < η → |f y| ≤ C * ‖y‖ ^ 2) (hfar : ∀ y : E, η ≤ ‖y‖ → |f y| ≤ B y)
    (hB : IntegrableOn (fun y ↦ B y * nlKernel d σ y) (ball 0 η)ᶜ) :
    Integrable (fun y ↦ f y * nlKernel d σ y) := by
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) η)]
  refine (integrableOn_ball_of_le_sq hd hσ hf hC hnear).union ?_
  refine hB.mono' (hf.mul (measurable_nlKernel σ).aestronglyMeasurable).restrict
    ((ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall fun y hy ↦ ?_))
  have hy : η ≤ ‖y‖ := by simpa using hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y)]
  exact mul_le_mul_of_nonneg_right (hfar y hy) (nlKernel_nonneg σ y)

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
  have h2 : AEStronglyMeasurable (fun y : E ↦ V (x - y)) volume := by
    have := h1.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure E))
    simpa [Function.comp_def, ← sub_eq_add_neg] using this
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
  obtain ⟨C, η', hC, hη', hT⟩ := exists_abs_secondDiff_le isOpen_ball (mem_ball_self hη) hφ
  set V := (ball x η).piecewise φ u
  have hVm : AEStronglyMeasurable V volume :=
    aestronglyMeasurable_piecewise isOpen_ball.measurableSet hφ.continuousOn hu.aestronglyMeasurable
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφM x (mem_ball_self hη))
  have hVle : ∀ z, |V z| ≤ |u z| + M := fun z ↦ by
    by_cases hz : z ∈ ball x η
    · simp only [V, piecewise_eq_of_mem _ _ _ hz]; linarith [hφM z hz, abs_nonneg (u z)]
    · simp only [V, piecewise_eq_of_notMem _ _ _ hz]; linarith
  set η'' := min η η'
  have hη'' : 0 < η'' := lt_min hη hη'
  have hfar : IntegrableOn (fun y ↦ (L * (|u (x + y)| + |u (x - y)| + (2 * M + 2 * |V x|))) *
      nlKernel d σ y) (ball 0 η'')ᶜ :=
    MeasureTheory.IntegrableOn.congr_fun
      ((hu.integrableOn_compl_ball_bound hσ0 x hη'' (2 * M + 2 * |V x|)).const_mul L)
      (fun y _ ↦ by ring) measurableSet_ball.compl
  refine integrable_kernel_of_bounds hd hσ (hmc.comp_aestronglyMeasurable
    (aestronglyMeasurable_secondDiff hVm x)) (by positivity : 0 ≤ L * C) (fun y hy ↦ ?_)
    (fun y _ ↦ ?_) hfar
  · have hy1 : ‖y‖ < η := hy.trans_le (min_le_left _ _)
    have hy2 : ‖y‖ < η' := hy.trans_le (min_le_right _ _)
    have hm1 : x + y ∈ ball x η := by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hy1
    have hm2 : x - y ∈ ball x η := by rw
        [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]; exact hy1
    have hδ : secondDiff V x y = secondDiff φ x y := by
      simp only [secondDiff, V, piecewise_eq_of_mem _ _ _ hm1, piecewise_eq_of_mem _ _ _ hm2,
        piecewise_eq_of_mem _ _ _ (mem_ball_self hη)]
    calc |m (secondDiff V x y)| ≤ L * |secondDiff V x y| := hm _
      _ ≤ L * (C * ‖y‖ ^ 2) := by rw [hδ]; exact mul_le_mul_of_nonneg_left (hT y hy2) hL
      _ = L * C * ‖y‖ ^ 2 := by ring
  · calc |m (secondDiff V x y)| ≤ L * |secondDiff V x y| := hm _
      _ ≤ L * (|u (x + y)| + |u (x - y)| + (2 * M + 2 * |V x|)) := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        have h1 := hVle (x + y)
        have h2 := hVle (x - y)
        unfold secondDiff
        calc |V (x + y) + V (x - y) - 2 * V x| ≤ |V (x + y)| + |V (x - y)| + 2 * |V x| := by
              have := abs_sub (V (x + y) + V (x - y)) (2 * V x)
              have := abs_add_le (V (x + y)) (V (x - y))
              rw [abs_mul, abs_two] at *; linarith
          _ ≤ _ := by linarith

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
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 hI.lt_top⟩, ?_⟩
  exact integral_eq_lintegral_of_nonneg_ae hnn hm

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
    (fun y ↦ ?_), (continuous_id.max continuous_const).comp_continuousOn hc,
    fun x hx N hN hxN hNΩ φ hφ hφM hφx hφu ↦ ?_⟩
  · rcases le_total 0 (v y) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
  have hNU : N ⊆ U := hNΩ.trans hΩU
  have hφx' : φ x = v x := by rw [hφx]; exact max_eq_left (hv0 x (hΩU hx))
  have hφu' : ∀ y ∈ N, φ y ≤ v y := fun y hy ↦
    (hφu y hy).trans_eq (max_eq_left (hv0 y (hNU hy)))
  have hG := h x hx N hN hxN hNΩ φ hφ hφM hφx' hφu'
  set V := N.piecewise φ v with hV
  set e : E → ℝ := fun z ↦ max (-v z) 0 with he
  have he0 : ∀ z, 0 ≤ e z := fun z ↦ le_max_right _ _
  have hem : AEStronglyMeasurable e volume :=
    (continuous_neg.max continuous_const).comp_aestronglyMeasurable hvm
  have hex : e x = 0 := max_eq_right (by linarith [hv0 x (hΩU hx)])
  have hW : N.piecewise φ (fun y ↦ max (v y) 0) = fun z ↦ V z + e z := by
    funext z
    by_cases hz : z ∈ N
    · simp only [V, piecewise_eq_of_mem _ _ _ hz, e]
      rw [max_eq_right (by linarith [hv0 z (hNU hz)]), add_zero]
    · simp only [V, piecewise_eq_of_notMem _ _ _ hz, e]
      rcases le_total 0 (v z) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hVle : ∀ z, V z ≤ v z := fun z ↦ by
    by_cases hz : z ∈ N
    · simp only [V, piecewise_eq_of_mem _ _ _ hz]; exact hφu' z hz
    · simp only [V, piecewise_eq_of_notMem _ _ _ hz]; rfl
  have hVx : V x = v x := by simp only [V, piecewise_eq_of_mem _ _ _ hxN]; exact hφx'
  have hVm : AEStronglyMeasurable V volume :=
    aestronglyMeasurable_piecewise hN.measurableSet hφ.continuousOn hvm
  -- the tail integrals
  have hI := htail x hx
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (2 - σ) * Lam) := by
    rw [ENNReal.ofReal_pos]; positivity
  have hIfin : ∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hpos.ne'] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hI)
  obtain ⟨hint, hinteq⟩ := integrable_of_lintegral_kernel_lt_top hem he0 x hIfin
  have hint' : Integrable (fun y ↦ e (x - y) * nlKernel d σ y) := by
    have := hint.comp_neg
    simpa [nlKernel_neg, ← sub_eq_add_neg] using this
  have hinteq' : ∫ y, e (x - y) * nlKernel d σ y = ∫ y, e (x + y) * nlKernel d σ y := by
    rw [← integral_neg_eq_self (fun y ↦ e (x + y) * nlKernel d σ y)]
    simp [nlKernel_neg, ← sub_eq_add_neg]
  have hItoReal : 2 * (2 - σ) * Lam *
      (∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y)).toReal ≤ T := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hT] at this
  -- the integrands
  set F := fun y ↦ pucciMinusFn lam Lam (secondDiff (fun z ↦ V z + e z) x y) * nlKernel d σ y
  set G := fun y ↦ pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y
  set H := fun y ↦ Lam * (e (x + y) * nlKernel d σ y + e (x - y) * nlKernel d σ y)
  have hFGH : ∀ y, F y ≤ G y + H y := fun y ↦ by
    have hδe : secondDiff e x y = e (x + y) + e (x - y) := by
      simp only [secondDiff, hex, mul_zero, sub_zero]
    have h1 := pucciMinusFn_add_le hlL (secondDiff V x y) (secondDiff e x y)
    rw [pucciPlusFn_of_nonneg (by rw [hδe]; exact add_nonneg (he0 _) (he0 _)), hδe] at h1
    have hk := nlKernel_nonneg σ y
    calc F y = pucciMinusFn lam Lam (secondDiff V x y + secondDiff e x y) * nlKernel d σ y := by
          simp only [F, secondDiff_add]
      _ ≤ (pucciMinusFn lam Lam (secondDiff V x y) + Lam * (e (x + y) + e (x - y))) *
            nlKernel d σ y := by rw [hδe]; exact mul_le_mul_of_nonneg_right h1 hk
      _ = G y + H y := by simp only [G, H]; ring
  have hH : Integrable H := (hint.add hint').const_mul Lam
  have hHint : ∫ y, H y = 2 * Lam * (∫⁻ y, ENNReal.ofReal (e (x + y) * nlKernel d σ y)).toReal := by
    simp only [H]
    rw [integral_const_mul, integral_add hint hint', hinteq', hinteq]; ring
  have hGm : AEStronglyMeasurable G volume :=
    ((pucciMinusFn_continuous).comp_aestronglyMeasurable
      (aestronglyMeasurable_secondDiff hVm x)).mul (measurable_nlKernel σ).aestronglyMeasurable
  -- the positive part of `G` is integrable
  obtain ⟨C, η', hC, hη', hTay⟩ := exists_abs_secondDiff_le hN hxN hφ
  obtain ⟨ηN, hηN, hballN⟩ := Metric.mem_nhds_iff.1 (hN.mem_nhds hxN)
  set ρ := min η' ηN
  have hρ : 0 < ρ := lt_min hη' hηN
  have hfp : Integrable (fun y ↦ max (secondDiff V x y) 0 * nlKernel d σ y) := by
    refine integrable_kernel_of_bounds hd hσ ((continuous_id.max continuous_const)
      |>.comp_aestronglyMeasurable (aestronglyMeasurable_secondDiff hVm x)) hC (η := ρ)
      (fun y hy ↦ ?_) (fun y _ ↦ ?_) (hw.integrableOn_compl_ball_bound hσ0 x hρ (2 * |v x|))
    · have hy1 : ‖y‖ < ηN := hy.trans_le (min_le_right _ _)
      have hm1 : x + y ∈ N := hballN (by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hy1)
      have hm2 : x - y ∈ N := hballN (by
        rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]; exact hy1)
      have hδ : secondDiff V x y = secondDiff φ x y := by
        simp only [secondDiff, V, piecewise_eq_of_mem _ _ _ hm1, piecewise_eq_of_mem _ _ _ hm2,
          piecewise_eq_of_mem _ _ _ hxN]
      rw [hδ]
      refine (abs_max_le_max_abs_abs.trans ?_).trans (hTay y (hy.trans_le (min_le_left _ _)))
      rw [abs_zero]; exact max_le le_rfl (abs_nonneg _)
    · rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      unfold secondDiff
      rw [hVx]
      linarith [hVle (x + y), hVle (x - y), le_abs_self (v (x + y)), le_abs_self (v (x - y)),
        neg_abs_le (v x)]
  have hGp : Integrable (fun y ↦ max (G y) 0) := by
    refine (hfp.const_mul lam).mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hGm) (.of_forall fun y ↦ ?_)
    have hk := nlKernel_nonneg σ y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    simp only [G]
    have := pucciMinusFn_le_pos hL.le (secondDiff V x y) (lam := lam)
    nlinarith
  -- conclude with the junk lemma
  rw [hW, nonlocalPucciMinus_eq]
  have hGA : ∫ y, G y ≤ K / (2 - σ) := by
    rw [le_div_iff₀ h2σ, mul_comm]; exact hG
  have hHB : ∫ y, H y ≤ T / (2 - σ) := by
    rw [hHint, le_div_iff₀ h2σ]; linarith
  have := integral_le_of_le_add hGm hGp hH (.of_forall hFGH) hGA hHB (by positivity)
  change (2 - σ) * ∫ y, F y ≤ K + T
  calc (2 - σ) * ∫ y, F y ≤ (2 - σ) * (K / (2 - σ) + T / (2 - σ)) :=
        mul_le_mul_of_nonneg_left this h2σ.le
    _ = K + T := by field_simp

end EllipticRegularity

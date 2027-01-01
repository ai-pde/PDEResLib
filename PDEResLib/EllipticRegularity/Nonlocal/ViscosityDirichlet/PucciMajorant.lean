import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Semicontinuous

/-!
# Strict supersolutions in the integral sense

A function `ζ` satisfies `𝓜⁺_σ ζ(x) ≤ −c` in the integral sense if the integrand `m⁺(δ(ζ, x, y))`
has an integrable majorant `g` with `(2 − σ) ∫ g(y) |y|^{−d−σ} dy ≤ −c`. The function `ζ` need not
be `C²` near `x`. This notion implies the inequality for the functions touching `ζ` from below at
`x`, and in contrast to the viscosity sense it is stable under sums, so that barriers can be added.

## Main definitions

* `IsPucciMajorized σ lam Lam ζ x c`: `𝓜⁺_σ ζ(x) ≤ −c` in the integral sense.

## Main results

* `IsPucciMajorized.nonlocalPucciPlus_le`: functions touching from below.
* `IsPucciMajorized.add`, `IsPucciMajorized.const_mul`, `IsPucciMajorized.sum`: sums.
* `IsPucciMajorized.of_comp_affine`: translations and dilations.
* `isPucciMajorized_of_secondDiff_le`: functions with nonpositive second differences.
* `nonlocalPucciPlus_le_of_secondDiff_le`: a negative upper bound of `𝓜⁺ v(x)`.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam c c₁ c₂ : ℝ} {ζ ζ₁ ζ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
  {x : EuclideanSpace ℝ (Fin d)}

/-- **The inequality `𝓜⁺_σ ζ(x) ≤ −c` in the integral sense**: `m⁺(δ(ζ, x, y))` has an integrable
majorant whose integral against `(2 − σ) |y|^{−d−σ}` is at most `−c`. -/
def IsPucciMajorized (σ lam Lam : ℝ) (ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, (Integrable fun y ↦ g y * nlKernel d σ y) ∧
    (∀ y, pucciPlusFn lam Lam (secondDiff ζ x y) ≤ g y) ∧
      (2 - σ) * ∫ y, g y * nlKernel d σ y ≤ -c

/-- The inequality with a smaller constant. -/
theorem IsPucciMajorized.mono (h : IsPucciMajorized σ lam Lam ζ x c₁) (hc : c₂ ≤ c₁) :
    IsPucciMajorized σ lam Lam ζ x c₂ :=
  let ⟨g, hg, hle, hgc⟩ := h
  ⟨g, hg, hle, hgc.trans (neg_le_neg hc)⟩

/-- **Functions touching from below** satisfy the inequality. -/
theorem IsPucciMajorized.nonlocalPucciPlus_le (h : IsPucciMajorized σ lam Lam ζ x c) (hd : 0 < d)
    (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {V : E → ℝ}
    (hV : IsNonlocalAdmissible σ V x) (hle : ∀ y, V y ≤ ζ y) (hVx : V x = ζ x) :
    nonlocalPucciPlus σ lam Lam V x ≤ -c := by
  obtain ⟨g, hg, hgle, hgc⟩ := h
  refine (nonlocalPucciPlus_le_integral hd hσ0 hσ hl hlL hV hg fun y ↦ ?_).trans hgc
  refine (pucciPlusFn_mono hl (hl.trans hlL) ?_).trans (hgle y)
  simp only [secondDiff, hVx]
  linarith [hle (x + y), hle (x - y)]

/-- Sums of two functions. -/
theorem IsPucciMajorized.add (hlL : lam ≤ Lam) (h₁ : IsPucciMajorized σ lam Lam ζ₁ x c₁)
    (h₂ : IsPucciMajorized σ lam Lam ζ₂ x c₂) :
    IsPucciMajorized σ lam Lam (fun y ↦ ζ₁ y + ζ₂ y) x (c₁ + c₂) := by
  obtain ⟨g₁, hg₁, hle₁, hc₁⟩ := h₁
  obtain ⟨g₂, hg₂, hle₂, hc₂⟩ := h₂
  refine ⟨fun y ↦ g₁ y + g₂ y, by simp only [add_mul]; exact hg₁.add hg₂, fun y ↦ ?_, ?_⟩
  · have h1 := pucciPlusFn_sub_le hlL (secondDiff ζ₁ x y + secondDiff ζ₂ x y) (secondDiff ζ₂ x y)
    rw [add_sub_cancel_right] at h1
    rw [secondDiff_add]
    linarith [hle₁ y, hle₂ y]
  · simp only [add_mul]
    rw [integral_add hg₁ hg₂]
    linarith

/-- Nonnegative multiples, with constants added. -/
theorem IsPucciMajorized.const_mul_add (h : IsPucciMajorized σ lam Lam ζ x c) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : IsPucciMajorized σ lam Lam (fun y ↦ a * ζ y + b) x (a * c) := by
  obtain ⟨g, hg, hle, hc⟩ := h
  refine ⟨fun y ↦ a * g y, by simpa only [mul_assoc] using hg.const_mul a, fun y ↦ ?_, ?_⟩
  · rw [secondDiff_add_const (fun y ↦ a * ζ y), secondDiff_const_mul, pucciPlusFn_mul ha]
    exact mul_le_mul_of_nonneg_left (hle y) ha
  · simp only [mul_assoc]
    rw [integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hc ha]

/-- The constant function `0`. -/
theorem isPucciMajorized_zero (σ lam Lam : ℝ) (x : E) :
    IsPucciMajorized σ lam Lam (fun _ : E ↦ (0 : ℝ)) x 0 :=
  ⟨fun _ ↦ 0, by simp, fun y ↦ by simp [secondDiff, pucciPlusFn], by simp⟩

/-- **Finite sums**. -/
theorem IsPucciMajorized.sum (hlL : lam ≤ Lam) {ι : Type*} (s : Finset ι) {ζ : ι → E → ℝ}
    {c : ι → ℝ} (h : ∀ i ∈ s, IsPucciMajorized σ lam Lam (ζ i) x (c i)) :
    IsPucciMajorized σ lam Lam (fun y ↦ ∑ i ∈ s, ζ i y) x (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPucciMajorized_zero σ lam Lam x
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hlL
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Translations and dilations**: from `z ↦ ζ(a + r z)` at `z` to `ζ` at `a + r z`. -/
theorem IsPucciMajorized.of_comp_affine {a z : E} {r : ℝ} (hr : 0 < r)
    (h : IsPucciMajorized σ lam Lam (fun z ↦ ζ (a + r • z)) z c) :
    IsPucciMajorized σ lam Lam ζ (a + r • z) (c / r ^ σ) := by
  obtain ⟨g, hg, hle, hc⟩ := h
  have hrd : 0 < r ^ ((d : ℝ) + σ) := Real.rpow_pos_of_pos hr _
  have e : (fun y ↦ g (r⁻¹ • y) * nlKernel d σ y) = fun y ↦
      (r ^ ((d : ℝ) + σ))⁻¹ * (g (r⁻¹ • y) * nlKernel d σ (r⁻¹ • y)) := by
    funext y
    rw [nlKernel_smul σ (inv_nonneg.2 hr.le), Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
    field_simp
  refine ⟨fun y ↦ g (r⁻¹ • y), ?_, fun y ↦ ?_, ?_⟩
  · rw [e]
    exact (hg.comp_smul (inv_ne_zero hr.ne')).const_mul _
  · simpa only [secondDiff_comp_affine, smul_inv_smul₀ hr.ne'] using hle (r⁻¹ • y)
  · rw [e, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y ↦ g y * nlKernel d σ y) hr.le, finrank_euclideanSpace_fin, smul_eq_mul,
      Real.rpow_add hr, Real.rpow_natCast, ← neg_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hc
    field_simp

/-- **Functions with nonpositive second differences**, which are at most `−m` on a set `S` of
displacements. -/
theorem isPucciMajorized_of_secondDiff_le (hl : 0 ≤ lam) {S : Set E} (hS : MeasurableSet S)
    (hSi : IntegrableOn (nlKernel d σ) S) {m : ℝ}
    (h0 : ∀ y, secondDiff ζ x y ≤ 0) (hm : ∀ y ∈ S, secondDiff ζ x y ≤ -m) :
    IsPucciMajorized σ lam Lam ζ x ((2 - σ) * lam * m * ∫ y in S, nlKernel d σ y) := by
  have hg : (fun y ↦ S.indicator (fun _ ↦ -(lam * m)) y * nlKernel d σ y) =
      S.indicator fun y ↦ -(lam * m) * nlKernel d σ y := by
    simp only [← indicator_mul_left]
  refine ⟨S.indicator fun _ ↦ -(lam * m), ?_, fun y ↦ ?_, le_of_eq ?_⟩
  · rw [hg]
    exact (integrable_indicator_iff hS).2 (hSi.const_mul _)
  · rw [pucciPlusFn_of_nonpos (h0 y)]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      linarith [mul_le_mul_of_nonneg_left (hm y hy) hl]
    · rw [indicator_of_notMem hy]
      exact mul_nonpos_of_nonneg_of_nonpos hl (h0 y)
  · rw [hg, integral_indicator hS, integral_const_mul]
    ring

/-- **A negative upper bound of `𝓜⁺`**: if the second differences of `v` at `x` are nonpositive, and
at most `−m` for the displacements in `S`, then `𝓜⁺ v(x) ≤ −(2 − σ) λ m ∫_S |y|^{−d−σ} dy`. -/
theorem nonlocalPucciPlus_le_of_secondDiff_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {x : E} {v : E → ℝ} (hv : IsNonlocalAdmissible σ v x)
    {S : Set E} (hS : MeasurableSet S) (hSi : IntegrableOn (nlKernel d σ) S) {m : ℝ}
    (h0 : ∀ y, secondDiff v x y ≤ 0) (hm : ∀ y ∈ S, secondDiff v x y ≤ -m) :
    nonlocalPucciPlus σ lam Lam v x ≤ -((2 - σ) * lam * m * ∫ y in S, nlKernel d σ y) :=
  (isPucciMajorized_of_secondDiff_le hl hS hSi h0 hm).nonlocalPucciPlus_le hd hσ0 hσ hl hlL hv
    (fun _ ↦ le_rfl) rfl

end EllipticRegularity

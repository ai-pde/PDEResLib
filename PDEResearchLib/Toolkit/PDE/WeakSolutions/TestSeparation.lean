import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestedWeakForm
import PDEResearchLib.Toolkit.PDE.WeakSolutions.SpatialPrinciple
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Separating space-time tests

Weak formulations of evolution equations on `ℝ × X` are usually stated with space-time test
functions `η(t, x)`. The abstract results of `TestedWeakForm.lean` need the *separated* form, with
tests `ρ(t) φ(x)` and a fixed spatial test `φ`. This file passes from one to the other and then
recovers the time-primitive identity of an `L²(X)`-valued solution.

## Main results

* `exists_schwartz_eq_mul_of_hasCompactSupport`: for `ρ` smooth on `ℝ` vanishing on `[b, ∞)` and
  `φ` smooth with compact support on `X`, there is a Schwartz test `η` on `ℝ × X` that vanishes for
  `t ≥ b` and agrees with `ρ(t) φ(x)`, together with its time derivative, on `[a, b] × X`.
* `integral_tensor_eq_of_forall_weak_schwartz`: a space-time weak identity tested against all
  Schwartz tests vanishing for `t ≥ b` gives the separated identity
  `∫ₐᵇ (-(ρ' ⟨φ, f⟩) - ρ ⟨φ, g⟩) = ρ(a) ⟨φ, f₀⟩`.
* `ae_eq_add_intervalIntegral_of_forall_weak_schwartz`: for `q, r ∈ L¹(a, b; L²(μ))` with
  representatives `f, g`, the space-time weak equation `∂ₜ f = g`, `f(a) = f₀` gives
  `q(t) = q₀ + ∫ₐᵗ r` for a.e. `t ∈ (a, b)`.

## Implementation notes

The spatial tests are smooth with compact support, so the space-time tensor test (after a cutoff in
time) has compact support and is a Schwartz map by `HasCompactSupport.toSchwartzMap`; no decay
estimate for tensor products is needed. Their `L²` classes are dense in `L²(μ)` for every measure
that is finite on compact sets (`dense_range_toLp_of_hasCompactSupport`), so no temperate growth
of `μ` is assumed.

## References

* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer 1972, Ch. 1, §2.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS 2010, §5.9 and §7.1.
-/

open MeasureTheory Set Filter
open scoped ContDiff SchwartzMap RealInnerProductSpace ENNReal Topology

noncomputable section

namespace PDEResLib

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A smooth compactly supported function on `ℝ` equal to `1` on `(a - 1, b + 1)`. -/
private theorem exists_cutoff (a b : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ t ∈ Ioo (a - 1) (b + 1), χ t = 1 := by
  let χ : ContDiffBump ((a + b) / 2) :=
    ⟨|b - a| / 2 + 1, |b - a| / 2 + 2, by positivity, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun t ht => χ.one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  have h₁ := le_abs_self (b - a)
  have h₂ := neg_abs_le (b - a)
  rw [abs_le]
  change -(|b - a| / 2 + 1) ≤ t - (a + b) / 2 ∧ t - (a + b) / 2 ≤ |b - a| / 2 + 1
  constructor <;> linarith [ht.1, ht.2]

/-- **Separated tests are Schwartz tests.** For `ρ` smooth on `ℝ` vanishing on `[b, ∞)` and `φ`
smooth with compact support on `X`, there is `η ∈ 𝓢(ℝ × X)` vanishing for `t ≥ b` with
`η(t, x) = ρ(t) φ(x)` and `∂ₜ η(t, x) = ρ'(t) φ(x)` for `t ∈ [a, b]`. -/
theorem exists_schwartz_eq_mul_of_hasCompactSupport {a b : ℝ} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ t, b ≤ t → ρ t = 0) {φ : X → ℝ} (hφc : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) :
    ∃ η : 𝓢(ℝ × X, ℝ), (∀ t ≥ b, ∀ x, η (t, x) = 0) ∧
      (∀ t ∈ Icc a b, ∀ x, η (t, x) = ρ t * φ x) ∧
      ∀ t ∈ Icc a b, ∀ x, fderiv ℝ η (t, x) (1, 0) = deriv ρ t * φ x := by
  obtain ⟨χ, hχ, hχc, hχ₁⟩ := exists_cutoff a b
  let F : ℝ × X → ℝ := fun z => χ z.1 * ρ z.1 * φ z.2
  have hF : ContDiff ℝ ∞ F :=
    ((hχ.comp contDiff_fst).mul (hρ.comp contDiff_fst)).mul (hφ.comp contDiff_snd)
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro (hχc.isCompact.prod hφc.isCompact) fun z hz => ?_
    rcases not_and_or.1 (mt mem_prod.2 hz) with h | h
    · simp only [F, image_eq_zero_of_notMem_tsupport h, zero_mul]
    · simp only [F, image_eq_zero_of_notMem_tsupport h, mul_zero]
  let η := hFc.toSchwartzMap hF
  have hη : ∀ z, η z = F z := fun _ => rfl
  have hin : ∀ t ∈ Icc a b, χ t = 1 := fun t ht => hχ₁ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨η, fun t ht x => ?_, fun t ht x => ?_, fun t ht x => ?_⟩
  · rw [hη]
    simp only [F, hρb t ht, mul_zero, zero_mul]
  · rw [hη]
    simp only [F, hin t ht, one_mul]
  · have hline : HasDerivAt (fun s => η (s, x)) (fderiv ℝ η (t, x) (1, 0)) t :=
      (η.differentiableAt.hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have hloc : (fun s => η (s, x)) =ᶠ[𝓝 t] fun s => ρ s * φ x := by
      filter_upwards [Ioo_mem_nhds (show a - 1 < t by linarith [ht.1])
        (show t < b + 1 by linarith [ht.2])] with s hs
      rw [hη]
      simp only [F, hχ₁ s hs, one_mul]
    have hρd : HasDerivAt (fun s => ρ s * φ x) (deriv ρ t * φ x) t :=
      ((hρ.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const _
    exact hline.unique (hρd.congr_of_eventuallyEq hloc)

variable [MeasurableSpace X]

/-- **Space-time tests to separated tests.** If `f, g : ℝ → X → ℝ` satisfy the space-time weak
identity `∫ₐᵇ (-∫ ∂ₜη f - ∫ η g) = ∫ η(a, ·) f₀` for every Schwartz test `η` on `ℝ × X`
vanishing for `t ≥ b`, then for `ρ` smooth vanishing on `[b, ∞)` and `φ` smooth with compact support,
`∫ₐᵇ (-(ρ' ⟨φ, f⟩) - ρ ⟨φ, g⟩) = ρ(a) ⟨φ, f₀⟩`, where `⟨φ, h⟩ = ∫ φ h dμ`. -/
theorem integral_tensor_eq_of_forall_weak_schwartz (μ : Measure X) {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → X → ℝ} {f₀ : X → ℝ}
    (he : ∀ η : 𝓢(ℝ × X, ℝ), (∀ t ≥ b, ∀ x, η (t, x) = 0) →
      (∫ t in Ioo a b, -(∫ x, fderiv ℝ η (t, x) (1, 0) * f t x ∂μ) -
        (∫ x, η (t, x) * g t x ∂μ)) = ∫ x, η (a, x) * f₀ x ∂μ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ t, b ≤ t → ρ t = 0) {φ : X → ℝ}
    (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ t in Ioo a b, -(deriv ρ t * ∫ x, φ x * f t x ∂μ) - ρ t * ∫ x, φ x * g t x ∂μ) =
      ρ a * ∫ x, φ x * f₀ x ∂μ := by
  obtain ⟨η, hηb, hη, hηD⟩ := exists_schwartz_eq_mul_of_hasCompactSupport (a := a) hρ hρb hφc hφ
  have h := he η hηb
  have hinit : (∫ x, η (a, x) * f₀ x ∂μ) = ρ a * ∫ x, φ x * f₀ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [hη a ⟨le_rfl, hab⟩ x, mul_assoc])
  rw [hinit] at h
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_) h
  have ht' := Ioo_subset_Icc_self ht
  have h₁ : (∫ x, fderiv ℝ η (t, x) (1, 0) * f t x ∂μ) = deriv ρ t * ∫ x, φ x * f t x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hηD t ht' x, mul_assoc])
  have h₂ : (∫ x, η (t, x) * g t x ∂μ) = ρ t * ∫ x, φ x * g t x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hη t ht' x, mul_assoc])
  rw [h₁, h₂]

variable [FiniteDimensional ℝ X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [IsFiniteMeasureOnCompacts μ] in
private theorem inner_toLp_eq {q : Lp ℝ 2 μ} {f : X → ℝ} (hq : (q : X → ℝ) =ᵐ[μ] f)
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) : ⟪q, hφ.toLp φ⟫ = ∫ x, φ x * f x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq, hφ.coeFn_toLp] with x hx he
  simp only [Real.inner_apply, he, hx, mul_comm]

/-- **Time primitives from space-time weak equations.** Let `q, r ∈ L¹(a, b; L²(μ))` have
representatives `f(t), g(t)`, and `q₀ ∈ L²(μ)` the representative `f₀`. If
`∫ₐᵇ (-∫ ∂ₜη f - ∫ η g) = ∫ η(a, ·) f₀` for every Schwartz test `η` on `ℝ × X` vanishing for
`t ≥ b` (the weak form of `∂ₜ f = g`, `f(a) = f₀`), then `q(t) = q₀ + ∫ₐᵗ r` for a.e.
`t ∈ (a, b)`. -/
theorem ae_eq_add_intervalIntegral_of_forall_weak_schwartz {a b : ℝ} (hab : a < b)
    {f g : ℝ → X → ℝ} {f₀ : X → ℝ} {q r : ℝ → Lp ℝ 2 μ} {q₀ : Lp ℝ 2 μ}
    (hq : IntegrableOn q (Ioo a b)) (hr : IntegrableOn r (Ioo a b))
    (hQ : ∀ t, (q t : X → ℝ) =ᵐ[μ] f t) (hR : ∀ t, (r t : X → ℝ) =ᵐ[μ] g t)
    (h₀ : (q₀ : X → ℝ) =ᵐ[μ] f₀)
    (he : ∀ η : 𝓢(ℝ × X, ℝ), (∀ t ≥ b, ∀ x, η (t, x) = 0) →
      (∫ t in Ioo a b, -(∫ x, fderiv ℝ η (t, x) (1, 0) * f t x ∂μ) -
        (∫ x, η (t, x) * g t x ∂μ)) = ∫ x, η (a, x) * f₀ x ∂μ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), q t = q₀ + ∫ s in a..t, r s := by
  refine ae_eq_add_intervalIntegral_of_forall_weak_initial
    ((dense_range_toLp_of_hasCompactSupport (μ := μ) (p := 2) (by norm_num)).mono
      Submodule.subset_span) hq hr ?_
  rintro _ ⟨⟨φ, hφc, hφ⟩, rfl⟩ ρ hρ hρb
  set hm := hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc
  have h := integral_tensor_eq_of_forall_weak_schwartz μ hab.le he hρ hρb hφc hφ
  have hiq : ∀ t, ⟪q t, hm.toLp φ⟫ = ∫ x, φ x * f t x ∂μ := fun t => inner_toLp_eq (hQ t) hm
  have hir : ∀ t, ⟪r t, hm.toLp φ⟫ = ∫ x, φ x * g t x ∂μ := fun t => inner_toLp_eq (hR t) hm
  simp only [← hiq, ← hir, ← inner_toLp_eq h₀ hm] at h
  let L := innerSL ℝ (hm.toLp φ)
  have hL : ∀ y, ⟪y, hm.toLp φ⟫ = L y := fun y => by
    rw [innerSL_apply_apply, real_inner_comm]
  have hqv : IntegrableOn (fun t => ⟪q t, hm.toLp φ⟫) (Ioo a b) := by
    simp only [hL]; exact L.integrable_comp hq
  have hrv : IntegrableOn (fun t => ⟪r t, hm.toLp φ⟫) (Ioo a b) := by
    simp only [hL]; exact L.integrable_comp hr
  have hdη : Continuous (deriv ρ) :=
    (contDiff_one_iff_deriv.mp (hρ.of_le (by simp))).2
  have hi₁ : IntegrableOn (fun t => deriv ρ t * ⟪q t, hm.toLp φ⟫) (Ioo a b) := by
    simpa [mul_comm] using hqv.mul_continuousOn_of_subset hdη.continuousOn measurableSet_Ioo
      isCompact_Icc Ioo_subset_Icc_self
  have hi₂ : IntegrableOn (fun t => ρ t * ⟪r t, hm.toLp φ⟫) (Ioo a b) := by
    simpa [mul_comm] using hrv.mul_continuousOn_of_subset hρ.continuous.continuousOn
      measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hs := integral_sub hi₁.neg hi₂
  simp only [Pi.neg_apply, integral_neg] at hs
  rw [hs] at h
  have e₁ : (∫ t in Ioo a b, ⟪q t, hm.toLp φ⟫ * deriv ρ t) =
      ∫ t in Ioo a b, deriv ρ t * ⟪q t, hm.toLp φ⟫ := by simp only [mul_comm]
  have e₂ : (∫ t in Ioo a b, ⟪r t, hm.toLp φ⟫ * ρ t) =
      ∫ t in Ioo a b, ρ t * ⟪r t, hm.toLp φ⟫ := by simp only [mul_comm]
  rw [e₁, e₂]
  linarith

end PDEResLib

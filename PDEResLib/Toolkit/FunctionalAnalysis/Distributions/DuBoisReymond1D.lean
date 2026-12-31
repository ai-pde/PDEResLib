import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Test functions on an interval: primitives and unit integral

Preliminaries for the du Bois-Reymond lemma (`DuBoisReymondL1Interval1D.lean`):

* `DuBoisReymond.exists_testFunction_integral_one`: there is `ψ₀ ∈ C_c^∞((a,b))` with `∫ ψ₀ = 1`;
* `DuBoisReymond.exists_primitive_of_tsupport_subset`: a test function on `(a,b)` with zero integral
  is the derivative of a test function `χ ∈ C_c^∞((a,b))`, the primitive `∫_a^x`.

We also record the elementary topological fact used to solve `L_p(u') = const` for `u'`:
a continuous function with finitely many values on a preconnected set is constant
(`DuBoisReymond.eqOn_const_of_finite_image`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace DuBoisReymond

/-- A smooth compactly supported `φ` with `tsupport φ ⊆ (a,b)` and `∫ φ = 0` is the derivative of
a smooth compactly supported `χ` with `tsupport χ ⊆ (a,b)`, namely `χ(x) = ∫_a^x φ`. -/
theorem exists_primitive_of_tsupport_subset {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ioo a b) (h0 : ∫ x, φ x = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo a b ∧ deriv χ = φ := by
  set χ : ℝ → ℝ := fun x ↦ ∫ t in a..x, φ t with hχ
  have hderiv : deriv χ = φ := funext fun x ↦ hφ.continuous.deriv_integral φ a x
  have hsmooth : ContDiff ℝ ∞ χ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hφ.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt,
      ?_⟩
    rw [hderiv]; exact hφ
  by_cases hne : (tsupport φ).Nonempty
  · have hcpt : IsCompact (tsupport φ) := hc
    set m := sInf (tsupport φ) with hm
    set M := sSup (tsupport φ) with hM
    have hmmem : m ∈ tsupport φ := hcpt.sInf_mem hne
    have hMmem : M ∈ tsupport φ := hcpt.sSup_mem hne
    have hmab := hsupp hmmem
    have hMab := hsupp hMmem
    have hle : ∀ t ∈ tsupport φ, m ≤ t ∧ t ≤ M := fun t ht ↦
      ⟨csInf_le hcpt.bddBelow ht, le_csSup hcpt.bddAbove ht⟩
    have hzero_lt : ∀ x, x < m → χ x = 0 := by
      intro x hx
      have : ∫ t in a..x, φ t = ∫ t in a..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have h1 := (hle t hmem).1
        rcases le_total a x with hax | hxa
        · rw [uIcc_of_le hax] at ht; linarith [ht.2]
        · rw [uIcc_of_ge hxa] at ht; linarith [ht.2, hmab.1]
      simp only [hχ, this, intervalIntegral.integral_zero]
    have hzero_gt : ∀ x, M < x → χ x = 0 := by
      intro x hx
      have : ∫ t in a..x, φ t = ∫ t, φ t := by
        apply intervalIntegral.integral_eq_integral_of_support_subset
        intro t ht
        have ht' : t ∈ tsupport φ := subset_closure ht
        exact ⟨by linarith [(hle t ht').1, hmab.1], by linarith [(hle t ht').2]⟩
      simp only [hχ, this, h0]
    have hsub : tsupport χ ⊆ Icc m M := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact hx (hzero_lt x h)
      · exact hx (hzero_gt x h)
    refine ⟨χ, hsmooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (Icc_subset_Ioo hmab.1 hMab.2), hderiv⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    have hφ0 : ∀ x, φ x = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty x)
    have hχ0 : ∀ x, χ x = 0 := by
      intro x
      simp only [hχ]
      have : (fun t ↦ φ t) = fun _ ↦ (0 : ℝ) := funext hφ0
      rw [this, intervalIntegral.integral_zero]
    have hts : tsupport χ = ∅ := by
      rw [tsupport_eq_empty_iff]
      funext x; exact hχ0 x
    refine ⟨χ, hsmooth, ?_, by rw [hts]; exact empty_subset _, hderiv⟩
    change IsCompact (tsupport χ)
    rw [hts]; exact isCompact_empty

/-- There is a smooth compactly supported `ψ₀ ≥ 0` with `tsupport ψ₀ ⊆ (a,b)` and `∫ ψ₀ = 1`. -/
theorem exists_testFunction_integral_one {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 := by
  set c : ℝ := (a + b) / 2 with hc
  set r : ℝ := (b - a) / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  let φ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨φ.normed volume, φ.contDiff_normed (n := ⊤), φ.hasCompactSupport_normed, ?_,
    φ.nonneg_normed, φ.integral_normed⟩
  rw [φ.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have hx' := abs_le.mp hx
  have hrOut : φ.rOut = r := rfl
  rw [hrOut] at hx'
  constructor <;> linarith [hx'.1, hx'.2]

/-- A continuous function with finitely many values on a preconnected set is constant there. -/
theorem eqOn_const_of_finite_image {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (hfin : (f '' s).Finite) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : Icc (f x) (f y) ⊆ f '' s :=
      (hs.image f hf).Icc_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    exact (Set.Icc_infinite hlt) (hfin.subset hsub)
  · have hsub : Icc (f y) (f x) ⊆ f '' s :=
      (hs.image f hf).Icc_subset (mem_image_of_mem f hy) (mem_image_of_mem f hx)
    exact (Set.Icc_infinite hlt) (hfin.subset hsub)

end DuBoisReymond

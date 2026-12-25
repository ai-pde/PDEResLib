import PDE.Background.FunctionalAnalysis.TestFunctionPairingND
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite

/-!
# The du Bois-Reymond lemma on an interval

Let `q : ℝ → ℝ` be continuous and `a < b`. If

  `∫ q φ' = 0`  for every `φ ∈ C_c^∞((a, b))`,

then `q` is constant on `(a, b)` (`DuBoisReymond.eq_const_of_integral_mul_deriv_eq_zero`). This is
the form of the fundamental lemma of the calculus of variations needed to pass from the weak
Euler–Lagrange equation `∫ L_p(u') φ' = 0` to `L_p(u') = const`.

The proof is the classical one: fix `ψ₀ ∈ C_c^∞((a,b))` with `∫ ψ₀ = 1`
(`DuBoisReymond.exists_testFunction_integral_one`); for any test function `ψ` the function
`ψ − (∫ψ) ψ₀` has zero integral, hence is the derivative of a test function `χ ∈ C_c^∞((a,b))`
(`DuBoisReymond.exists_primitive_of_tsupport_subset`, the primitive `∫_a^x`), so
`∫ (q − k) ψ = ∫ q χ' = 0` with `k = ∫ q ψ₀`, and the fundamental lemma
(`TestFunctionPairingND.eq_zero_of_integral_mul_eq_zero_of_continuousOn`) gives `q = k` on `(a,b)`.

We also record the elementary topological fact used to solve `L_p(u') = const` for `u'`:
a continuous function with finitely many values on a preconnected set is constant
(`DuBoisReymond.eqOn_const_of_finite_image`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace DuBoisReymond

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

/-- A smooth compactly supported `φ` with `tsupport φ ⊆ (a,b)` and `∫ φ = 0` is the derivative of
a smooth compactly supported `χ` with `tsupport χ ⊆ (a,b)`, namely `χ(x) = ∫_a^x φ`. -/
theorem exists_primitive_of_tsupport_subset {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ioo a b) (h0 : ∫ x, φ x = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo a b ∧ deriv χ = φ := by
  set χ : ℝ → ℝ := fun x => ∫ t in a..x, φ t with hχ
  have hderiv : deriv χ = φ := funext fun x => hφ.continuous.deriv_integral φ a x
  have hsmooth : ContDiff ℝ ∞ χ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hφ.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt,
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
    have hle : ∀ t ∈ tsupport φ, m ≤ t ∧ t ≤ M := fun t ht =>
      ⟨csInf_le hcpt.bddBelow ht, le_csSup hcpt.bddAbove ht⟩
    have hzero_lt : ∀ x, x < m → χ x = 0 := by
      intro x hx
      have : ∫ t in a..x, φ t = ∫ t in a..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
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
    have hφ0 : ∀ x, φ x = 0 := fun x =>
      image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty x)
    have hχ0 : ∀ x, χ x = 0 := by
      intro x
      simp only [hχ]
      have : (fun t => φ t) = fun _ => (0 : ℝ) := funext hφ0
      rw [this, intervalIntegral.integral_zero]
    have hts : tsupport χ = ∅ := by
      rw [tsupport_eq_empty_iff]
      funext x; exact hχ0 x
    refine ⟨χ, hsmooth, ?_, by rw [hts]; exact empty_subset _, hderiv⟩
    show IsCompact (tsupport χ)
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

/-- **du Bois-Reymond lemma**: if `q` is continuous and `∫ q φ' = 0` for every
`φ ∈ C_c^∞((a,b))`, then `q` is constant on `(a,b)`. -/
theorem eq_const_of_integral_mul_deriv_eq_zero {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : Continuous q)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x, q x * deriv φ x = 0) :
    ∃ k : ℝ, ∀ x ∈ Ioo a b, q x = k := by
  obtain ⟨ψ₀, hψ₀s, hψ₀c, hψ₀supp, -, hψ₀1⟩ := exists_testFunction_integral_one hab
  set k : ℝ := ∫ y, q y * ψ₀ y with hk
  refine ⟨k, fun x hx => ?_⟩
  have key : ∀ x ∈ Ioo a b, q x - k = 0 := by
    apply eq_zero_of_integral_mul_eq_zero_of_continuousOn (μ := volume) (f := fun x => q x - k)
      isOpen_Ioo (hq.sub continuous_const).continuousOn
    intro ψ hψ hψc hψsupp
    set I : ℝ := ∫ y, ψ y with hI
    set φ : ℝ → ℝ := fun x => ψ x - I * ψ₀ x with hφ
    have hφs : ContDiff ℝ ∞ φ := hψ.sub (contDiff_const.mul hψ₀s)
    have hψ₀c' : HasCompactSupport fun x => I * ψ₀ x := hψ₀c.mul_left
    have hφc : HasCompactSupport φ := hψc.sub hψ₀c'
    have hφsupp : tsupport φ ⊆ Ioo a b := by
      have hsub : Function.support φ ⊆ tsupport ψ ∪ tsupport ψ₀ := by
        intro x hx
        by_contra hnot
        rw [mem_union, not_or] at hnot
        have h1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
        have h2 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport hnot.2
        apply hx
        simp [hφ, h1, h2]
      have hcl : IsClosed (tsupport ψ ∪ tsupport ψ₀) :=
        (isClosed_tsupport _).union (isClosed_tsupport _)
      exact (closure_minimal hsub hcl).trans (union_subset hψsupp hψ₀supp)
    have hψint : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hψ₀int : Integrable ψ₀ := hψ₀s.continuous.integrable_of_hasCompactSupport hψ₀c
    have hφ0 : ∫ x, φ x = 0 := by
      simp only [hφ]
      rw [integral_sub hψint (hψ₀int.const_mul I), integral_const_mul, hψ₀1]
      ring
    obtain ⟨χ, hχs, hχc, hχsupp, hχd⟩ := exists_primitive_of_tsupport_subset hφs hφc hφsupp hφ0
    have hχ := h χ hχs hχc hχsupp
    rw [hχd] at hχ
    have hqψ : Integrable fun x => q x * ψ x :=
      (hq.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
    have hqψ₀ : Integrable fun x => q x * ψ₀ x :=
      (hq.mul hψ₀s.continuous).integrable_of_hasCompactSupport hψ₀c.mul_left
    have hexp : (fun x => q x * φ x) = fun x => q x * ψ x - I * (q x * ψ₀ x) := by
      funext x; simp only [hφ]; ring
    rw [hexp, integral_sub hqψ (hqψ₀.const_mul I), integral_const_mul] at hχ
    have hexp2 : (fun x => ψ x * (q x - k)) = fun x => q x * ψ x - k * ψ x := by
      funext x; ring
    rw [hexp2, integral_sub hqψ (hψint.const_mul k), integral_const_mul]
    rw [hk, ← hI]
    linarith
  have := key x hx
  linarith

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

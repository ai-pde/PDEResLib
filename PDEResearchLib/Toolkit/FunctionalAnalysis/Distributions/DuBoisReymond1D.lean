import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.SpectralBasis.Library.GelfandTripleApparatus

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
(`TestFunctionPairing.eq_zero_of_integral_mul_eq_zero_of_continuousOn`) gives `q = k` on `(a,b)`.

We also record the elementary topological fact used to solve `L_p(u') = const` for `u'`:
a continuous function with finitely many values on a preconnected set is constant
(`DuBoisReymond.eqOn_const_of_finite_image`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace DuBoisReymond

open PDEResLib.TestFunctionPairing

/-- A smooth compactly supported `φ` with `tsupport φ ⊆ (a,b)` and `∫ φ = 0` is the derivative of
a smooth compactly supported `χ` with `tsupport χ ⊆ (a,b)`, namely `χ(x) = ∫_a^x φ`. -/
theorem exists_primitive_of_tsupport_subset {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ioo a b) (h0 : ∫ x, φ x = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo a b ∧ deriv χ = φ :=
  _root_.Library.DuBoisReymond.exists_primitive_of_tsupport_subset hφ hc hsupp h0

/-- There is a smooth compactly supported `ψ₀ ≥ 0` with `tsupport ψ₀ ⊆ (a,b)` and `∫ ψ₀ = 1`. -/
theorem exists_testFunction_integral_one {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 :=
  _root_.Library.exists_testFunction_integral_one_Ioo hab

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

end DuBoisReymond

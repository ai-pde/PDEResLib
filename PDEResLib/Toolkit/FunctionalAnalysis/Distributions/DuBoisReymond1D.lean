import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Separation.CompletelyRegular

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
  rcases (tsupport φ).eq_empty_or_nonempty with hne | hne
  · rw [tsupport_eq_empty_iff] at hne
    exact ⟨0, contDiff_const, .zero, by simp, by simp [hne]⟩
  have hderiv : deriv (fun x ↦ ∫ t in a..x, φ t) = φ :=
    funext fun x ↦ hφ.continuous.deriv_integral φ a x
  have ha := hsupp (hc.isCompact.sInf_mem hne)
  have hb := hsupp (hc.isCompact.sSup_mem hne)
  have hle := hc.isCompact.isBounded.subset_Icc_sInf_sSup
  have hsub : tsupport (fun x ↦ ∫ t in a..x, φ t) ⊆
      Icc (sInf (tsupport φ)) (sSup (tsupport φ)) := by
    refine closure_minimal (Function.support_subset_iff'.2 fun x hx ↦ ?_) isClosed_Icc
    rcases not_and_or.1 hx with h | h <;> rw [not_le] at h
    · rw [intervalIntegral.integral_congr (g := 0) fun t ht ↦ image_eq_zero_of_notMem_tsupport
        fun h' ↦ (ht.2.trans_lt (max_lt ha.1 h)).not_ge (hle h').1]
      simp
    · rwa [intervalIntegral.integral_eq_integral_of_support_subset fun t ht ↦ ?_]
      have ht' := subset_tsupport φ ht
      exact ⟨(hsupp ht').1, (hle ht').2.trans h.le⟩
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun x ↦ ?_, hderiv.symm ▸ hφ⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (Icc_subset_Ioo ha.1 hb.2), hderiv⟩
  exact (hφ.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt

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
    f x = f y :=
  hfin.countable.isTotallyDisconnected _ subset_rfl (hs.image f hf) (mem_image_of_mem f hx)
    (mem_image_of_mem f hy)

end DuBoisReymond

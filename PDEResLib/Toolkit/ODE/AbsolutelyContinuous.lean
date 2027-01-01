import PDEResLib.Toolkit.ODE.Inequalities.GronwallAbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Absolutely continuous coefficients - substrate for the AC Galerkin pipeline

The Galerkin ODE `d' = F(t) − A(t)·d` lives in the honest measurable-in-`t` regime, where its
solutions are **absolutely continuous**, never `C¹` (forcing by the indicator of a fat Cantor set
admits no `C¹` solution: `deriv d` would be a continuous function a.e. equal to `1_K`, forcing
`deriv d ≡ 0` by density of `Kᶜ` and contradicting `|K| > 0`).  The whole downstream pipeline -
energy estimates, `u'approxLift`, the weak-time-derivative identity - was written against
`ContDiff ℝ 1 (dCoeffs k)`, which is therefore unattainable.

Mathlib supplies the replacement: `AbsolutelyContinuousOnInterval f a b`, together with FTC
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`), the product rule
(`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`), integration by parts
(`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`), a.e. differentiability
(`.ae_differentiableAt`), and interval-integrability of the derivative
(`.intervalIntegrable_deriv`).  This file adds the few glue lemmas Mathlib lacks:

* `AbsolutelyContinuousOnInterval.const` - constants are absolutely continuous;
* `AbsolutelyContinuousOnInterval.clm_apply₂` - a bounded bilinear map of two absolutely continuous
  functions is absolutely continuous;
* `AbsolutelyContinuousOnInterval.congr_of_eqOn` - absolute continuity on `uIcc a b` only sees the
  values of the function on `uIcc a b`;
* `AbsolutelyContinuousOnInterval.of_dist_le_mul` - a function whose increments are dominated by
  those of an absolutely continuous function is absolutely continuous;
* `AbsolutelyContinuousOnInterval.of_integral_eq` - a function satisfying an **integral equation**
  `y t = y a + ∫ₐᵗ v` on `uIcc a b` is absolutely continuous there.  This is the bridge from
  `affine_ode_exists_global_ac` (whose Carathéodory solution comes with exactly this integral
  equation) into the AC world;
* `AbsolutelyContinuousOnInterval.ae_deriv_eq_of_integral_eq` - and its derivative is `v` a.e.;
* `ContDiff.absolutelyContinuousOnInterval` - `C¹` implies absolutely continuous, which is what
  lets a `C¹` time test function be paired with an absolutely continuous coefficient in the
  integration-by-parts step;
* `AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral` - the integrating-factor Grönwall
  inequality for an absolutely
  continuous `η`, replacing the classical version that needed `η` differentiable everywhere with
  a continuous derivative.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- A scalar `Lᵖ` function times a fixed vector is `Lᵖ`.  Used to lift the Galerkin derivative
coefficients `deriv dₖ ∈ L²(0,T)` to the vector-valued `u'ₘ = ∑ₖ (deriv dₖ) • wₖ`, where in the
absolutely continuous regime `deriv dₖ` is merely square integrable, not continuous. -/
theorem MeasureTheory.MemLp.smul_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} {f : α → ℝ}
    (hf : MemLp f p μ) (c : E) : MemLp (fun x ↦ f x • c) p μ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight c).comp_memLp' hf

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X]

/-- A constant function is absolutely continuous. -/
theorem const (c : X) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b := by
  exact ((LipschitzWith.const c).lipschitzOnWith).absolutelyContinuousOnInterval

/-- Absolute continuity on `uIcc a b` only depends on the values of the function on `uIcc a b`:
the `ε`-`δ` condition quantifies over interval endpoints drawn from `uIcc a b`. -/
theorem congr_of_eqOn {f g : ℝ → X} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (h : Set.EqOn f g (Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b :=
  hf.congr h

/-- A finite sum of absolutely continuous functions is absolutely continuous. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : ℝ) a b
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (s.mem_insert_self i)).fun_add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Domination**: a function whose increments on `uIcc a b` are bounded by `C` times those of an
absolutely continuous function `g` is absolutely continuous. -/
theorem of_dist_le_mul {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → X} {g : ℝ → Y} {a b C : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) (hC : 0 ≤ C)
    (h : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc a b, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  have _ := hC
  refine squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
    (by simpa using Tendsto.const_mul C hg)
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ h _ (hE.1 i hi).1 _ (hE.1 i hi).2

variable {y v : ℝ → ℝ} {a b : ℝ}

/-- **Integral equation ⟹ absolute continuity.**  If `y` is given on `uIcc a b` by the indefinite
integral of an interval-integrable `v`, then `y` is absolutely continuous on `uIcc a b`.

This is the entry point from a Carathéodory ODE solution: `affine_ode_exists_global_ac` delivers
precisely `y t = y₀ + ∫₀ᵗ (field)`, and the field is integrable. -/
theorem of_integral_eq (hv : IntervalIntegrable v volume a b)
    (hy : ∀ t ∈ Set.uIcc a b, y t = y a + ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval y a b :=
  ((const (y a) a b).fun_add (hv.absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc)).congr fun t ht ↦ (hy t ht).symm

/-- The derivative of a function satisfying the integral equation `y t = y a + ∫ₐᵗ v` is `v`,
almost everywhere on `(a, b)` (hence a.e. on `[a,b]`, the endpoints being null). -/
theorem ae_deriv_eq_of_integral_eq (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hy : ∀ t ∈ Set.Icc a b, y t = y a + ∫ s in a..t, v s) :
    ∀ᵐ t, t ∈ Set.Ioo a b → deriv y t = v t := by
  have _ := hab
  filter_upwards [hv.ae_hasDerivAt_integral] with t hint ht
  refine (((hint (Icc_subset_uIcc (Ioo_subset_Icc_self ht)) a left_mem_uIcc).const_add
    (y a)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using hy x hx

end AbsolutelyContinuousOnInterval

/-- A `C¹` function is absolutely continuous on every compact interval.  Used for the `C¹` time
test functions of `IsTimeTestFn`, which must be paired against absolutely continuous coefficients
in `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`. -/
theorem ContDiff.absolutelyContinuousOnInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  (hf.contDiffOn (s := Set.uIcc a b)).absolutelyContinuousOnInterval

/-- If `P` and `Q` are absolutely continuous on `uIcc a b` and `B` is a bounded bilinear map, then
`τ ↦ B (P τ) (Q τ)` is absolutely continuous on `uIcc a b`. -/
theorem AbsolutelyContinuousOnInterval.clm_apply₂ {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {a b : ℝ} (B : X →L[ℝ] Y →L[ℝ] Z) {P : ℝ → X}
    {Q : ℝ → Y} (hP : AbsolutelyContinuousOnInterval P a b)
    (hQ : AbsolutelyContinuousOnInterval Q a b) :
    AbsolutelyContinuousOnInterval (fun τ ↦ B (P τ) (Q τ)) a b := by
  obtain ⟨C, hC⟩ := hP.exists_bound
  obtain ⟨D, hD⟩ := hQ.exists_bound
  unfold AbsolutelyContinuousOnInterval at hP hQ
  refine squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
    (by simpa using (hP.const_mul (‖B‖ * D)).add (hQ.const_mul (‖B‖ * C)))
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i hi
  have hx := hD _ (hnI.left i hi).1
  have hy := hC _ (hnI.left i hi).2
  simp only [dist_eq_norm]
  calc ‖B (P (I i).1) (Q (I i).1) - B (P (I i).2) (Q (I i).2)‖
      = ‖B (P (I i).1 - P (I i).2) (Q (I i).1) + B (P (I i).2) (Q (I i).1 - Q (I i).2)‖ := by
        simp only [map_sub, sub_apply]; abel_nf
    _ ≤ ‖B‖ * ‖P (I i).1 - P (I i).2‖ * D + ‖B‖ * C * ‖Q (I i).1 - Q (I i).2‖ :=
        (norm_add_le _ _).trans (add_le_add ((B.le_opNorm₂ _ _).trans (by gcongr))
          ((B.le_opNorm₂ _ _).trans (by gcongr)))
    _ = _ := by ring

/-- **Integrating-factor Grönwall for an absolutely continuous `η`.**  If `η` is absolutely
continuous on `[0,T]` with `deriv η ≤ K·η + φ` almost everywhere, `φ ≥ 0` integrable and
`η 0 ≤ δ`, then `η t ≤ e^{KT}(δ + ∫₀ᵀ φ)` on `[0,T]`.

This is the `C¹`-free form.  The classical statement needs `η` differentiable *everywhere* on
`[0,T]` with a continuous derivative in order to invoke FTC.  The Galerkin energy
`t ↦ ‖uₘ(t)‖²` is only absolutely continuous in the measurable-in-`t` regime, and absolute
continuity is exactly enough: `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` *is* FTC for
such functions.

Proof: `ψ = η·e^{-Kt}` is absolutely continuous (product of absolutely continuous functions), so
`ψ t − ψ 0 = ∫₀ᵗ deriv ψ`, and `deriv ψ = (deriv η − K·η)·e^{-Kt} ≤ φ` a.e. -/
theorem AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral {η φ : ℝ → ℝ} {K T δ : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hηac : AbsolutelyContinuousOnInterval η 0 T)
    (hφint : IntervalIntegrable φ volume 0 T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), deriv η t ≤ K * η t + φ t)
    (hφnn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ φ t)
    (hδ : η 0 ≤ δ) (hδnn : 0 ≤ δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, η t ≤ Real.exp (K * T) * (δ + ∫ s in (0 : ℝ)..T, φ s) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hφt := hφint.mono_set hsub
  have h := Gronwall.mul_exp_neg_integral_sub_le_of_ae_deriv_le (β := fun _ ↦ K) ht.1
    (hηac.mono hsub) intervalIntegrable_const hφt
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hineq)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have h1 : ∫ s in (0 : ℝ)..t, φ s * Real.exp (-(s * K)) ≤ ∫ s in (0 : ℝ)..t, φ s :=
    intervalIntegral.integral_mono_on ht.1 (hφt.mul_continuousOn (by fun_prop)) hφt fun s hs ↦
      mul_le_of_le_one_right (hφnn s ⟨hs.1, hs.2.trans ht.2⟩)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs.1 hK)))
  have h2 : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ s in (0 : ℝ)..T, φ s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hφnn s (Ioc_subset_Icc_self hs)) hφint
  have h3 : 0 ≤ ∫ s in (0 : ℝ)..T, φ s := intervalIntegral.integral_nonneg hT hφnn
  rw [Real.exp_neg, sub_le_iff_le_add, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.2])) (add_nonneg hδnn h3))
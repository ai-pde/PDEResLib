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
    (hf : MemLp f p μ) (c : E) : MemLp (fun x ↦ f x • c) p μ := by
  refine MemLp.of_le_mul (c := ‖c‖) hf (hf.aestronglyMeasurable.smul_const c) ?_
  filter_upwards with x
  rw [norm_smul]
  exact le_of_eq (mul_comm _ _)

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X]

/-- A constant function is absolutely continuous. -/
theorem const (c : X) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b := by
  have h : LipschitzOnWith 0 (fun _ : ℝ ↦ c) (Set.uIcc a b) :=
    (LipschitzWith.const c).lipschitzOnWith
  exact h.absolutelyContinuousOnInterval

/-- Absolute continuity on `uIcc a b` only depends on the values of the function on `uIcc a b`:
the `ε`-`δ` condition quantifies over interval endpoints drawn from `uIcc a b`. -/
theorem congr_of_eqOn {f g : ℝ → X} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (h : Set.EqOn f g (Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hf ε hε
  refine ⟨δ, hδpos, fun E hE hlen ↦ ?_⟩
  have hsum : ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2)
      = ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    Finset.sum_congr rfl (fun i hi ↦ by
      rw [← h (hE.1 i hi).1, ← h (hE.1 i hi).2])
  rw [hsum]
  exact hδ E hE hlen

/-- A finite sum of absolutely continuous functions is absolutely continuous. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa using AbsolutelyContinuousOnInterval.const (0 : ℝ) a b
  | @insert i s hi ih =>
      intro h
      have h1 : AbsolutelyContinuousOnInterval (f i) a b := h i (Finset.mem_insert_self i s)
      have h2 := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      exact (h1.add h2).congr_of_eqOn (fun t _ ↦ by simp [Finset.sum_insert hi])

/-- **Domination**: a function whose increments on `uIcc a b` are bounded by `C` times those of an
absolutely continuous function `g` is absolutely continuous. -/
theorem of_dist_le_mul {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → X} {g : ℝ → Y} {a b C : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) (hC : 0 ≤ C)
    (h : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc a b, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hg (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hsum ↦ ?_⟩
  calc ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, C * dist (g (E.2 i).1) (g (E.2 i).2) :=
        Finset.sum_le_sum fun i hi ↦ h _ (hE.1 i hi).1 _ (hE.1 i hi).2
    _ = C * ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by rw [Finset.mul_sum]
    _ ≤ C * (ε / (C + 1)) := by gcongr; exact (H E hE hsum).le
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := by field_simp

variable {y v : ℝ → ℝ} {a b : ℝ}

/-- **Integral equation ⟹ absolute continuity.**  If `y` is given on `uIcc a b` by the indefinite
integral of an interval-integrable `v`, then `y` is absolutely continuous on `uIcc a b`.

This is the entry point from a Carathéodory ODE solution: `affine_ode_exists_global_ac` delivers
precisely `y t = y₀ + ∫₀ᵗ (field)`, and the field is integrable. -/
theorem of_integral_eq (hv : IntervalIntegrable v volume a b)
    (hy : ∀ t ∈ Set.uIcc a b, y t = y a + ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval y a b := by
  refine ((const (y a) a b).add
    (hv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr_of_eqOn ?_
  intro t ht
  simpa using (hy t ht).symm

/-- The derivative of a function satisfying the integral equation `y t = y a + ∫ₐᵗ v` is `v`,
almost everywhere on `(a, b)` (hence a.e. on `[a,b]`, the endpoints being null). -/
theorem ae_deriv_eq_of_integral_eq (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hy : ∀ t ∈ Set.Icc a b, y t = y a + ∫ s in a..t, v s) :
    ∀ᵐ t, t ∈ Set.Ioo a b → deriv y t = v t := by
  filter_upwards [hv.ae_hasDerivAt_integral] with t hint ht
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have htIcc : t ∈ Set.uIcc a b := by rw [huIcc]; exact Set.Ioo_subset_Icc_self ht
  -- `y` agrees with the (shifted) primitive on a neighbourhood of `t`, since `Ioo a b` is open.
  have hnhds : (fun x ↦ y a + ∫ s in a..x, v s) =ᶠ[𝓝 t] y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (hy x (Set.Ioo_subset_Icc_self hx)).symm
  have haIcc : a ∈ Set.uIcc a b := by rw [huIcc]; exact Set.left_mem_Icc.mpr hab
  have hd : HasDerivAt y (v t) t :=
    (((hint htIcc) a haIcc).const_add (y a)).congr_of_eventuallyEq hnhds.symm
  exact hd.deriv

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
  have hsub {s : ℝ} (hs : s ∈ Icc 0 T) : uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2
  have hE := Gronwall.le_exp_neg_mul_add_integral_of_ae_le (κ := -K) (E := η) (e := deriv η)
    (fun s hs ↦ by rw [(hηac.mono (hsub hs)).integral_deriv_eq_sub]; ring)
    hηac.intervalIntegrable_deriv hφint
    (by simpa using ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hineq) ht
  simp only [neg_neg, sub_zero] at hE
  have hφ0 : ∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ φ s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hφnn s (Ioc_subset_Icc_self hs)
  have h1 : ∫ s in (0 : ℝ)..t, Real.exp (K * (t - s)) * φ s ≤
      ∫ s in (0 : ℝ)..t, Real.exp (K * T) * φ s := by
    refine intervalIntegral.integral_mono_on ht.1
      ((hφint.mono_set (hsub ht)).continuousOn_mul (by fun_prop))
      ((hφint.mono_set (hsub ht)).const_mul _) fun s hs ↦ ?_
    have := hφnn s ⟨hs.1, hs.2.trans ht.2⟩
    gcongr
    linarith [hs.1, ht.2]
  have h2 : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ s in (0 : ℝ)..T, φ s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hφ0 hφint
  rw [intervalIntegral.integral_const_mul] at h1
  calc η t ≤ Real.exp (K * t) * η 0 + Real.exp (K * T) * ∫ s in (0 : ℝ)..t, φ s :=
        hE.trans (by gcongr)
    _ ≤ Real.exp (K * T) * δ + Real.exp (K * T) * ∫ s in (0 : ℝ)..T, φ s := by
      have := mul_le_mul_of_nonneg_left hδ (Real.exp_pos (K * t)).le
      refine add_le_add (this.trans ?_) ?_ <;> gcongr
      exact ht.2
    _ = _ := (mul_add _ _ _).symm

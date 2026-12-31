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
  have hexpcd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-K * s)) :=
    (contDiff_const.mul contDiff_id).exp
  have hexpderiv : ∀ s : ℝ,
      HasDerivAt (fun s ↦ Real.exp (-K * s)) (Real.exp (-K * s) * (-K)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ -K * s) (-K) s := by
      simpa using (hasDerivAt_id s).const_mul (-K)
    simpa using h1.exp
  have hintφnn : 0 ≤ ∫ s in (0 : ℝ)..T, φ s :=
    intervalIntegral.integral_nonneg hT (fun s hs ↦ hφnn s ⟨hs.1, hs.2⟩)
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc le_rfl htT
  have huIcc0t : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht0
  have hηac_t : AbsolutelyContinuousOnInterval η 0 t :=
    hηac.mono (by rw [huIcc0t, Set.uIcc_of_le hT]; exact hsub)
  -- `ψ = η · e^{-K·}` is absolutely continuous on `[0,t]`
  have hψac : AbsolutelyContinuousOnInterval (fun s ↦ η s * Real.exp (-K * s)) 0 t :=
    hηac_t.fun_mul (hexpcd.absolutelyContinuousOnInterval 0 t)
  have hψderiv : ∀ᵐ s, s ∈ Set.uIcc (0 : ℝ) t →
      deriv (fun s ↦ η s * Real.exp (-K * s)) s
        = (deriv η s - K * η s) * Real.exp (-K * s) := by
    filter_upwards [hηac_t.ae_differentiableAt] with s hs hsm
    have hd : HasDerivAt (fun s ↦ η s * Real.exp (-K * s))
        ((deriv η s - K * η s) * Real.exp (-K * s)) s := by
      have h := ((hs hsm).hasDerivAt).mul (hexpderiv s)
      convert h using 1; ring
    exact hd.deriv
  have hFTC : (∫ s in (0 : ℝ)..t, deriv (fun s ↦ η s * Real.exp (-K * s)) s)
      = η t * Real.exp (-K * t) - η 0 * Real.exp (-K * 0) :=
    hψac.integral_deriv_eq_sub
  have hφint_t : IntervalIntegrable φ volume 0 t :=
    hφint.mono_set (by rw [huIcc0t, Set.uIcc_of_le hT]; exact hsub)
  have hcompare : (∫ s in (0 : ℝ)..t, deriv (fun s ↦ η s * Real.exp (-K * s)) s)
      ≤ ∫ s in (0 : ℝ)..t, φ s := by
    refine intervalIntegral.integral_mono_ae_restrict ht0
      hψac.intervalIntegrable_deriv hφint_t ?_
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), deriv η s ≤ K * η s + φ s :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hineq
    filter_upwards [hae, ae_restrict_of_ae hψderiv, ae_restrict_mem measurableSet_Icc]
      with s hs hseq hs_mem
    rw [hseq (by rw [huIcc0t]; exact hs_mem)]
    have h1 : deriv η s - K * η s ≤ φ s := by linarith
    have hexp1 : Real.exp (-K * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hs_mem.1, hK]
    calc (deriv η s - K * η s) * Real.exp (-K * s)
        ≤ φ s * Real.exp (-K * s) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ φ s := mul_le_of_le_one_right (hφnn s (hsub hs_mem)) hexp1
  have hmono : (∫ s in (0 : ℝ)..t, φ s) ≤ ∫ s in (0 : ℝ)..T, φ s := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hφint_t
      (hφint.mono_set (by rw [Set.uIcc_of_le htT, Set.uIcc_of_le hT]
                          exact Set.Icc_subset_Icc ht0 le_rfl))
    have hrest : 0 ≤ ∫ s in t..T, φ s :=
      intervalIntegral.integral_nonneg htT (fun s hs ↦ hφnn s ⟨le_trans ht0 hs.1, hs.2⟩)
    linarith [hadj]
  have hψt : η t * Real.exp (-K * t) ≤ δ + ∫ s in (0 : ℝ)..T, φ s := by
    have hchain : η t * Real.exp (-K * t) - η 0 * Real.exp (-K * 0) ≤ ∫ s in (0 : ℝ)..T, φ s := by
      rw [← hFTC]; exact hcompare.trans hmono
    simp only [mul_zero, Real.exp_zero, mul_one] at hchain
    linarith [hδ]
  have hcancel : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
    rw [← Real.exp_add, show -K * t + K * t = 0 from by ring, Real.exp_zero]
  have key : η t ≤ (δ + ∫ s in (0 : ℝ)..T, φ s) * Real.exp (K * t) := by
    have h2 := mul_le_mul_of_nonneg_right hψt (Real.exp_pos (K * t)).le
    rwa [mul_assoc, hcancel, mul_one] at h2
  calc η t ≤ (δ + ∫ s in (0 : ℝ)..T, φ s) * Real.exp (K * t) := key
    _ ≤ (δ + ∫ s in (0 : ℝ)..T, φ s) * Real.exp (K * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hK))
          (by linarith [hintφnn])
    _ = Real.exp (K * T) * (δ + ∫ s in (0 : ℝ)..T, φ s) := mul_comm _ _

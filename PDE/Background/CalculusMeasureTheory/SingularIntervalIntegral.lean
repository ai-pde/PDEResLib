import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interval integrals with an integrable singularity at an endpoint

Auxiliary results for Duhamel-type formulas `∫₀ᵗ (S(t−s) f)(x) ds`, whose integrands are continuous
on the open interval but singular (like `(t−s)^{-1/2}`) at the endpoint `s = t`.

* `intervalIntegrable_of_bound_Ioo` — interval integrability from continuity on the open interval
  and an integrable majorant;
* `intervalIntegrable_sub_rpow_neg_half`, `integral_sub_rpow_neg_half` — the model singularity
  `(t − s)^{-1/2}` and `∫ₐᵗ (t−s)^{-1/2} ds = 2√(t−a)`;
* `intervalIntegrable_sub_rpow`, `integrableOn_Ioo_sub_rpow` — the general Duhamel majorant
  `(t − s)^r`, `r > −1`, is integrable on `a..t` and on `(0, t)`;
* `div_sqrt_mul_eq` — `B/√(cτ) = (B/√c) τ^{-1/2}`;
* `continuousAt_intervalIntegral_singular` — continuity of `p ↦ ∫₀^{e(p)} H(p,τ) dτ` when `H` is
  jointly continuous for `τ > 0` and dominated by an integrable `bnd(τ)` continuous on `(0,∞)`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

namespace SingularIntervalIntegral

/-- a.e.-strong measurability on `Ι a b` from continuity on the open interval. -/
theorem aestronglyMeasurable_uIoc_of_continuousOn_Ioo {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Ioo a b)) : AEStronglyMeasurable F (volume.restrict (Ι a b)) := by
  rw [uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact hF.aestronglyMeasurable measurableSet_Ioo

/-- Interval integrability from continuity on the open interval and an integrable majorant. -/
theorem intervalIntegrable_of_bound_Ioo {F bound : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Ioo a b)) (hbound : IntervalIntegrable bound volume a b)
    (hle : ∀ s ∈ Ioo a b, |F s| ≤ bound s) : IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hbound
  refine hbound.mono' (hF.aestronglyMeasurable measurableSet_Ioo) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs]; exact hle s hs

/-- `τ ↦ τ^{-1/2}` is continuous on `(0,∞)`. -/
theorem continuousOn_rpow_neg_half : ContinuousOn (fun τ : ℝ => τ ^ (-(1/2:ℝ))) (Ioi 0) :=
  continuousOn_id.rpow_const (fun _ hτ => Or.inl (ne_of_gt hτ))

theorem intervalIntegrable_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ => τ ^ (-(1/2:ℝ))) volume a b :=
  intervalIntegrable_rpow' (by norm_num)

/-- `∫₀ᵀ τ^{-1/2} dτ = 2√T`. -/
theorem integral_rpow_neg_half {T : ℝ} (_hT : 0 ≤ T) :
    ∫ τ in (0:ℝ)..T, τ ^ (-(1/2:ℝ)) = 2 * Real.sqrt T := by
  rw [integral_rpow (Or.inl (by norm_num))]
  have h : (-(1/2:ℝ) + 1) = 1/2 := by norm_num
  rw [h, Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]; ring

/-- `s ↦ (t − s)^{-1/2}` is interval integrable on `a..t`. -/
theorem intervalIntegrable_sub_rpow_neg_half (a t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1/2:ℝ))) volume a t := by
  have h := (intervalIntegrable_rpow_neg_half 0 (t - a)).comp_sub_left t
  rw [sub_zero, sub_sub_cancel] at h
  exact h.symm

/-- `σ ↦ (σ − s)^{-1/2}` is interval integrable on `s..t`. -/
theorem intervalIntegrable_rpow_neg_half_sub (s t : ℝ) :
    IntervalIntegrable (fun σ : ℝ => (σ - s) ^ (-(1/2:ℝ))) volume s t := by
  have h := (intervalIntegrable_rpow_neg_half 0 (t - s)).comp_sub_right s
  rwa [zero_add, sub_add_cancel] at h

/-- `∫ₛᵗ (σ − s)^{-1/2} dσ = 2√(t − s)`. -/
theorem integral_rpow_neg_half_sub {s t : ℝ} (hst : s ≤ t) :
    ∫ σ in s..t, (σ - s) ^ (-(1/2:ℝ)) = 2 * Real.sqrt (t - s) := by
  rw [integral_comp_sub_right (fun τ : ℝ => τ ^ (-(1/2:ℝ))) s, sub_self]
  exact integral_rpow_neg_half (by linarith)

/-- `∫ₐᵗ (t − s)^{-1/2} ds = 2√(t − a)`. -/
theorem integral_sub_rpow_neg_half {a t : ℝ} (hat : a ≤ t) :
    ∫ s in a..t, (t - s) ^ (-(1/2:ℝ)) = 2 * Real.sqrt (t - a) := by
  rw [integral_comp_sub_left (fun τ : ℝ => τ ^ (-(1/2:ℝ))) t, sub_self]
  exact integral_rpow_neg_half (by linarith)

/-- `s ↦ (t − s)^r` is interval integrable on `a..t` for every exponent `r > −1` (the Duhamel
majorant `(t − s)^{α/2 − 1}`, `α > 0`, is the case `r = α/2 − 1`). -/
theorem intervalIntegrable_sub_rpow {r : ℝ} (hr : -1 < r) (a t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ r) volume a t := by
  have h := (intervalIntegrable_rpow' (a := 0) (b := t - a) hr).comp_sub_left t
  rw [sub_zero, sub_sub_cancel] at h
  exact h.symm

/-- The Duhamel majorant `s ↦ (t − s)^r`, `r > −1`, is integrable on `(0, t)`. -/
theorem integrableOn_Ioo_sub_rpow {r : ℝ} (hr : -1 < r) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ => (t - s) ^ r) (Ioo 0 t) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  exact intervalIntegrable_sub_rpow hr 0 t

/-- `B / √(c τ) = (B/√c) τ^{-1/2}` for `c, τ > 0`. -/
theorem div_sqrt_mul_eq {B c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    B / Real.sqrt (c * τ) = B / Real.sqrt c * τ ^ (-(1/2:ℝ)) := by
  have h1 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h2 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rw [Real.sqrt_mul hc.le, Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  field_simp

/-- **Continuity of a parametric interval integral with a singular integrand.**
If `H` is jointly continuous on `{τ > 0}`, `|H p τ| ≤ bnd τ` with `bnd` continuous on `(0,∞)`
and integrable on every `[0, M]`, and `e` is continuous with `e p₀ > 0`, then
`p ↦ ∫₀^{e p} H p τ dτ` is continuous at `p₀`. -/
theorem continuousAt_intervalIntegral_singular {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X]
    {H : X → ℝ → ℝ} {e : X → ℝ} {bnd : ℝ → ℝ}
    (hH : ContinuousOn (fun q : X × ℝ => H q.1 q.2) {q | 0 < q.2})
    (hbound : ∀ p τ, 0 < τ → |H p τ| ≤ bnd τ)
    (hbnd_cont : ContinuousOn bnd (Ioi 0))
    (hbnd_int : ∀ M, 0 < M → IntervalIntegrable bnd volume 0 M)
    (he : Continuous e) {p₀ : X} (hp₀ : 0 < e p₀) :
    ContinuousAt (fun p => ∫ τ in (0:ℝ)..e p, H p τ) p₀ := by
  set T := e p₀ with hT
  have hslice : ∀ p, ContinuousOn (fun τ => H p τ) (Ioi 0) := fun p =>
    hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun τ hτ => hτ)
  have hint : ∀ p, ∀ M, 0 < M → IntervalIntegrable (fun τ => H p τ) volume 0 M :=
    fun p M hM => intervalIntegrable_of_bound_Ioo hM.le ((hslice p).mono Ioo_subset_Ioi_self)
      (hbnd_int M hM) (fun τ hτ => hbound p τ hτ.1)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := T/2) (b := 2*T)).exists_bound_of_continuousOn
    (hbnd_cont.mono (fun τ hτ => lt_of_lt_of_le (half_pos hp₀) hτ.1))
  have hev : ∀ᶠ p in 𝓝 p₀, e p ∈ Ioo (T/2) (2*T) :=
    he.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  -- decomposition `∫₀^{e p} = ∫₀ᵀ + ∫_T^{e p}`
  have hdecomp : ∀ᶠ p in 𝓝 p₀, (∫ τ in (0:ℝ)..e p, H p τ) =
      (∫ τ in (0:ℝ)..T, H p τ) + ∫ τ in T..e p, H p τ := by
    filter_upwards [hev] with p hp
    rw [integral_add_adjacent_intervals (hint p T hp₀)]
    apply ContinuousOn.intervalIntegrable
    refine (hslice p).mono fun τ hτ => ?_
    rcases mem_uIcc.mp hτ with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hp₀ h1
    · exact lt_of_lt_of_le (by linarith [hp.1]) h1
  -- the frozen part is continuous by dominated convergence
  have hA : ContinuousAt (fun p => ∫ τ in (0:ℝ)..T, H p τ) p₀ := by
    refine continuousAt_of_dominated_interval (bound := bnd) ?_ ?_ (hbnd_int T hp₀) ?_
    · exact Eventually.of_forall fun p =>
        aestronglyMeasurable_uIoc_of_continuousOn_Ioo hp₀.le ((hslice p).mono Ioo_subset_Ioi_self)
    · refine Eventually.of_forall fun p => Eventually.of_forall fun τ hτ => ?_
      rw [uIoc_of_le hp₀.le] at hτ
      rw [Real.norm_eq_abs]; exact hbound p τ hτ.1
    · refine Eventually.of_forall fun τ hτ => ?_
      rw [uIoc_of_le hp₀.le] at hτ
      have h1 : ContinuousAt (fun q : X × ℝ => H q.1 q.2) (p₀, τ) :=
        hH.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hτ.1)
      have h2 : ContinuousAt (fun p : X => (p, τ)) p₀ :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (g := fun q : X × ℝ => H q.1 q.2) (f := fun p : X => (p, τ)) h1 h2
  -- the remainder is `O(|e p − T|)`
  have hR : Tendsto (fun p => ∫ τ in T..e p, H p τ) (𝓝 p₀) (𝓝 0) := by
    have hbnd_le : ∀ᶠ p in 𝓝 p₀, ‖∫ τ in T..e p, H p τ‖ ≤ C * |e p - T| := by
      filter_upwards [hev] with p hp
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro τ hτ
      have hτ' : τ ∈ Icc (T/2) (2*T) := by
        rcases mem_uIoc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith [hp.2]⟩
        · exact ⟨by linarith [hp.1], by linarith⟩
      have hτpos : 0 < τ := by linarith [hτ'.1]
      calc ‖H p τ‖ = |H p τ| := Real.norm_eq_abs _
        _ ≤ bnd τ := hbound p τ hτpos
        _ ≤ ‖bnd τ‖ := le_abs_self _
        _ ≤ C := hC τ hτ'
    have hlim : Tendsto (fun p => C * |e p - T|) (𝓝 p₀) (𝓝 0) := by
      have h1 : Tendsto (fun p => e p - T) (𝓝 p₀) (𝓝 (e p₀ - T)) := (he.tendsto p₀).sub_const T
      rw [← hT, sub_self] at h1
      have h2 := (h1.abs).const_mul C
      simpa using h2
    exact squeeze_zero_norm' hbnd_le hlim
  have hlimAR : Tendsto (fun p => (∫ τ in (0:ℝ)..T, H p τ) + ∫ τ in T..e p, H p τ) (𝓝 p₀)
      (𝓝 ((∫ τ in (0:ℝ)..T, H p₀ τ) + 0)) := hA.tendsto.add hR
  rw [add_zero] at hlimAR
  exact hlimAR.congr' (hdecomp.mono fun p hp => hp.symm)

end SingularIntervalIntegral

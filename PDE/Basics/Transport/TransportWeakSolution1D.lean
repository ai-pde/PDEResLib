import PDE.Background.FunctionalAnalysis.TestFunctionPairingND
import PDE.Background.CalculusMeasureTheory.LeibnizIntegralRule
import PDE.Equations.Hyperbolic.RankineHugoniot
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Weak Solutions of the Linear Transport Equation `u_t + a(x) u_x = 0`

Coordinates `p = (x, t) ∈ ℝ × ℝ`; partial derivatives are directional derivatives
`fderiv ℝ φ p (1,0)` (in `x`) and `fderiv ℝ φ p (0,1)` (in `t`).

For a smooth coefficient `a : ℝ → ℝ`, a function `u ∈ L¹_loc(Q)` on an open set `Q ⊆ ℝ²` is a
**weak solution** of `u_t + a(x) u_x = 0` if

`∬_Q u (φ_t + (a φ)_x) dx dt = 0` for every `φ ∈ C_c^∞(Q)`.

## Main declarations

* `adjointTransportOp a φ = φ_t + (a φ)_x` — the formal adjoint operator acting on test functions.
* `IsWeakTransportSolution a Q u` — the weak formulation (`u ∈ L¹_loc(Q)` plus the identity above).
* `isWeakTransportSolution_of_classical` — a `C¹` classical solution is a weak solution
  (integration by parts, no boundary terms).
* `piecewiseAcross s uL uR` — the function equal to `uL` on `{x < s t}` and `uR` on `{x ≥ s t}`.
* `IsWeakTransportSolution.deriv_eq_of_jump` — **a discontinuity curve of a piecewise-smooth weak
  solution is a characteristic**: if `piecewiseAcross s uL uR` is a weak solution, the smooth pieces
  solve the equation classically on their sides, and `uL ≠ uR` at `(s t₀, t₀) ∈ Q`, then
  `s'(t₀) = a(s t₀)`.

The proof of the jump condition tests the weak formulation against product test functions
`φ(x,t) = χ(x) ψ(t)`: Fubini reduces the double integral to
`∫ ψ'(t) F(t) dt + ∫ ψ(t) J(t) dt` with
`F(t) = ∫_α^{s t} uL χ + ∫_{s t}^β uR χ` and `J(t) = ∫_α^{s t} uL (aχ)' + ∫_{s t}^β uR (aχ)'`;
`F` is differentiated by the Leibniz rule, `J` is integrated by parts in `x`, the classical equation
kills the interior terms, and what remains is `∫ ψ(t) (a(s t) − s'(t)) χ(s t) [u](t) dt = 0` for
all `ψ`, whence `s' = a(s)` where the jump `[u] = uL − uR` is nonzero.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Transport

/-- Lebesgue measure on `ℝ × ℝ` is a Haar measure (needed to see through the defeq
`volume = volume.prod volume`). -/
instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The formal adjoint of `∂_t + a(x) ∂_x` acting on a test function: `φ ↦ φ_t + (a φ)_x`. -/
noncomputable def adjointTransportOp (a : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ p ((0 : ℝ), (1 : ℝ)) + fderiv ℝ (fun q => a q.1 * φ q) p ((1 : ℝ), (0 : ℝ))

/-- **Weak solution of `u_t + a(x) u_x = 0`** on an open set `Q ⊆ ℝ²`: `u ∈ L¹_loc(Q)` and
`∬_Q u (φ_t + (a φ)_x) = 0` for every smooth `φ` compactly supported in `Q`. -/
def IsWeakTransportSolution (a : ℝ → ℝ) (Q : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrableOn u Q ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      ∫ p in Q, u p * adjointTransportOp a φ p = 0

/-! ## Bookkeeping for `a(x) φ` and the adjoint operator -/

theorem contDiff_coeff_mul {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (fun q : ℝ × ℝ => a q.1 * φ q) :=
  (ha.comp contDiff_fst).mul hφ

theorem hasCompactSupport_coeff_mul (a : ℝ → ℝ) {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun q : ℝ × ℝ => a q.1 * φ q) :=
  hφc.mul_left

theorem tsupport_coeff_mul_subset (a : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    tsupport (fun q : ℝ × ℝ => a q.1 * φ q) ⊆ tsupport φ :=
  tsupport_mul_subset_right

theorem tsupport_adjointTransportOp_subset (a : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    tsupport (adjointTransportOp a φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro p hp
  by_contra hp'
  apply hp
  have h1 := image_eq_zero_of_notMem_tsupport
    (f := fun q => fderiv ℝ φ q ((0 : ℝ), (1 : ℝ)))
    (fun h => hp' (tsupport_dirDeriv_subset φ _ h))
  have h2 := image_eq_zero_of_notMem_tsupport
    (f := fun q => fderiv ℝ (fun q : ℝ × ℝ => a q.1 * φ q) q ((1 : ℝ), (0 : ℝ)))
    (fun h => hp' ((tsupport_dirDeriv_subset _ _).trans (tsupport_coeff_mul_subset a φ) h))
  simp only [adjointTransportOp, h1, h2, add_zero]

theorem hasCompactSupport_adjointTransportOp (a : ℝ → ℝ) {φ : ℝ × ℝ → ℝ}
    (hφc : HasCompactSupport φ) : HasCompactSupport (adjointTransportOp a φ) :=
  hφc.mono' ((subset_tsupport _).trans (tsupport_adjointTransportOp_subset a φ))

theorem continuous_adjointTransportOp {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (adjointTransportOp a φ) :=
  ((contDiff_dirDeriv (n := 0) hφ _).continuous).add
    ((contDiff_dirDeriv (n := 0) (contDiff_coeff_mul ha hφ) _).continuous)

/-! ## Classical solutions are weak solutions -/

/-- A `C¹` classical solution of `u_t + a(x) u_x = 0` on an open set `Q` is a weak solution:
multiply by `φ` and integrate by parts (no boundary terms since `φ ∈ C_c^∞(Q)`). -/
theorem isWeakTransportSolution_of_classical {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u Q)
    (hpde : ∀ p ∈ Q, fderiv ℝ u p ((0 : ℝ), (1 : ℝ)) + a p.1 * fderiv ℝ u p ((1 : ℝ), (0 : ℝ)) = 0) :
    IsWeakTransportSolution a Q u := by
  refine ⟨hu.continuousOn.locallyIntegrableOn hQ.measurableSet, fun φ hφ hφc hφQ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hψ1 : ContDiff ℝ 1 (fun q : ℝ × ℝ => a q.1 * φ q) := contDiff_coeff_mul ha hφ1
  have hψc := hasCompactSupport_coeff_mul a hφc
  have hψQ : tsupport (fun q : ℝ × ℝ => a q.1 * φ q) ⊆ Q :=
    (tsupport_coeff_mul_subset a φ).trans hφQ
  rw [show (∫ p in Q, u p * adjointTransportOp a φ p) = ∫ p, u p * adjointTransportOp a φ p from
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport
        (fun h => hp ((tsupport_adjointTransportOp_subset a φ).trans hφQ h)), mul_zero]]
  have h1 : Integrable (fun p => u p * fderiv ℝ φ p ((0 : ℝ), (1 : ℝ))) :=
    integrable_mul_of_continuousOn_of_tsupport_subset hQ hu.continuousOn
      (contDiff_dirDeriv (n := 0) hφ1 _).continuous (hasCompactSupport_dirDeriv hφc _)
      ((tsupport_dirDeriv_subset φ _).trans hφQ)
  have h2 : Integrable
      (fun p => u p * fderiv ℝ (fun q : ℝ × ℝ => a q.1 * φ q) p ((1 : ℝ), (0 : ℝ))) :=
    integrable_mul_of_continuousOn_of_tsupport_subset hQ hu.continuousOn
      (contDiff_dirDeriv (n := 0) hψ1 _).continuous (hasCompactSupport_dirDeriv hψc _)
      ((tsupport_dirDeriv_subset _ _).trans hψQ)
  simp only [adjointTransportOp, mul_add]
  rw [integral_add h1 h2, integral_mul_dirDeriv_eq_neg hQ hu hφ1 hφc hφQ,
    integral_mul_dirDeriv_eq_neg hQ hu hψ1 hψc hψQ]
  have h3 : Integrable (fun p => fderiv ℝ u p ((0 : ℝ), (1 : ℝ)) * φ p) :=
    integrable_mul_of_continuousOn_of_tsupport_subset hQ
      (continuousOn_dirDeriv_of_isOpen hQ hu _) hφ1.continuous hφc hφQ
  have h4 : Integrable (fun p => fderiv ℝ u p ((1 : ℝ), (0 : ℝ)) * (a p.1 * φ p)) :=
    integrable_mul_of_continuousOn_of_tsupport_subset hQ
      (continuousOn_dirDeriv_of_isOpen hQ hu _) hψ1.continuous hψc hψQ
  rw [← neg_add, ← integral_add h3 h4]
  have hzero : ∀ p, fderiv ℝ u p ((0 : ℝ), (1 : ℝ)) * φ p +
      fderiv ℝ u p ((1 : ℝ), (0 : ℝ)) * (a p.1 * φ p) = 0 := by
    intro p
    by_cases hp : p ∈ Q
    · have := hpde p hp
      linear_combination φ p * this
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hφQ h))]
      ring
  simp [hzero]

/-! ## Piecewise-smooth functions across a curve `x = s(t)` -/

/-- The function equal to `uL` on `{x < s t}` and to `uR` on `{x ≥ s t}`. -/
noncomputable def piecewiseAcross (s : ℝ → ℝ) (uL uR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < s p.2 then uL p else uR p

theorem measurable_piecewiseAcross {s : ℝ → ℝ} (hs : Continuous s) {uL uR : ℝ × ℝ → ℝ}
    (hL : Continuous uL) (hR : Continuous uR) : Measurable (piecewiseAcross s uL uR) := by
  unfold piecewiseAcross
  exact Measurable.ite (measurableSet_lt measurable_fst
    (hs.comp continuous_snd).measurable) hL.measurable hR.measurable

/-- A piecewise-continuous function times a continuous compactly supported function is
integrable on `ℝ²`. -/
theorem integrable_piecewiseAcross_mul {s : ℝ → ℝ} (hs : Continuous s) {uL uR : ℝ × ℝ → ℝ}
    (hL : Continuous uL) (hR : Continuous uR) {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) :
    Integrable (fun p => piecewiseAcross s uL uR p * w p) := by
  -- Bound |piecewiseAcross s uL uR p * w p| ≤ M * |w p| where M bounds |uL|, |uR| on tsupport w
  have hK : IsCompact (tsupport w) := hwc
  have hLK := hK.exists_bound_of_continuousOn hL.continuousOn
  have hRK := hK.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨ML, hML⟩ := hLK
  obtain ⟨MR, hMR⟩ := hRK
  set M := max ML MR with hMdef
  have hbnd : ∀ p, ‖piecewiseAcross s uL uR p * w p‖ ≤ M * ‖w p‖ := by
    intro p
    by_cases hp : p ∈ tsupport w
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold piecewiseAcross
      split_ifs
      · exact (hML p hp).trans (le_max_left _ _)
      · exact (hMR p hp).trans (le_max_right _ _)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  exact ((hw.integrable_of_hasCompactSupport hwc).norm.const_mul M).mono
    ((measurable_piecewiseAcross hs hL hR).mul hw.measurable).aestronglyMeasurable
    (ae_of_all _ fun p => by
      calc ‖piecewiseAcross s uL uR p * w p‖ ≤ M * ‖w p‖ := hbnd p
        _ ≤ ‖M * ‖w p‖‖ := le_abs_self _)

/-- Fubini for a piecewise-continuous function against `w` supported in the strip
`[α, β] × ℝ`: the inner `x`-integral splits at `x = s t` into two interval integrals. -/
theorem integral_piecewiseAcross_mul_eq {s : ℝ → ℝ} (hs : Continuous s) {uL uR : ℝ × ℝ → ℝ}
    (hL : Continuous uL) (hR : Continuous uR) {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {α β : ℝ} (hsupp : ∀ p, w p ≠ 0 → p.1 ∈ Icc α β) :
    ∫ p, piecewiseAcross s uL uR p * w p =
      ∫ t, ((∫ x in α..s t, uL (x, t) * w (x, t)) + ∫ x in s t..β, uR (x, t) * w (x, t)) := by
  have hint := integrable_piecewiseAcross_mul hs hL hR hw hwc
  -- Fubini: convert to iterated integral
  have hprod : Integrable (fun p => piecewiseAcross s uL uR p * w p)
      ((volume : Measure ℝ).prod volume) := by rwa [Measure.volume_eq_prod] at hint
  conv_lhs => rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  rw [integral_prod _ hprod, integral_integral_swap hprod]
  congr 1; ext t
  -- Slice helpers
  have mk_cont (u : ℝ × ℝ → ℝ) (hu : Continuous u) : Continuous (fun x => u (x, t) * w (x, t)) :=
    (hu.comp (continuous_id.prodMk continuous_const)).mul
      (hw.comp (continuous_id.prodMk continuous_const))
  have mk_int (u : ℝ × ℝ → ℝ) (hu : Continuous u) :
      Integrable (fun x => u (x, t) * w (x, t)) (volume : Measure ℝ) :=
    (mk_cont u hu).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact isCompact_Icc fun x hx =>
        hsupp (x, t) (right_ne_zero_of_mul (Function.mem_support.mp hx)))
  have hfint : Integrable (fun x => piecewiseAcross s uL uR (x, t) * w (x, t))
      (volume : Measure ℝ) := by
    have hm : AEStronglyMeasurable (fun x => piecewiseAcross s uL uR (x, t) * w (x, t))
        (volume : Measure ℝ) :=
      Measurable.aestronglyMeasurable
        ((measurable_piecewiseAcross hs hL hR).comp (measurable_id.prodMk measurable_const)
          |>.mul (hw.measurable.comp (measurable_id.prodMk measurable_const)))
    exact ((mk_int uL hL).norm.add (mk_int uR hR).norm).mono hm (ae_of_all _ fun x => by
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      unfold piecewiseAcross; split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _))
  -- Full integral → interval integral [α, β]
  set f := fun x => piecewiseAcross s uL uR (x, t) * w (x, t) with hfdef
  have hvan : ∀ x, x ∉ Icc α β → f x = 0 := fun x hx => by
    simp only [hfdef]; apply mul_eq_zero_of_right
    by_contra hw'; exact hx (hsupp (x, t) hw')
  have hfull : ∫ x, f x = ∫ x in α..β, f x := by
    rcases le_total α β with hab | hab
    · rw [intervalIntegral.integral_of_le hab]; symm
      exact (setIntegral_congr_set Ioc_ae_eq_Icc).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hvan x hx)
    · -- beta <= alpha: support has measure 0, everything is 0
      have hmeas : volume (Icc α β) = 0 := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hab)
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), f x = 0 :=
        ae_iff.mpr (measure_mono_null (fun x (hx : f x ≠ 0) =>
          show x ∈ Icc α β from by by_contra h; exact hx (hvan x h)) hmeas)
      have h_int : ∫ x in α..β, f x = 0 := by
        have : ∀ᵐ x, x ∈ uIoc α β → f x = (0 : ℝ) := hae.mono fun x hx _ => hx
        rw [intervalIntegral.integral_congr_ae this]; exact intervalIntegral.integral_zero
      linarith [integral_eq_zero_of_ae hae]
  -- Split at s t
  have hsplit : ∫ x in α..β, f x =
      (∫ x in α..s t, f x) + ∫ x in s t..β, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ⟨hfint.integrableOn, hfint.integrableOn⟩
      ⟨hfint.integrableOn, hfint.integrableOn⟩).symm
  -- Left piece: pw * w = uL * w a.e. on uIoc alpha (s t)
  have hL_ae : ∫ x in α..s t, f x = ∫ x in α..s t, uL (x, t) * w (x, t) := by
    apply intervalIntegral.integral_congr_ae
    -- Goal: ∀ᵐ x, x ∈ uIoc α (s t) → f x = uL (x,t) * w(x,t)
    -- The bad set {x ∈ uIoc | f x ≠ uL*w} ⊆ {s t} ∪ {α}, measure zero
    refine ae_iff.mpr (measure_mono_null (t := ({s t} : Set ℝ) ∪ ({α} : Set ℝ)) ?_
      (measure_union_null Real.volume_singleton Real.volume_singleton))
    intro x hx
    simp only [mem_compl_iff, mem_setOf_eq, not_forall, Classical.not_imp] at hx
    obtain ⟨hx_mem, hx_ne⟩ := hx
    simp only [hfdef] at hx_ne
    unfold piecewiseAcross at hx_ne
    by_cases hlt : x < s t
    · simp [hlt] at hx_ne
    · push_neg at hlt
      rw [if_neg (not_lt.mpr hlt)] at hx_ne
      by_cases hw0 : w (x, t) = 0
      · simp [hw0] at hx_ne
      · rcases le_total α (s t) with hαs | hsα
        · exact mem_union_left _ (mem_singleton_iff.mpr
            (le_antisymm (max_eq_right hαs ▸ hx_mem.2) hlt))
        · exact mem_union_right _ (mem_singleton_iff.mpr
            (le_antisymm (max_eq_left hsα ▸ hx_mem.2) (hsupp (x, t) hw0).1))
  -- Right piece: pw * w = uR * w a.e. on uIoc (s t) beta
  have hR_pw : ∫ x in s t..β, f x = ∫ x in s t..β, uR (x, t) * w (x, t) := by
    apply intervalIntegral.integral_congr_ae
    -- Goal: ∀ᵐ x, x ∈ uIoc (s t) β → f x = uR(x,t)*w(x,t)
    -- This holds pointwise: on uIoc, either x >= s t (pw = uR) or x < s t (w = 0)
    apply ae_of_all; intro x hx
    simp only [hfdef]; unfold piecewiseAcross
    by_cases hlt : x < s t
    · have hw0 : w (x, t) = 0 := by
        by_contra hw
        rcases le_total (s t) β with hab | hab
        · exact absurd hlt (not_lt.mpr (min_eq_left hab ▸ hx.1).le)
        · linarith [(min_eq_right hab ▸ hx.1 : β < x), (hsupp (x, t) hw).2]
      rw [if_pos hlt, hw0, mul_zero, mul_zero]
    · rw [if_neg hlt]
  rw [hfull, hsplit, hL_ae, hR_pw]

/-- The adjoint operator on a product test function `χ(x) ψ(t)`:
`(χψ)_t + (a χ ψ)_x = χ ψ' + (aχ)' ψ`. -/
theorem adjointTransportOp_prod {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) {χ ψ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ) (x t : ℝ) :
    adjointTransportOp a (fun p => χ p.1 * ψ p.2) (x, t) =
      χ x * deriv ψ t + deriv (fun x => a x * χ x) x * ψ t := by
  unfold adjointTransportOp
  have hχψ_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => χ p.1 * ψ p.2) (x, t) :=
    ((hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd)).differentiable one_ne_zero (x, t)
  have haχψ_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => a q.1 * (χ q.1 * ψ q.2)) (x, t) :=
    ((ha.comp contDiff_fst).mul ((hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd))).differentiable
      one_ne_zero (x, t)
  have h1 : fderiv ℝ (fun p : ℝ × ℝ => χ p.1 * ψ p.2) (x, t) ((0 : ℝ), (1 : ℝ)) =
      χ x * deriv ψ t := by
    have hγ : HasDerivAt (fun s => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hchain := hχψ_diff.hasFDerivAt.comp_hasDerivAt t hγ
    have : ((fun p : ℝ × ℝ => χ p.1 * ψ p.2) ∘ (fun s => (x, s))) = fun s => χ x * ψ s := by
      ext s; simp
    rw [this] at hchain
    exact hchain.unique ((hψ.differentiable one_ne_zero t).hasDerivAt.const_mul (χ x))
  have h2 : fderiv ℝ (fun q : ℝ × ℝ => a q.1 * (χ q.1 * ψ q.2)) (x, t) ((1 : ℝ), (0 : ℝ)) =
      deriv (fun x => a x * χ x) x * ψ t := by
    have hγ : HasDerivAt (fun s => (s, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hchain := haχψ_diff.hasFDerivAt.comp_hasDerivAt x hγ
    have : ((fun q : ℝ × ℝ => a q.1 * (χ q.1 * ψ q.2)) ∘ (fun s => (s, t))) =
        fun s => a s * χ s * ψ t := by ext s; simp [mul_assoc]
    rw [this] at hchain
    have hd : HasDerivAt (fun s => a s * χ s * ψ t)
        (deriv (fun x => a x * χ x) x * ψ t) x := by
      have := ((ha.mul hχ).differentiable one_ne_zero x).hasDerivAt.mul_const (ψ t)
      exact this.congr_deriv (by ring)
    exact hchain.unique hd
  rw [h1, h2]

/-- Integration by parts in `x` on a smooth piece against `(aχ)'`. -/
theorem integral_mul_deriv_coeff_eq {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (α β t : ℝ) :
    ∫ x in α..β, v (x, t) * deriv (fun x => a x * χ x) x =
      v (β, t) * (a β * χ β) - v (α, t) * (a α * χ α) -
        ∫ x in α..β, fderiv ℝ v (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x) := by
  have hg : ContDiff ℝ 1 (fun x => a x * χ x) := ha.mul hχ
  have hf'c : Continuous (fun x => fderiv ℝ v (x, t) ((1 : ℝ), (0 : ℝ))) :=
    ((hv.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hg'c : Continuous (fun x => deriv (fun x => a x * χ x) x) := hg.continuous_deriv le_rfl
  have hfc : Continuous (fun x => v (x, t)) :=
    hv.continuous.comp (continuous_id.prodMk continuous_const)
  have hftc : ∫ y in α..β, (fderiv ℝ v (y, t) (1, 0) * (a y * χ y) +
      v (y, t) * deriv (fun x => a x * χ x) y) =
      v (β, t) * (a β * χ β) - v (α, t) * (a α * χ α) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (Hyperbolic.hasDerivAt_slice_x hv x t).mul
        ((hg.differentiable one_ne_zero x).hasDerivAt))
      (((hf'c.mul hg.continuous).add (hfc.mul hg'c)).intervalIntegrable _ _)
  have hint1 : IntervalIntegrable (fun y => fderiv ℝ v (y, t) (1, 0) * (a y * χ y)) volume α β :=
    (hf'c.mul hg.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y => v (y, t) * deriv (fun x => a x * χ x) y) volume α β :=
    (hfc.mul hg'c).intervalIntegrable _ _
  have hsplit : ∫ y in α..β, (fderiv ℝ v (y, t) (1, 0) * (a y * χ y) +
      v (y, t) * deriv (fun x => a x * χ x) y) =
      (∫ y in α..β, fderiv ℝ v (y, t) (1, 0) * (a y * χ y)) +
        ∫ y in α..β, v (y, t) * deriv (fun x => a x * χ x) y :=
    intervalIntegral.integral_add hint1 hint2
  linarith

/-- Derivative of the "mass" `F(τ) = ∫_α^{s τ} uL χ + ∫_{s τ}^β uR χ` (Leibniz rule). -/
theorem hasDerivAt_piecewise_mass {uL uR : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 uL)
    (hR : ContDiff ℝ 1 uR) {s : ℝ → ℝ} (hs : ContDiff ℝ 1 s) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (α β t : ℝ) :
    HasDerivAt (fun τ => (∫ x in α..s τ, uL (x, τ) * χ x) + ∫ x in s τ..β, uR (x, τ) * χ x)
      ((uL (s t, t) - uR (s t, t)) * χ (s t) * deriv s t +
        (∫ x in α..s t, fderiv ℝ uL (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) +
        ∫ x in s t..β, fderiv ℝ uR (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) t := by
  have hvL : ContDiff ℝ 1 (fun p : ℝ × ℝ => uL p * χ p.1) := hL.mul (hχ.comp contDiff_fst)
  have hvR : ContDiff ℝ 1 (fun p : ℝ × ℝ => uR p * χ p.1) := hR.mul (hχ.comp contDiff_fst)
  have hs' : HasDerivAt s (deriv s t) t := (hs.differentiable one_ne_zero t).hasDerivAt
  have hL_leib := LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hvL
    (hasDerivAt_const t α) hs'
  have hR_leib := LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hvR
    hs' (hasDerivAt_const t β)
  have hfvL : ∀ x, fderiv ℝ (fun p : ℝ × ℝ => uL p * χ p.1) (x, t) (0, 1) =
      fderiv ℝ uL (x, t) (0, 1) * χ x := by
    intro x
    have h1 := LeibnizIntegralRule.hasDerivAt_slice_t hvL x t
    have heq : (fun t' => (fun p : ℝ × ℝ => uL p * χ p.1) (x, t')) =
        fun t' => uL (x, t') * χ x := rfl
    rw [heq] at h1
    exact h1.unique ((LeibnizIntegralRule.hasDerivAt_slice_t hL x t).mul_const _)
  have hfvR : ∀ x, fderiv ℝ (fun p : ℝ × ℝ => uR p * χ p.1) (x, t) (0, 1) =
      fderiv ℝ uR (x, t) (0, 1) * χ x := by
    intro x
    have h1 := LeibnizIntegralRule.hasDerivAt_slice_t hvR x t
    have heq : (fun t' => (fun p : ℝ × ℝ => uR p * χ p.1) (x, t')) =
        fun t' => uR (x, t') * χ x := rfl
    rw [heq] at h1
    exact h1.unique ((LeibnizIntegralRule.hasDerivAt_slice_t hR x t).mul_const _)
  refine (hL_leib.add hR_leib).congr_deriv ?_
  simp only [mul_zero, sub_zero, zero_sub]
  rw [intervalIntegral.integral_congr (fun x _ => hfvL x),
      intervalIntegral.integral_congr (fun x _ => hfvR x)]
  ring

private theorem eq_zero_of_continuous_of_zero_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hzero : ∀ x ∈ Ioo a b, f x = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  have hset : closure (Ioo a b) ⊆ f ⁻¹' {0} :=
    closure_minimal (fun y hy => by simp [hzero y hy]) (isClosed_singleton.preimage hf)
  rw [closure_Ioo hab.ne] at hset
  exact mem_singleton_iff.mp (hset hx)

/-- The key identity behind the jump condition. If the segment `[α, β] × {t}` lies in `Q`,
`s t ∈ (α, β)`, the pieces solve the equation classically on their sides, and `χ(α) = χ(β) = 0`,
then `J(t) − F'(t) = (a(s t) − s'(t)) χ(s t) (uL − uR)(s t, t)`, where
`J(t) = ∫_α^{s t} uL (aχ)' + ∫_{s t}^β uR (aχ)'` and `F'` is the derivative computed in
`hasDerivAt_piecewise_mass`. -/
theorem flux_sub_deriv_mass_eq {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) {Q : Set (ℝ × ℝ)}
    {uL uR : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR) {s : ℝ → ℝ}
    (hpdeL : ∀ p ∈ Q, p.1 < s p.2 →
      fderiv ℝ uL p ((0 : ℝ), (1 : ℝ)) + a p.1 * fderiv ℝ uL p ((1 : ℝ), (0 : ℝ)) = 0)
    (hpdeR : ∀ p ∈ Q, s p.2 < p.1 →
      fderiv ℝ uR p ((0 : ℝ), (1 : ℝ)) + a p.1 * fderiv ℝ uR p ((1 : ℝ), (0 : ℝ)) = 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {α β t : ℝ} (hχα : χ α = 0) (hχβ : χ β = 0)
    (hseg : ∀ x ∈ Icc α β, (x, t) ∈ Q) (hin : α < s t ∧ s t < β) :
    ((∫ x in α..s t, uL (x, t) * deriv (fun x => a x * χ x) x) +
        ∫ x in s t..β, uR (x, t) * deriv (fun x => a x * χ x) x) -
      ((uL (s t, t) - uR (s t, t)) * χ (s t) * deriv s t +
        (∫ x in α..s t, fderiv ℝ uL (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) +
        ∫ x in s t..β, fderiv ℝ uR (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) =
      (a (s t) - deriv s t) * χ (s t) * (uL (s t, t) - uR (s t, t)) := by
  rw [integral_mul_deriv_coeff_eq ha hχ hL α (s t) t,
      integral_mul_deriv_coeff_eq ha hχ hR (s t) β t]
  simp only [hχα, hχβ, mul_zero]
  have mk_cont (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (fun x =>
      fderiv ℝ u (x, t) ((0 : ℝ), (1 : ℝ)) * χ x +
      fderiv ℝ u (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x)) :=
    (((hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const |>.mul hχ.continuous).add
    (((hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const |>.mul (ha.continuous.mul hχ.continuous))
  have hzeroL : ∀ x ∈ Icc α (s t),
      fderiv ℝ uL (x, t) ((0 : ℝ), (1 : ℝ)) * χ x +
      fderiv ℝ uL (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x) = 0 :=
    eq_zero_of_continuous_of_zero_on_Ioo (mk_cont uL hL) hin.1 fun x ⟨hα, hxs⟩ => by
      have := hpdeL (x, t) (hseg x ⟨hα.le, hxs.le.trans hin.2.le⟩) hxs
      linear_combination χ x * this
  have hzeroR : ∀ x ∈ Icc (s t) β,
      fderiv ℝ uR (x, t) ((0 : ℝ), (1 : ℝ)) * χ x +
      fderiv ℝ uR (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x) = 0 :=
    eq_zero_of_continuous_of_zero_on_Ioo (mk_cont uR hR) hin.2 fun x ⟨hsx, hβ⟩ => by
      have := hpdeR (x, t) (hseg x ⟨hin.1.le.trans hsx.le, hβ.le⟩) hsx
      linear_combination χ x * this
  have hfc (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (fun x =>
      fderiv ℝ u (x, t)) :=
    (hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have intL_eq : ∫ x in α..s t, fderiv ℝ uL (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x) =
      -(∫ x in α..s t, fderiv ℝ uL (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) := by
    have hiL1 : IntervalIntegrable (fun x => fderiv ℝ uL (x, t) ((0:ℝ), (1:ℝ)) * χ x)
        volume α (s t) :=
      ((hfc uL hL).clm_apply continuous_const |>.mul hχ.continuous).intervalIntegrable _ _
    have hiL2 : IntervalIntegrable (fun x => fderiv ℝ uL (x, t) ((1:ℝ), (0:ℝ)) * (a x * χ x))
        volume α (s t) :=
      ((hfc uL hL).clm_apply continuous_const |>.mul
        (ha.continuous.mul hχ.continuous)).intervalIntegrable _ _
    have h0 : (∫ x in α..s t, fderiv ℝ uL (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) +
        (∫ x in α..s t, fderiv ℝ uL (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x)) = 0 := by
      rw [← intervalIntegral.integral_add hiL1 hiL2,
          intervalIntegral.integral_congr fun x hx =>
            hzeroL x (uIcc_of_le hin.1.le ▸ hx),
          intervalIntegral.integral_zero]
    linarith
  have intR_eq : ∫ x in s t..β, fderiv ℝ uR (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x) =
      -(∫ x in s t..β, fderiv ℝ uR (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) := by
    have hiR1 : IntervalIntegrable (fun x => fderiv ℝ uR (x, t) ((0:ℝ), (1:ℝ)) * χ x)
        volume (s t) β :=
      ((hfc uR hR).clm_apply continuous_const |>.mul hχ.continuous).intervalIntegrable _ _
    have hiR2 : IntervalIntegrable (fun x => fderiv ℝ uR (x, t) ((1:ℝ), (0:ℝ)) * (a x * χ x))
        volume (s t) β :=
      ((hfc uR hR).clm_apply continuous_const |>.mul
        (ha.continuous.mul hχ.continuous)).intervalIntegrable _ _
    have h0 : (∫ x in s t..β, fderiv ℝ uR (x, t) ((0 : ℝ), (1 : ℝ)) * χ x) +
        (∫ x in s t..β, fderiv ℝ uR (x, t) ((1 : ℝ), (0 : ℝ)) * (a x * χ x)) = 0 := by
      rw [← intervalIntegral.integral_add hiR1 hiR2,
          intervalIntegral.integral_congr fun x hx =>
            hzeroR x (uIcc_of_le hin.2.le ▸ hx),
          intervalIntegral.integral_zero]
    linarith
  rw [intL_eq, intR_eq]; ring

/-- **A discontinuity curve of a piecewise-smooth weak solution is a characteristic.**
Let `uL, uR ∈ C¹(ℝ²)` solve `u_t + a(x) u_x = 0` classically on their sides of the `C¹` curve
`x = s(t)` inside the open set `Q`, and suppose the glued function `piecewiseAcross s uL uR` is a
weak solution on `Q`. At every point `(s t₀, t₀) ∈ Q` where the jump `uL − uR` is nonzero,
`s'(t₀) = a(s t₀)`, i.e. the curve satisfies the characteristic equation `dx/dt = a(x)`. -/
theorem IsWeakTransportSolution.deriv_eq_of_jump {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) {uL uR : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 uL)
    (hR : ContDiff ℝ 1 uR) {s : ℝ → ℝ} (hs : ContDiff ℝ 1 s)
    (hpdeL : ∀ p ∈ Q, p.1 < s p.2 →
      fderiv ℝ uL p ((0 : ℝ), (1 : ℝ)) + a p.1 * fderiv ℝ uL p ((1 : ℝ), (0 : ℝ)) = 0)
    (hpdeR : ∀ p ∈ Q, s p.2 < p.1 →
      fderiv ℝ uR p ((0 : ℝ), (1 : ℝ)) + a p.1 * fderiv ℝ uR p ((1 : ℝ), (0 : ℝ)) = 0)
    (hweak : IsWeakTransportSolution a Q (piecewiseAcross s uL uR))
    {t₀ : ℝ} (h₀ : (s t₀, t₀) ∈ Q) (hjump : uL (s t₀, t₀) ≠ uR (s t₀, t₀)) :
    deriv s t₀ = a (s t₀) := by
  obtain ⟨_, hweak_test⟩ := hweak
  -- Suffices: (a(s t₀) - s'(t₀)) * (uL(s t₀,t₀) - uR(s t₀,t₀)) = 0
  suffices hsuff : (a (s t₀) - deriv s t₀) * (uL (s t₀, t₀) - uR (s t₀, t₀)) = 0 by
    rcases mul_eq_zero.mp hsuff with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) hjump
  -- Step 1: Find ε > 0 with Metric.ball (s t₀, t₀) ε ⊆ Q
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hQ _ h₀
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  -- Step 2: By continuity of s, find δ with s(t) near s(t₀) for t near t₀
  obtain ⟨δ₁, hδ₁, hδ₁_s⟩ := Metric.continuousAt_iff.mp hs.continuous.continuousAt (ε/3) hε3
  set δ := min δ₁ (ε / 3)
  have hδ : 0 < δ := lt_min hδ₁ hε3
  set α := s t₀ - ε / 3; set β := s t₀ + ε / 3
  have hαβ : α < β := by simp [α, β]; linarith
  -- Key properties of the box
  have hin : ∀ t, dist t t₀ < δ → α < s t ∧ s t < β := by
    intro t ht
    have : dist (s t) (s t₀) < ε / 3 := hδ₁_s (lt_of_lt_of_le ht (min_le_left _ _))
    rw [Real.dist_eq] at this; constructor <;> simp_all [α, β] <;> linarith [abs_lt.mp this]
  have hseg : ∀ t, dist t t₀ < δ → ∀ x ∈ Icc α β, (x, t) ∈ Q := by
    intro t ht x hx; apply hball; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; constructor
    · rw [Real.dist_eq]; simp only [α, β] at hx; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    · exact lt_of_lt_of_le (lt_of_lt_of_le ht (min_le_right _ _)) (by linarith)
  -- Step 3: The function G(t) = (a(st) - s'(t)) * (uL - uR)(st,t) is continuous
  set G : ℝ → ℝ := fun t => (a (s t) - deriv s t) * (uL (s t, t) - uR (s t, t))
  have hGcont : Continuous G := by
    exact (((ha.continuous.comp hs.continuous).sub (hs.continuous_deriv le_rfl)).mul
      ((hL.continuous.comp (hs.continuous.prodMk continuous_id)).sub
        (hR.continuous.comp (hs.continuous.prodMk continuous_id))))
  -- Step 4: Construct a smooth bump χ supported in (α, β) with χ(s t₀) = 1
  set bmp : ContDiffBump (s t₀ : ℝ) := ⟨ε / 6, ε / 4, by linarith, by linarith⟩
  have hbmpRout : bmp.rOut = ε / 4 := rfl
  have hbmp1 : ContDiff ℝ 1 (bmp : ℝ → ℝ) := bmp.contDiff
  have hbmpα : (bmp : ℝ → ℝ) α = 0 :=
    bmp.zero_of_le_dist (show bmp.rOut ≤ dist α (s t₀) by
      show ε / 4 ≤ dist α (s t₀); rw [Real.dist_eq]; simp only [α]
      rw [show |s t₀ - ε / 3 - s t₀| = ε / 3 from by
        rw [show s t₀ - ε / 3 - s t₀ = -(ε / 3) from by ring]; rw [abs_neg, abs_of_pos hε3]]
      linarith)
  have hbmpβ : (bmp : ℝ → ℝ) β = 0 :=
    bmp.zero_of_le_dist (show bmp.rOut ≤ dist β (s t₀) by
      show ε / 4 ≤ dist β (s t₀); rw [Real.dist_eq]; simp only [β]
      rw [show |s t₀ + ε / 3 - s t₀| = ε / 3 from by
        rw [show s t₀ + ε / 3 - s t₀ = ε / 3 from by ring]; rw [abs_of_pos hε3]]
      linarith)
  have hbmp_st₀ : (bmp : ℝ → ℝ) (s t₀) = 1 :=
    bmp.one_of_mem_closedBall (Metric.mem_closedBall_self bmp.rIn_pos.le)
  have hbmp_in : ∀ x, (bmp : ℝ → ℝ) x ≠ 0 → x ∈ Icc α β := by
    intro x hx
    have : x ∈ Metric.closedBall (s t₀) (ε / 4) := bmp.tsupport_eq ▸ subset_tsupport _ hx
    rw [Metric.mem_closedBall, Real.dist_eq] at this
    have := abs_le.mp this
    exact ⟨by simp only [α]; linarith [this.1], by simp only [β]; linarith [this.2]⟩
  -- Step 5: Define H(t) = (a(st) - s'(t)) * χ(st) * (uL - uR)(st, t)
  set H : ℝ → ℝ := fun t =>
    (a (s t) - deriv s t) * (bmp : ℝ → ℝ) (s t) * (uL (s t, t) - uR (s t, t))
  have hHcont : Continuous H :=
    ((ha.continuous.comp hs.continuous).sub (hs.continuous_deriv le_rfl)).mul
      (bmp.continuous.comp hs.continuous) |>.mul
      ((hL.continuous.comp (hs.continuous.prodMk continuous_id)).sub
        (hR.continuous.comp (hs.continuous.prodMk continuous_id)))
  -- Step 6: Apply the open-set fundamental lemma on ball(t₀, δ) to show H = 0 a.e.
  have hHae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Metric.ball t₀ δ → H t = 0 := by
    apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact hHcont.continuousOn.locallyIntegrableOn Metric.isOpen_ball.measurableSet
    -- For each smooth ψ with tsupport ψ ⊆ ball(t₀, δ): ∫ ψ • H = 0
    intro ψ hψ hψc hψQ
    -- Product test function φ(x,t) = bmp(x) * ψ(t)
    set φ : ℝ × ℝ → ℝ := fun p => (bmp : ℝ → ℝ) p.1 * ψ p.2
    have hφtop : ContDiff ℝ ∞ φ := (bmp.contDiff.comp contDiff_fst).mul (hψ.comp contDiff_snd)
    have hφ1 : ContDiff ℝ 1 φ := hφtop.of_le (by exact_mod_cast le_top)
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    -- tsupport φ ⊆ tsupport bmp ×ˢ tsupport ψ
    have hφ_ts : tsupport φ ⊆ tsupport (bmp : ℝ → ℝ) ×ˢ tsupport ψ := by
      apply closure_minimal _ (bmp.hasCompactSupport.prod hψc).isClosed
      intro ⟨x, t⟩ hp
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hp)),
             subset_tsupport _ (right_ne_zero_of_mul (Function.mem_support.mp hp))⟩
    have hφc : HasCompactSupport φ :=
      (bmp.hasCompactSupport.prod hψc).of_isClosed_subset (isClosed_tsupport _) hφ_ts
    have hφQ : tsupport φ ⊆ Q := by
      intro ⟨x, t⟩ hp; obtain ⟨hx, ht⟩ := hφ_ts hp
      have hx_in : x ∈ Icc α β := by
        have := bmp.tsupport_eq ▸ hx; rw [Metric.mem_closedBall, Real.dist_eq] at this
        have := abs_le.mp (this.trans (le_of_eq hbmpRout))
        exact ⟨by simp only [α]; linarith [this.1], by simp only [β]; linarith [this.2]⟩
      exact hseg t (Metric.mem_ball.mpr (Metric.mem_ball.mp (hψQ ht))) x hx_in
    -- Weak formulation gives ∫ pw * adjoint φ = 0
    have h_weak := hweak_test φ hφtop hφc hφQ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport
        (fun h => hp ((tsupport_adjointTransportOp_subset a φ).trans hφQ h)), mul_zero])] at h_weak
    -- Fubini: rewrite as iterated integral
    have hw_supp : ∀ p, adjointTransportOp a φ p ≠ 0 → p.1 ∈ Icc α β := by
      intro p hp
      obtain ⟨hx, _⟩ := hφ_ts ((tsupport_adjointTransportOp_subset a φ) (subset_tsupport _ hp))
      have := bmp.tsupport_eq ▸ hx; rw [Metric.mem_closedBall, Real.dist_eq] at this
      have := abs_le.mp this
      exact ⟨by simp only [α]; linarith [this.1], by simp only [β]; linarith [this.2]⟩
    rw [integral_piecewiseAcross_mul_eq hs.continuous hL.continuous hR.continuous
      (continuous_adjointTransportOp ha hφ1) (hasCompactSupport_adjointTransportOp a hφc)
      hw_supp] at h_weak
    -- Define mass F and flux J functions
    set F : ℝ → ℝ := fun τ =>
      (∫ x in α..s τ, uL (x, τ) * (bmp : ℝ → ℝ) x) +
      ∫ x in s τ..β, uR (x, τ) * (bmp : ℝ → ℝ) x
    set J : ℝ → ℝ := fun τ =>
      (∫ x in α..s τ, uL (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x) +
      ∫ x in s τ..β, uR (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x
    set F' : ℝ → ℝ := fun τ =>
      (uL (s τ, τ) - uR (s τ, τ)) * (bmp : ℝ → ℝ) (s τ) * deriv s τ +
        (∫ x in α..s τ, fderiv ℝ uL (x, τ) ((0 : ℝ), (1 : ℝ)) * (bmp : ℝ → ℝ) x) +
        ∫ x in s τ..β, fderiv ℝ uR (x, τ) ((0 : ℝ), (1 : ℝ)) * (bmp : ℝ → ℝ) x
    have hF_deriv : ∀ τ, HasDerivAt F (F' τ) τ :=
      fun τ => hasDerivAt_piecewise_mass hL hR hs hbmp1 α β τ
    -- Rewrite inner integrals: ∫ uL * w + ∫ uR * w = ψ' F + ψ J
    have hinner_eq : ∀ τ,
        (∫ x in α..s τ, uL (x, τ) * adjointTransportOp a φ (x, τ)) +
        (∫ x in s τ..β, uR (x, τ) * adjointTransportOp a φ (x, τ)) =
        deriv ψ τ * F τ + ψ τ * J τ := by
      intro τ
      have hadj : ∀ x, adjointTransportOp a φ (x, τ) =
          (bmp : ℝ → ℝ) x * deriv ψ τ + deriv (fun x => a x * (bmp : ℝ → ℝ) x) x * ψ τ :=
        fun x => adjointTransportOp_prod ha hbmp1 hψ1 x τ
      have hLb : Continuous (fun x => uL (x, τ) * (bmp : ℝ → ℝ) x) :=
        (hL.continuous.comp (continuous_id.prodMk continuous_const)).mul bmp.continuous
      have hRb : Continuous (fun x => uR (x, τ) * (bmp : ℝ → ℝ) x) :=
        (hR.continuous.comp (continuous_id.prodMk continuous_const)).mul bmp.continuous
      have hab' : Continuous (fun x => deriv (fun x => a x * (bmp : ℝ → ℝ) x) x) :=
        (ha.mul hbmp1).continuous_deriv le_rfl
      have hLab : Continuous (fun x => uL (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x) :=
        (hL.continuous.comp (continuous_id.prodMk continuous_const)).mul hab'
      have hRab : Continuous (fun x => uR (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x) :=
        (hR.continuous.comp (continuous_id.prodMk continuous_const)).mul hab'
      have hL_eq : ∫ x in α..s τ, uL (x, τ) * adjointTransportOp a φ (x, τ) =
          deriv ψ τ * (∫ x in α..s τ, uL (x, τ) * (bmp : ℝ → ℝ) x) +
          ψ τ * (∫ x in α..s τ, uL (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x) := by
        rw [show (∫ x in α..s τ, uL (x, τ) * adjointTransportOp a φ (x, τ)) =
          ∫ x in α..s τ, (uL (x, τ) * (bmp : ℝ → ℝ) x * deriv ψ τ +
            uL (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x * ψ τ) from
          intervalIntegral.integral_congr (fun x _ => by rw [hadj]; ring),
          intervalIntegral.integral_add
            ((hLb.mul_const (deriv ψ τ)).intervalIntegrable _ _)
            ((hLab.mul_const (ψ τ)).intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]; ring
      have hR_eq : ∫ x in s τ..β, uR (x, τ) * adjointTransportOp a φ (x, τ) =
          deriv ψ τ * (∫ x in s τ..β, uR (x, τ) * (bmp : ℝ → ℝ) x) +
          ψ τ * (∫ x in s τ..β, uR (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x) := by
        rw [show (∫ x in s τ..β, uR (x, τ) * adjointTransportOp a φ (x, τ)) =
          ∫ x in s τ..β, (uR (x, τ) * (bmp : ℝ → ℝ) x * deriv ψ τ +
            uR (x, τ) * deriv (fun x => a x * (bmp : ℝ → ℝ) x) x * ψ τ) from
          intervalIntegral.integral_congr (fun x _ => by rw [hadj]; ring),
          intervalIntegral.integral_add
            ((hRb.mul_const (deriv ψ τ)).intervalIntegrable _ _)
            ((hRab.mul_const (ψ τ)).intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]; ring
      rw [hL_eq, hR_eq]; ring
    simp_rw [hinner_eq] at h_weak
    -- h_weak : ∫ t, (deriv ψ t * F t + ψ t * J t) = 0
    -- Setup: interval [γ, δ'] containing support of ψ
    set γ := t₀ - δ - 1; set δ' := t₀ + δ + 1
    have hγδ : γ < δ' := by simp only [γ, δ']; linarith
    have hψγ : ψ γ = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
      have hm := hψQ h; rw [Metric.mem_ball, Real.dist_eq] at hm; simp only [γ] at hm
      linarith [(abs_lt.mp hm).1])
    have hψδ : ψ δ' = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
      have hm := hψQ h; rw [Metric.mem_ball, Real.dist_eq] at hm; simp only [δ'] at hm
      linarith [(abs_lt.mp hm).2])
    have hψ_van : ∀ t, t ∉ tsupport ψ → ψ t = 0 :=
      fun t ht => image_eq_zero_of_notMem_tsupport (fun h => absurd h ht)
    have hψ'_van : ∀ t, t ∉ tsupport ψ → deriv ψ t = 0 := by
      intro t ht
      have : ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds ht] with x hx
        exact image_eq_zero_of_notMem_tsupport (fun h => hx h)
      rw [this.deriv_eq, deriv_const]
    have h_supp_in : tsupport ψ ⊆ Icc γ δ' := by
      intro t ht; have := hψQ ht; rw [Metric.mem_ball, Real.dist_eq] at this
      have := abs_lt.mp this
      exact ⟨by simp only [γ]; linarith [this.1], by simp only [δ']; linarith [this.2]⟩
    -- F' is continuous using continuous_parametric_intervalIntegral_of_continuous
    have hFdiff : Differentiable ℝ F := fun τ => (hF_deriv τ).differentiableAt
    have hfderiv_uL_bmp_cont : Continuous (fun p : ℝ × ℝ =>
        fderiv ℝ uL (p.2, p.1) ((0 : ℝ), (1 : ℝ)) * (bmp : ℝ → ℝ) p.2) :=
      ((hL.continuous_fderiv one_ne_zero).comp continuous_swap |>.clm_apply
        continuous_const).mul (bmp.continuous.comp continuous_snd)
    have hfderiv_uR_bmp_cont : Continuous (fun p : ℝ × ℝ =>
        fderiv ℝ uR (p.2, p.1) ((0 : ℝ), (1 : ℝ)) * (bmp : ℝ → ℝ) p.2) :=
      ((hR.continuous_fderiv one_ne_zero).comp continuous_swap |>.clm_apply
        continuous_const).mul (bmp.continuous.comp continuous_snd)
    have hF'cont : Continuous F' := by
      have hterm1 := ((hL.continuous.comp (hs.continuous.prodMk continuous_id)).sub
        (hR.continuous.comp (hs.continuous.prodMk continuous_id))).mul
        (bmp.continuous.comp hs.continuous) |>.mul (hs.continuous_deriv le_rfl)
      have hterm2 : Continuous (fun τ =>
          ∫ x in α..s τ, fderiv ℝ uL (x, τ) ((0 : ℝ), (1 : ℝ)) * (bmp : ℝ → ℝ) x) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          hfderiv_uL_bmp_cont hs.continuous
      have hterm3 : Continuous (fun τ =>
          ∫ x in s τ..β, fderiv ℝ uR (x, τ) ((0 : ℝ), (1 : ℝ)) * (bmp : ℝ → ℝ) x) := by
        have : (fun τ => ∫ x in s τ..β, fderiv ℝ uR (x, τ) (0, 1) * (bmp : ℝ → ℝ) x) =
            fun τ => -(∫ x in β..s τ, fderiv ℝ uR (x, τ) (0, 1) * (bmp : ℝ → ℝ) x) :=
          funext fun τ => intervalIntegral.integral_symm _ _
        rw [this]
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          hfderiv_uR_bmp_cont hs.continuous).neg
      exact hterm1.add hterm2 |>.add hterm3
    -- FTC: ∫_γ^δ' (ψ' F + ψ F') = ψ(δ') F(δ') - ψ(γ) F(γ) = 0
    have h_ibp_cont : Continuous (fun t => deriv ψ t * F t + ψ t * F' t) :=
      (hψ1.continuous_deriv le_rfl |>.mul hFdiff.continuous).add (hψ1.continuous.mul hF'cont)
    have h_ftc : ∫ t in γ..δ', (deriv ψ t * F t + ψ t * F' t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hψ1.differentiable one_ne_zero t).hasDerivAt.mul (hF_deriv t))
        (h_ibp_cont.intervalIntegrable _ _)]
      simp only [Pi.mul_apply, hψγ, hψδ, zero_mul, sub_self]
    -- Convert FTC result to full integral: ∫_ℝ (ψ' F + ψ F') = 0
    have h_ibp : ∫ t, (deriv ψ t * F t + ψ t * F' t) = 0 := by
      rw [(setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc γ δ') (fun t ht => by
        have h_not_ts : t ∉ tsupport ψ := fun h => ht (h_supp_in h)
        rw [hψ'_van t h_not_ts, hψ_van t h_not_ts]; ring)).symm,
        (setIntegral_congr_set Ioc_ae_eq_Icc).symm,
        (intervalIntegral.integral_of_le hγδ.le).symm]
      exact h_ftc
    -- Key identity: ψ' F + ψ J = (ψ' F + ψ F') + ψ H (using the flux identity)
    have h_split : ∀ t, deriv ψ t * F t + ψ t * J t =
        (deriv ψ t * F t + ψ t * F' t) + ψ t * H t := by
      intro t
      by_cases ht : dist t t₀ < δ
      · -- flux_sub_deriv_mass_eq gives J t - F' t = H t
        have hflux := flux_sub_deriv_mass_eq ha hL hR hpdeL hpdeR hbmp1 hbmpα hbmpβ
          (hseg t ht) (hin t ht)
        linear_combination ψ t * hflux
      · have h_not_ts : t ∉ tsupport ψ := fun h => ht (Metric.mem_ball.mp (hψQ h))
        rw [hψ'_van t h_not_ts, hψ_van t h_not_ts]; ring
    simp_rw [h_split] at h_weak
    -- h_weak : ∫ t, ((ψ' F + ψ F') + ψ H) = 0
    -- Split and use h_ibp to conclude ∫ ψ H = 0
    have hsup_ibp : Function.support (fun t => deriv ψ t * F t + ψ t * F' t) ⊆ Icc γ δ' := by
      intro t ht; by_contra h_not
      exact Function.mem_support.mp ht (by
        have h_not_ts : t ∉ tsupport ψ := fun h => h_not (h_supp_in h)
        rw [hψ'_van t h_not_ts, hψ_van t h_not_ts]; ring)
    have hint_ibp : Integrable (fun t => deriv ψ t * F t + ψ t * F' t) :=
      h_ibp_cont.integrable_of_hasCompactSupport
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsup_ibp isClosed_Icc))
    have hsup_ψH : Function.support (fun t => ψ t * H t) ⊆ Icc γ δ' := by
      intro t ht; by_contra h_not
      exact Function.mem_support.mp ht (by
        have h_not_ts : t ∉ tsupport ψ := fun h => h_not (h_supp_in h)
        rw [hψ_van t h_not_ts, zero_mul])
    have hint_ψH : Integrable (fun t => ψ t * H t) :=
      (hψ.continuous.mul hHcont).integrable_of_hasCompactSupport
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsup_ψH isClosed_Icc))
    rw [integral_add hint_ibp hint_ψH, h_ibp, zero_add] at h_weak
    -- h_weak : ∫ ψ * H = 0; convert to smul form
    rw [show (∫ t, ψ t • H t) = ∫ t, ψ t * H t from
      integral_congr_ae (ae_of_all _ fun t => smul_eq_mul _ _)]
    exact h_weak
  -- Step 7: H = 0 a.e. on ball(t₀, δ) + H continuous → H(t₀) = 0
  -- The set {t ∈ ball | H t ≠ 0} is open with measure 0, hence empty
  have hH_t₀ : H t₀ = 0 := by
    by_contra h_ne
    have hS_open : IsOpen (Metric.ball t₀ δ ∩ H ⁻¹' {(0 : ℝ)}ᶜ) :=
      Metric.isOpen_ball.inter (isOpen_compl_singleton.preimage hHcont)
    have h_pos : 0 < volume (Metric.ball t₀ δ ∩ H ⁻¹' {(0 : ℝ)}ᶜ) :=
      hS_open.measure_pos volume ⟨t₀, Metric.mem_ball_self hδ, h_ne⟩
    have h_zero : volume (Metric.ball t₀ δ ∩ H ⁻¹' {(0 : ℝ)}ᶜ) = 0 := by
      have h_eq : Metric.ball t₀ δ ∩ H ⁻¹' {(0 : ℝ)}ᶜ =
          {t | ¬(t ∈ Metric.ball t₀ δ → H t = 0)} := by
        ext t; simp [mem_preimage, mem_compl_iff, mem_singleton_iff, Classical.not_imp]
      rw [h_eq]; exact ae_iff.mp hHae
    exact absurd h_zero h_pos.ne'
  -- Step 8: H(t₀) = G(t₀) * bmp(s t₀) = G(t₀) * 1, so G(t₀) = 0
  simp only [H, hbmp_st₀, mul_one] at hH_t₀
  exact hH_t₀

end Transport

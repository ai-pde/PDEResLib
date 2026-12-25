import PDE.Equations.Hyperbolic.RankineHugoniot
import PDE.Background.CalculusMeasureTheory.LeibnizIntegralRule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Strong and weak solutions of `g(u)_t + f(u)_x = 0`

For the general scalar conservation law `[g(u)]_t + [f(u)]_x = 0` on `ℝ × (0,∞)` with initial data
`u(x,0) = φ(x)` (coordinates `p = (x, t)`, `∂_x = fderiv ℝ · p (1,0)`, `∂_t = fderiv ℝ · p (0,1)`):

* a **strong solution** (`IsStrongSolution g f φ u`) is `u ∈ C¹` up to `t = 0` (realised as a `C¹`
  function on `ℝ²`) satisfying the equation at every point with `t > 0` and the initial condition;
* the **weak formulation** (`WeakIdentity g f φ u`) is
  `∬_{t>0} (g(u) η_t + f(u) η_x) dx dt + ∫ g(φ(x)) η(x,0) dx = 0` for every test function
  `η ∈ C_c^∞(ℝ × [0,∞))` (realised as the restriction of an `η ∈ C_c^∞(ℝ²)`), and a **weak
  solution** (`IsWeakSolution g f φ u`) is a locally bounded measurable `u` on `{t > 0}` satisfying
  it (the compositions `g(u)`, `f(u)` are then locally integrable for continuous `g`, `f`).

The main theorem `IsStrongSolution.isWeakSolution` — **every strong solution is a weak solution** —
is integration by parts: Fubini on the half-plane `{t > 0} = ℝ × (0,∞)`, the fundamental theorem of
calculus in `t` on `(0,∞)` (producing the boundary term `−∫ g(u(x,0)) η(x,0) dx`), integration by
parts in `x` on `ℝ` (no boundary term since `η` has compact support), and the pointwise equation
to kill the interior term.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Hyperbolic.GeneralConservationLaw

/-- The open half-plane `{t > 0}`. -/
def halfPlane : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem halfPlane_eq : halfPlane = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext p; simp [halfPlane]

theorem measurableSet_halfPlane : MeasurableSet halfPlane :=
  measurableSet_lt measurable_const measurable_snd

/-- **Strong solution** of `g(u)_t + f(u)_x = 0`, `u(·,0) = φ`: `u ∈ C¹` (up to `t = 0`), the
equation at every point with `t > 0`, and the initial condition. -/
structure IsStrongSolution (g f φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 u
  pde : ∀ p : ℝ × ℝ, 0 < p.2 → fderiv ℝ (g ∘ u) p (0, 1) + fderiv ℝ (f ∘ u) p (1, 0) = 0
  init : ∀ x, u (x, 0) = φ x

/-- **The weak formulation**: for every `η ∈ C_c^∞(ℝ × [0,∞))`,
`∬_{t>0} (g(u) η_t + f(u) η_x) + ∫ g(φ) η(·,0) = 0`. -/
def WeakIdentity (g f φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ η : ℝ × ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    (∫ p in halfPlane, (g (u p) * fderiv ℝ η p (0, 1) + f (u p) * fderiv ℝ η p (1, 0))) +
      ∫ x, g (φ x) * η (x, 0) = 0

/-- **Weak solution** with initial data `φ`: a locally bounded measurable function on `{t > 0}`
satisfying the weak formulation. -/
structure IsWeakSolution (g f φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  measurable : AEStronglyMeasurable u (volume.restrict halfPlane)
  locallyBounded : ∀ K : Set (ℝ × ℝ), IsCompact K → ∃ C, ∀ p ∈ K, 0 < p.2 → |u p| ≤ C
  weak : WeakIdentity g f φ u

/-! ### Compactly supported functions on `ℝ²` -/

/-- A compactly supported function on `ℝ²` vanishes where either coordinate exceeds some `r ≥ 0`. -/
theorem exists_radius {ψ : ℝ × ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ p : ℝ × ℝ, (r < |p.1| ∨ r < |p.2|) → ψ p = 0 := by
  obtain ⟨r, hr⟩ := hψ.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun p hp => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h1 := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  rcases hp with hp | hp
  · have h2 := norm_fst_le p
    rw [Real.norm_eq_abs] at h2
    have := le_max_left r 0
    linarith
  · have h2 := norm_snd_le p
    rw [Real.norm_eq_abs] at h2
    have := le_max_left r 0
    linarith

/-- The horizontal slice `x ↦ ψ(x,t)` of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_slice_x {ψ : ℝ × ℝ → ℝ} (hψ : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport fun x => ψ (x, t) := by
  obtain ⟨r, hr0, hr⟩ := exists_radius hψ
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r))
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxr
  apply hx
  apply hr (x, t)
  left
  simp only [mem_Icc, not_and_or, not_le] at hxr
  rcases hxr with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact h

/-- The vertical slice `t ↦ ψ(x,t)` of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_slice_t {ψ : ℝ × ℝ → ℝ} (hψ : HasCompactSupport ψ) (x : ℝ) :
    HasCompactSupport fun t => ψ (x, t) := by
  obtain ⟨r, hr0, hr⟩ := exists_radius hψ
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r))
  intro t ht
  rw [Function.mem_support] at ht
  by_contra htr
  apply ht
  apply hr (x, t)
  right
  simp only [mem_Icc, not_and_or, not_le] at htr
  rcases htr with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact h

/-- A compactly supported function on `ℝ` tends to `0` at `+∞` and `−∞`. -/
theorem tendsto_atTop_of_hasCompactSupport {ψ : ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    Tendsto ψ atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := hψ.isCompact.isBounded.subset_closedBall 0
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (max r 0)] with x hx
  symm
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h1 := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (lt_of_le_of_lt (le_max_right r 0) hx)] at h1
  linarith [le_max_left r 0]

theorem tendsto_atBot_of_hasCompactSupport {ψ : ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    Tendsto ψ atBot (𝓝 0) := by
  obtain ⟨r, hr⟩ := hψ.isCompact.isBounded.subset_closedBall 0
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (-(max r 0))] with x hx
  symm
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h1 := hr hmem
  have hx0 : x < 0 := lt_of_lt_of_le hx (by linarith [le_max_right r 0])
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_neg hx0] at h1
  linarith [le_max_left r 0]

/-! ### Fubini on the half-plane -/

theorem integral_halfPlane_eq_iterated_x {G : ℝ × ℝ → ℝ} (hG : Integrable G) :
    ∫ p in halfPlane, G p = ∫ x, ∫ t in Ioi (0 : ℝ), G (x, t) := by
  rw [halfPlane_eq]
  have hi : Integrable G (((volume : Measure ℝ).restrict univ).prod
      ((volume : Measure ℝ).restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]; exact hG.integrableOn
  have := integral_prod G hi
  rw [Measure.prod_restrict, Measure.restrict_univ] at this
  exact this

theorem integral_halfPlane_eq_iterated_t {G : ℝ × ℝ → ℝ} (hG : Integrable G) :
    ∫ p in halfPlane, G p = ∫ t in Ioi (0 : ℝ), ∫ x, G (x, t) := by
  rw [halfPlane_eq]
  have hi : Integrable G (((volume : Measure ℝ).restrict univ).prod
      ((volume : Measure ℝ).restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]; exact hG.integrableOn
  have := integral_prod_symm G hi
  rw [Measure.prod_restrict, Measure.restrict_univ] at this
  exact this

theorem integrable_integral_Ioi {G : ℝ × ℝ → ℝ} (hG : Integrable G) :
    Integrable fun x => ∫ t in Ioi (0 : ℝ), G (x, t) := by
  have hi : Integrable G (((volume : Measure ℝ).restrict univ).prod
      ((volume : Measure ℝ).restrict (Ioi 0))) := by
    rw [Measure.prod_restrict, ← halfPlane_eq]; exact hG.integrableOn
  have := hi.integral_prod_left
  rwa [Measure.restrict_univ] at this

/-! ### Integration by parts in each variable -/

/-- **Integration by parts in `x`** at a fixed time `t`: for `C¹` functions `v`, `η` on `ℝ²` with
`η` compactly supported, `∫ v η_x dx = −∫ v_x η dx`. -/
theorem integral_slice_x_eq {v η : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (t : ℝ) :
    ∫ x, v (x, t) * fderiv ℝ η (x, t) (1, 0) = -∫ x, fderiv ℝ v (x, t) (1, 0) * η (x, t) := by
  have hU : ∀ x, HasDerivAt (fun x => v (x, t)) (fderiv ℝ v (x, t) (1, 0)) x :=
    fun x => hasDerivAt_slice_x hv x t
  have hV : ∀ x, HasDerivAt (fun x => η (x, t)) (fderiv ℝ η (x, t) (1, 0)) x :=
    fun x => hasDerivAt_slice_x hη x t
  have hVc : HasCompactSupport fun x => η (x, t) := hasCompactSupport_slice_x hηc t
  have hV'c : HasCompactSupport fun x => fderiv ℝ η (x, t) (1, 0) :=
    hasCompactSupport_slice_x (hηc.fderiv_apply (𝕜 := ℝ) _) t
  have hvc : Continuous fun x => v (x, t) := hv.continuous.comp (continuous_id.prodMk continuous_const)
  have hv'c : Continuous fun x => fderiv ℝ v (x, t) (1, 0) :=
    ((hv.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hηtc : Continuous fun x => η (x, t) := hη.continuous.comp (continuous_id.prodMk continuous_const)
  have hη'c : Continuous fun x => fderiv ℝ η (x, t) (1, 0) :=
    ((hη.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have h1 : Integrable ((fun x => v (x, t)) * fun x => fderiv ℝ η (x, t) (1, 0)) :=
    (hvc.mul hη'c).integrable_of_hasCompactSupport hV'c.mul_left
  have h2 : Integrable ((fun x => fderiv ℝ v (x, t) (1, 0)) * fun x => η (x, t)) :=
    (hv'c.mul hηtc).integrable_of_hasCompactSupport hVc.mul_left
  have hprod : HasCompactSupport ((fun x => v (x, t)) * fun x => η (x, t)) := hVc.mul_left
  have h := integral_mul_deriv_eq_deriv_mul (fun x _ => hU x) (fun x _ => hV x) h1 h2
    (tendsto_atBot_of_hasCompactSupport hprod) (tendsto_atTop_of_hasCompactSupport hprod)
  rw [h]; ring

/-- **Fundamental theorem of calculus in `t` on `(0,∞)`** at a fixed `x`: for `C¹` functions `v`,
`η` on `ℝ²` with `η` compactly supported,
`∫_0^∞ v η_t dt = −v(x,0) η(x,0) − ∫_0^∞ v_t η dt`. -/
theorem integral_slice_t_eq {v η : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), v (x, t) * fderiv ℝ η (x, t) (0, 1) =
      -(v (x, 0) * η (x, 0)) - ∫ t in Ioi (0 : ℝ), fderiv ℝ v (x, t) (0, 1) * η (x, t) := by
  have hF : ∀ t, HasDerivAt (fun t => v (x, t) * η (x, t))
      (fderiv ℝ v (x, t) (0, 1) * η (x, t) + v (x, t) * fderiv ℝ η (x, t) (0, 1)) t :=
    fun t => (LeibnizIntegralRule.hasDerivAt_slice_t hv x t).mul
      (LeibnizIntegralRule.hasDerivAt_slice_t hη x t)
  have hVc : HasCompactSupport fun t => η (x, t) := hasCompactSupport_slice_t hηc x
  have hV'c : HasCompactSupport fun t => fderiv ℝ η (x, t) (0, 1) :=
    hasCompactSupport_slice_t (hηc.fderiv_apply (𝕜 := ℝ) _) x
  have hvc : Continuous fun t => v (x, t) := hv.continuous.comp (continuous_const.prodMk continuous_id)
  have hv'c : Continuous fun t => fderiv ℝ v (x, t) (0, 1) :=
    ((hv.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hηtc : Continuous fun t => η (x, t) := hη.continuous.comp (continuous_const.prodMk continuous_id)
  have hη'c : Continuous fun t => fderiv ℝ η (x, t) (0, 1) :=
    ((hη.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have h1 : Integrable fun t => v (x, t) * fderiv ℝ η (x, t) (0, 1) :=
    (hvc.mul hη'c).integrable_of_hasCompactSupport hV'c.mul_left
  have h2 : Integrable fun t => fderiv ℝ v (x, t) (0, 1) * η (x, t) :=
    (hv'c.mul hηtc).integrable_of_hasCompactSupport hVc.mul_left
  have hprod : HasCompactSupport fun t => v (x, t) * η (x, t) := hVc.mul_left
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (hF 0).continuousAt.continuousWithinAt
    (fun t _ => hF t) (h2.add h1).integrableOn (tendsto_atTop_of_hasCompactSupport hprod)
  rw [integral_add h2.integrableOn h1.integrableOn] at hftc
  linarith

/-! ### Strong solutions are weak solutions -/

variable {g f φ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}

/-- **Every strong solution satisfies the weak formulation.** -/
theorem IsStrongSolution.weakIdentity (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    (hu : IsStrongSolution g f φ u) : WeakIdentity g f φ u := by
  intro η hηs hηc
  have hη : ContDiff ℝ 1 η := hηs.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgu : ContDiff ℝ 1 (g ∘ u) := hg.comp hu.contDiff
  have hfu : ContDiff ℝ 1 (f ∘ u) := hf.comp hu.contDiff
  have hηt_c : Continuous fun p => fderiv ℝ η p (0, 1) :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηx_c : Continuous fun p => fderiv ℝ η p (1, 0) :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηt_s : HasCompactSupport fun p => fderiv ℝ η p (0, 1) := hηc.fderiv_apply (𝕜 := ℝ) _
  have hηx_s : HasCompactSupport fun p => fderiv ℝ η p (1, 0) := hηc.fderiv_apply (𝕜 := ℝ) _
  -- the four integrands
  set G : ℝ × ℝ → ℝ := fun p => g (u p) * fderiv ℝ η p (0, 1) with hG
  set F₁ : ℝ × ℝ → ℝ := fun p => f (u p) * fderiv ℝ η p (1, 0) with hF₁
  set A : ℝ × ℝ → ℝ := fun p => fderiv ℝ (g ∘ u) p (0, 1) * η p with hA
  set Bf : ℝ × ℝ → ℝ := fun p => fderiv ℝ (f ∘ u) p (1, 0) * η p with hBf
  have hGi : Integrable G :=
    (hgu.continuous.mul hηt_c).integrable_of_hasCompactSupport hηt_s.mul_left
  have hF₁i : Integrable F₁ :=
    (hfu.continuous.mul hηx_c).integrable_of_hasCompactSupport hηx_s.mul_left
  have hAi : Integrable A :=
    (((hgu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  have hBfi : Integrable Bf :=
    (((hfu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  -- the `t`-part
  have hslice_t : ∀ x, ∫ t in Ioi (0 : ℝ), G (x, t) =
      -(g (φ x) * η (x, 0)) - ∫ t in Ioi (0 : ℝ), A (x, t) := fun x => by
    have := integral_slice_t_eq hgu hη hηc x
    simp only [Function.comp_apply, hu.init] at this
    exact this
  have hinit_i : Integrable fun x => g (φ x) * η (x, 0) := by
    have hc : Continuous fun x => g (φ x) * η (x, 0) := by
      have h1 : (fun x => g (φ x) * η (x, 0)) = fun x => g (u (x, 0)) * η (x, 0) :=
        funext fun x => by rw [hu.init]
      rw [h1]
      exact (hgu.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (hη.continuous.comp (continuous_id.prodMk continuous_const))
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_slice_x hηc 0).mul_left
  have hG_eq : ∫ p in halfPlane, G p = -(∫ x, g (φ x) * η (x, 0)) - ∫ p in halfPlane, A p := by
    rw [integral_halfPlane_eq_iterated_x hGi, integral_halfPlane_eq_iterated_x hAi]
    simp_rw [hslice_t]
    have hneg : Integrable fun x => -(g (φ x) * η (x, 0)) := hinit_i.neg
    rw [integral_sub hneg (integrable_integral_Ioi hAi), integral_neg]
  -- the `x`-part
  have hslice_x : ∀ t, ∫ x, F₁ (x, t) = -∫ x, Bf (x, t) := fun t =>
    integral_slice_x_eq hfu hη hηc t
  have hF₁_eq : ∫ p in halfPlane, F₁ p = -∫ p in halfPlane, Bf p := by
    rw [integral_halfPlane_eq_iterated_t hF₁i, integral_halfPlane_eq_iterated_t hBfi]
    simp_rw [hslice_x]
    rw [integral_neg]
  -- the interior term vanishes by the equation
  have hAB : (∫ p in halfPlane, A p) + ∫ p in halfPlane, Bf p = 0 := by
    rw [← integral_add hAi.integrableOn hBfi.integrableOn]
    have : ∀ p ∈ halfPlane, A p + Bf p = 0 := fun p hp => by
      have := hu.pde p hp
      simp only [hA, hBf]
      linear_combination η p * this
    rw [setIntegral_congr_fun measurableSet_halfPlane this, integral_zero]
  -- assemble
  have hsplit : ∫ p in halfPlane, (g (u p) * fderiv ℝ η p (0, 1) + f (u p) * fderiv ℝ η p (1, 0)) =
      (∫ p in halfPlane, G p) + ∫ p in halfPlane, F₁ p :=
    integral_add hGi.integrableOn hF₁i.integrableOn
  rw [hsplit, hG_eq, hF₁_eq]
  linarith

/-- **Every strong solution is a weak solution.** -/
theorem IsStrongSolution.isWeakSolution (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    (hu : IsStrongSolution g f φ u) : IsWeakSolution g f φ u where
  measurable := hu.contDiff.continuous.aestronglyMeasurable
  locallyBounded := fun K hK => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.contDiff.continuous.continuousOn
    exact ⟨C, fun p hp _ => by have := hC p hp; rwa [Real.norm_eq_abs] at this⟩
  weak := hu.weakIdentity hg hf

end Hyperbolic.GeneralConservationLaw

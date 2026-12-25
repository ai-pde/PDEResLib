import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weak derivatives of functions of one variable and the Heaviside counterexample

`WeakDeriv1D.IsWeakDerivOn U u g` says that `g ∈ L¹_loc(U)` is the weak derivative of
`u ∈ L¹_loc(U)` on the open set `U ⊆ ℝ`:

  `∫ u φ' = −∫ g φ`   for every `φ ∈ C_c^∞(U)`

(test functions: smooth, compactly supported, `tsupport φ ⊆ U`).  This is the elementary
one-variable form of the definition used in the Sobolev layer (`WkpU`, on `Fin d → ℝ`).

* `isWeakDerivOn_of_contDiff` — **motivation**: for `u ∈ C¹(ℝ)` the classical derivative is a weak
  derivative on every open `U` (integration by parts, no boundary terms).
* `heaviside`, `heaviside_hasDerivAt` — the Heaviside function `u = 1_{(0,∞)}` on `(−1,1)` has
  classical derivative `0` at every `x ≠ 0` (hence almost everywhere).
* `integral_heaviside_mul_deriv` — `∫ u φ' = −φ(0)` for every `φ ∈ C_c^1(ℝ)` (the distributional
  derivative of `u` is the Dirac mass at `0`).
* `isWeakDerivOn_iff_setIntegral` — the defining identity with integrals over `U` (`∫_U u φ' = −∫_U g φ`).
* `heaviside_not_isWeakDerivOn` — **`u` has no weak derivative in `L¹_loc((−1,1))`**: a weak
  derivative `g` would vanish a.e. on `(−1,0)` and on `(0,1)` (fundamental lemma of the calculus of
  variations, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), hence a.e. on `(−1,1)`, while
  a bump `φ` with `φ(0) = 1` gives `∫ u φ' = ∫₀^∞ φ' = −φ(0) = −1 ≠ 0 = −∫ g φ`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakDeriv1D

/-- `g` is the weak derivative of `u` on the open set `U ⊆ ℝ`: both are locally integrable on `U`
and `∫ u φ' = −∫ g φ` for every test function `φ ∈ C_c^∞(U)`. -/
def IsWeakDerivOn (U : Set ℝ) (u g : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧ LocallyIntegrableOn g U ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * deriv φ x = -∫ x, g x * φ x

/-- A function vanishes outside its topological support; so does its derivative. -/
theorem deriv_eq_zero_of_notMem_tsupport {φ : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport φ) :
    deriv φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_deriv_subset h)

/-- For `tsupport φ ⊆ U` the integrals `∫_U h φ'`, `∫_U h φ` over `U` coincide with the integrals
over `ℝ` (the integrands vanish outside `tsupport φ`). -/
theorem setIntegral_mul_deriv_eq_integral {U : Set ℝ} {φ : ℝ → ℝ} (hφU : tsupport φ ⊆ U)
    (h : ℝ → ℝ) : ∫ x in U, h x * deriv φ x = ∫ x, h x * deriv φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [deriv_eq_zero_of_notMem_tsupport (fun hm => hx (hφU hm)), mul_zero]

theorem setIntegral_mul_eq_integral {U : Set ℝ} {φ : ℝ → ℝ} (hφU : tsupport φ ⊆ U)
    (h : ℝ → ℝ) : ∫ x in U, h x * φ x = ∫ x, h x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hφU hm)), mul_zero]

/-- `IsWeakDerivOn` with the defining identity written with integrals over `U`
(`∫_U u φ' = −∫_U g φ`), as in the textbook definition. -/
theorem isWeakDerivOn_iff_setIntegral {U : Set ℝ} {u g : ℝ → ℝ} :
    IsWeakDerivOn U u g ↔
      LocallyIntegrableOn u U ∧ LocallyIntegrableOn g U ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          ∫ x in U, u x * deriv φ x = -∫ x in U, g x * φ x := by
  unfold IsWeakDerivOn
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun φ => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun hφU => ?_
  rw [setIntegral_mul_deriv_eq_integral hφU, setIntegral_mul_eq_integral hφU]

/-- `∫_ℝ φ' = 0` for a `C¹` function with compact support. -/
theorem integral_deriv_eq_zero_of_hasCompactSupport {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) : ∫ x, deriv φ x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ x, R < |x| → φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  have hderiv : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable one_ne_zero) x).hasDerivAt
  have hint : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsupp.deriv
  have htop : Tendsto φ atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max R 0)] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_right R 0) hx
    exact (hzero x (by rw [abs_of_pos hx0]; exact lt_of_le_of_lt (le_max_left R 0) hx)).symm
  have hbot : Tendsto φ atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (min (-R) 0)] with x hx
    have hx0 : x < 0 := lt_of_lt_of_le hx (min_le_right _ _)
    exact (hzero x (by rw [abs_of_neg hx0]; linarith [lt_of_lt_of_le hx (min_le_left (-R) 0)])).symm
  have h := integral_of_hasDerivAt_of_tendsto (fun x => hderiv x) hint hbot htop
  simpa using h

/-- **Motivation**: for `u ∈ C¹(ℝ)` the classical derivative is a weak derivative on every open
set `U` (integration by parts against `φ ∈ C_c^∞(U)` produces no boundary term). -/
theorem isWeakDerivOn_of_contDiff {U : Set ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    IsWeakDerivOn U u (deriv u) := by
  refine ⟨hu.continuous.locallyIntegrable.locallyIntegrableOn U,
    (hu.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn U, ?_⟩
  intro φ hφ hsupp _
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  -- `(u φ)' = u' φ + u φ'`, with compact support, integrates to zero
  have hprod : ContDiff ℝ 1 (fun x => u x * φ x) := hu.mul hφ1
  have hsupp' : HasCompactSupport (fun x => u x * φ x) := hsupp.mul_left
  have h0 := integral_deriv_eq_zero_of_hasCompactSupport hprod hsupp'
  have hd : deriv (fun x => u x * φ x) = fun x => deriv u x * φ x + u x * deriv φ x := by
    funext x
    exact (((hu.differentiable one_ne_zero) x).hasDerivAt.mul
      ((hφ1.differentiable one_ne_zero) x).hasDerivAt).deriv
  rw [hd] at h0
  have hi1 : Integrable (fun x => deriv u x * φ x) :=
    ((hu.continuous_deriv le_rfl).mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hi2 : Integrable (fun x => u x * deriv φ x) :=
    (hu.continuous.mul (hφ1.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hsupp.deriv.mul_left
  rw [integral_add hi1 hi2] at h0
  linarith

/-! ### The Heaviside function -/

/-- The Heaviside function `1_{(0,∞)}`. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := if_pos hx

theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := if_neg (not_lt.mpr hx)

/-- The Heaviside function is classically differentiable, with derivative `0`, at every `x ≠ 0`. -/
theorem heaviside_hasDerivAt {x : ℝ} (hx : x ≠ 0) : HasDerivAt heaviside 0 x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hev : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] heaviside := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (heaviside_of_nonpos (le_of_lt hy)).symm
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev.symm
  · have hev : (fun _ => (1:ℝ)) =ᶠ[𝓝 x] heaviside := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact (heaviside_of_pos hy).symm
    exact (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq hev.symm

/-- The Heaviside function is locally integrable (it is bounded and measurable). -/
theorem locallyIntegrableOn_heaviside (U : Set ℝ) : LocallyIntegrableOn heaviside U := by
  have hind : heaviside = (Ioi 0).indicator fun _ => (1:ℝ) := by
    funext x; simp [heaviside, indicator_apply]
  have hloc : LocallyIntegrable heaviside := by
    rw [hind, locallyIntegrable_iff]
    intro K hK
    exact (integrableOn_const hK.measure_lt_top.ne).indicator measurableSet_Ioi
  exact hloc.locallyIntegrableOn U

theorem measurable_heaviside : Measurable heaviside := by
  have hind : heaviside = (Ioi 0).indicator fun _ => (1:ℝ) := by
    funext x; simp [heaviside, indicator_apply]
  rw [hind]
  exact measurable_const.indicator measurableSet_Ioi

theorem abs_heaviside_le_one (x : ℝ) : |heaviside x| ≤ 1 := by
  unfold heaviside; split_ifs <;> simp

/-- **The distributional derivative of the Heaviside function is the Dirac mass at `0`**:
`∫ H φ' = ∫₀^∞ φ' = −φ(0)` for every `C¹` compactly supported `φ`. -/
theorem integral_heaviside_mul_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ) : ∫ x, heaviside x * deriv φ x = -φ 0 := by
  have hind : (fun x => heaviside x * deriv φ x) = (Ioi 0).indicator (deriv φ) := by
    funext x
    by_cases hx : 0 < x
    · rw [heaviside_of_pos hx, one_mul, indicator_of_mem (mem_Ioi.mpr hx)]
    · rw [heaviside_of_nonpos (not_lt.mp hx), zero_mul,
        indicator_of_notMem (fun h => hx (mem_Ioi.mp h))]
  rw [hind, integral_indicator measurableSet_Ioi]
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt φ (deriv φ x) x := fun x _ =>
    ((hφ.differentiable one_ne_zero) x).hasDerivAt
  have hint : IntegrableOn (deriv φ) (Ioi 0) :=
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hφs.deriv).integrableOn
  have htop : Tendsto φ atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall 0
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max R 0)] with x hx
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (lt_of_le_of_lt (le_max_right R 0) hx)] at this
    linarith [lt_of_le_of_lt (le_max_left R 0) hx]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hφ.continuous.continuousWithinAt hderiv hint htop]
  ring

/-- The bump function `φ ∈ C_c^∞((−1,1))` with `φ = 1` on `[−1/2, 1/2]`. -/
noncomputable def bump : ContDiffBump (0:ℝ) := ⟨1/2, 3/4, by norm_num, by norm_num⟩

/-- **The Heaviside function has no weak derivative on `(−1,1)`.** -/
theorem heaviside_not_isWeakDerivOn : ¬ ∃ g : ℝ → ℝ, IsWeakDerivOn (Ioo (-1) 1) heaviside g := by
  rintro ⟨g, -, hg_loc, hweak⟩
  -- Step 1: `g = 0` a.e. on `(−1, 0)`
  have hneg : ∀ᵐ x, x ∈ Ioo (-1:ℝ) 0 → g x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg_loc.mono_set (Ioo_subset_Ioo le_rfl zero_le_one))
    intro ψ hψ hψs hψsupp
    have hsub : tsupport ψ ⊆ Ioo (-1) 1 := hψsupp.trans (Ioo_subset_Ioo le_rfl zero_le_one)
    have h := hweak ψ hψ hψs hsub
    have hzero : ∀ x, heaviside x * deriv ψ x = 0 := by
      intro x
      by_cases hx : 0 < x
      · have : x ∉ tsupport ψ := fun hm => by have := hψsupp hm; linarith [this.2]
        rw [deriv_eq_zero_of_notMem_tsupport this, mul_zero]
      · rw [heaviside_of_nonpos (not_lt.mp hx), zero_mul]
    simp only [hzero, integral_zero] at h
    have : ∫ x, g x * ψ x = 0 := by linarith
    simpa [smul_eq_mul, mul_comm] using this
  -- Step 2: `g = 0` a.e. on `(0, 1)`
  have hpos : ∀ᵐ x, x ∈ Ioo (0:ℝ) 1 → g x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg_loc.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))
    intro ψ hψ hψs hψsupp
    have hsub : tsupport ψ ⊆ Ioo (-1) 1 := hψsupp.trans (Ioo_subset_Ioo (by norm_num) le_rfl)
    have h := hweak ψ hψ hψs hsub
    have hone : ∀ x, heaviside x * deriv ψ x = deriv ψ x := by
      intro x
      by_cases hx : 0 < x
      · rw [heaviside_of_pos hx, one_mul]
      · have : x ∉ tsupport ψ := fun hm => by have := hψsupp hm; linarith [this.1]
        rw [deriv_eq_zero_of_notMem_tsupport this, mul_zero]
    simp only [hone] at h
    rw [integral_deriv_eq_zero_of_hasCompactSupport (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hψs] at h
    have : ∫ x, g x * ψ x = 0 := by linarith
    simpa [smul_eq_mul, mul_comm] using this
  -- Step 3: `g = 0` a.e. on `(−1, 1)`
  have hae : ∀ᵐ x, x ∈ Ioo (-1:ℝ) 1 → g x = 0 := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
      have : ({0}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
      exact this
    filter_upwards [hneg, hpos, hne] with x h1 h2 h3 hx
    rcases lt_or_gt_of_ne h3 with h | h
    · exact h1 ⟨hx.1, h⟩
    · exact h2 ⟨h, hx.2⟩
  -- Step 4: test with the bump
  set φ : ℝ → ℝ := ⇑bump with hφdef
  have hφ : ContDiff ℝ ∞ φ := bump.contDiff
  have hφs : HasCompactSupport φ := bump.hasCompactSupport
  have hφsupp : tsupport φ ⊆ Ioo (-1) 1 := by
    rw [hφdef, bump.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    have : (bump : ContDiffBump (0:ℝ)).rOut = 3/4 := rfl
    rw [this] at hx
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hφ0 : φ 0 = 1 := bump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    have : (bump : ContDiffBump (0:ℝ)).rIn = 1/2 := rfl
    rw [this]; norm_num)
  have h := hweak φ hφ hφs hφsupp
  -- the right-hand side vanishes
  have hrhs : ∫ x, g x * φ x = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    by_cases hmem : x ∈ Ioo (-1:ℝ) 1
    · rw [hx hmem, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hm => hmem (hφsupp hm)), mul_zero]
  -- the left-hand side is `∫₀^∞ φ' = −φ(0) = −1`
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hlhs : ∫ x, heaviside x * deriv φ x = -1 := by
    rw [integral_heaviside_mul_deriv hφ1 hφs, hφ0]
  rw [hlhs, hrhs] at h
  norm_num at h

end WeakDeriv1D

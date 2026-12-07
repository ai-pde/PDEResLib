import PDEResearchLib.ConvexIntegration.Torus.Integration
import PDEResearchLib.ConvexIntegration.Torus.SmoothNorms
import PDEResearchLib.Toolkit.Calculus.Integration.ParametricSetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth space-time functions on `ℝ × 𝕋^ι` and test functions on `(0,1) × 𝕋^ι`

A time-dependent function on the torus is modelled as `F : ℝ → (ι → ℝ) → E`, `F t x = F(t, x)`,
and it is *smooth periodic* (`ConvexIntegration.IsSmoothPeriodic F`) when `(t, x) ↦ F t x` is
`C^∞` on `ℝ × ℝ^ι` and `F t` is `ℤ^ι`-periodic for every `t`. This is the class of all the smooth
objects of a convex-integration scheme (densities, fields, defects, cutoffs, test functions).

* `ConvexIntegration.dt F t x = ∂ₜ F(t, x)` is the time derivative; `IsSmoothPeriodic.dt` shows it
  is again smooth periodic, and `IsSmoothPeriodic.pd` does the same for the spatial partial
  derivatives `∂ᵢ F(t, ·)`.
* `IsSmoothPeriodic.hasDerivAt_integral`: differentiation under the integral sign,
  `d/dt ∫_{𝕋} F(t, x) dx = ∫_{𝕋} ∂ₜF(t, x) dx` (from the library's
  `ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn`), and the resulting continuity and
  integrability of `t ↦ ∫_{𝕋} F(t, x) dx`.
* `IsSmoothPeriodic.integral_integral_dt_eq_zero`: `∫_ℝ ∫_{𝕋} ∂ₜF = 0` when `F` vanishes outside
  `[a, b]` in time, and the integration by parts in time `IsSmoothPeriodic.integral_integral_dt_mul`.
* `ConvexIntegration.TestFunction ι`: smooth periodic `φ` vanishing outside `[a, b] × 𝕋^ι` with
  `0 < a ≤ b < 1`, i.e. `φ ∈ C_c^∞((0,1) × 𝕋^ι)`, the test functions of the weak formulation of
  the transport equation.

All space integrals are with respect to `Torus.vol ι = volume.restrict (cube ι)`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ContDiff

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A space-time function `F t x`, `C^∞` jointly in `(t, x) ∈ ℝ × ℝ^ι` and `ℤ^ι`-periodic in `x`. -/
structure IsSmoothPeriodic (F : ℝ → (ι → ℝ) → E) : Prop where
  /-- The uncurried form of `F` is smooth. -/
  contDiff : ContDiff ℝ ∞ (Function.uncurry F)
  /-- For every `t`, `F t` is periodic. -/
  periodic : ∀ t, IsPeriodic (F t)

/-- The time derivative `∂ₜ F(t, x)`. -/
noncomputable def dt (F : ℝ → (ι → ℝ) → E) (t : ℝ) (x : ι → ℝ) : E :=
  deriv (fun s => F s x) t

namespace IsSmoothPeriodic

variable {F G : ℝ → (ι → ℝ) → E}

/-- If `F` is smooth and periodic, then the uncurried form of `F` is continuous. -/
theorem continuous (hF : IsSmoothPeriodic F) : Continuous (Function.uncurry F) :=
  hF.contDiff.continuous

/-- If `F` is smooth and periodic, then `F t` is smooth. -/
theorem contDiff_slice (hF : IsSmoothPeriodic F) (t : ℝ) : ContDiff ℝ ∞ (F t) :=
  hF.contDiff.comp (contDiff_prodMk_right t)

/-- If `F` is smooth and periodic, then the map `fun t => F t x` is smooth. -/
theorem contDiff_time (hF : IsSmoothPeriodic F) (x : ι → ℝ) : ContDiff ℝ ∞ fun t => F t x :=
  hF.contDiff.comp (contDiff_prodMk_left x)

/-- If `F` is smooth and periodic, then `F t` is continuous. -/
theorem continuous_slice (hF : IsSmoothPeriodic F) (t : ℝ) : Continuous (F t) :=
  (hF.contDiff_slice t).continuous

/-- If `F` is smooth and periodic, then the map `fun t => F t x` is continuous. -/
theorem continuous_time (hF : IsSmoothPeriodic F) (x : ι → ℝ) : Continuous fun t => F t x :=
  (hF.contDiff_time x).continuous

/-- The slices are smooth periodic functions on the torus. -/
theorem slice (hF : IsSmoothPeriodic F) (t : ℝ) :
    ContDiff ℝ ∞ (F t) ∧ IsPeriodic (F t) :=
  ⟨hF.contDiff_slice t, hF.periodic t⟩

/-! ### Algebra -/

/-- `fun (_ : ℝ) (_ : ι → ℝ) => c` is smooth and periodic. -/
theorem const (c : E) : IsSmoothPeriodic fun (_ : ℝ) (_ : ι → ℝ) => c where
  contDiff := contDiff_const
  periodic _ := IsPeriodic.const c

/-- A smooth periodic function of `x` alone. -/
theorem ofSpace {f : (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) :
    IsSmoothPeriodic fun (_ : ℝ) x => f x where
  contDiff := hf.comp contDiff_snd
  periodic _ := hp

/-- A smooth function of `t` alone. -/
theorem ofTime {g : ℝ → E} (hg : ContDiff ℝ ∞ g) : IsSmoothPeriodic fun t (_ : ι → ℝ) => g t where
  contDiff := hg.comp contDiff_fst
  periodic _ := IsPeriodic.const _

/-- If `F` is smooth and periodic and `G` is smooth and periodic, then `fun t x => F t x + G t x`
is smooth and periodic. -/
theorem add (hF : IsSmoothPeriodic F) (hG : IsSmoothPeriodic G) :
    IsSmoothPeriodic fun t x => F t x + G t x where
  contDiff := hF.contDiff.add hG.contDiff
  periodic t := (hF.periodic t).add (hG.periodic t)

/-- If `F` is smooth and periodic and `G` is smooth and periodic, then `fun t x => F t x - G t x`
is smooth and periodic. -/
theorem sub (hF : IsSmoothPeriodic F) (hG : IsSmoothPeriodic G) :
    IsSmoothPeriodic fun t x => F t x - G t x where
  contDiff := hF.contDiff.sub hG.contDiff
  periodic t := (hF.periodic t).sub (hG.periodic t)

/-- If `F` is smooth and periodic, then `fun t x => -F t x` is smooth and periodic. -/
theorem neg (hF : IsSmoothPeriodic F) : IsSmoothPeriodic fun t x => -F t x where
  contDiff := hF.contDiff.neg
  periodic t := (hF.periodic t).neg'

/-- If `φ` is smooth and periodic and `F` is smooth and periodic, then `fun t x => φ t x • F t x`
is smooth and periodic. -/
theorem smul {φ : ℝ → (ι → ℝ) → ℝ} (hφ : IsSmoothPeriodic φ) (hF : IsSmoothPeriodic F) :
    IsSmoothPeriodic fun t x => φ t x • F t x where
  contDiff := hφ.contDiff.smul hF.contDiff
  periodic t := fun m x => by simp only [hφ.periodic t m x, hF.periodic t m x]

/-- If `F` is smooth and periodic, then `fun t x => c • F t x` is smooth and periodic. -/
theorem const_smul (c : ℝ) (hF : IsSmoothPeriodic F) : IsSmoothPeriodic fun t x => c • F t x where
  contDiff := contDiff_const.smul hF.contDiff
  periodic t := fun m x => by simp only [hF.periodic t m x]

/-- If `φ` is smooth and periodic and `ψ` is smooth and periodic, then `fun t x => φ t x * ψ t x`
is smooth and periodic. -/
theorem mul {φ ψ : ℝ → (ι → ℝ) → ℝ} (hφ : IsSmoothPeriodic φ) (hψ : IsSmoothPeriodic ψ) :
    IsSmoothPeriodic fun t x => φ t x * ψ t x where
  contDiff := hφ.contDiff.mul hψ.contDiff
  periodic t := (hφ.periodic t).mul (hψ.periodic t)

/-- If `∀ j ∈ s, IsSmoothPeriodic (F j)`, then `fun t x => ∑ j ∈ s, F j t x` is smooth and
periodic. -/
theorem sum {δ : Type*} (s : Finset δ) {F : δ → ℝ → (ι → ℝ) → E}
    (hF : ∀ j ∈ s, IsSmoothPeriodic (F j)) :
    IsSmoothPeriodic fun t x => ∑ j ∈ s, F j t x where
  contDiff := ContDiff.sum fun j hj => (hF j hj).contDiff
  periodic t := IsPeriodic.sum s fun j hj => (hF j hj).periodic t

/-- A component of a smooth periodic vector field. -/
theorem apply {δ : Type*} [Fintype δ] {U : ℝ → (ι → ℝ) → δ → ℝ} (hU : IsSmoothPeriodic U)
    (j : δ) :
    IsSmoothPeriodic fun t x => U t x j where
  contDiff := (contDiff_apply ℝ ℝ j).comp hU.contDiff
  periodic t := (hU.periodic t).apply j

/-- If `∀ j, IsSmoothPeriodic (U j)`, then `fun t x j => U j t x` is smooth and periodic. -/
theorem pi {δ : Type*} [Fintype δ] {U : δ → ℝ → (ι → ℝ) → ℝ} (hU : ∀ j, IsSmoothPeriodic (U j)) :
    IsSmoothPeriodic fun t x j => U j t x where
  contDiff := contDiff_pi.2 fun j => (hU j).contDiff
  periodic t := IsPeriodic.pi fun j => (hU j).periodic t

/-! ### Derivatives -/

/-- If `F` is smooth and periodic, then the derivative of `fun s => F s x` at `t` is `dt F t x`.
-/
theorem hasDerivAt_dt (hF : IsSmoothPeriodic F) (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s => F s x) (dt F t x) t :=
  ((hF.contDiff_time x).differentiable (by simp) t).hasDerivAt

/-- If `F` is smooth and periodic, then `dt F t x` equals `fderiv ℝ (Function.uncurry F) (t, x)
(1, 0)`. -/
theorem dt_eq_fderiv (hF : IsSmoothPeriodic F) (t : ℝ) (x : ι → ℝ) :
    dt F t x = fderiv ℝ (Function.uncurry F) (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ι → ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h2 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
    (hF.contDiff.differentiable (by simp) (t, x)).hasFDerivAt
  exact (h2.comp_hasDerivAt t h1).deriv

/-- If `F` is smooth and periodic, then the uncurried form of `dt F` is given pointwise by `fun p
: ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry F) p (1, 0)`. -/
theorem uncurry_dt_eq (hF : IsSmoothPeriodic F) :
    Function.uncurry (dt F) = fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry F) p (1, 0) := by
  funext p; exact hF.dt_eq_fderiv p.1 p.2

/-- If `F` is smooth and periodic, then the uncurried form of `dt F` is smooth. -/
theorem contDiff_uncurry_dt (hF : IsSmoothPeriodic F) :
    ContDiff ℝ ∞ (Function.uncurry (dt F)) := by
  rw [hF.uncurry_dt_eq]
  exact (hF.contDiff.fderiv_right (by simp)).clm_apply contDiff_const

/-- The time derivative of a smooth periodic function is smooth periodic. -/
protected theorem dt (hF : IsSmoothPeriodic F) : IsSmoothPeriodic (dt F) where
  contDiff := hF.contDiff_uncurry_dt
  periodic t := fun m x => by
    unfold ConvexIntegration.dt
    have : (fun s => F s (x + latticePt m)) = fun s => F s x :=
      funext fun s => hF.periodic s m x
    rw [this]

/-- If `F` is smooth and periodic and `G` is smooth and periodic, then `dt (fun t x => F t x + G t
x) t x` equals `dt F t x + dt G t x`. -/
theorem dt_add (hF : IsSmoothPeriodic F) (hG : IsSmoothPeriodic G) (t : ℝ) (x : ι → ℝ) :
    dt (fun t x => F t x + G t x) t x = dt F t x + dt G t x :=
  ((hF.hasDerivAt_dt t x).add (hG.hasDerivAt_dt t x)).deriv

/-- If `φ` is smooth and periodic and `ψ` is smooth and periodic, then `dt (fun t x => φ t x * ψ t
x) t x` equals `dt φ t x * ψ t x + φ t x * dt ψ t x`. -/
theorem dt_mul {φ ψ : ℝ → (ι → ℝ) → ℝ} (hφ : IsSmoothPeriodic φ) (hψ : IsSmoothPeriodic ψ)
    (t : ℝ) (x : ι → ℝ) :
    dt (fun t x => φ t x * ψ t x) t x = dt φ t x * ψ t x + φ t x * dt ψ t x :=
  ((hφ.hasDerivAt_dt t x).mul (hψ.hasDerivAt_dt t x)).deriv

/-- If `φ` is smooth and periodic and `F` is smooth and periodic, then `dt (fun t x => φ t x • F t
x) t x` equals `dt φ t x • F t x + φ t x • dt F t x`. -/
theorem dt_smul {φ : ℝ → (ι → ℝ) → ℝ} (hφ : IsSmoothPeriodic φ) (hF : IsSmoothPeriodic F)
    (t : ℝ) (x : ι → ℝ) :
    dt (fun t x => φ t x • F t x) t x = dt φ t x • F t x + φ t x • dt F t x := by
  have := ((hφ.hasDerivAt_dt t x).smul (hF.hasDerivAt_dt t x)).deriv
  rw [add_comm] at this
  exact this

/-- If `F` is smooth and periodic, then `dt (fun t x => c • F t x) t x` equals `c • dt F t x`. -/
theorem dt_const_smul (c : ℝ) (hF : IsSmoothPeriodic F) (t : ℝ) (x : ι → ℝ) :
    dt (fun t x => c • F t x) t x = c • dt F t x :=
  ((hF.hasDerivAt_dt t x).const_smul c).deriv

omit [Fintype ι] in
/-- `dt (fun (_ : ℝ) x => f x) t x` vanishes. -/
theorem dt_ofSpace {f : (ι → ℝ) → E} (t : ℝ) (x : ι → ℝ) :
    dt (fun (_ : ℝ) x => f x) t x = 0 := by
  unfold ConvexIntegration.dt; exact deriv_const t (f x)

section pd

variable [DecidableEq ι]

/-- If `F` is smooth and periodic, then `pd i (F t) x` equals `fderiv ℝ (Function.uncurry F) (t,
x) (0, Pi.single i 1)`. -/
theorem pd_slice_eq_fderiv (hF : IsSmoothPeriodic F) (i : ι) (t : ℝ) (x : ι → ℝ) :
    pd i (F t) x = fderiv ℝ (Function.uncurry F) (t, x) (0, Pi.single i 1) := by
  have h2 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
    (hF.contDiff.differentiable (by simp) (t, x)).hasFDerivAt
  have h := (h2.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  unfold pd
  rw [show F t = Function.uncurry F ∘ fun y : ι → ℝ => (t, y) from rfl, h]
  simp

/-- The spatial partial derivatives of a smooth periodic function are smooth periodic. -/
protected theorem pd (hF : IsSmoothPeriodic F) (i : ι) :
    IsSmoothPeriodic fun t x => pd i (F t) x where
  contDiff := by
    have : Function.uncurry (fun t x => pd i (F t) x)
        = fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry F) p (0, Pi.single i 1) := by
      funext p; exact hF.pd_slice_eq_fderiv i p.1 p.2
    rw [this]
    exact (hF.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  periodic t := (hF.periodic t).pd i

/-- The spatial gradient of a smooth periodic scalar function is smooth periodic. -/
protected theorem grad {φ : ℝ → (ι → ℝ) → ℝ} (hφ : IsSmoothPeriodic φ) :
    IsSmoothPeriodic fun t x => grad (φ t) x :=
  IsSmoothPeriodic.pi fun i => hφ.pd i

/-- The spatial divergence of a smooth periodic vector field is smooth periodic. -/
protected theorem div {U : ℝ → (ι → ℝ) → ι → ℝ} (hU : IsSmoothPeriodic U) :
    IsSmoothPeriodic fun t x => div (U t) x :=
  IsSmoothPeriodic.sum Finset.univ fun i _ => (hU.apply i).pd i

end pd

/-! ### Bounds -/

/-- A smooth periodic function is bounded on `[a, b] × ℝ^ι`. -/
theorem exists_bound (hF : IsSmoothPeriodic F) (a b : ℝ) :
    ∃ C, ∀ t ∈ Icc a b, ∀ x, ‖F t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨C, fun t ht x => ?_⟩
  rw [← (hF.periodic t).apply_fract x]
  exact hC (t, fract x) ⟨ht, cube_subset_Icc (fract_mem_cube x)⟩

/-- A smooth periodic function vanishing outside `[a, b]` in time is bounded everywhere. -/
theorem exists_bound_of_support (hF : IsSmoothPeriodic F) {a b : ℝ}
    (hsupp : ∀ t, t ∉ Icc a b → F t = 0) : ∃ C, 0 ≤ C ∧ ∀ t x, ‖F t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF.exists_bound a b
  refine ⟨max C 0, le_max_right _ _, fun t x => ?_⟩
  by_cases ht : t ∈ Icc a b
  · exact (hC t ht x).trans (le_max_left _ _)
  · rw [hsupp t ht]; simp

/-! ### Integrals over the torus -/

section integral

variable {f g : ℝ → (ι → ℝ) → ℝ}

/-- **Differentiation under the integral sign**:
`d/dt ∫_{𝕋} f(t, x) dx = ∫_{𝕋} ∂ₜ f(t, x) dx`. -/
theorem hasDerivAt_integral (hf : IsSmoothPeriodic f) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x, f τ x ∂(vol ι)) (∫ x, dt f t x ∂(vol ι)) t := by
  have hcont : ∀ {G : ℝ → (ι → ℝ) → ℝ}, IsSmoothPeriodic G →
      ContinuousOn (fun p : (ι → ℝ) × ℝ => G p.2 p.1)
        (Icc (0 : ι → ℝ) 1 ×ˢ Icc (t - 1) (t + 1)) := fun hG =>
    (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
  exact ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn (μ := volume)
    (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) cube_subset_Icc measurableSet_cube
    (by rw [volume_cube]; exact ENNReal.one_lt_top) (f := fun x τ => f τ x)
    (f' := fun x τ => dt f τ x) one_pos (hcont hf) (hcont hf.dt)
    fun x _ τ _ => hf.hasDerivAt_dt τ x

/-- If `f` is smooth and periodic, then the map `fun t => ∫ x, f t x ∂(vol ι)` is continuous. -/
theorem continuous_integral (hf : IsSmoothPeriodic f) :
    Continuous fun t => ∫ x, f t x ∂(vol ι) :=
  continuous_iff_continuousAt.2 fun t => (hf.hasDerivAt_integral t).continuousAt

/-- If `f` is smooth and periodic, then the derivative of `(fun τ => ∫ x, f τ x ∂(vol ι))` at `t`
is the integral `∫ x, dt f t x ∂(vol ι)`. -/
theorem deriv_integral (hf : IsSmoothPeriodic f) (t : ℝ) :
    deriv (fun τ => ∫ x, f τ x ∂(vol ι)) t = ∫ x, dt f t x ∂(vol ι) :=
  (hf.hasDerivAt_integral t).deriv

omit [Fintype ι] in
/-- `∂ₜ f = 0` where `f` vanishes identically in time near `t`. -/
theorem dt_eq_zero_of_notMem_Icc {f : ℝ → (ι → ℝ) → E} {a b : ℝ}
    (hsupp : ∀ t, t ∉ Icc a b → f t = 0) {t : ℝ} (ht : t ∉ Icc a b) (x : ι → ℝ) :
    dt f t x = 0 := by
  have hev : (fun s => f s x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    exact congrFun (hsupp s hs) x
  unfold ConvexIntegration.dt
  rw [hev.deriv_eq, deriv_const]

/-- `t ↦ ∫_{𝕋} f(t, x) dx` is integrable on `ℝ` when `f` vanishes outside `[a, b]` in time. -/
theorem integrable_integral_of_support (hf : IsSmoothPeriodic f) {a b : ℝ}
    (hsupp : ∀ t, t ∉ Icc a b → f t = 0) :
    Integrable fun t => ∫ x, f t x ∂(vol ι) :=
  hf.continuous_integral.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht => by simp [hsupp t ht])

/-- `∫_ℝ ∫_{𝕋} ∂ₜ f = 0` when `f` vanishes outside `[a, b]` in time. -/
theorem integral_integral_dt_eq_zero (hf : IsSmoothPeriodic f) {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ t, t ∉ Icc a b → f t = 0) :
    ∫ t, ∫ x, dt f t x ∂(vol ι) = 0 := by
  set g := fun t => ∫ x, f t x ∂(vol ι) with hg_def
  have hg : ∀ t, HasDerivAt g (∫ x, dt f t x ∂(vol ι)) t := hf.hasDerivAt_integral
  have hzero : ∀ t, t ∉ Icc a b → (∫ x, dt f t x ∂(vol ι)) = 0 := fun t ht => by
    simp [dt_eq_zero_of_notMem_Icc hsupp ht]
  have hcont : Continuous fun t => ∫ x, dt f t x ∂(vol ι) := hf.dt.continuous_integral
  calc ∫ t, ∫ x, dt f t x ∂(vol ι)
      = ∫ t in Icc (a - 1) (b + 1), ∫ x, dt f t x ∂(vol ι) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
          hzero t fun h => ht (⟨by linarith [h.1], by linarith [h.2]⟩ : t ∈ Icc (a - 1) (b + 1))).symm
    _ = ∫ t in (a - 1)..(b + 1), ∫ x, dt f t x ∂(vol ι) := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    _ = g (b + 1) - g (a - 1) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
          (hcont.intervalIntegrable _ _)
    _ = 0 := by
        have h1 : g (b + 1) = 0 := by simp [hg_def, hsupp (b + 1) fun h => by linarith [h.2]]
        have h2 : g (a - 1) = 0 := by simp [hg_def, hsupp (a - 1) fun h => by linarith [h.1]]
        rw [h1, h2, sub_zero]

/-- **Integration by parts in time**: `∫_ℝ ∫_{𝕋} ∂ₜf g = - ∫_ℝ ∫_{𝕋} f ∂ₜg` when `g` vanishes
outside `[a, b]` in time. -/
theorem integral_integral_dt_mul (hf : IsSmoothPeriodic f) (hg : IsSmoothPeriodic g) {a b : ℝ}
    (hab : a ≤ b) (hsupp : ∀ t, t ∉ Icc a b → g t = 0) :
    ∫ t, ∫ x, dt f t x * g t x ∂(vol ι) = - ∫ t, ∫ x, f t x * dt g t x ∂(vol ι) := by
  have hfg : IsSmoothPeriodic fun t x => f t x * g t x := hf.mul hg
  have hsupp' : ∀ t, t ∉ Icc a b → (fun x => f t x * g t x) = 0 := fun t ht => by
    funext x; simp [hsupp t ht]
  have h0 := hfg.integral_integral_dt_eq_zero hab hsupp'
  have h1 : ∀ t, t ∉ Icc a b → (fun x => dt f t x * g t x) = 0 := fun t ht => by
    funext x; simp [hsupp t ht]
  have h2 : ∀ t, t ∉ Icc a b → (fun x => f t x * dt g t x) = 0 := fun t ht => by
    funext x; simp [dt_eq_zero_of_notMem_Icc hsupp ht]
  have i1 := (hf.dt.mul hg).integrable_integral_of_support h1
  have i2 := (hf.mul hg.dt).integrable_integral_of_support h2
  have hsplit : ∀ t, ∫ x, dt (fun t x => f t x * g t x) t x ∂(vol ι)
      = (∫ x, dt f t x * g t x ∂(vol ι)) + ∫ x, f t x * dt g t x ∂(vol ι) := fun t => by
    simp_rw [hf.dt_mul hg]
    exact integral_add (integrable_vol_of_continuous ((hf.dt.mul hg).continuous_slice t))
      (integrable_vol_of_continuous ((hf.mul hg.dt).continuous_slice t))
  simp_rw [hsplit] at h0
  rw [integral_add i1 i2] at h0
  linarith

end integral

end IsSmoothPeriodic

/-! ### Test functions on `(0,1) × 𝕋^ι` -/

/-- A test function on `(0, 1) × 𝕋^ι`: a smooth periodic `φ` vanishing outside `[a, b] × ℝ^ι` for
some `0 < a ≤ b < 1`. -/
structure TestFunction (ι : Type*) [Fintype ι] where
  /-- the function `φ t x = φ(t, x)` -/
  toFun : ℝ → (ι → ℝ) → ℝ
  /-- `toFun` is smooth and periodic. -/
  smooth : IsSmoothPeriodic toFun
  /-- the left end of the time support -/
  a : ℝ
  /-- the right end of the time support -/
  b : ℝ
  /-- `a` is positive. -/
  a_pos : 0 < a
  /-- `a` is bounded above by `b`. -/
  a_le_b : a ≤ b
  /-- `b` is strictly less than `1`. -/
  b_lt_one : b < 1
  /-- For every `t`, if `t` lies outside `Icc a b`, then `toFun t` vanishes. -/
  support : ∀ t, t ∉ Icc a b → toFun t = 0

namespace TestFunction

/-- Elements of `TestFunction ι` can be evaluated as functions of type `ℝ → (ι → ℝ) → ℝ`. -/
instance : CoeFun (TestFunction ι) fun _ => ℝ → (ι → ℝ) → ℝ := ⟨TestFunction.toFun⟩

variable (φ : TestFunction ι)

/-- If `t` lies outside `Icc φ.a φ.b`, then `φ t x` vanishes. -/
theorem apply_eq_zero {t : ℝ} (ht : t ∉ Icc φ.a φ.b) (x : ι → ℝ) : φ t x = 0 := by
  rw [φ.support t ht]; rfl

/-- If `t` lies outside `Icc φ.a φ.b`, then `dt φ t x` vanishes. -/
theorem dt_eq_zero {t : ℝ} (ht : t ∉ Icc φ.a φ.b) (x : ι → ℝ) : dt φ t x = 0 :=
  IsSmoothPeriodic.dt_eq_zero_of_notMem_Icc φ.support ht x

/-- `Icc φ.a φ.b` is contained in `Ioo 0 1`. -/
theorem Icc_subset_Ioo : Icc φ.a φ.b ⊆ Ioo 0 1 :=
  Set.Icc_subset_Ioo φ.a_pos φ.b_lt_one

/-- The time derivative of a test function is bounded. -/
theorem exists_bound_dt : ∃ C, 0 ≤ C ∧ ∀ t x, |dt φ t x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := φ.smooth.dt.exists_bound_of_support
    (a := φ.a) (b := φ.b) fun t ht => funext fun x => φ.dt_eq_zero ht x
  exact ⟨C, hC0, fun t x => by simpa using hC t x⟩

/-- The spatial partial derivatives of a test function are bounded. -/
theorem exists_bound_pd [DecidableEq ι] (i : ι) : ∃ C, 0 ≤ C ∧ ∀ t x, |pd i (φ t) x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (φ.smooth.pd i).exists_bound_of_support (a := φ.a) (b := φ.b)
    fun t ht => by
      funext x
      simp only [φ.support t ht]
      exact congrFun (pd_const (0 : ℝ) i) x
  exact ⟨C, hC0, fun t x => by simpa using hC t x⟩

end TestFunction

end ConvexIntegration

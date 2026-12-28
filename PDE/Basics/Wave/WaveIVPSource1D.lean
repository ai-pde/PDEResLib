/-
Copyright (c) 2026. All rights reserved.
Formalization of the 1D wave equation with a source term.

The inhomogeneous initial value problem on the whole line,

  u_tt - c² u_xx = f(x, t),   u(x, 0) = φ(x),   u_t(x, 0) = ψ(x),

is solved by the source-term extension of D'Alembert's formula

  u(x,t) = ½[φ(x+ct) + φ(x-ct)] + (1/2c) ∫_{x-ct}^{x+ct} ψ(s) ds
           + (1/2c) ∬_D f(y,τ) dy dτ,

where D is the domain of dependence of (x, t): the triangle with top point
(x, t) and base points (x ± ct, 0).  Duhamel's principle produces the
zero-data solution of the inhomogeneous problem as a time integral of a
family of homogeneous solutions.

Reference: Choksi, "Partial Differential Equations, A First Course",
AMS 2022, Section 3.6 (Theorem 3.2, Duhamel's Principle).
Source LaTeX: pde_latex/PDE/Basics/Wave/WaveIVPSource1D.tex
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.CompletePartialOrder
import PDE.Basics.Wave.WaveIVP1D

open MeasureTheory Real Set intervalIntegral

noncomputable section

namespace PDE.Basics.Wave.WaveIVPSource1D

/-! # The 1D wave equation with a source term

## Main declarations

* `IsSolutionWaveIVPSource1D` — classical solution predicate for the
  inhomogeneous whole-line IVP `u_tt - c²u_xx = f`, `u(·,0) = φ`,
  `u_t(·,0) = ψ`.
* `dependenceTriangle` — the domain of dependence of the point `(x, t)`.
* `dAlembertSource` — the source-term extension of D'Alembert's formula.
* `integral_dependenceTriangle` — the double integral over the domain of
  dependence as an iterated interval integral.
* `isSolution_eq_dAlembertSource` — Theorem 3.2: every classical solution
  is given by the extended D'Alembert formula.
* `duhamel_aux_hasDerivAt_endpoint`, `duhamel_aux_hasDerivAt_param`,
  `duhamel_aux_hasDerivAt_diagonal` — the moving-endpoint Leibniz rule for
  parametric primitives, split into endpoint, parameter, and diagonal parts.
* `contDiff_primitive_of_slice_contDiff` — joint `C²` regularity of the
  shifted Duhamel primitive `(x,t) ↦ ∫_0^t U x (t-s) s ds` for slice-`C²`
  kernels with vanishing initial values.
* `duhamel_principle_of_slice_contDiff` — Duhamel's principle in
  slice-regularity form: each fixed-`s` slice of `U` is `C²` and the
  `(x,τ)`-derivatives up to order 2 are jointly continuous.
* `duhamel_principle` — Duhamel's principle for the 1D wave equation, in
  the form `u(x,t) = ∫_0^t U(x, t-s, s) ds`, for jointly `C²` kernels.

## Conventions

Functions of space-time are curried, `u : ℝ → ℝ → ℝ` with `u x t`; time is
the second argument.  Partial derivatives are expressed with `deriv` in one
variable while the other is frozen, matching the convention of
`PDE.Basics.Heat`.  Classical regularity is imposed as joint `C²`
smoothness on all of `ℝ × ℝ` (the standard extension of "C² on the closed
upper half-plane" used throughout this library); the PDE itself is only
required where the informal problem poses it, `t > 0`.
-/

/-- `u` is a classical solution of the whole-line initial value problem for
the 1D wave equation with source term `f`, initial displacement `φ` and
initial velocity `ψ`:

  `u_tt - c² u_xx = f(x,t)` for `t > 0`,  `u(x,0) = φ(x)`,  `u_t(x,0) = ψ(x)`. -/
structure IsSolutionWaveIVPSource1D (c : ℝ) (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  /-- `u` is twice continuously differentiable jointly in `(x, t)`. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  /-- The inhomogeneous wave equation holds for positive times. -/
  waveEq : ∀ x t, 0 < t →
    deriv (deriv (u x)) t
      - c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = f x t
  /-- Initial displacement. -/
  init : ∀ x, u x 0 = φ x
  /-- Initial velocity. -/
  initVel : ∀ x, deriv (u x) 0 = ψ x

/-- The domain of dependence of the point `(x, t)` for propagation speed `c`:
the closed triangle in the `(y, τ)` plane with top vertex `(x, t)` and base
points `(x - ct, 0)`, `(x + ct, 0)`. -/
def dependenceTriangle (c x t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ t ∧
    x - c * (t - p.2) ≤ p.1 ∧ p.1 ≤ x + c * (t - p.2)}

/-- The source-term extension of D'Alembert's formula (Choksi (3.11)):

  `½[φ(x+ct) + φ(x-ct)] + (1/2c)∫_{x-ct}^{x+ct} ψ + (1/2c)∬_D f`,

with the double integral over the domain of dependence written as an
iterated interval integral. -/
def dAlembertSource (c : ℝ) (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (φ (x + c * t) + φ (x - c * t)) / 2
    + (1 / (2 * c)) * (∫ s in (x - c * t)..(x + c * t), ψ s)
    + (1 / (2 * c)) *
        (∫ s in (0 : ℝ)..t, ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s)

/-- The dependence triangle is compact: it is closed (four non-strict
inequalities among continuous functions) and contained in the compact
rectangle `[x - ct, x + ct] × [0, t]`. -/
private lemma isCompact_dependenceTriangle (c x t : ℝ) (hc : 0 < c)
    (_ht : 0 ≤ t) : IsCompact (dependenceTriangle c x t) := by
  have hclosed : IsClosed (dependenceTriangle c x t) := by
    have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} :=
      isClosed_le continuous_const continuous_snd
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ t} :=
      isClosed_le continuous_snd continuous_const
    have h3 : IsClosed {p : ℝ × ℝ | x - c * (t - p.2) ≤ p.1} :=
      isClosed_le (by fun_prop) continuous_fst
    have h4 : IsClosed {p : ℝ × ℝ | p.1 ≤ x + c * (t - p.2)} :=
      isClosed_le continuous_fst (by fun_prop)
    have : dependenceTriangle c x t
        = ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ t})
          ∩ ({p : ℝ × ℝ | x - c * (t - p.2) ≤ p.1}
            ∩ {p : ℝ × ℝ | p.1 ≤ x + c * (t - p.2)}) := by
      ext p
      simp [dependenceTriangle, Set.mem_ofPred_eq, and_assoc]
    rw [this]
    exact ((h1.inter h2).inter (h3.inter h4))
  have hsub : dependenceTriangle c x t
      ⊆ Set.Icc (x - c * t) (x + c * t) ×ˢ Set.Icc (0 : ℝ) t := by
    rintro ⟨y, s⟩ ⟨h0, hst, hl, hr⟩
    have hcs : c * (t - s) ≤ c * t :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    exact ⟨⟨by linarith, by linarith⟩, h0, hst⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The horizontal slice of the dependence triangle at height `s ∈ [0, t]`
is the closed interval `[x - c(t-s), x + c(t-s)]`. -/
private lemma dependenceTriangle_slice (c x t s : ℝ) (h0 : 0 ≤ s)
    (hst : s ≤ t) : {y : ℝ | (y, s) ∈ dependenceTriangle c x t}
      = Set.Icc (x - c * (t - s)) (x + c * (t - s)) := by
  ext y
  simp [dependenceTriangle, Set.mem_ofPred_eq, Set.mem_Icc, h0, hst, and_comm]

/-- The double integral of a continuous function over the domain of
dependence equals the iterated interval integral appearing in
`dAlembertSource` (Fubini over the triangle). -/
theorem integral_dependenceTriangle (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (x t : ℝ) (ht : 0 ≤ t) :
    ∫ p in dependenceTriangle c x t, f p.1 p.2
      = ∫ s in (0 : ℝ)..t, ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s := by
  have hK := isCompact_dependenceTriangle c x t hc ht
  have hmeas : MeasurableSet (dependenceTriangle c x t) :=
    hK.isClosed.measurableSet
  have hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2 := hf
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (dependenceTriangle c x t) volume :=
    hfc.continuousOn.integrableOn_compact hK
  have hind : Integrable
      ((dependenceTriangle c x t).indicator fun p : ℝ × ℝ ↦ f p.1 p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hmeas).mpr hint
  -- the sliced outer integrand: indicator of [0, t] of the inner interval integral
  have hslice : ∀ s : ℝ,
      (∫ y : ℝ, (dependenceTriangle c x t).indicator
        (fun p : ℝ × ℝ ↦ f p.1 p.2) (y, s))
      = (Set.Icc (0 : ℝ) t).indicator
          (fun s ↦ ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem hs]
      have h1 : ∀ y : ℝ, (dependenceTriangle c x t).indicator
          (fun p : ℝ × ℝ ↦ f p.1 p.2) (y, s)
          = (Set.Icc (x - c * (t - s)) (x + c * (t - s))).indicator
              (fun y ↦ f y s) y := by
        intro y
        rw [← dependenceTriangle_slice c x t s hs.1 hs.2]
        rfl
      have hord : x - c * (t - s) ≤ x + c * (t - s) := by
        have : 0 ≤ c * (t - s) := mul_nonneg hc.le (by linarith [hs.2])
        linarith
      simp_rw [h1]
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hord]
    · rw [Set.indicator_of_notMem hs]
      have h1 : ∀ y : ℝ, (dependenceTriangle c x t).indicator
          (fun p : ℝ × ℝ ↦ f p.1 p.2) (y, s) = 0 := by
        intro y
        apply Set.indicator_of_notMem
        intro hmem
        exact hs ⟨hmem.1, hmem.2.1⟩
      simp [h1]
  calc ∫ p in dependenceTriangle c x t, f p.1 p.2
      = ∫ p : ℝ × ℝ, (dependenceTriangle c x t).indicator
          (fun p : ℝ × ℝ ↦ f p.1 p.2) p :=
        (MeasureTheory.integral_indicator hmeas).symm
    _ = ∫ p : ℝ × ℝ, (dependenceTriangle c x t).indicator
          (fun p : ℝ × ℝ ↦ f p.1 p.2) p ∂(volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
    _ = ∫ s : ℝ, ∫ y : ℝ, (dependenceTriangle c x t).indicator
          (fun p : ℝ × ℝ ↦ f p.1 p.2) (y, s) :=
        MeasureTheory.integral_prod_symm _ hind
    _ = ∫ s : ℝ, (Set.Icc (0 : ℝ) t).indicator
          (fun s ↦ ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s) s := by
        simp_rw [hslice]
    _ = ∫ s in Set.Icc (0 : ℝ) t,
          ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s :=
        MeasureTheory.integral_indicator measurableSet_Icc
    _ = ∫ s in Set.Ioc (0 : ℝ) t,
          ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
    _ = ∫ s in (0 : ℝ)..t, ∫ y in (x - c * (t - s))..(x + c * (t - s)), f y s :=
        (intervalIntegral.integral_of_le ht).symm

-- Theorem 3.2 (isSolution_eq_dAlembertSource) is proved at end of file,
-- after the Duhamel infrastructure it depends on.

/-- Endpoint derivative of the parametric primitive: at fixed parameter `t`,
`a' ↦ ∫_0^{a'} v t s ds` differentiates to the integrand value `v t a`
(fundamental theorem of calculus, continuous integrand). -/
lemma duhamel_aux_hasDerivAt_endpoint (v : ℝ → ℝ → ℝ)
    (hv : Continuous (Function.uncurry v)) (t a : ℝ) :
    HasDerivAt (fun a' ↦ ∫ s in (0:ℝ)..a', v t s) (v t a) a := by
  have hslice : Continuous fun s ↦ v t s :=
    hv.comp (continuous_const.prodMk continuous_id)
  exact (hslice.integral_hasStrictDerivAt 0 a).hasDerivAt

/-- Parameter derivative at fixed endpoints: differentiation under the
interval integral, dominated locally by the sup of `|v'|` on a compact
rectangle. `v'` is the given slice derivative of `v` in its first
argument, assumed jointly continuous. -/
lemma duhamel_aux_hasDerivAt_param (v v' : ℝ → ℝ → ℝ)
    (hv : Continuous (Function.uncurry v))
    (hv' : Continuous (Function.uncurry v'))
    (hslice : ∀ s τ, HasDerivAt (fun σ ↦ v σ s) (v' τ s) τ)
    (a t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in (0:ℝ)..a, v τ s)
      (∫ s in (0:ℝ)..a, v' t s) t := by
  -- sup bound for `|v'|` on the compact rectangle `[t-1, t+1] × uIcc 0 a`
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := a))).exists_bound_of_continuousOn
    hv'.continuousOn
  have hs : Metric.ball t 1 ∈ nhds t := Metric.ball_mem_nhds t one_pos
  have hF_meas : ∀ᶠ τ in nhds t, AEStronglyMeasurable (fun s ↦ v τ s)
      (volume.restrict (Set.uIoc (0:ℝ) a)) :=
    Filter.Eventually.of_forall fun τ ↦
      ((hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
  have hF_int : IntervalIntegrable (fun s ↦ v t s) volume 0 a :=
    (hv.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 a
  have hF'_meas : AEStronglyMeasurable (fun s ↦ v' t s)
      (volume.restrict (Set.uIoc (0:ℝ) a)) :=
    ((hv'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0:ℝ) a → ∀ τ ∈ Metric.ball t 1,
      ‖v' τ s‖ ≤ C := by
    refine Filter.Eventually.of_forall fun s hsmem τ hτ ↦ ?_
    have hτ' : τ ∈ Set.Icc (t - 1) (t + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
      exact Set.mem_Icc.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    exact hC (τ, s) ⟨hτ', Set.uIoc_subset_uIcc hsmem⟩
  have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ C) volume 0 a :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0:ℝ) a → ∀ τ ∈ Metric.ball t 1,
      HasDerivAt (fun σ ↦ v σ s) (v' τ s) τ :=
    Filter.Eventually.of_forall fun s _ τ _ ↦ hslice s τ
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Diagonal derivative of the moving-endpoint parametric primitive:
`τ ↦ ∫_0^τ v τ s ds` differentiates to `v t t + ∫_0^t v' t s ds` — the
endpoint contribution plus the parameter contribution. -/
lemma duhamel_aux_hasDerivAt_diagonal (v v' : ℝ → ℝ → ℝ)
    (hv : Continuous (Function.uncurry v))
    (hv' : Continuous (Function.uncurry v'))
    (hslice : ∀ s τ, HasDerivAt (fun σ ↦ v σ s) (v' τ s) τ)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in (0:ℝ)..τ, v τ s)
      (v t t + ∫ s in (0:ℝ)..t, v' t s) t := by
  -- the two-variable primitive `f a τ = ∫_0^a v τ s ds` and its partial-derivative CLMs
  set F : ℝ → ℝ → ℝ := fun a τ ↦ ∫ s in (0:ℝ)..a, v τ s with hF
  set F₁ : ℝ → ℝ → (ℝ →L[ℝ] ℝ) :=
    fun a τ ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v τ a) with hF₁
  set F₂ : ℝ → ℝ → (ℝ →L[ℝ] ℝ) :=
    fun a τ ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (∫ s in (0:ℝ)..a, v' τ s) with hF₂
  -- endpoint partial (everywhere): FTC
  have df₁ : ∀ᶠ w in nhds ((t, t) : ℝ × ℝ),
      HasFDerivAt (F · w.2) (↿F₁ w) w.1 :=
    Filter.Eventually.of_forall fun w ↦
      (duhamel_aux_hasDerivAt_endpoint v hv w.2 w.1).hasFDerivAt
  -- parameter partial (everywhere): differentiation under the integral
  have df₂ : ∀ᶠ w in nhds ((t, t) : ℝ × ℝ),
      HasFDerivAt (F w.1 ·) (↿F₂ w) w.2 :=
    Filter.Eventually.of_forall fun w ↦
      (duhamel_aux_hasDerivAt_param v v' hv hv' hslice w.1 w.2).hasFDerivAt
  -- joint continuity of the endpoint partial
  have cf₁ : ContinuousAt (↿F₁) (t, t) := by
    have h : Continuous fun w : ℝ × ℝ ↦ v w.2 w.1 :=
      hv.comp (continuous_snd.prodMk continuous_fst)
    exact ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      h).continuousAt
  -- joint continuity of the parameter partial (continuity of the parametric primitive)
  have cf₂ : ContinuousAt (↿F₂) (t, t) := by
    have hprim : Continuous fun p : ℝ × ℝ ↦ ∫ s in (0:ℝ)..p.2, v' p.1 s :=
      intervalIntegral.continuous_parametric_primitive_of_continuous hv'
    have h : Continuous fun w : ℝ × ℝ ↦ ∫ s in (0:ℝ)..w.1, v' w.2 s :=
      hprim.comp (f := fun w : ℝ × ℝ ↦ (w.2, w.1)) (continuous_snd.prodMk continuous_fst)
    exact ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      h).continuousAt
  -- joint strict derivative of the two-variable primitive at `(t, t)`
  have hjoint := hasStrictFDerivAt_uncurry_coprod df₁ df₂ cf₁ cf₂
  -- compose with the diagonal `τ ↦ (τ, τ)`
  have hdiag : HasDerivAt (fun τ : ℝ ↦ ((τ, τ) : ℝ × ℝ)) (1, 1) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  have hcomp := hjoint.hasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ ((τ, τ) : ℝ × ℝ))
    t hdiag
  have hval : ((↿F₁ ((t, t) : ℝ × ℝ)).coprod (↿F₂ ((t, t) : ℝ × ℝ))) ((1 : ℝ), (1 : ℝ))
      = v t t + ∫ s in (0:ℝ)..t, v' t s := by
    show (F₁ t t) 1 + (F₂ t t) 1 = _
    simp [F₁, F₂]
  rw [← hval]
  exact hcomp

/-- Slice-derivative readoff in three variables, second coordinate: for a
function differentiable at `(x, τ, s)`, the `τ`-slice differentiates to the
joint `fderiv` applied to the direction `(0, 1, 0)`. -/
private lemma hasDerivAt_slice_t3 {G : ℝ × ℝ × ℝ → ℝ} {x τ s : ℝ}
    (hd : DifferentiableAt ℝ G (x, τ, s)) :
    HasDerivAt (fun σ ↦ G (x, σ, s)) (fderiv ℝ G (x, τ, s) (0, 1, 0)) τ := by
  have hcurve : HasDerivAt (fun σ : ℝ ↦ ((x, σ, s) : ℝ × ℝ × ℝ))
      ((0 : ℝ), (1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_const τ x).prodMk ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s))
  exact hd.hasFDerivAt.comp_hasDerivAt τ hcurve

/-- Slice-derivative readoff in three variables, first coordinate: for a
function differentiable at `(x, τ, s)`, the `x`-slice differentiates to the
joint `fderiv` applied to the direction `(1, 0, 0)`. -/
private lemma hasDerivAt_slice_x3 {G : ℝ × ℝ × ℝ → ℝ} {x τ s : ℝ}
    (hd : DifferentiableAt ℝ G (x, τ, s)) :
    HasDerivAt (fun y ↦ G (y, τ, s)) (fderiv ℝ G (x, τ, s) (1, 0, 0)) x := by
  have hcurve : HasDerivAt (fun y : ℝ ↦ ((y, τ, s) : ℝ × ℝ × ℝ))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x τ).prodMk (hasDerivAt_const x s))
  exact hd.hasFDerivAt.comp_hasDerivAt x hcurve

private lemma hasDerivAt_slice_t2 {G : ℝ × ℝ → ℝ} {x τ : ℝ}
    (hd : DifferentiableAt ℝ G (x, τ)) :
    HasDerivAt (fun σ ↦ G (x, σ)) (fderiv ℝ G (x, τ) (0, 1)) τ := by
  have hcurve : HasDerivAt (fun σ : ℝ ↦ ((x, σ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
  exact hd.hasFDerivAt.comp_hasDerivAt τ hcurve

private lemma hasDerivAt_slice_x2 {G : ℝ × ℝ → ℝ} {x τ : ℝ}
    (hd : DifferentiableAt ℝ G (x, τ)) :
    HasDerivAt (fun y ↦ G (y, τ)) (fderiv ℝ G (x, τ) (1, 0)) x := by
  have hcurve : HasDerivAt (fun y : ℝ ↦ ((y, τ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x τ)
  exact hd.hasFDerivAt.comp_hasDerivAt x hcurve

/- Planner strategy (lem:duhamel-aux-primitive3):
- Write `G x τ s := U x (τ - s) s`. The diagonal vanishes:
  `G x τ τ = U x 0 τ = 0` by `hU0` — the load-bearing fact that makes the
  statement true (the previous unshifted general form was FALSE: ∂ₜ² of the
  primitive contains d/dt g(x,t,t), which needs s-regularity we don't have).
- ∂t u at fixed x: `duhamel_aux_hasDerivAt_diagonal` (in-file) with
  `v τ s := U x (τ-s) s`, `v' τ s := deriv (fun σ ↦ U x σ s) (τ-s)`;
  the boundary term `v t t = 0` by `hU0`, so
  `∂t u = ∫_0^t (∂_τU)(x,t-s,s) ds`. The closed `waveEq` field of
  `duhamel_principle_of_slice_contDiff` below already builds exactly these
  `hslice_v`/`hslice_w` kits — copy them.
- ∂x u at fixed t: fixed endpoint, `duhamel_aux_hasDerivAt_param` with
  `v x' s := U x' (t-s) s` — `∂x u = ∫_0^t (∂_xU)(x,t-s,s) ds`.
- Second order: same two lemmas once more on the two first partials.
  `∂tt u = (∂_τU)(x,0,t) + ∫_0^t (∂_ττU)(x,t-s,s) ds` (the boundary term is
  only EVALUATED, never differentiated — needs `hUt_cont`, not more
  regularity); `∂xt u`, `∂xx u` by param. For `∂t(∂x u)` the integrand's
  τ-slice derivative is `∂_τ∂_xU`, the OTHER mixed order — swap to
  `hUxt_cont`'s `∂_x∂_τU` by Schwarz on each C² fixed-s slice:
  `second_derivative_symmetric` [verified iter-011,
  `Analysis/Calculus/FDeriv/Symmetric.lean:482`] or
  `ContDiffAt.isSymmSndFDerivAt` [:533], read off along the
  `hasDerivAt_slice_t3`/`_x3` patterns already in-file.
- Joint continuity of every term: evaluation terms compose `hU*_cont` with
  continuous maps (e.g. `(x,t) ↦ (x,0,t)`); integral terms =
  `intervalIntegral.continuous_parametric_primitive_of_continuous`
  [verified, `MeasureTheory/Integral/DominatedConvergence.lean:494`;
  `[IsLocallyFiniteMeasure]` — volume qualifies] composed with the shift
  embedding `(x,τ,s) ↦ (x,τ-s,s)` readoffs (`fun_prop`).
- C¹→C² assembly: `hasStrictFDerivAt_uncurry_coprod` [verified,
  `FDeriv/Partial.lean:59`] — BINARY and `(x,t)` IS a pair now (no
  3-variable nesting needed, unlike the old false route);
  `contDiff_succ_iff_fderiv` [`ContDiff/Defs.lean:1256`],
  `contDiff_one_iff_fderiv` [:1262], package derivative CLMs with
  `ContinuousLinearMap.coprod` of `.smulRight` pieces, mirroring
  `duhamel_aux_hasDerivAt_diagonal`'s F₁/F₂ pattern.
- v4.33 traps (carried): `⊤` means ω — `contDiffAt_infty.mp h k`, never
  `.of_le`; `.smulRightL` dot-notation dies on StrongDual coercion — write
  `StrongDual.smulRightL ℝ ℝ ℝ` explicitly; filter is `nhds`,
  not `𝓝`; coprod-CLM value goals need
  `show (F₁ t t) 1 + (F₂ t t) 1 = _` before `simp`. -/
set_option maxHeartbeats 800000 in
/-- **Joint `C²` regularity of the shifted Duhamel primitive.** For
`U : ℝ → ℝ → ℝ → ℝ` with each fixed-`s` slice `(x,τ) ↦ U x τ s` of class
`C²`, with `U` and its `(x,τ)`-partials up to order 2 jointly continuous
in `(x,τ,s)`, and with vanishing initial values `U x 0 s = 0`, the map
`(x,t) ↦ ∫_0^t U x (t-s) s ds` is jointly `C²`. The `hU0` hypothesis kills
the diagonal boundary term (`U x 0 t = 0`) that made the previous general
(unshifted) form of this lemma false. The hypotheses are verbatim those of
`duhamel_principle_of_slice_contDiff`, whose `contDiff` field consumes this
lemma with no reshaping. -/
lemma contDiff_primitive_of_slice_contDiff (U : ℝ → ℝ → ℝ → ℝ)
    (hUslice : ∀ s, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 s))
    (hUcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2))
    (hUt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun σ ↦ U p.1 σ p.2.2) p.2.1))
    (hUx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ U y p.2.1 p.2.2) p.1))
    (hUtt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (deriv (fun σ ↦ U p.1 σ p.2.2)) p.2.1))
    (hUxx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun z ↦ U z p.2.1 p.2.2) y) p.1))
    (hUxt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun σ ↦ U y σ p.2.2) p.2.1) p.1))
    (hU0 : ∀ s x, U x 0 s = 0) :
    ContDiff ℝ 2 (Function.uncurry fun x t ↦ ∫ s in (0 : ℝ)..t, U x (t - s) s) := by
  -- Main function
  set F : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..p.2, U p.1 (p.2 - s) s with hF_def
  -- === Shift embeddings ===
  have hemb_t : ∀ x : ℝ, Continuous fun p : ℝ × ℝ ↦ ((x, p.1 - p.2, p.2) : ℝ × ℝ × ℝ) :=
    fun _ ↦ by fun_prop
  have hemb_x : ∀ t : ℝ, Continuous fun p : ℝ × ℝ ↦ ((p.1, t - p.2, p.2) : ℝ × ℝ × ℝ) :=
    fun _ ↦ by fun_prop
  -- === Slice C² facts ===
  have hgC2_t : ∀ x s : ℝ, ContDiff ℝ 2 (fun σ ↦ U x σ s) := fun x s ↦
    (hUslice s).comp (f := fun σ ↦ (x, σ)) (contDiff_const.prodMk contDiff_id)
  have hgC2_x : ∀ τ s : ℝ, ContDiff ℝ 2 (fun y ↦ U y τ s) := fun τ s ↦
    (hUslice s).comp (f := fun y ↦ (y, τ)) (contDiff_id.prodMk contDiff_const)
  -- === Continuity of shifted integrand families ===
  -- For t-diagonal: v(τ,s) = U x (τ-s) s, v'(τ,s) = ∂_τU x (τ-s) s, etc.
  have hv_t : ∀ x, Continuous (Function.uncurry fun τ s : ℝ ↦ U x (τ - s) s) :=
    fun x ↦ hUcont.comp (hemb_t x)
  have hv'_t : ∀ x, Continuous (Function.uncurry fun τ s : ℝ ↦
      deriv (fun σ ↦ U x σ s) (τ - s)) := fun x ↦ hUt_cont.comp (hemb_t x)
  have hw'_t : ∀ x, Continuous (Function.uncurry fun τ s : ℝ ↦
      deriv (deriv (fun σ ↦ U x σ s)) (τ - s)) := fun x ↦ hUtt_cont.comp (hemb_t x)
  -- For x-param: v(z,s) = U z (t-s) s, v'(z,s) = ∂_xU z (t-s) s, etc.
  have hv_x : ∀ t, Continuous (Function.uncurry fun z s : ℝ ↦ U z (t - s) s) :=
    fun t ↦ hUcont.comp (hemb_x t)
  have hv'_x : ∀ t, Continuous (Function.uncurry fun z s : ℝ ↦
      deriv (fun y ↦ U y (t - s) s) z) := fun t ↦ hUx_cont.comp (hemb_x t)
  have hw'_x : ∀ t, Continuous (Function.uncurry fun z s : ℝ ↦
      deriv (fun y ↦ deriv (fun z' ↦ U z' (t - s) s) y) z) :=
    fun t ↦ hUxx_cont.comp (hemb_x t)
  -- For t-diagonal of ∂_τU: v(τ,s) = ∂_τU x (τ-s) s, v'(τ,s) = ∂_ττU x (τ-s) s
  -- For x-param of ∂_τU: v(z,s) = ∂_τU z (t-s) s, v'(z,s) = ∂_x∂_τU z (t-s) s
  have hv_Ut_x : ∀ t, Continuous (Function.uncurry fun z s : ℝ ↦
      deriv (fun σ ↦ U z σ s) (t - s)) := fun t ↦ hUt_cont.comp (hemb_x t)
  have hv'_Ut_x : ∀ t, Continuous (Function.uncurry fun z s : ℝ ↦
      deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (t - s)) z) :=
    fun t ↦ hUxt_cont.comp (hemb_x t)
  -- For t-diagonal of ∂_xU: v(τ,s) = ∂_xU x (τ-s) s, v'(τ,s) = ∂_τ∂_xU x (τ-s) s
  -- We need Schwarz: ∂_τ(∂_xU) = ∂_x(∂_τU) since each slice is C²
  have hSchwarz : ∀ x τ s, deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) τ =
      deriv (fun y ↦ deriv (fun σ ↦ U y σ s) τ) x := by
    intro x τ s
    have hC2 := hUslice s
    -- The uncurried function f(x,τ) = U x τ s is C²
    set f : ℝ × ℝ → ℝ := fun p ↦ U p.1 p.2 s
    have hfC2 : ContDiff ℝ 2 f := hC2
    -- fderiv of f at (x,τ) applied to (1,0) = ∂_x U
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) :=
      (hfC2.fderiv_right (m := 1) (by norm_num))
    have hDiffF : ∀ p : ℝ × ℝ, DifferentiableAt ℝ f p :=
      fun p ↦ (hfC2.differentiable (by norm_num)) p
    have hDiffF' : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fderiv ℝ f) p :=
      fun p ↦ (hf'.differentiable one_ne_zero) p
    -- ∂_x U x τ s = fderiv ℝ f (x,τ) (1,0)
    have E_x : ∀ a b, deriv (fun y ↦ U y b s) a = fderiv ℝ f (a, b) (1, 0) := by
      intro a b
      exact (hasDerivAt_slice_x2 (G := f) (hDiffF (a, b))).deriv
    -- ∂_τ U x τ s = fderiv ℝ f (x,τ) (0,1)
    have E_t : ∀ a b, deriv (fun σ ↦ U a σ s) b = fderiv ℝ f (a, b) (0, 1) := by
      intro a b
      exact (hasDerivAt_slice_t2 (G := f) (hDiffF (a, b))).deriv
    -- ∂_τ(∂_x U) x τ s = fderiv of (fderiv f · (1,0)) at (x,τ) applied to (0,1)
    have E_tx : deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) τ =
        fderiv ℝ (fun p ↦ fderiv ℝ f p (1, 0)) (x, τ) (0, 1) := by
      have h_eq : (fun σ ↦ deriv (fun y ↦ U y σ s) x) =
          fun σ ↦ fderiv ℝ f (x, σ) (1, 0) := funext fun σ ↦ E_x x σ
      rw [h_eq]
      have hG : (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) =
          (fun L ↦ L (1, 0)) ∘ (fderiv ℝ f) := rfl
      have hGdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) (x, τ) :=
        ((hf'.clm_apply contDiff_const).differentiable one_ne_zero) (x, τ)
      exact (hasDerivAt_slice_t2 (G := fun p ↦ fderiv ℝ f p (1, 0)) hGdiff).deriv
    -- ∂_x(∂_τ U) x τ s = fderiv of (fderiv f · (0,1)) at (x,τ) applied to (1,0)
    have E_xt : deriv (fun y ↦ deriv (fun σ ↦ U y σ s) τ) x =
        fderiv ℝ (fun p ↦ fderiv ℝ f p (0, 1)) (x, τ) (1, 0) := by
      have h_eq : (fun y ↦ deriv (fun σ ↦ U y σ s) τ) =
          fun y ↦ fderiv ℝ f (y, τ) (0, 1) := funext fun y ↦ E_t y τ
      rw [h_eq]
      have hGdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) (x, τ) :=
        ((hf'.clm_apply contDiff_const).differentiable one_ne_zero) (x, τ)
      exact (hasDerivAt_slice_x2 (G := fun p ↦ fderiv ℝ f p (0, 1)) hGdiff).deriv
    -- By Schwarz symmetry for C² functions
    rw [E_tx, E_xt]
    -- Use second_derivative_symmetric with the full C² hypothesis
    have hf_diff : ∀ y, HasFDerivAt f (fderiv ℝ f y) y :=
      fun y ↦ (hDiffF y).hasFDerivAt
    have hf'_diff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (x, τ)) (x, τ) :=
      (hDiffF' (x, τ)).hasFDerivAt
    have key := second_derivative_symmetric hf_diff hf'_diff (0, 1) (1, 0)
    -- key: fderiv ℝ (fderiv ℝ f) (x,τ) (0,1) (1,0) = fderiv ℝ (fderiv ℝ f) (x,τ) (1,0) (0,1)
    -- Relate fderiv of (fderiv f · v) to fderiv(fderiv f) · v using clm_apply/fderiv linearity
    -- For a C¹ map g : X → (E →L[ℝ] F) and constant v : E,
    -- fderiv (fun x ↦ g x v) = fderiv g x · v (by linearity of CLM application)
    have hrel : ∀ v w : ℝ × ℝ,
        fderiv ℝ (fun p ↦ fderiv ℝ f p v) (x, τ) w =
        fderiv ℝ (fderiv ℝ f) (x, τ) w v := by
      intro v w
      have hg : (fun p ↦ fderiv ℝ f p v) =
          (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ f) := rfl
      have hchain := fderiv_comp (x := (x, τ))
        (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt (hDiffF' (x, τ))
      rw [hg, hchain]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    linarith [hrel (1, 0) (0, 1), hrel (0, 1) (1, 0), key]
  -- Continuity of ∂_τ(∂_xU) via Schwarz = ∂_x(∂_τU)
  have hv'_Ux_t_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun σ ↦ deriv (fun y ↦ U y σ p.2.2) p.1) p.2.1) := by
    have h_eq : (fun p : ℝ × ℝ × ℝ ↦
        deriv (fun σ ↦ deriv (fun y ↦ U y σ p.2.2) p.1) p.2.1) =
        (fun p : ℝ × ℝ × ℝ ↦
        deriv (fun y ↦ deriv (fun σ ↦ U y σ p.2.2) p.2.1) p.1) :=
      funext fun p ↦ hSchwarz p.1 p.2.1 p.2.2
    rw [h_eq]
    exact hUxt_cont
  have hv'_Ux_t : ∀ x, Continuous (Function.uncurry fun τ s : ℝ ↦
      deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) τ) := by
    intro x
    have hemb : Continuous fun p : ℝ × ℝ ↦ ((x, p.1, p.2) : ℝ × ℝ × ℝ) := by fun_prop
    exact hv'_Ux_t_cont.comp hemb
  -- === HasDerivAt facts for slice differentiation ===
  -- τ-slice: HasDerivAt (fun σ ↦ U x (σ-s) s) (∂_τU x (τ-s) s) τ
  have hslice_t : ∀ x s τ : ℝ, HasDerivAt (fun σ ↦ U x (σ - s) s)
      (deriv (fun σ ↦ U x σ s) (τ - s)) τ := by
    intro x s τ
    have h1 : HasDerivAt (fun σ ↦ U x σ s)
        (deriv (fun σ ↦ U x σ s) (τ - s)) (τ - s) :=
      (((hgC2_t x s).differentiable (by norm_num)) (τ - s)).hasDerivAt
    have h3 := h1.comp (h := fun σ ↦ σ - s) τ ((hasDerivAt_id' τ).sub_const s)
    simp only [Function.comp_def, mul_one] at h3
    exact h3
  -- x-slice: HasDerivAt (fun y ↦ U y (t-s) s) (∂_xU y (t-s) s) y
  have hslice_x : ∀ t s y : ℝ, HasDerivAt (fun z ↦ U z (t - s) s)
      (deriv (fun z ↦ U z (t - s) s) y) y :=
    fun t s y ↦ (((hgC2_x (t - s) s).differentiable (by norm_num)) y).hasDerivAt
  -- τ-slice of ∂_τU: HasDerivAt (fun σ ↦ ∂_τU x (σ-s) s) (∂_ττU x (τ-s) s) τ
  have hslice_tt : ∀ x s τ : ℝ, HasDerivAt (fun σ ↦ deriv (fun σ' ↦ U x σ' s) (σ - s))
      (deriv (deriv (fun σ ↦ U x σ s)) (τ - s)) τ := by
    intro x s τ
    have hg1 : ContDiff ℝ 1 (deriv (fun σ ↦ U x σ s)) := (hgC2_t x s).deriv'
    have h1 : HasDerivAt (deriv (fun σ ↦ U x σ s))
        (deriv (deriv (fun σ ↦ U x σ s)) (τ - s)) (τ - s) :=
      ((hg1.differentiable one_ne_zero) (τ - s)).hasDerivAt
    have h3 := h1.comp (h := fun σ ↦ σ - s) τ ((hasDerivAt_id' τ).sub_const s)
    simp only [Function.comp_def, mul_one] at h3
    exact h3
  -- x-slice of ∂_xU: HasDerivAt (fun y ↦ ∂_xU y (t-s) s) (∂_xxU y (t-s) s) y
  have hslice_xx : ∀ t s y : ℝ, HasDerivAt (fun z ↦ deriv (fun z' ↦ U z' (t - s) s) z)
      (deriv (fun y' ↦ deriv (fun z' ↦ U z' (t - s) s) y') y) y := by
    intro t s y
    have hg1 : ContDiff ℝ 1 (deriv (fun z ↦ U z (t - s) s)) := (hgC2_x (t - s) s).deriv'
    exact ((hg1.differentiable one_ne_zero) y).hasDerivAt
  -- x-slice of ∂_τU: HasDerivAt (fun y ↦ ∂_τU y (t-s) s) (∂_x∂_τU y (t-s) s) y
  have hslice_xt : ∀ t s y : ℝ, HasDerivAt (fun z ↦ deriv (fun σ ↦ U z σ s) (t - s))
      (deriv (fun y' ↦ deriv (fun σ ↦ U y' σ s) (t - s)) y) y := by
    intro t s y
    -- Use the slice C² fact: (z,τ) ↦ U z τ s is C², so τ ↦ ∂_x U z τ s is C¹ in z
    -- ∂_τ U z (t-s) s = fderiv (U · · s) (z, t-s) (0, 1)
    -- So (fun z ↦ ∂_τ U z (t-s) s) = (fun z ↦ fderiv (U · · s) (z, t-s) (0, 1))
    -- which is differentiable in z since the fderiv of a C² function is C¹
    set f := fun p : ℝ × ℝ ↦ U p.1 p.2 s
    have hfC2 : ContDiff ℝ 2 f := hUslice s
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hfC2.fderiv_right (m := 1) (by norm_num)
    have hG_eq : (fun z ↦ deriv (fun σ ↦ U z σ s) (t - s)) =
        fun z ↦ fderiv ℝ f (z, t - s) (0, 1) := by
      funext z
      have hd : DifferentiableAt ℝ f (z, t - s) := (hfC2.differentiable (by norm_num)) _
      exact (hasDerivAt_slice_t2 (G := f) hd).deriv
    rw [hG_eq]
    have hGdiff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ f (z, t - s) (0, 1)) y := by
      have : (fun z ↦ fderiv ℝ f (z, t - s) (0, 1)) =
          (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) ∘ (fun z ↦ (z, t - s)) := rfl
      rw [this]
      apply DifferentiableAt.comp
      · exact ((hf'.clm_apply contDiff_const).differentiable one_ne_zero) _
      · exact differentiableAt_id.prodMk (differentiableAt_const _)
    exact hGdiff.hasDerivAt
  -- τ-slice of ∂_xU: HasDerivAt (fun σ ↦ ∂_xU x (σ-s) s) (∂_τ∂_xU x (τ-s) s) τ
  -- By Schwarz, ∂_τ∂_xU = ∂_x∂_τU
  have hslice_tx : ∀ x s τ : ℝ, HasDerivAt (fun σ ↦ deriv (fun y ↦ U y (σ - s) s) x)
      (deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) (τ - s)) τ := by
    intro x s τ
    -- deriv (fun y ↦ U y σ s) x as a function of σ
    set g := fun σ ↦ deriv (fun y ↦ U y σ s) x
    -- g is differentiable: it's the x-partial of U evaluated at x, as a function of σ
    -- From the C² slice, this function is C¹
    set f := fun p : ℝ × ℝ ↦ U p.1 p.2 s
    have hfC2 : ContDiff ℝ 2 f := hUslice s
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hfC2.fderiv_right (m := 1) (by norm_num)
    have hg_eq : g = fun σ ↦ fderiv ℝ f (x, σ) (1, 0) := by
      funext σ
      have hd : DifferentiableAt ℝ f (x, σ) := (hfC2.differentiable (by norm_num)) _
      exact (hasDerivAt_slice_x2 (G := f) hd).deriv
    have hg_diff : Differentiable ℝ g := by
      rw [hg_eq]
      intro σ
      have : (fun σ ↦ fderiv ℝ f (x, σ) (1, 0)) =
          (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) ∘ (fun σ ↦ (x, σ)) := rfl
      rw [this]
      apply DifferentiableAt.comp
      · exact ((hf'.clm_apply contDiff_const).differentiable one_ne_zero) _
      · exact (differentiableAt_const _).prodMk differentiableAt_id
    have h1 : HasDerivAt g (deriv g (τ - s)) (τ - s) := (hg_diff (τ - s)).hasDerivAt
    have h3 := h1.comp (h := fun σ ↦ σ - s) τ ((hasDerivAt_id' τ).sub_const s)
    simp only [Function.comp_def, mul_one] at h3
    exact h3
  -- === FIRST DERIVATIVES of F ===
  -- ∂_t F(x,t) = ∫_0^t ∂_τU x (t-s) s ds  (boundary term U x 0 t = 0 by hU0)
  have hDt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ ∫ s in (0:ℝ)..τ, U x (τ - s) s)
      (∫ s in (0:ℝ)..t, deriv (fun σ ↦ U x σ s) (t - s)) t := by
    intro x t
    have hd := duhamel_aux_hasDerivAt_diagonal _ _ (hv_t x) (hv'_t x) (hslice_t x) t
    simp [hU0] at hd
    exact hd
  -- ∂_x F(x,t) = ∫_0^t ∂_xU x (t-s) s ds
  have hDx : ∀ x t : ℝ, HasDerivAt (fun y ↦ ∫ s in (0:ℝ)..t, U y (t - s) s)
      (∫ s in (0:ℝ)..t, deriv (fun y ↦ U y (t - s) s) x) x := by
    intro x t
    exact duhamel_aux_hasDerivAt_param _ _ (hv_x t) (hv'_x t) (hslice_x t) t x
  -- Define the scalar partial derivative functions
  set Ft : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0:ℝ)..p.2, deriv (fun σ ↦ U p.1 σ s) (p.2 - s) with hFt_def
  set Fx : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0:ℝ)..p.2, deriv (fun y ↦ U y (p.2 - s) s) p.1 with hFx_def
  -- Continuity of Ft and Fx
  have hFt_cont : Continuous Ft := by
    have : Ft = fun p : ℝ × ℝ ↦ ∫ s in (0:ℝ)..p.2,
        (Function.uncurry fun τ s' : ℝ ↦ deriv (fun σ ↦ U p.1 σ s') (τ - s')) (p.2, s) := by
      ext p; simp [Ft]
    -- Use continuous_parametric_primitive_of_continuous
    show Continuous fun p : ℝ × ℝ ↦ ∫ s in (0:ℝ)..p.2, deriv (fun σ ↦ U p.1 σ s) (p.2 - s)
    -- The integrand is (x,t,s) ↦ ∂_τU(x, t-s, s), jointly continuous
    have hUt_shift : Continuous (Function.uncurry fun (xt : ℝ × ℝ) (s : ℝ) ↦
        deriv (fun σ ↦ U xt.1 σ s) (xt.2 - s)) := by
      have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1, p.1.2 - p.2, p.2) : ℝ × ℝ × ℝ)) :=
        by fun_prop
      exact hUt_cont.comp hemb
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous hUt_shift).comp
      (f := fun p : ℝ × ℝ ↦ (p, p.2)) (continuous_id.prodMk continuous_snd)
  have hFx_cont : Continuous Fx := by
    show Continuous fun p : ℝ × ℝ ↦ ∫ s in (0:ℝ)..p.2, deriv (fun y ↦ U y (p.2 - s) s) p.1
    have hUx_shift : Continuous (Function.uncurry fun (xt : ℝ × ℝ) (s : ℝ) ↦
        deriv (fun y ↦ U y (xt.2 - s) s) xt.1) := by
      have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1, p.1.2 - p.2, p.2) : ℝ × ℝ × ℝ)) :=
        by fun_prop
      exact hUx_cont.comp hemb
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous hUx_shift).comp
      (f := fun p : ℝ × ℝ ↦ (p, p.2)) (continuous_id.prodMk continuous_snd)
  -- === HasFDerivAt for F at every point ===
  -- F' p = coprod of smulRight (Fx p) and smulRight (Ft p)
  set F' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) :=
    fun p ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (Fx p)).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight (Ft p))
  have hHasFDeriv : ∀ p : ℝ × ℝ, HasFDerivAt F (F' p) p := by
    intro ⟨x, t⟩
    -- Use hasStrictFDerivAt_uncurry_coprod on F viewed as f(x, t)
    -- Need curried versions for the theorem to unify
    set Fc : ℝ → ℝ → ℝ := fun x' t' ↦ F (x', t')
    set f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x' t' ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (Fx (x', t'))
    set f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x' t' ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (Ft (x', t'))
    -- partial in x at fixed t
    have df_x : ∀ᶠ w in nhds ((x, t) : ℝ × ℝ),
        HasFDerivAt (Fc · w.2) (↿f₁ w) w.1 := by
      apply Filter.Eventually.of_forall
      intro ⟨x', t'⟩
      exact (hDx x' t').hasFDerivAt
    -- partial in t at fixed x
    have df_t : ∀ᶠ w in nhds ((x, t) : ℝ × ℝ),
        HasFDerivAt (Fc w.1 ·) (↿f₂ w) w.2 := by
      apply Filter.Eventually.of_forall
      intro ⟨x', t'⟩
      exact (hDt x' t').hasFDerivAt
    -- continuity of the partial CLMs
    have cf_x : ContinuousAt (↿f₁) (x, t) :=
      ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        hFx_cont).continuousAt
    have cf_t : ContinuousAt (↿f₂) (x, t) :=
      ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        hFt_cont).continuousAt
    exact (hasStrictFDerivAt_uncurry_coprod df_x df_t cf_x cf_t).hasFDerivAt
  -- === SECOND DERIVATIVES: show Ft is C¹ and Fx is C¹ ===
  -- Second t-derivative of Ft: ∂_t(Ft)(x,t) = ∂_τU(x,0,t) + ∫_0^t ∂_ττU(x,t-s,s) ds
  have hDt_Ft : ∀ x t : ℝ, HasDerivAt (fun τ ↦ Ft (x, τ))
      (deriv (fun σ ↦ U x σ t) 0 + ∫ s in (0:ℝ)..t, deriv (deriv (fun σ ↦ U x σ s)) (t - s)) t := by
    intro x t
    show HasDerivAt (fun τ ↦ ∫ s in (0:ℝ)..τ, deriv (fun σ ↦ U x σ s) (τ - s))
      (deriv (fun σ ↦ U x σ t) 0 + ∫ s in (0:ℝ)..t, deriv (deriv (fun σ ↦ U x σ s)) (t - s)) t
    -- Apply diagonal Leibniz to v(τ,s) = ∂_τU x (τ-s) s, v'(τ,s) = ∂_ττU x (τ-s) s
    have hv_here := hv'_t x
    have hw_here := hw'_t x
    have hslice_here := hslice_tt x
    -- The boundary value is ∂_τU(x, t-t, t) = ∂_τU(x, 0, t)
    have := duhamel_aux_hasDerivAt_diagonal
      (fun τ s ↦ deriv (fun σ ↦ U x σ s) (τ - s))
      (fun τ s ↦ deriv (deriv (fun σ ↦ U x σ s)) (τ - s))
      hv_here hw_here (fun s τ ↦ hslice_here s τ) t
    simp only [sub_self] at this
    exact this
  -- Second x-derivative of Ft: ∂_x(Ft)(x,t) = ∫_0^t ∂_x∂_τU(x,t-s,s) ds
  have hDx_Ft : ∀ x t : ℝ, HasDerivAt (fun y ↦ Ft (y, t))
      (∫ s in (0:ℝ)..t, deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (t - s)) x) x := by
    intro x t
    show HasDerivAt (fun y ↦ ∫ s in (0:ℝ)..t, deriv (fun σ ↦ U y σ s) (t - s))
      (∫ s in (0:ℝ)..t, deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (t - s)) x) x
    exact duhamel_aux_hasDerivAt_param _ _ (hv_Ut_x t) (hv'_Ut_x t) (hslice_xt t) t x
  -- Second t-derivative of Fx: ∂_t(Fx)(x,t) = ∂_xU(x,0,t) + ∫_0^t ∂_τ∂_xU(x,t-s,s) ds
  -- By Schwarz, ∂_τ∂_xU = ∂_x∂_τU
  have hDt_Fx : ∀ x t : ℝ, HasDerivAt (fun τ ↦ Fx (x, τ))
      (deriv (fun y ↦ U y 0 t) x + ∫ s in (0:ℝ)..t, deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) (t - s)) t := by
    intro x t
    show HasDerivAt (fun τ ↦ ∫ s in (0:ℝ)..τ, deriv (fun y ↦ U y (τ - s) s) x)
      (deriv (fun y ↦ U y 0 t) x + ∫ s in (0:ℝ)..t, deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) (t - s)) t
    -- Apply diagonal Leibniz to v(τ,s) = ∂_xU x (τ-s) s, v'(τ,s) = ∂_τ(∂_xU) x (τ-s) s
    have hv_here := hv'_x t  -- wrong, need as function of τ not t
    -- Actually need: v(τ,s) = (fun (τ,s) ↦ deriv (fun y ↦ U y (τ-s) s) x)
    -- which is Continuous (uncurry (fun τ s ↦ deriv (fun y ↦ U y (τ-s) s) x))
    have hv_here' : Continuous (Function.uncurry fun τ s : ℝ ↦ deriv (fun y ↦ U y (τ - s) s) x) := by
      have hemb : Continuous fun p : ℝ × ℝ ↦ ((x, p.1 - p.2, p.2) : ℝ × ℝ × ℝ) := hemb_t x
      exact hUx_cont.comp hemb
    -- v'(τ,s) = deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) (τ-s)
    -- jointly continuous: compose hv'_Ux_t with (τ,s) ↦ (τ-s, s)
    have hw_here' : Continuous (Function.uncurry fun τ s : ℝ ↦
        deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x) (τ - s)) :=
      (hv'_Ux_t x).comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
    have := duhamel_aux_hasDerivAt_diagonal _ _ hv_here' hw_here' (fun s τ ↦ hslice_tx x s τ) t
    convert this using 2
    simp
  -- Second x-derivative of Fx: ∂_x(Fx)(x,t) = ∫_0^t ∂_xxU(x,t-s,s) ds
  have hDx_Fx : ∀ x t : ℝ, HasDerivAt (fun y ↦ Fx (y, t))
      (∫ s in (0:ℝ)..t, deriv (fun y' ↦ deriv (fun z ↦ U z (t - s) s) y') x) x := by
    intro x t
    show HasDerivAt (fun y ↦ ∫ s in (0:ℝ)..t, deriv (fun z ↦ U z (t - s) s) y)
      (∫ s in (0:ℝ)..t, deriv (fun y' ↦ deriv (fun z ↦ U z (t - s) s) y') x) x
    exact duhamel_aux_hasDerivAt_param _ _ (hv'_x t) (hw'_x t) (hslice_xx t) t x
  -- === Continuity of all four second partial derivatives ===
  -- ∂_t(Ft): ∂_τU(x,0,t) + ∫_0^t ∂_ττU(x,t-s,s) ds
  have hcont_DtFt : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun σ ↦ U p.1 σ p.2) 0 +
      ∫ s in (0:ℝ)..p.2, deriv (deriv (fun σ ↦ U p.1 σ s)) (p.2 - s)) := by
    refine Continuous.fun_add ?_ ?_
    · -- ∂_τU(x,0,t): compose hUt_cont with (x,t) ↦ (x,0,t)
      exact hUt_cont.comp (f := fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ), p.2))
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · -- ∫_0^t ∂_ττU(x,t-s,s) ds: parametric primitive
      have hUtt_shift : Continuous (Function.uncurry fun (xt : ℝ × ℝ) (s : ℝ) ↦
          deriv (deriv (fun σ ↦ U xt.1 σ s)) (xt.2 - s)) := by
        have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1, p.1.2 - p.2, p.2) : ℝ × ℝ × ℝ)) :=
          by fun_prop
        exact hUtt_cont.comp hemb
      exact (intervalIntegral.continuous_parametric_primitive_of_continuous hUtt_shift).comp
        (f := fun p : ℝ × ℝ ↦ (p, p.2)) (continuous_id.prodMk continuous_snd)
  -- ∂_x(Ft): ∫_0^t ∂_x∂_τU(x,t-s,s) ds
  have hcont_DxFt : Continuous (fun p : ℝ × ℝ ↦
      ∫ s in (0:ℝ)..p.2, deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (p.2 - s)) p.1) := by
    have hUxt_shift : Continuous (Function.uncurry fun (xt : ℝ × ℝ) (s : ℝ) ↦
        deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (xt.2 - s)) xt.1) := by
      have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1, p.1.2 - p.2, p.2) : ℝ × ℝ × ℝ)) :=
        by fun_prop
      exact hUxt_cont.comp hemb
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous hUxt_shift).comp
      (f := fun p : ℝ × ℝ ↦ (p, p.2)) (continuous_id.prodMk continuous_snd)
  -- ∂_t(Fx): ∂_xU(x,0,t) + ∫_0^t ∂_τ∂_xU(x,t-s,s) ds = ∂_xU(x,0,t) + ∫_0^t ∂_x∂_τU(x,t-s,s) ds
  have hcont_DtFx : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun y ↦ U y 0 p.2) p.1 +
      ∫ s in (0:ℝ)..p.2, deriv (fun σ ↦ deriv (fun y ↦ U y σ s) p.1) (p.2 - s)) := by
    refine Continuous.fun_add ?_ ?_
    · exact hUx_cont.comp (f := fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ), p.2))
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · -- ∫_0^t ∂_τ(∂_xU)(x,t-s,s) ds = ∫_0^t ∂_x(∂_τU)(x,t-s,s) ds by Schwarz
      have h_eq : (fun p : ℝ × ℝ ↦
          ∫ s in (0:ℝ)..p.2, deriv (fun σ ↦ deriv (fun y ↦ U y σ s) p.1) (p.2 - s)) =
          (fun p : ℝ × ℝ ↦
          ∫ s in (0:ℝ)..p.2, deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (p.2 - s)) p.1) := by
        funext ⟨x, t⟩
        congr 1
        ext s
        exact hSchwarz x (t - s) s
      rw [h_eq]
      have hUxt_shift : Continuous (Function.uncurry fun (xt : ℝ × ℝ) (s : ℝ) ↦
          deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (xt.2 - s)) xt.1) := by
        have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1, p.1.2 - p.2, p.2) : ℝ × ℝ × ℝ)) :=
          by fun_prop
        exact hUxt_cont.comp hemb
      exact (intervalIntegral.continuous_parametric_primitive_of_continuous hUxt_shift).comp
        (f := fun p : ℝ × ℝ ↦ (p, p.2)) (continuous_id.prodMk continuous_snd)
  -- ∂_x(Fx): ∫_0^t ∂_xxU(x,t-s,s) ds
  have hcont_DxFx : Continuous (fun p : ℝ × ℝ ↦
      ∫ s in (0:ℝ)..p.2, deriv (fun y' ↦ deriv (fun z ↦ U z (p.2 - s) s) y') p.1) := by
    have hUxx_shift : Continuous (Function.uncurry fun (xt : ℝ × ℝ) (s : ℝ) ↦
        deriv (fun y' ↦ deriv (fun z ↦ U z (xt.2 - s) s) y') xt.1) := by
      have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1, p.1.2 - p.2, p.2) : ℝ × ℝ × ℝ)) :=
        by fun_prop
      exact hUxx_cont.comp hemb
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous hUxx_shift).comp
      (f := fun p : ℝ × ℝ ↦ (p, p.2)) (continuous_id.prodMk continuous_snd)
  -- === Assemble C² via contDiff_succ_iff_hasFDerivAt ===
  -- Helper: a continuous map into CLM space from two continuous scalar functions
  have coprod_cont {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
      Continuous (fun p ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (f₁ p)).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f₂ p))) := by
    have h1 : Continuous (fun p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f₁ p)) :=
      (StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hf₁
    have h2 : Continuous (fun p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f₂ p)) :=
      (StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hf₂
    exact (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (S := ℝ)
      (E := ℝ) (F := ℝ) (G := ℝ)).continuous.comp
      (f := fun p ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (f₁ p), (1 : ℝ →L[ℝ] ℝ).smulRight (f₂ p)))
      (h1.prodMk h2)
  -- Show Fx is C¹
  have hFx_C1 : ContDiff ℝ 1 Fx := by
    rw [contDiff_one_iff_hasFDerivAt]
    refine ⟨fun p ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight
        (∫ s in (0:ℝ)..p.2, deriv (fun y' ↦ deriv (fun z ↦ U z (p.2 - s) s) y') p.1)).coprod
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (deriv (fun y ↦ U y 0 p.2) p.1 +
         ∫ s in (0:ℝ)..p.2, deriv (fun σ ↦ deriv (fun y ↦ U y σ s) p.1) (p.2 - s))), ?_, ?_⟩
    · exact coprod_cont hcont_DxFx hcont_DtFx
    · intro ⟨x, t⟩
      -- Curried versions for unification with hasStrictFDerivAt_uncurry_coprod
      set Fxc : ℝ → ℝ → ℝ := fun x' t' ↦ Fx (x', t')
      set g₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
        fun x' t' ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
          (∫ s in (0:ℝ)..t', deriv (fun y' ↦ deriv (fun z ↦ U z (t' - s) s) y') x')
      set g₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
        fun x' t' ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
          (deriv (fun y ↦ U y 0 t') x' +
           ∫ s in (0:ℝ)..t', deriv (fun σ ↦ deriv (fun y ↦ U y σ s) x') (t' - s))
      exact (hasStrictFDerivAt_uncurry_coprod (f := Fxc) (f₁ := g₁) (f₂ := g₂)
        (Filter.Eventually.of_forall fun w ↦ (hDx_Fx w.1 w.2).hasFDerivAt)
        (Filter.Eventually.of_forall fun w ↦ (hDt_Fx w.1 w.2).hasFDerivAt)
        (show ContinuousAt ↿g₁ (x, t) from
          ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
            hcont_DxFx).continuousAt)
        (show ContinuousAt ↿g₂ (x, t) from
          ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
            hcont_DtFx).continuousAt)).hasFDerivAt
  -- Show Ft is C¹
  have hFt_C1 : ContDiff ℝ 1 Ft := by
    rw [contDiff_one_iff_hasFDerivAt]
    refine ⟨fun p ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight
        (∫ s in (0:ℝ)..p.2, deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (p.2 - s)) p.1)).coprod
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (deriv (fun σ ↦ U p.1 σ p.2) 0 +
         ∫ s in (0:ℝ)..p.2, deriv (deriv (fun σ ↦ U p.1 σ s)) (p.2 - s))), ?_, ?_⟩
    · exact coprod_cont hcont_DxFt hcont_DtFt
    · intro ⟨x, t⟩
      set Ftc : ℝ → ℝ → ℝ := fun x' t' ↦ Ft (x', t')
      set g₃ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
        fun x' t' ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
          (∫ s in (0:ℝ)..t', deriv (fun y ↦ deriv (fun σ ↦ U y σ s) (t' - s)) x')
      set g₄ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
        fun x' t' ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
          (deriv (fun σ ↦ U x' σ t') 0 +
           ∫ s in (0:ℝ)..t', deriv (deriv (fun σ ↦ U x' σ s)) (t' - s))
      exact (hasStrictFDerivAt_uncurry_coprod (f := Ftc) (f₁ := g₃) (f₂ := g₄)
        (Filter.Eventually.of_forall fun w ↦ (hDx_Ft w.1 w.2).hasFDerivAt)
        (Filter.Eventually.of_forall fun w ↦ (hDt_Ft w.1 w.2).hasFDerivAt)
        (show ContinuousAt ↿g₃ (x, t) from
          ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
            hcont_DxFt).continuousAt)
        (show ContinuousAt ↿g₄ (x, t) from
          ((StrongDual.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
            hcont_DtFt).continuousAt)).hasFDerivAt
  -- F' = L ∘ (Fx, Ft) where L is a CLM, hence F' is C¹
  have hF'_C1 : ContDiff ℝ 1 F' := by
    -- F' p = coprod (smulRight 1 (Fx p)) (smulRight 1 (Ft p))
    -- = coprodEquivL (smulRightL 1 (Fx p), smulRightL 1 (Ft p))
    -- The CLM from ℝ × ℝ to (ℝ × ℝ →L[ℝ] ℝ)
    set LL : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
      (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (S := ℝ) (E := ℝ) (F := ℝ) (G := ℝ)
        : ((ℝ →L[ℝ] ℝ) × (ℝ →L[ℝ] ℝ)) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) ∘L
      (((StrongDual.smulRightL ℝ ℝ ℝ) (1 : ℝ →L[ℝ] ℝ)).prodMap
       ((StrongDual.smulRightL ℝ ℝ ℝ) (1 : ℝ →L[ℝ] ℝ)))
    have hF'_eq : F' = LL ∘ (fun p ↦ (Fx p, Ft p)) := by
      funext p
      simp only [F', LL, Function.comp_def]
      rfl
    rw [hF'_eq]
    exact LL.contDiff.comp (hFx_C1.prodMk hFt_C1)
  have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2eq, contDiff_succ_iff_hasFDerivAt]
  exact ⟨F', hF'_C1, hHasFDeriv⟩

/-- **Duhamel's principle, slice-regularity form.** Each fixed-`s` slice
`(x,τ) ↦ U x τ s` is `C²`, and `U` with its `(x,τ)`-derivatives up to
order 2 are jointly continuous in `(x,τ,s)`. This weak hypothesis profile
is what the C¹-source instantiation in `isSolution_eq_dAlembertSource`
can actually supply. -/
theorem duhamel_principle_of_slice_contDiff (c : ℝ) (_hc : 0 < c)
    (f : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (hUslice : ∀ s, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 s))
    (hUcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2))
    (hUt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun σ ↦ U p.1 σ p.2.2) p.2.1))
    (hUx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ U y p.2.1 p.2.2) p.1))
    (hUtt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (deriv (fun σ ↦ U p.1 σ p.2.2)) p.2.1))
    (hUxx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun z ↦ U z p.2.1 p.2.2) y) p.1))
    (hUxt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun σ ↦ U y σ p.2.2) p.2.1) p.1))
    (hUeq : ∀ s x τ, deriv (deriv (fun σ ↦ U x σ s)) τ
      = c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z τ s) y) x)
    (hU0 : ∀ s x, U x 0 s = 0)
    (hU1 : ∀ s x, deriv (fun σ ↦ U x σ s) 0 = f x s) :
    IsSolutionWaveIVPSource1D c f (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x t ↦ ∫ s in (0 : ℝ)..t, U x (t - s) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- joint C² regularity of `(x,t) ↦ ∫_0^t U x (t-s) s ds`
    exact contDiff_primitive_of_slice_contDiff U hUslice hUcont hUt_cont
      hUx_cont hUtt_cont hUxx_cont hUxt_cont hU0
  · -- wave equation for `t > 0`
    intro x t _ht
    -- shift embedding at fixed `x`: `(τ, s) ↦ (x, τ - s, s)`
    have hembt : Continuous fun p : ℝ × ℝ ↦ ((x, p.1 - p.2, p.2) : ℝ × ℝ × ℝ) := by
      fun_prop
    have hv : Continuous (Function.uncurry fun τ s : ℝ ↦ U x (τ - s) s) :=
      hUcont.comp hembt
    have hv' : Continuous (Function.uncurry fun τ s : ℝ ↦
        deriv (fun σ ↦ U x σ s) (τ - s)) := hUt_cont.comp hembt
    have hw' : Continuous (Function.uncurry fun τ s : ℝ ↦
        deriv (deriv (fun σ ↦ U x σ s)) (τ - s)) := hUtt_cont.comp hembt
    -- one-variable time slices are C²
    have hgC2 : ∀ s : ℝ, ContDiff ℝ 2 (fun σ ↦ U x σ s) := by
      intro s
      exact (hUslice s).comp (f := fun σ ↦ (x, σ)) (contDiff_const.prodMk contDiff_id)
    have hslice_v : ∀ s τ : ℝ, HasDerivAt (fun σ ↦ U x (σ - s) s)
        (deriv (fun σ ↦ U x σ s) (τ - s)) τ := by
      intro s τ
      have h1 : HasDerivAt (fun σ ↦ U x σ s)
          (deriv (fun σ ↦ U x σ s) (τ - s)) (τ - s) :=
        (((hgC2 s).differentiable (by norm_num)) (τ - s)).hasDerivAt
      have h3 := h1.comp (h := fun σ ↦ σ - s) τ ((hasDerivAt_id' τ).sub_const s)
      simp only [Function.comp_def, mul_one] at h3
      exact h3
    have hslice_w : ∀ s τ : ℝ,
        HasDerivAt (fun σ ↦ deriv (fun σ' ↦ U x σ' s) (σ - s))
        (deriv (deriv (fun σ ↦ U x σ s)) (τ - s)) τ := by
      intro s τ
      have hg1 : ContDiff ℝ 1 (deriv (fun σ ↦ U x σ s)) := (hgC2 s).deriv'
      have h1 : HasDerivAt (deriv (fun σ ↦ U x σ s))
          (deriv (deriv (fun σ ↦ U x σ s)) (τ - s)) (τ - s) :=
        ((hg1.differentiable one_ne_zero) (τ - s)).hasDerivAt
      have h3 := h1.comp (h := fun σ ↦ σ - s) τ ((hasDerivAt_id' τ).sub_const s)
      simp only [Function.comp_def, mul_one] at h3
      exact h3
    -- first time derivative: `u_t(x,τ) = ∫_0^τ U_τ(x, τ-s, s) ds`
    have hD1 : deriv (fun τ ↦ ∫ s in (0:ℝ)..τ, U x (τ - s) s)
        = fun τ ↦ ∫ s in (0:ℝ)..τ, deriv (fun σ ↦ U x σ s) (τ - s) := by
      funext τ
      rw [(duhamel_aux_hasDerivAt_diagonal _ _ hv hv' hslice_v τ).deriv]
      simp [hU0]
    -- second time derivative: `u_tt(x,t) = f x t + ∫_0^t U_ττ(x, t-s, s) ds`
    have hutt : deriv (deriv (fun τ ↦ ∫ s in (0:ℝ)..τ, U x (τ - s) s)) t
        = f x t + ∫ s in (0:ℝ)..t, deriv (deriv (fun σ ↦ U x σ s)) (t - s) := by
      rw [hD1, (duhamel_aux_hasDerivAt_diagonal _ _ hv' hw' hslice_w t).deriv]
      simp [hU1]
    -- fixed-time embedding: `(z, s) ↦ (z, t - s, s)`
    have hembx : Continuous fun p : ℝ × ℝ ↦ ((p.1, t - p.2, p.2) : ℝ × ℝ × ℝ) := by
      fun_prop
    have hvX : Continuous (Function.uncurry fun z s : ℝ ↦ U z (t - s) s) :=
      hUcont.comp hembx
    have hvX' : Continuous (Function.uncurry fun z s : ℝ ↦
        deriv (fun y ↦ U y (t - s) s) z) := hUx_cont.comp hembx
    have hwX' : Continuous (Function.uncurry fun z s : ℝ ↦
        deriv (fun y ↦ deriv (fun z' ↦ U z' (t - s) s) y) z) :=
      hUxx_cont.comp hembx
    -- one-variable space slices are C²
    have hgxC2 : ∀ τ s : ℝ, ContDiff ℝ 2 (fun y ↦ U y τ s) := by
      intro τ s
      exact (hUslice s).comp (f := fun y ↦ (y, τ)) (contDiff_id.prodMk contDiff_const)
    have hsliceX : ∀ s z : ℝ, HasDerivAt (fun σ ↦ U σ (t - s) s)
        (deriv (fun y ↦ U y (t - s) s) z) z := fun s z ↦
      (((hgxC2 (t - s) s).differentiable (by norm_num)) z).hasDerivAt
    have hsliceX2 : ∀ s z : ℝ,
        HasDerivAt (fun σ ↦ deriv (fun y ↦ U y (t - s) s) σ)
        (deriv (fun y ↦ deriv (fun z' ↦ U z' (t - s) s) y) z) z := by
      intro s z
      have hg1 : ContDiff ℝ 1 (deriv (fun y ↦ U y (t - s) s)) :=
        (hgxC2 (t - s) s).deriv'
      exact ((hg1.differentiable one_ne_zero) z).hasDerivAt
    -- first space derivative under the integral
    have hX1 : (fun y ↦ deriv (fun z ↦ ∫ s in (0:ℝ)..t, U z (t - s) s) y)
        = fun y ↦ ∫ s in (0:ℝ)..t, deriv (fun y' ↦ U y' (t - s) s) y := by
      funext y
      exact (duhamel_aux_hasDerivAt_param _ _ hvX hvX' hsliceX t y).deriv
    -- second space derivative under the integral
    have hX2 : deriv (fun y ↦ deriv (fun z ↦ ∫ s in (0:ℝ)..t, U z (t - s) s) y) x
        = ∫ s in (0:ℝ)..t,
            deriv (fun y ↦ deriv (fun z ↦ U z (t - s) s) y) x := by
      rw [hX1]
      exact (duhamel_aux_hasDerivAt_param _ _ hvX' hwX' hsliceX2 t x).deriv
    -- conclude with the slice wave equation under the integral
    have hcongr : (∫ s in (0:ℝ)..t, deriv (deriv (fun σ ↦ U x σ s)) (t - s))
        = ∫ s in (0:ℝ)..t,
            c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z (t - s) s) y) x :=
      intervalIntegral.integral_congr fun s _ ↦ hUeq s x (t - s)
    rw [hutt, hX2, hcongr, intervalIntegral.integral_const_mul]
    ring
  · -- init: `∫_0^0 = 0`
    intro x
    exact intervalIntegral.integral_same
  · -- initVel: diagonal derivative at `t = 0` is `U x 0 0 + ∫_0^0 = 0`
    intro x
    -- the shifted integrand `v τ s = U x (τ-s) s` and its `τ`-slice derivative
    have hv : Continuous (Function.uncurry fun τ s : ℝ ↦ U x (τ - s) s) := by
      have hemb : Continuous fun p : ℝ × ℝ ↦ ((x, p.1 - p.2, p.2) : ℝ × ℝ × ℝ) := by
        fun_prop
      exact hUcont.comp hemb
    have hv' : Continuous (Function.uncurry fun τ s : ℝ ↦
        deriv (fun σ ↦ U x σ s) (τ - s)) := by
      have hemb : Continuous fun p : ℝ × ℝ ↦ ((x, p.1 - p.2, p.2) : ℝ × ℝ × ℝ) := by
        fun_prop
      exact hUt_cont.comp hemb
    have hslice : ∀ s τ : ℝ, HasDerivAt (fun σ ↦ U x (σ - s) s)
        (deriv (fun σ ↦ U x σ s) (τ - s)) τ := by
      intro s τ
      have hdiff : DifferentiableAt ℝ (fun σ ↦ U x σ s) (τ - s) := by
        have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 s) (x, τ - s) :=
          ((hUslice s).differentiable (by norm_num)) (x, τ - s)
        exact h2.comp (τ - s) ((differentiableAt_const x).prodMk differentiableAt_id)
      have h1 : HasDerivAt (fun σ ↦ U x σ s)
          (deriv (fun σ ↦ U x σ s) (τ - s)) (τ - s) := hdiff.hasDerivAt
      have h2 : HasDerivAt (fun σ : ℝ ↦ σ - s) 1 τ := (hasDerivAt_id τ).sub_const s
      have h3 := h1.comp τ h2
      simp only [Function.comp_def, mul_one] at h3
      exact h3
    have hd := duhamel_aux_hasDerivAt_diagonal _ _ hv hv' hslice 0
    have hkey : deriv (fun t : ℝ ↦ ∫ s in (0:ℝ)..t, U x (t - s) s) 0
        = U x (0 - 0) 0 + ∫ s in (0:ℝ)..0, deriv (fun σ ↦ U x σ s) (0 - s) :=
      hd.deriv
    rw [hkey, intervalIntegral.integral_same]
    simp [hU0]

/-- **Duhamel's principle for the 1D wave equation.**
Let `U x τ s` be, for each fixed `s`, a solution of the homogeneous wave
equation in the variables `(x, τ)` with "initial" data at `τ = 0`

  `U(x, 0, s) = 0`,  `U_τ(x, 0, s) = f(x, s)`.

Then `u(x, t) = ∫_0^t U(x, t - s, s) ds` is a classical solution of the
inhomogeneous problem `u_tt - c² u_xx = f` with zero initial displacement
and velocity.

(Choksi states this with `w(x, t; s) := U(x, t - s, s)`, which solves the
wave equation for `t > s` with data prescribed at `t = s`; the two forms
are equivalent, and this is the form used by problem 9.) -/
theorem duhamel_principle (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ → ℝ)
    (U : ℝ → ℝ → ℝ → ℝ)
    (hU : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2))
    (hUeq : ∀ s x τ, deriv (deriv (fun σ ↦ U x σ s)) τ
      = c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z τ s) y) x)
    (hU0 : ∀ s x, U x 0 s = 0)
    (hU1 : ∀ s x, deriv (fun σ ↦ U x σ s) 0 = f x s) :
    IsSolutionWaveIVPSource1D c f (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x t ↦ ∫ s in (0 : ℝ)..t, U x (t - s) s) := by
  -- Derive from the slice-regularity form: joint `C²` regularity restricts to
  -- `C²` slices, and every `(x,τ)`-derivative up to order 2 is the continuous
  -- `fderiv` of a `C¹` function applied to a constant direction.
  set G : ℝ × ℝ × ℝ → ℝ := fun p ↦ U p.1 p.2.1 p.2.2 with hG_def
  set G₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G p (0, 1, 0) with hG₁_def
  set G₂ : ℝ × ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G p (1, 0, 0) with hG₂_def
  have hG₁ : ContDiff ℝ 1 G₁ :=
    (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hG₂ : ContDiff ℝ 1 G₂ :=
    (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hGd : ∀ p : ℝ × ℝ × ℝ, DifferentiableAt ℝ G p :=
    fun p ↦ (hU.differentiable (by norm_num)) p
  -- first-order slice readoffs
  have E1 : ∀ x τ s, deriv (fun σ ↦ U x σ s) τ = G₁ (x, τ, s) :=
    fun x τ s ↦ (hasDerivAt_slice_t3 (hGd (x, τ, s))).deriv
  have E2 : ∀ y τ s, deriv (fun z ↦ U z τ s) y = G₂ (y, τ, s) :=
    fun y τ s ↦ (hasDerivAt_slice_x3 (hGd (y, τ, s))).deriv
  -- second-order slice readoffs
  have E3 : ∀ x τ s, deriv (deriv (fun σ ↦ U x σ s)) τ
      = fderiv ℝ G₁ (x, τ, s) (0, 1, 0) := by
    intro x τ s
    have h : deriv (fun σ ↦ U x σ s) = fun σ ↦ G₁ (x, σ, s) :=
      funext fun σ ↦ E1 x σ s
    rw [h]
    exact (hasDerivAt_slice_t3 ((hG₁.differentiable one_ne_zero) (x, τ, s))).deriv
  have E4 : ∀ x τ s, deriv (fun y ↦ deriv (fun z ↦ U z τ s) y) x
      = fderiv ℝ G₂ (x, τ, s) (1, 0, 0) := by
    intro x τ s
    have h : (fun y ↦ deriv (fun z ↦ U z τ s) y) = fun y ↦ G₂ (y, τ, s) :=
      funext fun y ↦ E2 y τ s
    rw [h]
    exact (hasDerivAt_slice_x3 ((hG₂.differentiable one_ne_zero) (x, τ, s))).deriv
  have E5 : ∀ x τ s, deriv (fun y ↦ deriv (fun σ ↦ U y σ s) τ) x
      = fderiv ℝ G₁ (x, τ, s) (1, 0, 0) := by
    intro x τ s
    have h : (fun y ↦ deriv (fun σ ↦ U y σ s) τ) = fun y ↦ G₁ (y, τ, s) :=
      funext fun y ↦ E1 y τ s
    rw [h]
    exact (hasDerivAt_slice_x3 ((hG₁.differentiable one_ne_zero) (x, τ, s))).deriv
  -- continuity of the fderiv-readoff functions
  have hcont_G₁ : Continuous G₁ := hG₁.continuous
  have hcont_G₂ : Continuous G₂ := hG₂.continuous
  have hcont_dG₁ : ∀ w : ℝ × ℝ × ℝ,
      Continuous fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ G₁ p w := fun w ↦
    ((hG₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hcont_dG₂ : ∀ w : ℝ × ℝ × ℝ,
      Continuous fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ G₂ p w := fun w ↦
    ((hG₂.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  -- assemble the hypotheses of the weak form
  refine duhamel_principle_of_slice_contDiff c hc f U ?_ ?_ ?_ ?_ ?_ ?_ ?_ hUeq hU0 hU1
  · -- slice regularity
    intro s
    have hemb : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ ((p.1, p.2, s) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact hU.comp hemb
  · exact hU.continuous
  · -- U_τ jointly continuous
    have h : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun σ ↦ U p.1 σ p.2.2) p.2.1) = G₁ :=
      funext fun p ↦ E1 p.1 p.2.1 p.2.2
    rw [h]; exact hcont_G₁
  · -- U_x jointly continuous
    have h : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ U y p.2.1 p.2.2) p.1) = G₂ :=
      funext fun p ↦ E2 p.1 p.2.1 p.2.2
    rw [h]; exact hcont_G₂
  · -- U_ττ jointly continuous
    have h : (fun p : ℝ × ℝ × ℝ ↦ deriv (deriv (fun σ ↦ U p.1 σ p.2.2)) p.2.1)
        = fun p ↦ fderiv ℝ G₁ p (0, 1, 0) :=
      funext fun p ↦ E3 p.1 p.2.1 p.2.2
    rw [h]; exact hcont_dG₁ _
  · -- U_xx jointly continuous
    have h : (fun p : ℝ × ℝ × ℝ ↦
          deriv (fun y ↦ deriv (fun z ↦ U z p.2.1 p.2.2) y) p.1)
        = fun p ↦ fderiv ℝ G₂ p (1, 0, 0) :=
      funext fun p ↦ E4 p.1 p.2.1 p.2.2
    rw [h]; exact hcont_dG₂ _
  · -- U_xτ jointly continuous
    have h : (fun p : ℝ × ℝ × ℝ ↦
          deriv (fun y ↦ deriv (fun σ ↦ U y σ p.2.2) p.2.1) p.1)
        = fun p ↦ fderiv ℝ G₁ p (1, 0, 0) :=
      funext fun p ↦ E5 p.1 p.2.1 p.2.2
    rw [h]; exact hcont_dG₁ _

/-! ## Theorem 3.2: every classical solution equals the D'Alembert source formula -/

/-- **Theorem 3.2 (D'Alembert's formula with a source term).**
If `u` is a classical solution of the inhomogeneous initial value problem

  `u_tt - c² u_xx = f`, `u(x,0) = φ(x)`, `u_t(x,0) = ψ(x)`,

with `c > 0` and `f ∈ C¹`, then for every `t ≥ 0`

  `u(x,t) = ½[φ(x+ct) + φ(x-ct)] + (1/2c)∫_{x-ct}^{x+ct} ψ + (1/2c)∬_D f`,

where `D` is the domain of dependence of `(x, t)`. -/
theorem isSolution_eq_dAlembertSource (c : ℝ) (hc : 0 < c)
    (f : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (φ ψ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (hu : IsSolutionWaveIVPSource1D c f φ ψ u)
    (x t : ℝ) (ht : 0 ≤ t) :
    u x t = dAlembertSource c f φ ψ x t := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  -- === Step 0: Regularity of data ===
  -- φ is C² (slice of the C² solution at t = 0)
  have hφ2 : ContDiff ℝ 2 φ := by
    have heq : φ = fun x' ↦ (Function.uncurry u) (x', 0) :=
      funext fun x' ↦ (hu.init x').symm
    rw [heq]; exact hu.contDiff.comp (f := fun y : ℝ ↦ (y, (0 : ℝ))) (contDiff_id.prodMk contDiff_const)
  -- ψ is C¹ (time-derivative slice of the C² solution at t = 0)
  have hψ1 : ContDiff ℝ 1 ψ := by
    have heq : ψ = fun x' ↦ fderiv ℝ (Function.uncurry u) (x', 0) (0, 1) := by
      funext x'
      have hdiff : DifferentiableAt ℝ (Function.uncurry u) (x', 0) :=
        (hu.contDiff.differentiable (by norm_num)) _
      have hcurve : HasDerivAt (fun τ : ℝ ↦ ((x', τ) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const 0 x').prodMk (hasDerivAt_id 0)
      have hslice : HasDerivAt (u x') (fderiv ℝ (Function.uncurry u) (x', 0) (0, 1)) 0 :=
        hdiff.hasFDerivAt.comp_hasDerivAt 0 hcurve
      exact (hu.initVel x').symm.trans hslice.deriv
    rw [heq]
    exact ((hu.contDiff.fderiv_right (m := 1) le_rfl).clm_apply
      contDiff_const).comp (contDiff_id.prodMk contDiff_const)
  -- === Step 1: The homogeneous D'Alembert expression solves the whole-plane wave eqn ===
  have hw_h : Wave.IsSolutionWaveIVP1D c φ ψ (Wave.dAlembert c φ ψ) :=
    Wave.isSolutionWaveIVP1D_dAlembert hc hφ2 hψ1
  -- === Step 2: Define Duhamel kernel and apply duhamel_principle_of_slice_contDiff ===
  -- The kernel: U x τ s = (1/(2c)) ∫_{x-cτ}^{x+cτ} f(y,s) dy = dAlembert c 0 (f·s) x τ
  set U : ℝ → ℝ → ℝ → ℝ := fun x' τ s ↦
    (1 / (2 * c)) * ∫ y in (x' - c * τ)..(x' + c * τ), f y s
  -- Each slice (x',τ) ↦ U x' τ s is the D'Alembert formula with data (0, f(·,s))
  have hU_eq_dAlembert : ∀ x' τ s, U x' τ s = Wave.dAlembert c 0 (f · s) x' τ := by
    intro x' τ s; simp only [U, Wave.dAlembert, Pi.zero_apply, zero_add, zero_div]
  -- Each f(·,s) is C¹ (slice of C¹ f)
  have hfs_C1 : ∀ s, ContDiff ℝ 1 (f · s) :=
    fun s ↦ hf.comp (contDiff_id.prodMk contDiff_const)
  -- Each slice is a whole-plane wave solution
  have hU_sol : ∀ s, Wave.IsSolutionWaveIVP1D c 0 (f · s) (fun x' τ ↦ U x' τ s) := by
    intro s
    have heq : (fun x' τ ↦ U x' τ s) = Wave.dAlembert c 0 (f · s) :=
      funext₂ fun x' τ ↦ hU_eq_dAlembert x' τ s
    rw [heq]; exact Wave.isSolutionWaveIVP1D_dAlembert hc contDiff_const (hfs_C1 s)
  -- Slice C² regularity
  have hUslice : ∀ s, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 s) :=
    fun s ↦ (hU_sol s).contDiff
  -- Joint continuity of U via the primitive
  have hUcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) := by
    -- U p = (1/(2c)) * (Ψ(p.1+c*p.2.1, p.2.2) - Ψ(p.1-c*p.2.1, p.2.2))
    -- where Ψ(b,s) = ∫_0^b f(y,s) dy is jointly continuous
    apply Continuous.const_mul
    have hprim : Continuous (fun q : ℝ × ℝ ↦ ∫ y in (0:ℝ)..q.1, f y q.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (show Continuous (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) ↦ f y q.2) from
          hf.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        continuous_fst
    -- ∫_{a}^{b} f(y,s) dy = ∫_0^b f(y,s) dy - ∫_0^a f(y,s) dy
    show Continuous fun p : ℝ × ℝ × ℝ ↦ ∫ y in (p.1 - c * p.2.1)..(p.1 + c * p.2.1), f y p.2.2
    have hb : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1 + c * p.2.1, p.2.2)) := by fun_prop
    have ha : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1 - c * p.2.1, p.2.2)) := by fun_prop
    have h_upper := hprim.comp hb
    have h_lower := hprim.comp ha
    have heq : (fun p : ℝ × ℝ × ℝ ↦ ∫ y in (p.1 - c * p.2.1)..(p.1 + c * p.2.1), f y p.2.2) =
        fun p ↦ (∫ y in (0:ℝ)..(p.1 + c * p.2.1), f y p.2.2) -
          ∫ y in (0:ℝ)..(p.1 - c * p.2.1), f y p.2.2 := by
      funext p
      have hfc : Continuous (f · p.2.2) := (hfs_C1 p.2.2).continuous
      exact (intervalIntegral.integral_interval_sub_left
        (hfc.intervalIntegrable 0 _) (hfc.intervalIntegrable 0 _)).symm
    rw [heq]; exact h_upper.sub h_lower
  -- Derivative computations by FTC
  -- ∂_τ U x' τ s = (1/2)(f(x'+cτ,s) + f(x'-cτ,s))
  have hUt_val : ∀ x' τ s, deriv (fun σ ↦ U x' σ s) τ =
      (1 / 2) * (f (x' + c * τ) s + f (x' - c * τ) s) := by
    intro x' τ s
    have hfc : Continuous (f · s) := (hfs_C1 s).continuous
    have hFTC : ∀ b, HasDerivAt (fun b' ↦ ∫ y in (0:ℝ)..b', f y s) (f b s) b :=
      fun b ↦ (hfc.integral_hasStrictDerivAt 0 b).hasDerivAt
    have hU_split : (fun σ ↦ U x' σ s) = fun σ ↦
        (1 / (2 * c)) * ((∫ y in (0:ℝ)..(x' + c * σ), f y s) -
          ∫ y in (0:ℝ)..(x' - c * σ), f y s) := by
      funext σ; show U x' σ s = _; simp only [U]
      congr 1
      exact (intervalIntegral.integral_interval_sub_left
        (hfc.intervalIntegrable 0 _) (hfc.intervalIntegrable 0 _)).symm
    have hplus : HasDerivAt (fun σ ↦ x' + c * σ) c τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_add x'
    have hminus : HasDerivAt (fun σ ↦ x' - c * σ) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_sub x'
    have hd_plus := (hFTC (x' + c * τ)).comp τ hplus
    have hd_minus := (hFTC (x' - c * τ)).comp τ hminus
    have hd := (hd_plus.sub hd_minus).const_mul (1 / (2 * c))
    have hd' : HasDerivAt (fun σ ↦ U x' σ s)
        (1 / (2 * c) * (f (x' + c * τ) s * c - f (x' - c * τ) s * (-c))) τ := by
      rw [hU_split]; exact hd
    rw [show deriv (fun σ ↦ U x' σ s) τ = _ from hd'.deriv]; field_simp; ring
  -- Joint continuity of ∂_τ U
  have hUt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun σ ↦ U p.1 σ p.2.2) p.2.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun σ ↦ U p.1 σ p.2.2) p.2.1) =
        fun p ↦ (1 / 2) * (f (p.1 + c * p.2.1) p.2.2 + f (p.1 - c * p.2.1) p.2.2) :=
      funext fun p ↦ hUt_val p.1 p.2.1 p.2.2
    rw [heq]; exact ((hf.continuous.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 + c * p.2.1, p.2.2) : ℝ × ℝ)))).add
      (hf.continuous.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 - c * p.2.1, p.2.2) : ℝ × ℝ))))).const_mul _
  -- ∂_x U x' τ s = (1/(2c))(f(x'+cτ,s) - f(x'-cτ,s))
  have hUx_val : ∀ x' τ s, deriv (fun y ↦ U y τ s) x' =
      (1 / (2 * c)) * (f (x' + c * τ) s - f (x' - c * τ) s) := by
    intro x' τ s
    have hfc : Continuous (f · s) := (hfs_C1 s).continuous
    have hFTC : ∀ b, HasDerivAt (fun b' ↦ ∫ y in (0:ℝ)..b', f y s) (f b s) b :=
      fun b ↦ (hfc.integral_hasStrictDerivAt 0 b).hasDerivAt
    have hU_split : (fun y ↦ U y τ s) = fun y ↦
        (1 / (2 * c)) * ((∫ z in (0:ℝ)..(y + c * τ), f z s) -
          ∫ z in (0:ℝ)..(y - c * τ), f z s) := by
      funext y; show U y τ s = _; simp only [U]
      congr 1
      exact (intervalIntegral.integral_interval_sub_left
        (hfc.intervalIntegrable 0 _) (hfc.intervalIntegrable 0 _)).symm
    have hplus : HasDerivAt (fun y ↦ y + c * τ) 1 x' :=
      (hasDerivAt_id x').add_const _
    have hminus : HasDerivAt (fun y ↦ y - c * τ) 1 x' :=
      (hasDerivAt_id x').sub_const _
    have hd_plus := (hFTC (x' + c * τ)).comp x' hplus
    have hd_minus := (hFTC (x' - c * τ)).comp x' hminus
    have hd := (hd_plus.sub hd_minus).const_mul (1 / (2 * c))
    have hd' : HasDerivAt (fun y ↦ U y τ s)
        (1 / (2 * c) * (f (x' + c * τ) s * 1 - f (x' - c * τ) s * 1)) x' := by
      rw [hU_split]; exact hd
    rw [show deriv (fun y ↦ U y τ s) x' = _ from hd'.deriv]; ring
  -- Joint continuity of ∂_x U
  have hUx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ U y p.2.1 p.2.2) p.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ U y p.2.1 p.2.2) p.1) =
        fun p ↦ (1 / (2 * c)) * (f (p.1 + c * p.2.1) p.2.2 - f (p.1 - c * p.2.1) p.2.2) :=
      funext fun p ↦ hUx_val p.1 p.2.1 p.2.2
    rw [heq]; exact ((hf.continuous.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 + c * p.2.1, p.2.2) : ℝ × ℝ)))).sub
      (hf.continuous.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 - c * p.2.1, p.2.2) : ℝ × ℝ))))).const_mul _
  -- For second derivatives we need ∂₁f (derivative of f in first argument)
  have hf₁_cont : Continuous (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry f) p (1, 0)) :=
    ((hf.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous
  have hf₁_deriv : ∀ y s', HasDerivAt (f · s')
      (fderiv ℝ (Function.uncurry f) (y, s') (1, 0)) y := by
    intro y s'
    have hcurve : HasDerivAt (fun z : ℝ ↦ ((z, s') : ℝ × ℝ)) (1, 0) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y s')
    exact ((hf.differentiable one_ne_zero) (y, s')).hasFDerivAt.comp_hasDerivAt y hcurve
  -- ∂_ττ U = (c/2)[∂₁f(x'+cτ,s) - ∂₁f(x'-cτ,s)]
  have hUtt_val : ∀ x' τ s, deriv (deriv (fun σ ↦ U x' σ s)) τ =
      (c / 2) * (fderiv ℝ (Function.uncurry f) (x' + c * τ, s) (1, 0) -
        fderiv ℝ (Function.uncurry f) (x' - c * τ, s) (1, 0)) := by
    intro x' τ s
    have hD1 : deriv (fun σ ↦ U x' σ s) =
        fun σ ↦ (1 / 2) * (f (x' + c * σ) s + f (x' - c * σ) s) :=
      funext (hUt_val x' · s)
    rw [hD1]
    have hplus : HasDerivAt (fun σ ↦ x' + c * σ) c τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_add x'
    have hminus : HasDerivAt (fun σ ↦ x' - c * σ) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_sub x'
    have hd_plus := (hf₁_deriv (x' + c * τ) s).comp (h := fun σ ↦ x' + c * σ) τ hplus
    have hd_minus := (hf₁_deriv (x' - c * τ) s).comp (h := fun σ ↦ x' - c * σ) τ hminus
    have hd := (hd_plus.add hd_minus).const_mul (1 / 2)
    exact hd.deriv.trans (by field_simp; ring)
  -- Joint continuity of ∂_ττ U
  have hUtt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (deriv (fun σ ↦ U p.1 σ p.2.2)) p.2.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (deriv (fun σ ↦ U p.1 σ p.2.2)) p.2.1) =
        fun p ↦ (c / 2) * (fderiv ℝ (Function.uncurry f) (p.1 + c * p.2.1, p.2.2) (1, 0) -
          fderiv ℝ (Function.uncurry f) (p.1 - c * p.2.1, p.2.2) (1, 0)) :=
      funext fun p ↦ hUtt_val p.1 p.2.1 p.2.2
    rw [heq]; exact ((hf₁_cont.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 + c * p.2.1, p.2.2) : ℝ × ℝ)))).sub
      (hf₁_cont.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 - c * p.2.1, p.2.2) : ℝ × ℝ))))).const_mul _
  -- ∂_xx U = (1/(2c))[∂₁f(x'+cτ,s) - ∂₁f(x'-cτ,s)]
  have hUxx_val : ∀ x' τ s,
      deriv (fun y ↦ deriv (fun z ↦ U z τ s) y) x' =
      (1 / (2 * c)) * (fderiv ℝ (Function.uncurry f) (x' + c * τ, s) (1, 0) -
        fderiv ℝ (Function.uncurry f) (x' - c * τ, s) (1, 0)) := by
    intro x' τ s
    have hD1 : (fun y ↦ deriv (fun z ↦ U z τ s) y) =
        fun y ↦ (1 / (2 * c)) * (f (y + c * τ) s - f (y - c * τ) s) :=
      funext fun y ↦ hUx_val y τ s
    rw [hD1]
    have hplus : HasDerivAt (fun y ↦ y + c * τ) 1 x' :=
      (hasDerivAt_id x').add_const _
    have hminus : HasDerivAt (fun y ↦ y - c * τ) 1 x' :=
      (hasDerivAt_id x').sub_const _
    have hd_plus := (hf₁_deriv (x' + c * τ) s).comp (h := fun y ↦ y + c * τ) x' hplus
    have hd_minus := (hf₁_deriv (x' - c * τ) s).comp (h := fun y ↦ y - c * τ) x' hminus
    have hd := (hd_plus.sub hd_minus).const_mul (1 / (2 * c))
    have key := hd.deriv
    simp only [Function.comp, Pi.sub_apply, mul_one] at key
    exact key
  -- Joint continuity of ∂_xx U
  have hUxx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun z ↦ U z p.2.1 p.2.2) y) p.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ U z p.2.1 p.2.2) y) p.1) =
        fun p ↦ (1 / (2 * c)) * (fderiv ℝ (Function.uncurry f) (p.1 + c * p.2.1, p.2.2) (1, 0) -
          fderiv ℝ (Function.uncurry f) (p.1 - c * p.2.1, p.2.2) (1, 0)) :=
      funext fun p ↦ hUxx_val p.1 p.2.1 p.2.2
    rw [heq]; exact ((hf₁_cont.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 + c * p.2.1, p.2.2) : ℝ × ℝ)))).sub
      (hf₁_cont.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 - c * p.2.1, p.2.2) : ℝ × ℝ))))).const_mul _
  -- ∂_xτ U = (1/2)[∂₁f(x'+cτ,s) + ∂₁f(x'-cτ,s)]
  have hUxt_val : ∀ x' τ s,
      deriv (fun y ↦ deriv (fun σ ↦ U y σ s) τ) x' =
      (1 / 2) * (fderiv ℝ (Function.uncurry f) (x' + c * τ, s) (1, 0) +
        fderiv ℝ (Function.uncurry f) (x' - c * τ, s) (1, 0)) := by
    intro x' τ s
    have hD1 : (fun y ↦ deriv (fun σ ↦ U y σ s) τ) =
        fun y ↦ (1 / 2) * (f (y + c * τ) s + f (y - c * τ) s) :=
      funext fun y ↦ hUt_val y τ s
    rw [hD1]
    have hplus : HasDerivAt (fun y ↦ y + c * τ) 1 x' :=
      (hasDerivAt_id x').add_const _
    have hminus : HasDerivAt (fun y ↦ y - c * τ) 1 x' :=
      (hasDerivAt_id x').sub_const _
    have hd_plus := (hf₁_deriv (x' + c * τ) s).comp (h := fun y ↦ y + c * τ) x' hplus
    have hd_minus := (hf₁_deriv (x' - c * τ) s).comp (h := fun y ↦ y - c * τ) x' hminus
    have hd := (hd_plus.add hd_minus).const_mul (1 / 2)
    have key := hd.deriv
    simp only [Function.comp, Pi.add_apply, mul_one] at key
    exact key
  -- Joint continuity of ∂_xτ U
  have hUxt_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun y ↦ deriv (fun σ ↦ U y σ p.2.2) p.2.1) p.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun σ ↦ U y σ p.2.2) p.2.1) p.1) =
        fun p ↦ (1 / 2) * (fderiv ℝ (Function.uncurry f) (p.1 + c * p.2.1, p.2.2) (1, 0) +
          fderiv ℝ (Function.uncurry f) (p.1 - c * p.2.1, p.2.2) (1, 0)) :=
      funext fun p ↦ hUxt_val p.1 p.2.1 p.2.2
    rw [heq]; exact ((hf₁_cont.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 + c * p.2.1, p.2.2) : ℝ × ℝ)))).add
      (hf₁_cont.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ ((p.1 - c * p.2.1, p.2.2) : ℝ × ℝ))))).const_mul _
  -- Slice wave equation: ∂_ττ U = c² ∂_xx U
  have hUeq : ∀ s x' τ, deriv (deriv (fun σ ↦ U x' σ s)) τ =
      c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z τ s) y) x' := by
    intro s x' τ; rw [hUtt_val, hUxx_val]; field_simp
  -- Initial values
  have hU0 : ∀ s x', U x' 0 s = 0 := by
    intro s x'; simp only [U, mul_zero, sub_zero, add_zero, intervalIntegral.integral_same, mul_zero]
  have hU1 : ∀ s x', deriv (fun σ ↦ U x' σ s) 0 = f x' s := by
    intro s x'; simp only [hUt_val, mul_zero, add_zero, sub_zero]; ring
  -- Apply Duhamel's principle (slice form)
  have hw_0 : IsSolutionWaveIVPSource1D c f (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x' t' ↦ ∫ s in (0:ℝ)..t', U x' (t' - s) s) :=
    duhamel_principle_of_slice_contDiff c hc f U hUslice hUcont hUt_cont
      hUx_cont hUtt_cont hUxx_cont hUxt_cont hUeq hU0 hU1
  -- === Step 3: dAlembertSource is a classical solution (sum of parts) ===
  -- Key identity: dAlembertSource = dAlembert + Duhamel integral
  have hdecomp : ∀ x' t', dAlembertSource c f φ ψ x' t' =
      Wave.dAlembert c φ ψ x' t' + ∫ s in (0:ℝ)..t', U x' (t' - s) s := by
    intro x' t'; simp only [dAlembertSource, Wave.dAlembert, U]
    rw [show (1 : ℝ) / (2 * c) * ∫ s in (0:ℝ)..t',
        ∫ y in (x' - c * (t' - s))..(x' + c * (t' - s)), f y s =
        ∫ s in (0:ℝ)..t', 1 / (2 * c) *
        ∫ y in (x' - c * (t' - s))..(x' + c * (t' - s)), f y s from
      (intervalIntegral.integral_const_mul _ _).symm]
  -- dAlembertSource is a solution
  have hw_source : IsSolutionWaveIVPSource1D c f φ ψ (dAlembertSource c f φ ψ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- C² regularity
      have heq : Function.uncurry (dAlembertSource c f φ ψ) =
          fun p : ℝ × ℝ ↦ Function.uncurry (Wave.dAlembert c φ ψ) p +
            Function.uncurry (fun x' t' ↦ ∫ s in (0:ℝ)..t', U x' (t' - s) s) p :=
        funext fun ⟨x', t'⟩ ↦ hdecomp x' t'
      rw [heq]; exact hw_h.contDiff.add hw_0.contDiff
    · -- Wave equation
      intro x' t' ht'
      have hh := hw_h.waveEq x' t'  -- homogeneous: ∂_tt w_h = c² ∂_xx w_h
      have h0 := hw_0.waveEq x' t' ht'  -- inhomogeneous: ∂_tt w_0 - c² ∂_xx w_0 = f
      -- Differentiability
      have hdiff_h : Differentiable ℝ (Wave.dAlembert c φ ψ x') :=
        (hw_h.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
      have hdiff_0 : Differentiable ℝ (fun t'' ↦ ∫ s in (0:ℝ)..t'', U x' (t'' - s) s) :=
        (hw_0.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
      have hdiff_h' : Differentiable ℝ (deriv (Wave.dAlembert c φ ψ x')) :=
        ((hw_h.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id) :
          ContDiff ℝ 2 (Wave.dAlembert c φ ψ x')).deriv').differentiable one_ne_zero
      have hdiff_0' : Differentiable ℝ (deriv (fun t'' ↦ ∫ s in (0:ℝ)..t'', U x' (t'' - s) s)) :=
        ((hw_0.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id) :
          ContDiff ℝ 2 (fun t'' ↦ ∫ s in (0:ℝ)..t'', U x' (t'' - s) s)).deriv').differentiable one_ne_zero
      have hdiff_hx : ∀ t'', Differentiable ℝ (fun y ↦ Wave.dAlembert c φ ψ y t'') :=
        fun t'' ↦ (hw_h.contDiff.comp (f := fun y : ℝ ↦ (y, t'')) (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
      have hdiff_0x : ∀ t'', Differentiable ℝ (fun y ↦ ∫ s in (0:ℝ)..t'', U y (t'' - s) s) :=
        fun t'' ↦ (hw_0.contDiff.comp (f := fun y : ℝ ↦ (y, t'')) (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
      have hdiff_hx' : Differentiable ℝ (fun y ↦ deriv (fun z ↦ Wave.dAlembert c φ ψ z t') y) :=
        ((hw_h.contDiff.comp (f := fun y : ℝ ↦ (y, t')) (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ 2 (fun y ↦ Wave.dAlembert c φ ψ y t')).deriv').differentiable one_ne_zero
      have hdiff_0x' : Differentiable ℝ (fun y ↦ deriv (fun z ↦ ∫ s in (0:ℝ)..t', U z (t' - s) s) y) :=
        ((hw_0.contDiff.comp (f := fun y : ℝ ↦ (y, t')) (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ 2 (fun y ↦ ∫ s in (0:ℝ)..t', U y (t' - s) s)).deriv').differentiable one_ne_zero
      -- Sum derivatives
      have hsum_t : dAlembertSource c f φ ψ x' = fun t'' ↦
          Wave.dAlembert c φ ψ x' t'' + ∫ s in (0:ℝ)..t'', U x' (t'' - s) s :=
        funext (hdecomp x')
      have hD1 : deriv (dAlembertSource c f φ ψ x') t' =
          deriv (Wave.dAlembert c φ ψ x') t' +
          deriv (fun t'' ↦ ∫ s in (0:ℝ)..t'', U x' (t'' - s) s) t' := by
        rw [hsum_t]; exact deriv_add (hdiff_h t') (hdiff_0 t')
      have hDD : deriv (deriv (dAlembertSource c f φ ψ x')) t' =
          deriv (deriv (Wave.dAlembert c φ ψ x')) t' +
          deriv (deriv (fun t'' ↦ ∫ s in (0:ℝ)..t'', U x' (t'' - s) s)) t' := by
        have heq : deriv (dAlembertSource c f φ ψ x') = fun t'' ↦
            deriv (Wave.dAlembert c φ ψ x') t'' +
            deriv (fun t''' ↦ ∫ s in (0:ℝ)..t''', U x' (t''' - s) s) t'' := by
          rw [hsum_t]; exact funext fun t'' ↦ deriv_add (hdiff_h t'') (hdiff_0 t'')
        rw [heq]; exact deriv_add (hdiff_h' t') (hdiff_0' t')
      have hsum_x : (fun y ↦ dAlembertSource c f φ ψ y t') = fun y ↦
          Wave.dAlembert c φ ψ y t' + ∫ s in (0:ℝ)..t', U y (t' - s) s :=
        funext fun y ↦ hdecomp y t'
      have hDx : (fun y ↦ deriv (fun z ↦ dAlembertSource c f φ ψ z t') y) = fun y ↦
          deriv (fun z ↦ Wave.dAlembert c φ ψ z t') y +
          deriv (fun z ↦ ∫ s in (0:ℝ)..t', U z (t' - s) s) y := by
        funext y; show deriv (fun z ↦ dAlembertSource c f φ ψ z t') y = _
        conv_lhs => rw [show (fun z ↦ dAlembertSource c f φ ψ z t') = fun z ↦
          Wave.dAlembert c φ ψ z t' + ∫ s in (0:ℝ)..t', U z (t' - s) s from hsum_x]
        exact deriv_add ((hdiff_hx t') y) ((hdiff_0x t') y)
      have hDDx : deriv (fun y ↦ deriv (fun z ↦ dAlembertSource c f φ ψ z t') y) x' =
          deriv (fun y ↦ deriv (fun z ↦ Wave.dAlembert c φ ψ z t') y) x' +
          deriv (fun y ↦ deriv (fun z ↦ ∫ s in (0:ℝ)..t', U z (t' - s) s) y) x' := by
        rw [hDx]; exact deriv_fun_add (hdiff_hx' x') (hdiff_0x' x')
      rw [hDD, hDDx]; linarith [hh, h0]
    · -- Initial position
      intro x'
      have h1 := hw_h.initPos x'
      have h2 := hw_0.init x'
      rw [hdecomp, h1, h2, add_zero]
    · -- Initial velocity
      intro x'
      have hdiff_h : DifferentiableAt ℝ (Wave.dAlembert c φ ψ x') 0 :=
        (hw_h.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) 0
      have hdiff_0 : DifferentiableAt ℝ (fun t' ↦ ∫ s in (0:ℝ)..t', U x' (t' - s) s) 0 :=
        (hw_0.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) 0
      have hsum_t : dAlembertSource c f φ ψ x' = fun t' ↦
          Wave.dAlembert c φ ψ x' t' + ∫ s in (0:ℝ)..t', U x' (t' - s) s :=
        funext (hdecomp x')
      have hd : deriv (dAlembertSource c f φ ψ x') 0 =
          deriv (Wave.dAlembert c φ ψ x') 0 +
          deriv (fun t' ↦ ∫ s in (0:ℝ)..t', U x' (t' - s) s) 0 := by
        rw [hsum_t]; exact deriv_fun_add hdiff_h hdiff_0
      rw [hd, hw_h.initVel x', hw_0.initVel x', add_zero]
  -- === Step 4: Uniqueness via half-plane D'Alembert ===
  -- The difference d = u - dAlembertSource satisfies the homogeneous equation with zero data
  set w := dAlembertSource c f φ ψ
  set d := fun x' t' ↦ u x' t' - w x' t'
  have hd_C2 : ContDiff ℝ 2 (Function.uncurry d) := hu.contDiff.sub hw_source.contDiff
  -- Build the half-plane predicate for d
  have hd_halfplane : Wave.IsSolutionWaveIVPHalfPlane1D c (fun _ ↦ 0) (fun _ ↦ 0) d := by
    -- Regularity lemmas for u and w slices
    have hu_t : ∀ x', ContDiff ℝ 2 (u x') :=
      fun x' ↦ hu.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)
    have hw_t : ∀ x', ContDiff ℝ 2 (w x') :=
      fun x' ↦ hw_source.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)
    have hu_x : ∀ t', ContDiff ℝ 2 (fun y ↦ u y t') :=
      fun t' ↦ hu.contDiff.comp (f := fun y : ℝ ↦ (y, t')) (contDiff_id.prodMk contDiff_const)
    have hw_x : ∀ t', ContDiff ℝ 2 (fun y ↦ w y t') :=
      fun t' ↦ hw_source.contDiff.comp (f := fun y : ℝ ↦ (y, t')) (contDiff_id.prodMk contDiff_const)
    refine ⟨hd_C2.contDiffOn, ?_, ?_, ?_⟩
    · -- Wave equation for t > 0: tderiv (tderiv d) = c² * xderiv (xderiv d)
      intro x' t' ht'
      simp only [Wave.tderiv, Wave.xderiv, d]
      -- Differentiability facts
      have hut : Differentiable ℝ (u x') := (hu_t x').differentiable (by norm_num)
      have hwt : Differentiable ℝ (w x') := (hw_t x').differentiable (by norm_num)
      have hut' : Differentiable ℝ (deriv (u x')) := (hu_t x').deriv'.differentiable one_ne_zero
      have hwt' : Differentiable ℝ (deriv (w x')) := (hw_t x').deriv'.differentiable one_ne_zero
      have hux : ∀ t'', Differentiable ℝ (fun y ↦ u y t'') :=
        fun t'' ↦ (hu_x t'').differentiable (by norm_num)
      have hwx : ∀ t'', Differentiable ℝ (fun y ↦ w y t'') :=
        fun t'' ↦ (hw_x t'').differentiable (by norm_num)
      have hux' : Differentiable ℝ (fun y ↦ deriv (fun z ↦ u z t') y) :=
        (hu_x t').deriv'.differentiable one_ne_zero
      have hwx' : Differentiable ℝ (fun y ↦ deriv (fun z ↦ w z t') y) :=
        (hw_x t').deriv'.differentiable one_ne_zero
      -- deriv (d x') = deriv (u x') - deriv (w x')
      have hD1 : deriv (fun τ ↦ u x' τ - w x' τ) =
          fun τ ↦ deriv (u x') τ - deriv (w x') τ :=
        funext fun τ ↦ deriv_sub (hut τ) (hwt τ)
      -- deriv (deriv (d x')) t' = deriv (deriv (u x')) t' - deriv (deriv (w x')) t'
      have hDD_t : deriv (deriv (fun τ ↦ u x' τ - w x' τ)) t' =
          deriv (deriv (u x')) t' - deriv (deriv (w x')) t' := by
        rw [hD1]; exact deriv_sub (hut' t') (hwt' t')
      -- deriv (fun y ↦ d y t') = deriv (fun y ↦ u y t') - deriv (fun y ↦ w y t')
      have hDx : (fun y ↦ deriv (fun z ↦ u z t' - w z t') y) =
          fun y ↦ deriv (fun z ↦ u z t') y - deriv (fun z ↦ w z t') y :=
        funext fun y ↦ deriv_sub ((hux t') y) ((hwx t') y)
      -- deriv (deriv (fun y ↦ d y t')) x'
      have hDDx : deriv (fun y ↦ deriv (fun z ↦ u z t' - w z t') y) x' =
          deriv (fun y ↦ deriv (fun z ↦ u z t') y) x' -
          deriv (fun y ↦ deriv (fun z ↦ w z t') y) x' := by
        rw [hDx]; exact deriv_sub (hux' x') (hwx' x')
      rw [hDD_t, hDDx]
      have hu_eq := hu.waveEq x' t' ht'
      have hw_eq := hw_source.waveEq x' t' ht'
      linarith
    · -- initPos
      intro x'; show u x' 0 - w x' 0 = 0
      rw [hu.init x', hw_source.init x', sub_self]
    · -- initVel
      intro x'
      have hdu : DifferentiableAt ℝ (u x') 0 :=
        (hu.contDiff.comp (f := fun r : ℝ ↦ (x', r)) (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) 0
      have hdw : DifferentiableAt ℝ (w x') 0 :=
        (hw_source.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) 0
      have hda : HasDerivAt (d x') (deriv (u x') 0 - deriv (w x') 0) 0 :=
        hdu.hasDerivAt.sub hdw.hasDerivAt
      rw [hu.initVel x', hw_source.initVel x', sub_self] at hda
      exact hda.hasDerivWithinAt
  -- Apply half-plane uniqueness: d x t = dAlembert c 0 0 x t = 0
  have hd_eq := @Wave.IsSolutionWaveIVPHalfPlane1D.eq_dAlembert c hc _ _ d hd_halfplane (x := x) (t := t) ht
  have hzero : Wave.dAlembert c (fun _ ↦ 0) (fun _ ↦ 0) x t = 0 := by
    simp [Wave.dAlembert, intervalIntegral.integral_zero]
  rw [hzero] at hd_eq
  -- d x t = 0 means u x t - w x t = 0
  linarith [hd_eq]

end PDE.Basics.Wave.WaveIVPSource1D

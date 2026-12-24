import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinUniqueness
import PDEResLib.Toolkit.Calculus.Integration.ParametricSetIntegral
import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities

/-!
# Energy method for divergence-form parabolic problems with dynamic boundary conditions

For the initial–boundary value problem

    w_t − ∇·(a(x)∇w) + b(x) w = 0   in Ω × (0,∞),
    w(·,0) = 0                       in Ω,
    w_t + ∂_ν w + w = 0              on ∂Ω × (0,∞)

on a bounded `C¹` domain `Ω` of a finite-dimensional real inner product space `E` (divergence
`∇·F = tr (DF)`, surface measure `PDEResLib.boundaryMeasure Ω`) with `a ∈ C¹`, `a ≥ 0`, `b`
continuous and bounded below by `−B`, the **interior–boundary energy**

    E(t) = ∫_Ω w² dx + ∫_{∂Ω} a w² dS

satisfies the exact identity (obtained from the divergence theorem applied to
`a w ∇w` and the dynamic boundary condition)

    E'(t) + 2∫_Ω a|∇w|² + 2∫_{∂Ω} a w² + 2∫_Ω b w² = 0,

hence `E' ≤ 2B E`, and Grönwall gives `E ≡ 0`, so `w ≡ 0`: **smooth solutions of the
dynamic-boundary problem are unique** (`IsDynamicBCHeatSolution.eq_zero`).

## Contents

* Parameter integrals over compact sets (finite measure, jointly continuous integrands):
  `ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn` (differentiation under the
  integral), `ParametricIntegral.continuousOn_setIntegral_of_continuousOn`
  (`Calculus/Integration/ParametricSetIntegral.lean`).
* Grönwall: `Gronwall.le_mul_exp_of_hasDerivAt_le` (`PDE.Methods.ODEMethods.GronwallInequalities`).
* `setIntegral_mul_trace_fderiv_smul_gradient_eq` —
  `∫_Ω w ∇·(a∇w) = −∫_Ω a|∇w|² + ∫_{∂Ω} a w ∂_ν w`.
* `eq_zero_on_closure_of_continuousOn` — vanishing on `Ω` extends to `closure Ω`.
* `IsDynamicBCHeatSolution` (the homogeneous problem), the energy identity
  `IsDynamicBCHeatSolution.hasDerivAt_energy`, the Grönwall bound and
  `IsDynamicBCHeatSolution.eq_zero`.

Conventions follow `PDE.Equations.Parabolic.EnergyDecay`: `w : E → ℝ → ℝ`,
time slices `C²` on an open neighbourhood `O ⊇ closure Ω`, the time derivative given
by an explicit function `wt` with `HasDerivAt (w x) (wt x t) t`, joint continuity of
`w` on `closure Ω × [0,∞)` and of `wt` on `closure Ω × (0,∞)`.
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open ParametricIntegral (hasDerivAt_setIntegral_of_continuousOn
  continuousOn_setIntegral_of_continuousOn)
open Elliptic (integrableOn_of_continuousOn_closure)

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-! ### 3. Weighted Green identity and a closure lemma -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient field of a `C²` function is `C¹`. -/
private theorem contDiffOn_gradient {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : ContDiffOn ℝ 1 (fun y => gradient u y) O :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hO (m := 1) (by norm_num)) :)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The divergence `tr (DF)` of a `C¹` field is continuous. -/
private theorem continuousOn_trace_fderiv {O : Set E} (hO : IsOpen O) {F : E → E}
    (hF : ContDiffOn ℝ 1 F O) :
    ContinuousOn (fun x => LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)) O :=
  (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
    |>.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen hO le_rfl)

/-- A bounded `C¹` domain has boundary of finite surface measure. -/
private theorem frontier_lt_top (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hb : IsBounded Ω) :
    μHE[Module.finrank ℝ E - 1] (frontier Ω) < ∞ := by
  have := (hC1.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  simpa using measure_lt_top (PDEResLib.boundaryMeasure Ω) univ

/-- **Weighted Green identity.** For `a ∈ C¹(O)`, `w ∈ C²(O)`,

    ∫_Ω w ∇·(a∇w) = −∫_Ω a ‖∇w‖² + ∫_{∂Ω} a w ⟪∇w, ν⟫ dS,   ν = outwardNormal Ω

(divergence theorem for the field `w · (a∇w)` and the product rule). -/
theorem setIntegral_mul_trace_fderiv_smul_gradient_eq (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {a w : E → ℝ} (ha : ContDiffOn ℝ 1 a O) (hw : ContDiffOn ℝ 2 w O) :
    ∫ x in Ω, w x * LinearMap.trace ℝ E (fderiv ℝ (fun y => a y • gradient w y) x : E →ₗ[ℝ] E)
      = -(∫ x in Ω, a x * ‖gradient w x‖ ^ 2)
        + ∫ x, a x * w x * ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫
            ∂PDEResLib.boundaryMeasure Ω := by
  have hw1 : ContDiffOn ℝ 1 w O := hw.of_le one_le_two
  have hF : ContDiffOn ℝ 1 (fun y => a y • gradient w y) O :=
    ha.smul (contDiffOn_gradient hO hw)
  have key := hC1.setIntegral_fderiv_apply_field_eq hb hO hΩO hw1 hF
  have hL : ∫ x in Ω, fderiv ℝ w x (a x • gradient w x) = ∫ x in Ω, a x * ‖gradient w x‖ ^ 2 := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    have hg : ∀ v, ⟪gradient w x, v⟫ = fderiv ℝ w x v := fun v =>
      InnerProductSpace.toDual_symm_apply
    rw [map_smul, smul_eq_mul, ← hg, real_inner_self_eq_norm_sq]
  have hR : ∫ x, w x * ⟪a x • gradient w x, PDEResLib.outwardNormal Ω x⟫
        ∂PDEResLib.boundaryMeasure Ω
      = ∫ x, a x * w x * ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫
          ∂PDEResLib.boundaryMeasure Ω := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => ?_
    rw [real_inner_smul_left]
    ring
  rw [hL, hR] at key
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function continuous on `closure Ω` and vanishing on `Ω` vanishes on `closure Ω`. -/
lemma eq_zero_on_closure_of_continuousOn {f : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (h0 : ∀ x ∈ Ω, f x = 0) : ∀ x ∈ closure Ω, f x = 0 := by
  have hcl : IsClosed (closure Ω ∩ f ⁻¹' {0}) :=
    hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hsub : closure Ω ⊆ closure Ω ∩ f ⁻¹' {0} :=
    hcl.closure_subset_iff.mpr fun x hx => ⟨subset_closure hx, h0 x hx⟩
  intro x hx
  exact (hsub hx).2

/-! ### 4. The homogeneous dynamic-boundary problem -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth solution of the homogeneous problem
`w_t − ∇·(a∇w) + b w = 0` in `Ω × (0,∞)`, `w(·,0) = 0` in `Ω`,
`w_t + ∂_ν w + w = 0` on `∂Ω × (0,∞)` (`ν = outwardNormal Ω`): time slices `C²` on the open
neighbourhood `O` of `closure Ω`, time derivative `wt` on `closure Ω × (0,∞)`, the equation, the
dynamic boundary condition, the initial condition, and joint continuity of `w` on
`closure Ω × [0,∞)` and of `wt` on `closure Ω × (0,∞)`. -/
structure IsDynamicBCHeatSolution (Ω O : Set E) (a b : E → ℝ) (w wt : E → ℝ → ℝ) : Prop where
  /-- For every `t : ℝ`, if `t` is positive, then the map `fun y => w y t` is twice continuously
  differentiable on `O`. -/
  slice : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => w y t) O
  /-- For every `x ∈ closure Ω`, for every `t : ℝ`, if `t` is positive, then the derivative of `w
  x` at `t` is `wt x t`. -/
  deriv_t : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 < t → HasDerivAt (w x) (wt x t) t
  /-- For every `x ∈ Ω`, for every `t : ℝ`, if `t` is positive, then `wt x t - LinearMap.trace ℝ E
  (fderiv ℝ (fun y => a y • gradient (fun y => w y t) y) x : E →ₗ[ℝ] E) + b x * w x t` vanishes.
  -/
  pde : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    wt x t - LinearMap.trace ℝ E
      (fderiv ℝ (fun y => a y • gradient (fun y => w y t) y) x : E →ₗ[ℝ] E) + b x * w x t = 0
  /-- For every `x ∈ frontier Ω`, for every `t : ℝ`, if `t` is positive, then `wt x t + ⟪gradient
  (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ + w x t` vanishes. -/
  bc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    wt x t + ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ + w x t = 0
  /-- For every `x ∈ Ω`, `w x 0` vanishes. -/
  init : ∀ x ∈ Ω, w x 0 = 0
  /-- `(fun p : E × ℝ => w p.1 p.2)` is continuous on `closure Ω ×ˢ Ici 0`. -/
  cont : ContinuousOn (fun p : E × ℝ => w p.1 p.2) (closure Ω ×ˢ Ici 0)
  /-- `(fun p : E × ℝ => wt p.1 p.2)` is continuous on `closure Ω ×ˢ Ioi 0`. -/
  cont_t : ContinuousOn (fun p : E × ℝ => wt p.1 p.2) (closure Ω ×ˢ Ioi 0)

namespace IsDynamicBCHeatSolution

variable {O : Set E} {a b : E → ℝ} {w wt : E → ℝ → ℝ}

/-- The interior–boundary energy `E(t) = ∫_Ω w² + ∫_{∂Ω} a w² dS`. -/
noncomputable def energy (a : E → ℝ) (w : E → ℝ → ℝ) (Ω : Set E) (t : ℝ) : ℝ :=
  (∫ x in Ω, w x t ^ 2) + ∫ x, a x * w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω

omit [MeasurableSpace E] [BorelSpace E] in
/-- Time slices of `w` are continuous on `closure Ω` for `t ≥ 0`. -/
lemma slice_continuousOn (hw : IsDynamicBCHeatSolution Ω O a b w wt) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y => w y t) (closure Ω) :=
  hw.cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Time slices of `wt` are continuous on `closure Ω` for `t > 0`. -/
lemma slice_t_continuousOn (hw : IsDynamicBCHeatSolution Ω O a b w wt) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y => wt y t) (closure Ω) :=
  hw.cont_t.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- `w(·, 0) = 0` on `closure Ω`. -/
lemma init_closure (hw : IsDynamicBCHeatSolution Ω O a b w wt) :
    ∀ x ∈ closure Ω, w x 0 = 0 :=
  eq_zero_on_closure_of_continuousOn (hw.slice_continuousOn le_rfl) hw.init

/-- The energy is continuous on `[0, ∞)`. -/
lemma energy_continuousOn (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (ha : ContinuousOn a (closure Ω))
    (hw : IsDynamicBCHeatSolution Ω O a b w wt) :
    ContinuousOn (energy a w Ω) (Ici 0) := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  intro t ht
  have hsub : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    change Ici 0 ∩ Iic (t + 1) ∈ 𝓝[Ici 0] t
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hsub
  have hIcc : Icc (0:ℝ) (t + 1) ⊆ Ici 0 := fun τ hτ => hτ.1
  have h1 : ContinuousOn (fun τ => ∫ x in Ω, w x τ ^ 2) (Icc 0 (t + 1)) :=
    continuousOn_setIntegral_of_continuousOn hcl subset_closure hΩ.measurableSet
      hb.measure_lt_top isCompact_Icc
      ((hw.cont.mono (prod_mono_right hIcc)).pow 2)
  have h2 : ContinuousOn (fun τ => ∫ x, a x * w x τ ^ 2 ∂PDEResLib.boundaryMeasure Ω)
      (Icc 0 (t + 1)) :=
    continuousOn_setIntegral_of_continuousOn hcl frontier_subset_closure
      isClosed_frontier.measurableSet (frontier_lt_top hC1 hb)
      isCompact_Icc
      ((ha.comp continuousOn_fst fun p (hp : p ∈ closure Ω ×ˢ Icc 0 (t + 1)) => hp.1).mul
        ((hw.cont.mono (prod_mono_right hIcc)).pow 2))
  exact (h1.add h2) t ⟨mem_Ici.mp ht, by linarith⟩

/-- **Energy identity.** For `t > 0`,
`E'(t) = −2∫_Ω a‖∇w‖² − 2∫_Ω b w² − 2∫_{∂Ω} a w² dS`. -/
theorem hasDerivAt_energy (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (ha : ContDiffOn ℝ 1 a O)
    (hbc : ContinuousOn b (closure Ω))
    (hw : IsDynamicBCHeatSolution Ω O a b w wt) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energy a w Ω)
      (-2 * (∫ x in Ω, a x * ‖gradient (fun y => w y t) x‖ ^ 2)
        - 2 * (∫ x in Ω, b x * w x t ^ 2)
        - 2 * ∫ x, a x * w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hδ : 0 < t / 2 := by linarith
  have hI0 : Icc (t - t / 2) (t + t / 2) ⊆ Ici 0 := fun τ hτ => by
    simp only [mem_Ici]; linarith [hτ.1]
  have hI1 : Icc (t - t / 2) (t + t / 2) ⊆ Ioi 0 := fun τ hτ => by
    simp only [mem_Ioi]; linarith [hτ.1]
  have hwc : ContinuousOn (fun p : E × ℝ => w p.1 p.2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hw.cont.mono (prod_mono_right hI0)
  have hwtc : ContinuousOn (fun p : E × ℝ => wt p.1 p.2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hw.cont_t.mono (prod_mono_right hI1)
  have hac : ContinuousOn (fun p : E × ℝ => a p.1)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) :=
    (ha.continuousOn.mono hΩO).comp continuousOn_fst fun p hp => hp.1
  -- ## Step 1: differentiate under both integrals
  have hw2c : ContinuousOn (fun p : E × ℝ => w p.1 p.2 ^ 2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hwc.pow 2
  have hwwt : ContinuousOn (fun p : E × ℝ => 2 * w p.1 p.2 * wt p.1 p.2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := (continuousOn_const.mul hwc).mul hwtc
  have haw2 : ContinuousOn (fun p : E × ℝ => a p.1 * w p.1 p.2 ^ 2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hac.mul hw2c
  have hawwt : ContinuousOn (fun p : E × ℝ => a p.1 * (2 * w p.1 p.2 * wt p.1 p.2))
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hac.mul hwwt
  have hd1 : HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2) (∫ x in Ω, 2 * w x t * wt x t) t := by
    refine hasDerivAt_setIntegral_of_continuousOn (f := fun x τ => w x τ ^ 2)
      (f' := fun x τ => 2 * w x τ * wt x τ) hcl subset_closure hΩ.measurableSet
      hb.measure_lt_top hδ hw2c hwwt ?_
    intro x hx τ hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    simpa using (hw.deriv_t x (subset_closure hx) τ hτ0).fun_pow 2
  have hd2 : HasDerivAt (fun τ => ∫ x, a x * w x τ ^ 2 ∂PDEResLib.boundaryMeasure Ω)
      (∫ x, a x * (2 * w x t * wt x t) ∂PDEResLib.boundaryMeasure Ω) t := by
    refine hasDerivAt_setIntegral_of_continuousOn (f := fun x τ => a x * w x τ ^ 2)
      (f' := fun x τ => a x * (2 * w x τ * wt x τ)) hcl frontier_subset_closure
      isClosed_frontier.measurableSet (frontier_lt_top hC1 hb) hδ
      haw2 hawwt ?_
    intro x hx τ hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have h := ((hw.deriv_t x (frontier_subset_closure hx) τ hτ0).fun_pow 2).const_mul (a x)
    simpa using h
  have hd := hd1.add hd2
  -- ## Step 2: identify the derivative via the equation and the boundary condition
  set W : E → ℝ := fun y => w y t with hW
  have hWc2 : ContDiffOn ℝ 2 W O := hw.slice t ht
  have hgrad : ContDiffOn ℝ 1 (fun y => gradient W y) O := contDiffOn_gradient hO hWc2
  have hF : ContDiffOn ℝ 1 (fun y => a y • gradient W y) O := ha.smul hgrad
  have hG := setIntegral_mul_trace_fderiv_smul_gradient_eq hΩ hb hC1 hO hΩO ha hWc2
  -- slice continuity on the closure / frontier
  have hWcl : ContinuousOn W (closure Ω) := hw.slice_continuousOn ht.le
  have hWtcl : ContinuousOn (fun y => wt y t) (closure Ω) := hw.slice_t_continuousOn ht
  have hafr : ContinuousOn a (frontier Ω) := (ha.continuousOn.mono hΩO).mono frontier_subset_closure
  have hWfr : ContinuousOn W (frontier Ω) := hWcl.mono frontier_subset_closure
  have hWtfr : ContinuousOn (fun y => wt y t) (frontier Ω) := hWtcl.mono frontier_subset_closure
  -- interior: ∫ 2 w wt = 2 ∫ w div(a∇w) − 2 ∫ b w²
  have hintA : IntegrableOn (fun x => W x *
      LinearMap.trace ℝ E (fderiv ℝ (fun y => a y • gradient W y) x : E →ₗ[ℝ] E)) Ω volume :=
    integrableOn_of_continuousOn_closure hb hΩO
      (hWc2.continuousOn.mul (continuousOn_trace_fderiv hO hF))
  have hintB : IntegrableOn (fun x => b x * W x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hb subset_rfl (hbc.mul (hWcl.pow 2))
  have hint1 : ∫ x in Ω, 2 * w x t * wt x t
      = 2 * (∫ x in Ω, W x *
          LinearMap.trace ℝ E (fderiv ℝ (fun y => a y • gradient W y) x : E →ₗ[ℝ] E)) -
        2 * ∫ x in Ω, b x * W x ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hintA.const_mul 2) (hintB.const_mul 2)]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have hp := hw.pde x hx t ht
    simp only [hW]
    have : wt x t = LinearMap.trace ℝ E
        (fderiv ℝ (fun y => a y • gradient (fun y => w y t) y) x : E →ₗ[ℝ] E) - b x * w x t := by
      linarith
    rw [this]
    ring
  -- boundary: ∫ a (2 w wt) = −2 ∫ a w ⟪∇w, ν⟫ − 2 ∫ a w²
  have hLip := hC1.hasLipschitzBoundary le_rfl
  have hintC : Integrable (fun x => a x * W x * (wt x t)) (PDEResLib.boundaryMeasure Ω) :=
    memLp_one_iff_integrable.1 (hLip.memLp_boundaryMeasure hb ((hafr.mul hWfr).mul hWtfr) 1)
  have hintD : Integrable (fun x => a x * W x ^ 2) (PDEResLib.boundaryMeasure Ω) :=
    memLp_one_iff_integrable.1 (hLip.memLp_boundaryMeasure hb (hafr.mul (hWfr.pow 2)) 1)
  have hsplit : ∫ x, (-(a x * W x * wt x t) - a x * W x ^ 2) ∂PDEResLib.boundaryMeasure Ω
      = -(∫ x, a x * W x * wt x t ∂PDEResLib.boundaryMeasure Ω)
        - ∫ x, a x * W x ^ 2 ∂PDEResLib.boundaryMeasure Ω := by
    have h := integral_sub (μ := PDEResLib.boundaryMeasure Ω)
      (f := fun x => -(a x * W x * wt x t)) (g := fun x => a x * W x ^ 2) hintC.neg hintD
    rw [integral_neg] at h
    exact h
  have hflux : ∫ x, a x * W x * ⟪gradient W x, PDEResLib.outwardNormal Ω x⟫
        ∂PDEResLib.boundaryMeasure Ω
      = -(∫ x, a x * W x * wt x t ∂PDEResLib.boundaryMeasure Ω) -
        ∫ x, a x * W x ^ 2 ∂PDEResLib.boundaryMeasure Ω := by
    rw [← hsplit]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    have hbcx := hw.bc x hx t ht
    simp only [hW]
    have : ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ = -wt x t - w x t := by
      linarith
    rw [this]
    ring
  have hint2 : ∫ x, a x * (2 * w x t * wt x t) ∂PDEResLib.boundaryMeasure Ω
      = 2 * ∫ x, a x * W x * wt x t ∂PDEResLib.boundaryMeasure Ω := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => ?_
    simp only [hW]
    ring
  -- assemble
  have hval : (∫ x in Ω, 2 * w x t * wt x t) +
        ∫ x, a x * (2 * w x t * wt x t) ∂PDEResLib.boundaryMeasure Ω
      = -2 * (∫ x in Ω, a x * ‖gradient (fun y => w y t) x‖ ^ 2)
        - 2 * (∫ x in Ω, b x * w x t ^ 2)
        - 2 * ∫ x, a x * w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω := by
    rw [hint1, hint2, hG, hflux]
    simp only [hW]
    ring
  rw [hval] at hd
  exact hd

/-- **Grönwall bound.** If `a ≥ 0` on `closure Ω` and `b ≥ −B` on `Ω` (`B ≥ 0`), then
`E(t) ≤ E(0) e^{2Bt}` for `t ≥ 0`. -/
theorem energy_le (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (ha : ContDiffOn ℝ 1 a O)
    (ha0 : ∀ x ∈ closure Ω, 0 ≤ a x)
    (hbc : ContinuousOn b (closure Ω)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ Ω, -B ≤ b x)
    (hw : IsDynamicBCHeatSolution Ω O a b w wt) {t : ℝ} (ht : 0 ≤ t) :
    energy a w Ω t ≤ energy a w Ω 0 * Real.exp (2 * B * t) := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  refine Gronwall.le_mul_exp_of_hasDerivAt_le
    (energy_continuousOn hΩ hb hC1 (ha.continuousOn.mono hΩO) hw)
    (fun τ hτ => hasDerivAt_energy hΩ hb hC1 hO hΩO ha hbc hw hτ) (fun τ hτ => ?_) ht
  -- E'(τ) ≤ 2B E(τ)
  have hWcl : ContinuousOn (fun y => w y τ) (closure Ω) := hw.slice_continuousOn hτ.le
  have h1 : 0 ≤ ∫ x in Ω, a x * ‖gradient (fun y => w y τ) x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x hx =>
      mul_nonneg (ha0 x (subset_closure hx)) (sq_nonneg _)
  have h2 : 0 ≤ ∫ x, a x * w x τ ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx =>
      mul_nonneg (ha0 x (frontier_subset_closure hx)) (sq_nonneg _)
  have h3 : -(∫ x in Ω, b x * w x τ ^ 2) ≤ B * ∫ x in Ω, w x τ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_of_continuousOn_closure hb subset_rfl (hbc.mul (hWcl.pow 2))).neg
      ((integrableOn_of_continuousOn_closure hb subset_rfl (hWcl.pow 2)).const_mul B)
      hΩ.measurableSet fun x hx => ?_
    have := hB x hx
    nlinarith [sq_nonneg (w x τ)]
  have h4 : 0 ≤ ∫ x in Ω, w x τ ^ 2 := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  simp only [energy]
  nlinarith [h1, h2, h3, h4, hB0, mul_nonneg hB0 h2]

/-- **Uniqueness engine.** A smooth solution of the homogeneous dynamic-boundary problem
with `a ≥ 0` on `closure Ω` and `b` bounded below on `Ω` vanishes on `closure Ω × [0, ∞)`. -/
theorem eq_zero (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (ha : ContDiffOn ℝ 1 a O)
    (ha0 : ∀ x ∈ closure Ω, 0 ≤ a x)
    (hbc : ContinuousOn b (closure Ω)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ Ω, -B ≤ b x)
    (hw : IsDynamicBCHeatSolution Ω O a b w wt) :
    ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → w x t = 0 := by
  intro x hx t ht
  -- E(0) = 0
  have hE0 : energy a w Ω 0 = 0 := by
    have h0 := hw.init_closure
    simp only [energy]
    have e1 : ∫ x in Ω, w x 0 ^ 2 = 0 := by
      rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ => (0:ℝ))
        fun y hy => by simp [h0 y (subset_closure hy)]]
      simp
    have e2 : ∫ x, a x * w x 0 ^ 2 ∂PDEResLib.boundaryMeasure Ω = 0 := by
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet (g := fun _ => (0:ℝ))
        fun y hy => by simp [h0 y (frontier_subset_closure hy)]]
      simp
    rw [e1, e2, add_zero]
  have hle := hw.energy_le hΩ hb hC1 hO hΩO ha ha0 hbc hB0 hB ht
  rw [hE0, zero_mul] at hle
  have hWcl : ContinuousOn (fun y => w y t) (closure Ω) := hw.slice_continuousOn ht
  have h1 : 0 ≤ ∫ x in Ω, w x t ^ 2 := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x, a x * w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx =>
      mul_nonneg (ha0 x (frontier_subset_closure hx)) (sq_nonneg _)
  have hint0 : ∫ x in Ω, w x t ^ 2 = 0 := by
    simp only [energy] at hle
    linarith
  have hWsq : ContinuousOn (fun y => w y t ^ 2) Ω := (hWcl.mono subset_closure).pow 2
  have hWsq' : ContinuousOn (fun y => w y t ^ 2) (closure Ω) := hWcl.pow 2
  have hzero : ∀ y ∈ Ω, w y t ^ 2 = 0 :=
    PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ hWsq (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn_closure hb subset_rfl hWsq') hint0
  have hzero' : ∀ y ∈ Ω, w y t = 0 := fun y hy => pow_eq_zero_iff two_ne_zero |>.mp (hzero y hy)
  exact eq_zero_on_closure_of_continuousOn hWcl hzero' x hx

end IsDynamicBCHeatSolution

end Parabolic

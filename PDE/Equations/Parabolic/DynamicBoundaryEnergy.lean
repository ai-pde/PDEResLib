import PDE.Basics.Laplace.RobinUniqueness
import PDE.Methods.ODEMethods.GronwallInequalities

/-!
# Energy method for divergence-form parabolic problems with dynamic boundary conditions

For the initial–boundary value problem

    w_t − ∇·(a(x)∇w) + b(x) w = 0   in Ω × (0,∞),
    w(·,0) = 0                       in Ω,
    w_t + ∂_ν w + w = 0              on ∂Ω × (0,∞)

on a bounded `C¹` domain `Ω ⊂ ℝⁿ` with `a ∈ C¹`, `a ≥ 0`, `b` continuous and bounded
below by `−B`, the **interior–boundary energy**

    E(t) = ∫_Ω w² dx + ∫_{∂Ω} a w² dS

satisfies the exact identity (obtained from the divergence theorem applied to
`a w ∇w` and the dynamic boundary condition)

    E'(t) + 2∫_Ω a|∇w|² + 2∫_{∂Ω} a w² + 2∫_Ω b w² = 0,

hence `E' ≤ 2B E`, and Grönwall gives `E ≡ 0`, so `w ≡ 0`: **smooth solutions of the
dynamic-boundary problem are unique** (`IsDynamicBCHeatSolution.eq_zero`).

## Contents

* Parameter integrals over compact sets (finite measure, jointly continuous
  integrands): `integrableOn_of_continuousOn_closure`,
  `integrableOn_frontier_of_continuousOn`, `hasDerivAt_setIntegral_of_continuousOn`
  (differentiation under the integral), `continuousOn_setIntegral_of_continuousOn`.
* Grönwall: `Gronwall.gronwall_of_hasDerivAt_le` (`PDE.Methods.ODEMethods.GronwallInequalities`).
* `weighted_green_identity` — `∫_Ω w ∇·(a∇w) = −∫_Ω a|∇w|² + ∫_{∂Ω} a w ∂_ν w`.
* `eq_zero_on_closure_of_continuousOn` — vanishing on `Ω` extends to `closure Ω`.
* `IsDynamicBCHeatSolution` (the homogeneous problem), the energy identity
  `IsDynamicBCHeatSolution.hasDerivAt_energy`, the Grönwall bound and
  `IsDynamicBCHeatSolution.eq_zero`.

Conventions follow `PDE.Equations.Parabolic.EnergyDecay`: `w : EN m → ℝ → ℝ`,
time slices `C²` on an open neighbourhood `O ⊇ closure Ω`, the time derivative given
by an explicit function `wt` with `HasDerivAt (w x) (wt x t) t`, joint continuity of
`w` on `closure Ω × [0,∞)` and of `wt` on `closure Ω × (0,∞)`.
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Parabolic

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-! ### 0. Locality and linearity of the divergence -/

/-- The divergence at `x` only depends on the germ of the field at `x`. -/
lemma div_congr_of_eventuallyEq {F G : EN m → EN m} {x : EN m} (h : F =ᶠ[𝓝 x] G) :
    div F x = div G x := by
  unfold div
  rw [h.fderiv_eq]

/-- `div (F − G) = div F − div G` at a point where both fields are differentiable. -/
lemma div_sub {F G : EN m → EN m} {x : EN m} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    div (fun y => F y - G y) x = div F x - div G x := by
  unfold div
  rw [fderiv_fun_sub hF hG, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_apply, inner_sub_left]

/-! ### 1. Parameter integrals over compact sets -/

/-- A function continuous on `closure Ω` (`Ω` bounded) is integrable on `Ω`. -/
lemma integrableOn_of_continuousOn_closure (hb : IsBounded Ω) {f : EN m → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω volume := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  exact (hf.integrableOn_compact hcl).mono_set subset_closure

/-- A function continuous on `∂Ω` is integrable on `∂Ω` for the surface measure
(`μHE[m] (∂Ω) < ∞` for bounded `C¹` domains). -/
lemma integrableOn_frontier_of_continuousOn (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {f : EN m → ℝ} (hf : ContinuousOn f (frontier Ω)) :
    IntegrableOn f (frontier Ω) μHE[m] := by
  have hcl : IsCompact (frontier Ω) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := hcl.exists_bound_of_continuousOn hf
  haveI : IsFiniteMeasure (μHE[m].restrict (frontier Ω)) :=
    isFiniteMeasure_restrict.mpr (measure_frontier_lt_top hm hΩ hb hC1).ne
  refine Integrable.of_bound (hf.aestronglyMeasurable isClosed_frontier.measurableSet) M ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx using hM x hx

/-- **Differentiation under a set integral.** If `f` and `f'` are jointly continuous on
`K' × [t−δ, t+δ]` with `K'` compact, `K ⊆ K'` measurable of finite `μ`-measure, and
`∂_τ f(x, τ) = f'(x, τ)` for `x ∈ K`, `|τ − t| < δ`, then
`(d/dτ) ∫_K f(x, τ) dμ = ∫_K f'(x, t) dμ` at `τ = t`. -/
theorem hasDerivAt_setIntegral_of_continuousOn {μ : Measure (EN m)} {K K' : Set (EN m)}
    (hK' : IsCompact K') (hKK' : K ⊆ K') (hKm : MeasurableSet K) (hμK : μ K < ∞)
    {f f' : EN m → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : EN m × ℝ => f p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hcont' : ContinuousOn (fun p : EN m × ℝ => f' p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hderiv : ∀ x ∈ K, ∀ τ ∈ Ioo (t - δ) (t + δ), HasDerivAt (f x) (f' x τ) τ) :
    HasDerivAt (fun τ => ∫ x in K, f x τ ∂μ) (∫ x in K, f' x t ∂μ) t := by
  have hs_mem : Ioo (t - δ) (t + δ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hKI : IsCompact (K' ×ˢ Icc (t - δ) (t + δ)) := hK'.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hKI.exists_bound_of_continuousOn hcont'
  obtain ⟨M₀, hM₀⟩ := hKI.exists_bound_of_continuousOn hcont
  have hslice : ∀ τ ∈ Icc (t - δ) (t + δ), ContinuousOn (fun x => f x τ) K := fun τ hτ =>
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hKK' hx, hτ⟩
  have hslice' : ∀ τ ∈ Icc (t - δ) (t + δ), ContinuousOn (fun x => f' x τ) K := fun τ hτ =>
    hcont'.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hKK' hx, hτ⟩
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hμK.ne
  have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => f x τ) (F' := fun τ x => f' x τ) (bound := fun _ => M)
    (μ := μ.restrict K) hs_mem
    (by
      filter_upwards [hs_mem] with τ hτ
      exact (hslice τ (Ioo_subset_Icc_self hτ)).aestronglyMeasurable hKm)
    (by
      refine Integrable.of_bound ((hslice t htI).aestronglyMeasurable hKm) M₀ ?_
      filter_upwards [ae_restrict_mem hKm] with x hx
      exact hM₀ (x, t) ⟨hKK' hx, htI⟩)
    ((hslice' t htI).aestronglyMeasurable hKm)
    (by
      filter_upwards [ae_restrict_mem hKm] with x hx τ hτ
      exact hM (x, τ) ⟨hKK' hx, Ioo_subset_Icc_self hτ⟩)
    (integrable_const M)
    (by
      filter_upwards [ae_restrict_mem hKm] with x hx τ hτ
      exact hderiv x hx τ hτ)
  exact key.2

/-- **Continuity of a parameter integral** over a set of finite measure inside a compact
set on which the integrand is jointly continuous. -/
theorem continuousOn_setIntegral_of_continuousOn {μ : Measure (EN m)} {K K' : Set (EN m)}
    (hK' : IsCompact K') (hKK' : K ⊆ K') (hKm : MeasurableSet K) (hμK : μ K < ∞)
    {f : EN m → ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hcont : ContinuousOn (fun p : EN m × ℝ => f p.1 p.2) (K' ×ˢ I)) :
    ContinuousOn (fun τ => ∫ x in K, f x τ ∂μ) I := by
  obtain ⟨M, hM⟩ := (hK'.prod hI).exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hμK.ne
  refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro τ hτ
    exact (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hKK' hx, hτ⟩).aestronglyMeasurable hKm
  · intro τ hτ
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact hM (x, τ) ⟨hKK' hx, hτ⟩
  · filter_upwards [ae_restrict_mem hKm] with x hx
    exact hcont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hKK' hx, hτ⟩

/-! ### 3. Weighted Green identity and a closure lemma -/

/-- **Weighted Green identity.** For `a ∈ C¹(O)`, `w ∈ C²(O)`,

    ∫_Ω w ∇·(a∇w) = −∫_Ω a ‖∇w‖² + ∫_{∂Ω} a w ⟪∇w, ν⟫ dS

(divergence theorem for the field `w · (a∇w)` and the product rule). -/
theorem weighted_green_identity (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {a w : EN m → ℝ} (ha : ContDiffOn ℝ 1 a O)
    (hw : ContDiffOn ℝ 2 w O) :
    ∫ x in Ω, w x * div (fun y => a y • gradient w y) x
      = -(∫ x in Ω, a x * ‖gradient w x‖ ^ 2)
        + ∫ x in frontier Ω, a x * w x * ⟪gradient w x, ν x⟫ ∂μHE[m] := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw1 : ContDiffOn ℝ 1 w O := hw.of_le one_le_two
  have hgrad : ContDiffOn ℝ 1 (fun y => gradient w y) O := contDiffOn_gradient hO hw
  have hF : ContDiffOn ℝ 1 (fun y => a y • gradient w y) O := ha.smul hgrad
  have hflux : ∫ x in Ω, div (fun y => w y • (a y • gradient w y)) x
      = ∫ x in frontier Ω, ⟪w x • (a x • gradient w x), ν x⟫ ∂μHE[m] :=
    divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO (hw1.smul hF) hν
  have hL : ∫ x in Ω, div (fun y => w y • (a y • gradient w y)) x
      = ∫ x in Ω, (a x * ‖gradient w x‖ ^ 2 + w x * div (fun y => a y • gradient w y) x) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [div_smul_eq (differentiableAt_of_contDiffOn hO hw1 (hΩsub hx))
      (differentiableAt_of_contDiffOn' hO hF (hΩsub hx)), real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hR : ∫ x in frontier Ω, ⟪w x • (a x • gradient w x), ν x⟫ ∂μHE[m]
      = ∫ x in frontier Ω, a x * w x * ⟪gradient w x, ν x⟫ ∂μHE[m] := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    ring
  have hint1 : IntegrableOn (fun x => a x * ‖gradient w x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (ha.continuousOn.mul (hgrad.continuousOn.norm.pow 2))
  have hint2 : IntegrableOn (fun x => w x * div (fun y => a y • gradient w y) x) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (hw.continuousOn.mul (continuousOn_div hO hF))
  rw [hL, integral_add hint1 hint2, hR] at hflux
  linarith

/-- A function continuous on `closure Ω` and vanishing on `Ω` vanishes on `closure Ω`. -/
lemma eq_zero_on_closure_of_continuousOn {f : EN m → ℝ} (hf : ContinuousOn f (closure Ω))
    (h0 : ∀ x ∈ Ω, f x = 0) : ∀ x ∈ closure Ω, f x = 0 := by
  have hcl : IsClosed (closure Ω ∩ f ⁻¹' {0}) :=
    hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hsub : closure Ω ⊆ closure Ω ∩ f ⁻¹' {0} :=
    hcl.closure_subset_iff.mpr fun x hx => ⟨subset_closure hx, h0 x hx⟩
  intro x hx
  exact (hsub hx).2

/-! ### 4. The homogeneous dynamic-boundary problem -/

/-- A smooth solution of the homogeneous problem
`w_t − ∇·(a∇w) + b w = 0` in `Ω × (0,∞)`, `w(·,0) = 0` in `Ω`,
`w_t + ∂_ν w + w = 0` on `∂Ω × (0,∞)`: time slices `C²` on the open neighbourhood `O` of
`closure Ω`, time derivative `wt` on `closure Ω × (0,∞)`, the equation, the dynamic
boundary condition, the initial condition, and joint continuity of `w` on
`closure Ω × [0,∞)` and of `wt` on `closure Ω × (0,∞)`. -/
structure IsDynamicBCHeatSolution (Ω O : Set (EN m)) (ν : EN m → EN m) (a b : EN m → ℝ)
    (w wt : EN m → ℝ → ℝ) : Prop where
  slice : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => w y t) O
  deriv_t : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 < t → HasDerivAt (w x) (wt x t) t
  pde : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    wt x t - div (fun y => a y • gradient (fun y => w y t) y) x + b x * w x t = 0
  bc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    wt x t + ⟪gradient (fun y => w y t) x, ν x⟫ + w x t = 0
  init : ∀ x ∈ Ω, w x 0 = 0
  cont : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2) (closure Ω ×ˢ Ici 0)
  cont_t : ContinuousOn (fun p : EN m × ℝ => wt p.1 p.2) (closure Ω ×ˢ Ioi 0)

namespace IsDynamicBCHeatSolution

variable {O : Set (EN m)} {a b : EN m → ℝ} {w wt : EN m → ℝ → ℝ}

/-- The interior–boundary energy `E(t) = ∫_Ω w² + ∫_{∂Ω} a w² dS`. -/
noncomputable def energy (a : EN m → ℝ) (w : EN m → ℝ → ℝ) (Ω : Set (EN m)) (t : ℝ) : ℝ :=
  (∫ x in Ω, w x t ^ 2) + ∫ x in frontier Ω, a x * w x t ^ 2 ∂μHE[m]

/-- Time slices of `w` are continuous on `closure Ω` for `t ≥ 0`. -/
lemma slice_continuousOn (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y => w y t) (closure Ω) :=
  hw.cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht⟩

/-- Time slices of `wt` are continuous on `closure Ω` for `t > 0`. -/
lemma slice_t_continuousOn (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y => wt y t) (closure Ω) :=
  hw.cont_t.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht⟩

/-- `w(·, 0) = 0` on `closure Ω`. -/
lemma init_closure (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) :
    ∀ x ∈ closure Ω, w x 0 = 0 :=
  eq_zero_on_closure_of_continuousOn (hw.slice_continuousOn le_rfl) hw.init

/-- The energy is continuous on `[0, ∞)`. -/
lemma energy_continuousOn (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (ha : ContinuousOn a (closure Ω))
    (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) :
    ContinuousOn (energy a w Ω) (Ici 0) := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  intro t ht
  have hsub : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    apply inter_mem_nhdsWithin
    exact Iic_mem_nhds (by linarith [mem_Ici.mp ht])
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hsub
  have hIcc : Icc (0:ℝ) (t + 1) ⊆ Ici 0 := fun τ hτ => hτ.1
  have h1 : ContinuousOn (fun τ => ∫ x in Ω, w x τ ^ 2) (Icc 0 (t + 1)) :=
    continuousOn_setIntegral_of_continuousOn hcl subset_closure hΩ.measurableSet
      hb.measure_lt_top isCompact_Icc
      ((hw.cont.mono (prod_mono_right hIcc)).pow 2)
  have h2 : ContinuousOn (fun τ => ∫ x in frontier Ω, a x * w x τ ^ 2 ∂μHE[m]) (Icc 0 (t + 1)) :=
    continuousOn_setIntegral_of_continuousOn hcl frontier_subset_closure
      isClosed_frontier.measurableSet (measure_frontier_lt_top hm hΩ hb hC1) isCompact_Icc
      ((ha.comp continuousOn_fst fun p hp => hp.1).mul
        ((hw.cont.mono (prod_mono_right hIcc)).pow 2))
  exact (h1.add h2) t ⟨mem_Ici.mp ht, by linarith⟩

/-- **Energy identity.** For `t > 0`,
`E'(t) = −2∫_Ω a‖∇w‖² − 2∫_Ω b w² − 2∫_{∂Ω} a w² dS`. -/
theorem hasDerivAt_energy (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) (ha : ContDiffOn ℝ 1 a O) (hbc : ContinuousOn b (closure Ω))
    (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energy a w Ω)
      (-2 * (∫ x in Ω, a x * ‖gradient (fun y => w y t) x‖ ^ 2)
        - 2 * (∫ x in Ω, b x * w x t ^ 2)
        - 2 * ∫ x in frontier Ω, a x * w x t ^ 2 ∂μHE[m]) t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hδ : 0 < t / 2 := by linarith
  have hI0 : Icc (t - t / 2) (t + t / 2) ⊆ Ici 0 := fun τ hτ => by
    simp only [mem_Ici]; linarith [hτ.1]
  have hI1 : Icc (t - t / 2) (t + t / 2) ⊆ Ioi 0 := fun τ hτ => by
    simp only [mem_Ioi]; linarith [hτ.1]
  have hwc : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hw.cont.mono (prod_mono_right hI0)
  have hwtc : ContinuousOn (fun p : EN m × ℝ => wt p.1 p.2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hw.cont_t.mono (prod_mono_right hI1)
  have hac : ContinuousOn (fun p : EN m × ℝ => a p.1)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) :=
    (ha.continuousOn.mono hΩO).comp continuousOn_fst fun p hp => hp.1
  -- ## Step 1: differentiate under both integrals
  have hw2c : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2 ^ 2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hwc.pow 2
  have hwwt : ContinuousOn (fun p : EN m × ℝ => 2 * w p.1 p.2 * wt p.1 p.2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := (continuousOn_const.mul hwc).mul hwtc
  have haw2 : ContinuousOn (fun p : EN m × ℝ => a p.1 * w p.1 p.2 ^ 2)
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hac.mul hw2c
  have hawwt : ContinuousOn (fun p : EN m × ℝ => a p.1 * (2 * w p.1 p.2 * wt p.1 p.2))
      (closure Ω ×ˢ Icc (t - t / 2) (t + t / 2)) := hac.mul hwwt
  have hd1 : HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2) (∫ x in Ω, 2 * w x t * wt x t) t := by
    refine hasDerivAt_setIntegral_of_continuousOn (f := fun x τ => w x τ ^ 2)
      (f' := fun x τ => 2 * w x τ * wt x τ) hcl subset_closure hΩ.measurableSet
      hb.measure_lt_top hδ hw2c hwwt ?_
    intro x hx τ hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    simpa using (hw.deriv_t x (subset_closure hx) τ hτ0).fun_pow 2
  have hd2 : HasDerivAt (fun τ => ∫ x in frontier Ω, a x * w x τ ^ 2 ∂μHE[m])
      (∫ x in frontier Ω, a x * (2 * w x t * wt x t) ∂μHE[m]) t := by
    refine hasDerivAt_setIntegral_of_continuousOn (f := fun x τ => a x * w x τ ^ 2)
      (f' := fun x τ => a x * (2 * w x τ * wt x τ)) hcl frontier_subset_closure
      isClosed_frontier.measurableSet (measure_frontier_lt_top hm hΩ hb hC1) hδ
      haw2 hawwt ?_
    intro x hx τ hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have h := ((hw.deriv_t x (frontier_subset_closure hx) τ hτ0).fun_pow 2).const_mul (a x)
    simpa using h
  have hd := hd1.add hd2
  -- ## Step 2: identify the derivative via the equation and the boundary condition
  set W : EN m → ℝ := fun y => w y t with hW
  have hWc2 : ContDiffOn ℝ 2 W O := hw.slice t ht
  have hgrad : ContDiffOn ℝ 1 (fun y => gradient W y) O := contDiffOn_gradient hO hWc2
  have hF : ContDiffOn ℝ 1 (fun y => a y • gradient W y) O := ha.smul hgrad
  have hG := weighted_green_identity hm hΩ hb hC1 hO hΩO hν ha hWc2
  -- slice continuity on the closure / frontier
  have hWcl : ContinuousOn W (closure Ω) := hw.slice_continuousOn ht.le
  have hWtcl : ContinuousOn (fun y => wt y t) (closure Ω) := hw.slice_t_continuousOn ht
  have hafr : ContinuousOn a (frontier Ω) := (ha.continuousOn.mono hΩO).mono frontier_subset_closure
  have hWfr : ContinuousOn W (frontier Ω) := hWcl.mono frontier_subset_closure
  have hWtfr : ContinuousOn (fun y => wt y t) (frontier Ω) := hWtcl.mono frontier_subset_closure
  -- interior: ∫ 2 w wt = 2 ∫ w div(a∇w) − 2 ∫ b w²
  have hintA : IntegrableOn (fun x => W x * div (fun y => a y • gradient W y) x) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (hWc2.continuousOn.mul (continuousOn_div hO hF))
  have hintB : IntegrableOn (fun x => b x * W x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hb (hbc.mul (hWcl.pow 2))
  have hint1 : ∫ x in Ω, 2 * w x t * wt x t
      = 2 * (∫ x in Ω, W x * div (fun y => a y • gradient W y) x) - 2 * ∫ x in Ω, b x * W x ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hintA.const_mul 2) (hintB.const_mul 2)]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have hp := hw.pde x hx t ht
    simp only [hW]
    have : wt x t = div (fun y => a y • gradient (fun y => w y t) y) x - b x * w x t := by linarith
    rw [this]
    ring
  -- boundary: ∫ a (2 w wt) = −2 ∫ a w ⟪∇w, ν⟫ − 2 ∫ a w²
  have hintC : IntegrableOn (fun x => a x * W x * (wt x t)) (frontier Ω) μHE[m] :=
    integrableOn_frontier_of_continuousOn hm hΩ hb hC1 ((hafr.mul hWfr).mul hWtfr)
  have hintD : IntegrableOn (fun x => a x * W x ^ 2) (frontier Ω) μHE[m] :=
    integrableOn_frontier_of_continuousOn hm hΩ hb hC1 (hafr.mul (hWfr.pow 2))
  have hsplit : ∫ x in frontier Ω, (-(a x * W x * wt x t) - a x * W x ^ 2) ∂μHE[m]
      = -(∫ x in frontier Ω, a x * W x * wt x t ∂μHE[m])
        - ∫ x in frontier Ω, a x * W x ^ 2 ∂μHE[m] := by
    have h := integral_sub (μ := μHE[m].restrict (frontier Ω))
      (f := fun x => -(a x * W x * wt x t)) (g := fun x => a x * W x ^ 2) hintC.neg hintD
    rw [integral_neg] at h
    exact h
  have hflux : ∫ x in frontier Ω, a x * W x * ⟪gradient W x, ν x⟫ ∂μHE[m]
      = -(∫ x in frontier Ω, a x * W x * wt x t ∂μHE[m]) - ∫ x in frontier Ω, a x * W x ^ 2 ∂μHE[m] := by
    rw [← hsplit]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    have hbcx := hw.bc x hx t ht
    simp only [hW]
    have : ⟪gradient (fun y => w y t) x, ν x⟫ = -wt x t - w x t := by linarith
    rw [this]
    ring
  have hint2 : ∫ x in frontier Ω, a x * (2 * w x t * wt x t) ∂μHE[m]
      = 2 * ∫ x in frontier Ω, a x * W x * wt x t ∂μHE[m] := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => ?_
    simp only [hW]
    ring
  -- assemble
  have hval : (∫ x in Ω, 2 * w x t * wt x t) + ∫ x in frontier Ω, a x * (2 * w x t * wt x t) ∂μHE[m]
      = -2 * (∫ x in Ω, a x * ‖gradient (fun y => w y t) x‖ ^ 2)
        - 2 * (∫ x in Ω, b x * w x t ^ 2)
        - 2 * ∫ x in frontier Ω, a x * w x t ^ 2 ∂μHE[m] := by
    rw [hint1, hint2, hG, hflux]
    simp only [hW]
    ring
  rw [hval] at hd
  exact hd

/-- **Grönwall bound.** If `a ≥ 0` on `closure Ω` and `b ≥ −B` on `Ω` (`B ≥ 0`), then
`E(t) ≤ E(0) e^{2Bt}` for `t ≥ 0`. -/
theorem energy_le (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) (ha : ContDiffOn ℝ 1 a O) (ha0 : ∀ x ∈ closure Ω, 0 ≤ a x)
    (hbc : ContinuousOn b (closure Ω)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ Ω, -B ≤ b x)
    (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) {t : ℝ} (ht : 0 ≤ t) :
    energy a w Ω t ≤ energy a w Ω 0 * Real.exp (2 * B * t) := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  refine Gronwall.gronwall_of_hasDerivAt_le
    (energy_continuousOn hm hΩ hb hC1 (ha.continuousOn.mono hΩO) hw)
    (fun τ hτ => hasDerivAt_energy hm hΩ hb hC1 hO hΩO hν ha hbc hw hτ) (fun τ hτ => ?_) ht
  -- E'(τ) ≤ 2B E(τ)
  have hWcl : ContinuousOn (fun y => w y τ) (closure Ω) := hw.slice_continuousOn hτ.le
  have h1 : 0 ≤ ∫ x in Ω, a x * ‖gradient (fun y => w y τ) x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x hx =>
      mul_nonneg (ha0 x (subset_closure hx)) (sq_nonneg _)
  have h2 : 0 ≤ ∫ x in frontier Ω, a x * w x τ ^ 2 ∂μHE[m] :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx =>
      mul_nonneg (ha0 x (frontier_subset_closure hx)) (sq_nonneg _)
  have h3 : -(∫ x in Ω, b x * w x τ ^ 2) ≤ B * ∫ x in Ω, w x τ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_of_continuousOn_closure hb (hbc.mul (hWcl.pow 2))).neg
      ((integrableOn_of_continuousOn_closure hb (hWcl.pow 2)).const_mul B)
      hΩ.measurableSet fun x hx => ?_
    have := hB x hx
    nlinarith [sq_nonneg (w x τ)]
  have h4 : 0 ≤ ∫ x in Ω, w x τ ^ 2 := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  simp only [energy]
  nlinarith [h1, h2, h3, h4, hB0, mul_nonneg hB0 h2]

/-- **Uniqueness engine.** A smooth solution of the homogeneous dynamic-boundary problem
with `a ≥ 0` on `closure Ω` and `b` bounded below on `Ω` vanishes on `closure Ω × [0, ∞)`. -/
theorem eq_zero (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) (ha : ContDiffOn ℝ 1 a O) (ha0 : ∀ x ∈ closure Ω, 0 ≤ a x)
    (hbc : ContinuousOn b (closure Ω)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ Ω, -B ≤ b x)
    (hw : IsDynamicBCHeatSolution Ω O ν a b w wt) :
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
    have e2 : ∫ x in frontier Ω, a x * w x 0 ^ 2 ∂μHE[m] = 0 := by
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet (g := fun _ => (0:ℝ))
        fun y hy => by simp [h0 y (frontier_subset_closure hy)]]
      simp
    rw [e1, e2, add_zero]
  have hle := hw.energy_le hm hΩ hb hC1 hO hΩO hν ha ha0 hbc hB0 hB ht
  rw [hE0, zero_mul] at hle
  have hWcl : ContinuousOn (fun y => w y t) (closure Ω) := hw.slice_continuousOn ht
  have h1 : 0 ≤ ∫ x in Ω, w x t ^ 2 := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x in frontier Ω, a x * w x t ^ 2 ∂μHE[m] :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx =>
      mul_nonneg (ha0 x (frontier_subset_closure hx)) (sq_nonneg _)
  have hint0 : ∫ x in Ω, w x t ^ 2 = 0 := by
    simp only [energy] at hle
    linarith
  have hWsq : ContinuousOn (fun y => w y t ^ 2) Ω := (hWcl.mono subset_closure).pow 2
  have hWsq' : ContinuousOn (fun y => w y t ^ 2) (closure Ω) := hWcl.pow 2
  have hzero : ∀ y ∈ Ω, w y t ^ 2 = 0 :=
    Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ hWsq (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn_closure hb hWsq') hint0
  have hzero' : ∀ y ∈ Ω, w y t = 0 := fun y hy => pow_eq_zero_iff two_ne_zero |>.mp (hzero y hy)
  exact eq_zero_on_closure_of_continuousOn hWcl hzero' x hx

end IsDynamicBCHeatSolution

end Parabolic

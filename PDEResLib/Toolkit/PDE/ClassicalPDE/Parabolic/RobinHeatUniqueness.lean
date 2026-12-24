import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.DynamicBoundaryEnergy

/-!
# Energy method for the heat equation with Robin boundary condition

For the homogeneous Robin heat problem on a bounded `C¹` domain `Ω` of a finite-dimensional real
inner product space `E` (Mathlib's Laplacian `Δ`, surface measure `PDEResLib.boundaryMeasure Ω`),

    w_t = Δw in Ω × (0,T),   ∂_ν w + β w = 0 on ∂Ω × (0,T),   w(·,0) = 0,

the energy `E(t) = ∫_Ω w(·,t)²` satisfies `E'(t) = −2∫_Ω |∇w|² − 2β ∫_{∂Ω} w² ≤ 0`
(differentiation under the integral + the PDE + Green's first identity with the Robin condition
rewriting the boundary flux), so `E ≡ 0` and `w ≡ 0`: **classical solutions of the Robin
initial–boundary value problem are unique**.

## Main declarations

* `integral_mul_laplacian_of_robin` — `∫_Ω v Δv = −∫_Ω |∇v|² − β ∫_{∂Ω} v²` under the Robin
  condition.
* `heat_energy_dissipation_robin` — the energy identity `E'(t) = −2∫|∇w|² − 2β∫_{∂Ω} w²`.
* `heat_robin_eq_zero` — the uniqueness engine.
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal Laplacian
open ParametricIntegral (hasDerivAt_setIntegral_of_continuousOn
  continuousOn_setIntegral_of_continuousOn)
open Elliptic (integrableOn_of_continuousOn_closure)

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **Green's identity with the Robin condition**: if `v ∈ C²(O)`, `O ⊇ closure Ω`, and
`⟪∇v, ν⟫ = −βv` on `∂Ω` (`ν = outwardNormal Ω`), then `∫_Ω v Δv = −∫_Ω ‖∇v‖² − β ∫_{∂Ω} v²`. -/
theorem integral_mul_laplacian_of_robin (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v O) {β : ℝ}
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient v x, PDEResLib.outwardNormal Ω x⟫ = -(β * v x)) :
    ∫ x in Ω, v x * Δ v x =
      -(∫ x in Ω, ‖gradient v x‖ ^ 2) - β * ∫ x, v x ^ 2 ∂PDEResLib.boundaryMeasure Ω := by
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO (hv.of_le one_le_two) hv
  have hgv : ContinuousOn (gradient v) O :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hR : ∫ x, v x * ⟪gradient v x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω
      = -(β * ∫ x, v x ^ 2 ∂PDEResLib.boundaryMeasure Ω) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    rw [hRobin x hx]
    ring
  have hlapC : ContinuousOn (Δ v) O := hv.continuousOn_laplacian hO
  have hint1 : IntegrableOn (fun x => v x * Δ v x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hv.continuousOn.mul hlapC)
  have hint2 : IntegrableOn (fun x => ⟪gradient v x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO
      (hgv.inner hgv)
  rw [integral_add hint1 hint2, hR] at hG
  have hnorm : ∫ x in Ω, ⟪gradient v x, gradient v x⟫ = ∫ x in Ω, ‖gradient v x‖ ^ 2 :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => real_inner_self_eq_norm_sq _
  rw [hnorm] at hG
  linarith

/-- **Energy dissipation for the Robin heat equation** on the time window `(0, T)`:
`E'(t) = −2∫_Ω ‖∇w(·,t)‖² − 2β ∫_{∂Ω} w(·,t)²` where `E(t) = ∫_Ω w(·,t)²`. -/
theorem heat_energy_dissipation_robin (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {w : E → ℝ → ℝ} {T : ℝ}
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O) {β : ℝ}
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T,
      ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ = -(β * w x t))
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (w x) (Δ (fun y => w y t) x) t)
    (hw_cont : ContinuousOn (fun p : E × ℝ => w p.1 p.2) (closure Ω ×ˢ Ioo 0 T))
    (hlap_cont : ContinuousOn (fun p : E × ℝ => Δ (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2)
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) t := by
  set δ : ℝ := min (t / 2) ((T - t) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hwin : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun τ hτ =>
    ⟨by linarith [hτ.1, min_le_left (t / 2) ((T - t) / 2)],
     by linarith [hτ.2, min_le_right (t / 2) ((T - t) / 2)]⟩
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hd := hasDerivAt_setIntegral_of_continuousOn (μ := volume) (K := Ω) (K' := closure Ω)
    hK' subset_closure hΩ.measurableSet hb.measure_lt_top
    (f := fun x τ => w x τ ^ 2) (f' := fun x τ => 2 * w x τ * Δ (fun y => w y τ) x)
    hδpos ((hw_cont.mono (prod_mono_right hwin)).fun_pow 2)
    ((continuousOn_const.fun_mul (hw_cont.mono (prod_mono_right hwin))).fun_mul
      (hlap_cont.mono (prod_mono_right hwin)))
    (fun x hx τ hτ => by
      have h := (hheat x hx τ (hwin (Ioo_subset_Icc_self hτ))).fun_pow 2
      simpa using h)
  have hval : ∫ x in Ω, 2 * w x t * Δ (fun y => w y t) x =
      -2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω := by
    have h2 : ∫ x in Ω, 2 * w x t * Δ (fun y => w y t) x
        = 2 * ∫ x in Ω, w x t * Δ (fun y => w y t) x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
    rw [h2, integral_mul_laplacian_of_robin hΩ hb hC1 hO hΩO (hw_slice t ht)
      (fun x hx => hbc x hx t ht)]
    ring
  rw [hval] at hd
  exact hd

/-- **Uniqueness engine for the Robin heat problem**: a classical solution of the homogeneous
problem `w_t = Δw` in `Ω × (0,T)`, `∂_ν w + βw = 0` on `∂Ω × (0,T)` (`β ≥ 0`), `w(·,0) = 0`,
continuous on `closure Ω × [0,T]`, vanishes on `closure Ω × [0,T]`.
Proof: `E(t) = ∫_Ω w(·,t)²` is continuous on `[0,T]`, nonincreasing (its derivative on `(0,T)` is
`−2∫|∇w|² − 2β∫_{∂Ω} w² ≤ 0`), `E(0) = 0` and `E ≥ 0`, so `E ≡ 0` and the continuous slices
vanish. -/
theorem heat_robin_eq_zero (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {w : E → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O) {β : ℝ} (hβ : 0 ≤ β)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T,
      ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ = -(β * w x t))
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (w x) (Δ (fun y => w y t) x) t)
    (hinit : ∀ x ∈ Ω, w x 0 = 0)
    (hw_cont : ContinuousOn (fun p : E × ℝ => w p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hlap_cont : ContinuousOn (fun p : E × ℝ => Δ (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T)) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, w x t = 0 := by
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  set E : ℝ → ℝ := fun τ => ∫ x in Ω, w x τ ^ 2 with hE_def
  -- slices are continuous on `closure Ω`
  have hslice : ∀ t ∈ Icc 0 T, ContinuousOn (fun y => w y t) (closure Ω) := fun t ht =>
    hw_cont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      (fun x hx => mk_mem_prod hx ht)
  -- E is continuous on [0, T]
  have hEcont : ContinuousOn E (Icc 0 T) :=
    continuousOn_setIntegral_of_continuousOn hK' subset_closure hΩ.measurableSet
      hb.measure_lt_top isCompact_Icc (hw_cont.pow 2)
  -- E' ≤ 0 on (0, T)
  have hEderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) t := fun t ht =>
    heat_energy_dissipation_robin hΩ hb hC1 hO hΩO hw_slice hbc hheat
      (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self)) hlap_cont ht
  have hEanti : AntitoneOn E (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hEcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hEderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hEderiv t ht).deriv]
      have h1 : 0 ≤ ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2 :=
        setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
      have h2 : 0 ≤ ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
        setIntegral_nonneg isClosed_frontier.measurableSet fun x _ => sq_nonneg _
      nlinarith [mul_nonneg hβ h2]
  -- E(0) = 0
  have hE0 : E 0 = 0 := by
    simp only [hE_def]
    rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ => (0 : ℝ))
      fun x hx => by simp [hinit x hx]]
    simp
  -- hence E ≡ 0 and the slices vanish on Ω
  intro x hx t ht
  have hEt : E t = 0 := by
    have hle : E t ≤ E 0 := hEanti ⟨le_rfl, hT.le⟩ ht ht.1
    have hge : 0 ≤ E t := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
    linarith
  have hzero : ∀ y ∈ Ω, w y t = 0 := by
    intro y hy
    have h := PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
      (((hslice t ht).pow 2).mono subset_closure) (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn_closure hb subset_rfl ((hslice t ht).pow 2)) hEt y hy
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  exact eq_zero_on_closure_of_continuousOn (hslice t ht) hzero x hx

/-! ### The inhomogeneous Robin initial–boundary value problem -/

/-- A classical solution of the Robin initial–boundary value problem
`u_t − Δu = f` in `Ω × (0,T)`, `∂_ν u + β u = h` on `∂Ω × (0,T)` (`ν = outwardNormal Ω`),
`u(·,0) = g` in `Ω`,
with the regularity `u ∈ C^{2,1}(closure Ω × [0,T])` rendered as: time slices `C²` on an open
neighbourhood `O` of `closure Ω`, the time derivative on `Ω × (0,T)`, joint continuity of `u` on
`closure Ω × [0,T]` and of the Laplacian slices on `closure Ω × (0,T)`. -/
structure IsRobinHeatSolution (Ω O : Set E) (T β : ℝ)
    (f : E → ℝ → ℝ) (g : E → ℝ) (h : E → ℝ → ℝ) (u : E → ℝ → ℝ) : Prop where
  /-- For every `t ∈ Ioo 0 T`, the map `fun y => u y t` is twice continuously differentiable on
  `O`. -/
  slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => u y t) O
  /-- For every `x ∈ Ω`, for every `t ∈ Ioo 0 T`, the derivative of `u x` at `t` is `Δ (fun y => u
  y t) x + f x t`. -/
  heat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (u x) (Δ (fun y => u y t) x + f x t) t
  /-- For every `x ∈ frontier Ω`, for every `t ∈ Ioo 0 T`, `⟪gradient (fun y => u y t) x,
  PDEResLib.outwardNormal Ω x⟫ + β * u x t` equals `h x t`. -/
  bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T,
    ⟪gradient (fun y => u y t) x, PDEResLib.outwardNormal Ω x⟫ + β * u x t = h x t
  /-- For every `x ∈ Ω`, `u x 0` equals `g x`. -/
  init : ∀ x ∈ Ω, u x 0 = g x
  /-- `(fun p : E × ℝ => u p.1 p.2)` is continuous on `closure Ω ×ˢ Icc 0 T`. -/
  cont : ContinuousOn (fun p : E × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T)
  /-- `(fun p : E × ℝ => Δ (fun y => u y p.2) p.1)` is continuous on `closure Ω ×ˢ Ioo 0 T`. -/
  lap_cont : ContinuousOn (fun p : E × ℝ => Δ (fun y => u y p.2) p.1)
    (closure Ω ×ˢ Ioo 0 T)

/-- **Uniqueness for the Robin heat problem**: two classical solutions with the same data
`f, g, h` coincide on `closure Ω × [0,T]` (energy method applied to the difference). -/
theorem IsRobinHeatSolution.unique (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β)
    {f : E → ℝ → ℝ} {g : E → ℝ} {h : E → ℝ → ℝ} {u₁ u₂ : E → ℝ → ℝ}
    (h₁ : IsRobinHeatSolution Ω O T β f g h u₁) (h₂ : IsRobinHeatSolution Ω O T β f g h u₂) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have key := heat_robin_eq_zero hΩ hb hC1 hO hΩO hT
    (w := fun x t => u₁ x t - u₂ x t)
    (fun t ht => (h₁.slice t ht).sub (h₂.slice t ht)) hβ
    (fun x hx t ht => by
      have hx' : x ∈ O := hΩO (frontier_subset_closure hx)
      rw [PDEResLib.Laplace.gradient_sub
        ((((h₁.slice t ht).of_le one_le_two).contDiffAt (hO.mem_nhds hx')).differentiableAt
          one_ne_zero)
        ((((h₂.slice t ht).of_le one_le_two).contDiffAt (hO.mem_nhds hx')).differentiableAt
          one_ne_zero), inner_sub_left]
      have e1 := h₁.bc x hx t ht
      have e2 := h₂.bc x hx t ht
      linarith)
    (fun x hx t ht => by
      have hd := (h₁.heat x hx t ht).sub (h₂.heat x hx t ht)
      have hd' : HasDerivAt (fun τ => u₁ x τ - u₂ x τ)
          ((Δ (fun y => u₁ y t) x + f x t) - (Δ (fun y => u₂ y t) x + f x t))
          t := hd
      refine hd'.congr_deriv ?_
      rw [show Δ (fun y => u₁ y t - u₂ y t) x =
          Δ (fun y => u₁ y t) x - Δ (fun y => u₂ y t) x from
        ((h₁.slice t ht).contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          ((h₂.slice t ht).contDiffAt (hO.mem_nhds (hΩsub hx)))]
      ring)
    (fun x hx => by rw [h₁.init x hx, h₂.init x hx, sub_self])
    (h₁.cont.sub h₂.cont)
    (by
      refine (h₁.lap_cont.sub h₂.lap_cont).congr fun p hp => ?_
      show Δ (fun y => u₁ y p.2 - u₂ y p.2) p.1 =
        Δ (fun y => u₁ y p.2) p.1 - Δ (fun y => u₂ y p.2) p.1
      exact ((h₁.slice p.2 hp.2).contDiffAt (hO.mem_nhds (hΩO hp.1))).laplacian_sub
        ((h₂.slice p.2 hp.2).contDiffAt (hO.mem_nhds (hΩO hp.1))))
  intro x hx t ht
  exact sub_eq_zero.mp (key x hx t ht)


/-- **Energy dissipation with a potential and Robin data**: if `w_t = Δw − q w` in `Ω × (0,T)` with
`⟪∇w, ν⟫ = −β w` on `∂Ω`, then for `t ∈ (0,T)`
`d/dt ∫_Ω w² = −2∫_Ω |∇w|² − 2β∫_{∂Ω} w² − 2∫_Ω q w²`. -/
theorem heat_energy_dissipation_robin_potential (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {w : E → ℝ → ℝ} {q : E → ℝ} {T : ℝ}
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O) {β : ℝ}
    (hq : ContinuousOn q (closure Ω))
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T,
      ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ = -(β * w x t))
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      HasDerivAt (w x) (Δ (fun y => w y t) x - q x * w x t) t)
    (hw_cont : ContinuousOn (fun p : E × ℝ => w p.1 p.2) (closure Ω ×ˢ Ioo 0 T))
    (hlap_cont : ContinuousOn (fun p : E × ℝ => Δ (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2)
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * (∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) -
          2 * ∫ x in Ω, q x * w x t ^ 2) t := by
  -- Step 0: compact neighbourhood window
  set δ : ℝ := min (t / 2) ((T - t) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hwin : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun τ hτ =>
    ⟨by linarith [hτ.1, min_le_left (t / 2) ((T - t) / 2)],
     by linarith [hτ.2, min_le_right (t / 2) ((T - t) / 2)]⟩
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  -- Step 1: differentiation under the integral
  -- The integrand is w(x,τ)² with derivative 2 w(x,τ) (Δw(τ)(x) - q(x) w(x,τ))
  have hqcont : ContinuousOn (fun p : E × ℝ => q p.1 * w p.1 p.2)
      (closure Ω ×ˢ Ioo 0 T) :=
    (hq.comp continuousOn_fst fun p (hp : p ∈ closure Ω ×ˢ Ioo 0 T) => hp.1).fun_mul hw_cont
  have hd := hasDerivAt_setIntegral_of_continuousOn (μ := volume) (K := Ω) (K' := closure Ω)
    hK' subset_closure hΩ.measurableSet hb.measure_lt_top
    (f := fun x τ => w x τ ^ 2)
    (f' := fun x τ => 2 * w x τ * (Δ (fun y => w y τ) x - q x * w x τ))
    hδpos ((hw_cont.mono (prod_mono_right hwin)).fun_pow 2)
    ((continuousOn_const.fun_mul (hw_cont.mono (prod_mono_right hwin))).fun_mul
      ((hlap_cont.mono (prod_mono_right hwin)).fun_sub (hqcont.mono (prod_mono_right hwin))))
    (fun x hx τ hτ => by
      have h := (hheat x hx τ (hwin (Ioo_subset_Icc_self hτ))).fun_pow 2
      simpa using h)
  -- Step 2: split the derivative integral into the Green part and the potential part
  have hval : ∫ x in Ω, 2 * w x t * (Δ (fun y => w y t) x - q x * w x t) =
      -2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * (∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) - 2 * ∫ x in Ω, q x * w x t ^ 2 := by
    -- split: 2w(Δw - qw) = 2wΔw - 2qw²
    have hlapC : ContinuousOn (Δ (fun y => w y t)) O :=
      (hw_slice t ht).continuousOn_laplacian hO
    have hint_a : IntegrableOn (fun x => w x t * Δ (fun y => w y t) x) Ω :=
      integrableOn_of_continuousOn_closure hb hΩO ((hw_slice t ht).continuousOn.fun_mul hlapC)
    have hWcl : ContinuousOn (fun y => w y t) (closure Ω) :=
      hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, ht⟩)
    have hint_b : IntegrableOn (fun x => q x * w x t ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hb subset_rfl (hq.fun_mul (hWcl.fun_pow 2))
    -- ∫ 2w·Δw = 2 ∫ wΔw = 2(−∫|∇w|² − β∫w²) by Green
    have hGreen : ∫ x in Ω, w x t * Δ (fun y => w y t) x =
        -(∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
          β * ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
      integral_mul_laplacian_of_robin hΩ hb hC1 hO hΩO (hw_slice t ht)
        (fun x hx => hbc x hx t ht)
    -- Now compute: ∫ 2w(Δw - qw) = 2∫wΔw - 2∫qw²
    have hsplit : ∀ x ∈ Ω,
        2 * w x t * (Δ (fun y => w y t) x - q x * w x t) =
          2 * (w x t * Δ (fun y => w y t) x) - 2 * (q x * w x t ^ 2) := by
      intro x _; ring
    rw [setIntegral_congr_fun hΩ.measurableSet hsplit,
      integral_sub (hint_a.const_mul 2) (hint_b.const_mul 2),
      integral_const_mul, integral_const_mul, hGreen]
    ring
  rw [hval] at hd
  exact hd

end Parabolic

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-! ### Time-dependent potentials `q = q(x,t)` -/

/-- **Energy dissipation with a time-dependent potential and Robin data**: if
`w_t = Δw − q(x,t) w` in `Ω × (0,T)` with `⟪∇w, ν⟫ = −β w` on `∂Ω`, and `q` is jointly continuous on
`closure Ω × (0,T)`, then for `t ∈ (0,T)`
`d/dt ∫_Ω w² = −2∫_Ω |∇w|² − 2β∫_{∂Ω} w² − 2∫_Ω q(·,t) w²`. -/
theorem heat_energy_dissipation_robin_potential_t (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {w : E → ℝ → ℝ} {q : E → ℝ → ℝ}
    {T : ℝ}
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O) {β : ℝ}
    (hq : ContinuousOn (fun p : E × ℝ => q p.1 p.2) (closure Ω ×ˢ Ioo 0 T))
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T,
      ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ = -(β * w x t))
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      HasDerivAt (w x) (Δ (fun y => w y t) x - q x t * w x t) t)
    (hw_cont : ContinuousOn (fun p : E × ℝ => w p.1 p.2) (closure Ω ×ˢ Ioo 0 T))
    (hlap_cont : ContinuousOn (fun p : E × ℝ => Δ (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2)
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * (∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) -
          2 * ∫ x in Ω, q x t * w x t ^ 2) t := by
  -- Step 0: compact neighbourhood window
  set δ : ℝ := min (t / 2) ((T - t) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hwin : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun τ hτ =>
    ⟨by linarith [hτ.1, min_le_left (t / 2) ((T - t) / 2)],
     by linarith [hτ.2, min_le_right (t / 2) ((T - t) / 2)]⟩
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  -- Step 1: differentiation under the integral
  have hqcont : ContinuousOn (fun p : E × ℝ => q p.1 p.2 * w p.1 p.2)
      (closure Ω ×ˢ Ioo 0 T) := hq.fun_mul hw_cont
  have hd := hasDerivAt_setIntegral_of_continuousOn (μ := volume) (K := Ω) (K' := closure Ω)
    hK' subset_closure hΩ.measurableSet hb.measure_lt_top
    (f := fun x τ => w x τ ^ 2)
    (f' := fun x τ => 2 * w x τ * (Δ (fun y => w y τ) x - q x τ * w x τ))
    hδpos ((hw_cont.mono (prod_mono_right hwin)).fun_pow 2)
    ((continuousOn_const.fun_mul (hw_cont.mono (prod_mono_right hwin))).fun_mul
      ((hlap_cont.mono (prod_mono_right hwin)).fun_sub (hqcont.mono (prod_mono_right hwin))))
    (fun x hx τ hτ => by
      have h := (hheat x hx τ (hwin (Ioo_subset_Icc_self hτ))).fun_pow 2
      simpa using h)
  -- Step 2: split the derivative integral into the Green part and the potential part
  have hval : ∫ x in Ω, 2 * w x t * (Δ (fun y => w y t) x - q x t * w x t) =
      -2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * (∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) -
          2 * ∫ x in Ω, q x t * w x t ^ 2 := by
    have hlapC : ContinuousOn (Δ (fun y => w y t)) O :=
      (hw_slice t ht).continuousOn_laplacian hO
    have hint_a : IntegrableOn (fun x => w x t * Δ (fun y => w y t) x) Ω :=
      integrableOn_of_continuousOn_closure hb hΩO ((hw_slice t ht).continuousOn.fun_mul hlapC)
    have hWcl : ContinuousOn (fun y => w y t) (closure Ω) :=
      hw_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ht⟩)
    have hQcl : ContinuousOn (fun y => q y t) (closure Ω) :=
      hq.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ht⟩)
    have hint_b : IntegrableOn (fun x => q x t * w x t ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hb subset_rfl (hQcl.fun_mul (hWcl.fun_pow 2))
    have hGreen : ∫ x in Ω, w x t * Δ (fun y => w y t) x =
        -(∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
          β * ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
      integral_mul_laplacian_of_robin hΩ hb hC1 hO hΩO (hw_slice t ht)
        (fun x hx => hbc x hx t ht)
    have hsplit : ∀ x ∈ Ω,
        2 * w x t * (Δ (fun y => w y t) x - q x t * w x t) =
          2 * (w x t * Δ (fun y => w y t) x) - 2 * (q x t * w x t ^ 2) := by
      intro x _; ring
    rw [setIntegral_congr_fun hΩ.measurableSet hsplit,
      integral_sub (hint_a.const_mul 2) (hint_b.const_mul 2),
      integral_const_mul, integral_const_mul, hGreen]
    ring
  rw [hval] at hd
  exact hd

/-- **Uniqueness engine for the Robin heat problem with a nonnegative potential**: a classical
solution of `w_t = Δw − q(x,t) w` in `Ω × (0,T)` (`q ≥ 0` continuous on `closure Ω × (0,T)`),
`∂_ν w + βw = 0` on `∂Ω × (0,T)` (`β ≥ 0`), `w(·,0) = 0`, continuous on `closure Ω × [0,T]`,
vanishes on `closure Ω × [0,T]`: `E(t) = ∫_Ω w(·,t)²` is continuous, nonincreasing
(`E' = −2∫|∇w|² − 2β∫_{∂Ω} w² − 2∫ q w² ≤ 0`), `E(0) = 0` and `E ≥ 0`. -/
theorem heat_robin_potential_eq_zero (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {w : E → ℝ → ℝ} {q : E → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T)
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O) {β : ℝ} (hβ : 0 ≤ β)
    (hq : ContinuousOn (fun p : E × ℝ => q p.1 p.2) (closure Ω ×ˢ Ioo 0 T))
    (hq0 : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, 0 ≤ q x t)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T,
      ⟪gradient (fun y => w y t) x, PDEResLib.outwardNormal Ω x⟫ = -(β * w x t))
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      HasDerivAt (w x) (Δ (fun y => w y t) x - q x t * w x t) t)
    (hinit : ∀ x ∈ Ω, w x 0 = 0)
    (hw_cont : ContinuousOn (fun p : E × ℝ => w p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hlap_cont : ContinuousOn (fun p : E × ℝ => Δ (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T)) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, w x t = 0 := by
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  set E : ℝ → ℝ := fun τ => ∫ x in Ω, w x τ ^ 2 with hE_def
  have hslice : ∀ t ∈ Icc 0 T, ContinuousOn (fun y => w y t) (closure Ω) := fun t ht =>
    hw_cont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      (fun x hx => mk_mem_prod hx ht)
  have hEcont : ContinuousOn E (Icc 0 T) :=
    continuousOn_setIntegral_of_continuousOn hK' subset_closure hΩ.measurableSet
      hb.measure_lt_top isCompact_Icc (hw_cont.pow 2)
  have hEderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        2 * β * (∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω) -
          2 * ∫ x in Ω, q x t * w x t ^ 2) t :=
    fun t ht =>
    heat_energy_dissipation_robin_potential_t hΩ hb hC1 hO hΩO hw_slice hq hbc hheat
      (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self)) hlap_cont ht
  have hEanti : AntitoneOn E (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hEcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hEderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hEderiv t ht).deriv]
      have h1 : 0 ≤ ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2 :=
        setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
      have h2 : 0 ≤ ∫ x, w x t ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
        setIntegral_nonneg isClosed_frontier.measurableSet fun x _ => sq_nonneg _
      have h3 : 0 ≤ ∫ x in Ω, q x t * w x t ^ 2 :=
        setIntegral_nonneg hΩ.measurableSet fun x hx => mul_nonneg (hq0 x hx t ht) (sq_nonneg _)
      nlinarith [mul_nonneg hβ h2]
  have hE0 : E 0 = 0 := by
    simp only [hE_def]
    rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ => (0 : ℝ))
      fun x hx => by simp [hinit x hx]]
    simp
  intro x hx t ht
  have hEt : E t = 0 := by
    have hle : E t ≤ E 0 := hEanti ⟨le_rfl, hT.le⟩ ht ht.1
    have hge : 0 ≤ E t := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
    linarith
  have hzero : ∀ y ∈ Ω, w y t = 0 := by
    intro y hy
    have h := PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
      (((hslice t ht).pow 2).mono subset_closure) (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn_closure hb subset_rfl ((hslice t ht).pow 2)) hEt y hy
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  exact eq_zero_on_closure_of_continuousOn (hslice t ht) hzero x hx

end Parabolic

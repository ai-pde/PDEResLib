import PDE.Equations.Parabolic.RobinHeatUniqueness

/-!
# Energy Uniqueness for the Heat Equation with a Drift Term and Dirichlet Data

For the problem `u_t − Δu + Σⱼ ∂ⱼu = f` in `U × (0,T)`, `u = 0` on `∂U × [0,T]`, `u(0,·) = g`,
on a bounded `C¹` domain `U ⊆ ℝⁿ` (`EN m`, `n = m+1`), classical solutions are unique: for the
difference `w`, multiplying by `w` and integrating gives

`½ (d/dt) ∫ w² + ∫ |∇w|² = 0`,

because `∫ w Δw = −∫ |∇w|²` (Green's first identity, `w = 0` on `∂U`) and
`∫ w ∂ⱼw = ½ ∫_{∂U} w² νⱼ = 0` (divergence theorem for `X = ½ w² eⱼ`).

* `integral_mul_laplacian_of_dirichlet`, `integral_mul_fderiv_eq_zero_of_dirichlet` — the two
  integral identities.
* `driftDir m = Σⱼ eⱼ`, so that `Σⱼ ∂ⱼ v (x) = fderiv ℝ v x b`.
* `heat_energy_dissipation_dirichlet_drift`, `heat_dirichlet_drift_eq_zero` — the energy identity
  and the uniqueness engine; `IsDirichletDriftHeatSolution`, `IsDirichletDriftHeatSolution.unique`.
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Parabolic

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- **Green's identity with Dirichlet data**: `∫_Ω v Δv = −∫_Ω ‖∇v‖²` when `v = 0` on `∂Ω`. -/
theorem integral_mul_laplacian_of_dirichlet (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {v : EN m → ℝ} (hv : ContDiffOn ℝ 2 v O)
    (hbc : ∀ x ∈ frontier Ω, v x = 0) :
    ∫ x in Ω, v x * laplacian v x = -∫ x in Ω, ‖gradient v x‖ ^ 2 := by
  have hG := green_first_identity hm hΩ hb hC1 hO hΩO (hv.of_le one_le_two) hv hν
  have hR : ∫ x in frontier Ω, v x * ⟪gradient v x, ν x⟫ ∂μHE[m] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [hbc x hx, zero_mul]
  have hlapC : ContinuousOn (laplacian v) O := continuousOn_div hO (contDiffOn_gradient hO hv)
  have hint1 : IntegrableOn (fun x => v x * laplacian v x) Ω :=
    integrableOn_of_continuousOn hb hΩO (hv.continuousOn.mul hlapC)
  have hint2 : IntegrableOn (fun x => ⟪gradient v x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn hb hΩO
      ((contDiffOn_gradient hO hv).continuousOn.inner (contDiffOn_gradient hO hv).continuousOn)
  rw [integral_add hint1 hint2, hR] at hG
  have hnorm : ∫ x in Ω, ⟪gradient v x, gradient v x⟫ = ∫ x in Ω, ‖gradient v x‖ ^ 2 :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => real_inner_self_eq_norm_sq _
  rw [hnorm] at hG
  linarith

/-- **The drift term integrates to zero**: `∫_Ω v ∂_e v = ½ ∫_{∂Ω} v² ⟪ν, e⟫ = 0` when `v = 0`
on `∂Ω` (divergence theorem for `½ v² e`). -/
theorem integral_mul_fderiv_eq_zero_of_dirichlet (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {v : EN m → ℝ} (hv : ContDiffOn ℝ 1 v O)
    (hbc : ∀ x ∈ frontier Ω, v x = 0) (e : EN m) :
    ∫ x in Ω, v x * fderiv ℝ v x e = 0 := by
  have hIBP := integration_by_parts hm hΩ hb hC1 hO hΩO hv hv hν e
  -- boundary integral vanishes because v = 0 on ∂Ω
  have hbdry : ∫ x in frontier Ω, v x * v x * ⟪ν x, e⟫ ∂μHE[m] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [hbc x hx, zero_mul, zero_mul]
  -- rewrite ∫ (fderiv v · v) as ∫ (v · fderiv v) by commutativity
  have hcomm : ∫ x in Ω, fderiv ℝ v x e * v x = ∫ x in Ω, v x * fderiv ℝ v x e :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => mul_comm _ _
  rw [hbdry, hcomm] at hIBP
  linarith

/-- **Energy identity** for `w_t = Δw − Σⱼ ∂ⱼ w` with Dirichlet data:
`(d/dt) ∫_Ω w² = −2 ∫_Ω |∇w|²`. -/
theorem heat_energy_dissipation_dirichlet_drift (b : EN m) (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {w : EN m → ℝ → ℝ} {T : ℝ}
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, w x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (w x)
      (laplacian (fun y => w y t) x - fderiv ℝ (fun y => w y t) x b) t)
    (hw_cont : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2) (closure Ω ×ˢ Ioo 0 T))
    (hlap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T))
    (hdrift_cont : ContinuousOn (fun p : EN m × ℝ => fderiv ℝ (fun y => w y p.2) p.1 b)
      (closure Ω ×ˢ Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2)
      (-2 * ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) t := by
  set δ : ℝ := min (t / 2) ((T - t) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hwin : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun τ hτ =>
    ⟨by linarith [hτ.1, min_le_left (t / 2) ((T - t) / 2)],
     by linarith [hτ.2, min_le_right (t / 2) ((T - t) / 2)]⟩
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hd := hasDerivAt_setIntegral_of_continuousOn (μ := volume) (K := Ω) (K' := closure Ω)
    hK' subset_closure hΩ.measurableSet hb.measure_lt_top
    (f := fun x τ => w x τ ^ 2)
    (f' := fun x τ => 2 * w x τ * (laplacian (fun y => w y τ) x - fderiv ℝ (fun y => w y τ) x b))
    hδpos ((hw_cont.mono (prod_mono_right hwin)).pow 2)
    ((continuousOn_const.mul (hw_cont.mono (prod_mono_right hwin))).mul
      ((hlap_cont.mono (prod_mono_right hwin)).sub (hdrift_cont.mono (prod_mono_right hwin))))
    (fun x hx τ hτ => by
      have h := (hheat x hx τ (hwin (Ioo_subset_Icc_self hτ))).fun_pow 2
      simpa using h)
  have hval : ∫ x in Ω, 2 * w x t * (laplacian (fun y => w y t) x -
      fderiv ℝ (fun y => w y t) x b) =
      -2 * ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2 := by
    have hlapC : ContinuousOn (laplacian (fun y => w y t)) O :=
      continuousOn_div hO (contDiffOn_gradient hO (hw_slice t ht))
    have hDcont : ContinuousOn (fun x => fderiv ℝ (fun y => w y t) x b) O :=
      ((hw_slice t ht).of_le one_le_two |>.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply
        continuousOn_const
    have hint_lap : IntegrableOn (fun x => w x t * laplacian (fun y => w y t) x) Ω :=
      integrableOn_of_continuousOn hb hΩO
        ((hw_slice t ht).continuousOn.mul hlapC)
    have hint_drift : IntegrableOn (fun x => w x t * fderiv ℝ (fun y => w y t) x b) Ω :=
      integrableOn_of_continuousOn hb hΩO
        ((hw_slice t ht).continuousOn.mul hDcont)
    -- split the integral of 2*w*(Δw - fderiv w b)
    have hsplit : ∫ x in Ω, 2 * w x t * (laplacian (fun y => w y t) x -
        fderiv ℝ (fun y => w y t) x b) =
        2 * (∫ x in Ω, w x t * laplacian (fun y => w y t) x) -
        2 * (∫ x in Ω, w x t * fderiv ℝ (fun y => w y t) x b) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
        (hint_lap.const_mul 2) (hint_drift.const_mul 2)]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
    rw [hsplit,
      integral_mul_laplacian_of_dirichlet hm hΩ hb hC1 hO hΩO hν (hw_slice t ht)
        (fun x hx => hbc x hx t ht),
      integral_mul_fderiv_eq_zero_of_dirichlet hm hΩ hb hC1 hO hΩO hν
        ((hw_slice t ht).of_le one_le_two) (fun x hx => hbc x hx t ht) b]
    ring
  rw [hval] at hd
  exact hd

/-- **Uniqueness engine**: a classical solution of the homogeneous problem with zero data
vanishes on `closure Ω × [0,T]`. -/
theorem heat_dirichlet_drift_eq_zero (b : EN m) (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {w : EN m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hw_slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => w y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, w x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (w x)
      (laplacian (fun y => w y t) x - fderiv ℝ (fun y => w y t) x b) t)
    (hinit : ∀ x ∈ Ω, w x 0 = 0)
    (hw_cont : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hlap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T))
    (hdrift_cont : ContinuousOn (fun p : EN m × ℝ => fderiv ℝ (fun y => w y p.2) p.1 b)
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
      (-2 * ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) t := fun t ht =>
    heat_energy_dissipation_dirichlet_drift b hm hΩ hb hC1 hO hΩO hν hw_slice hbc hheat
      (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self)) hlap_cont hdrift_cont ht
  have hEanti : AntitoneOn E (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hEcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hEderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hEderiv t ht).deriv]
      have h1 : 0 ≤ ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2 :=
        setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
      nlinarith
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
    have h := Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
      (((hslice t ht).pow 2).mono subset_closure) (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn_closure hb ((hslice t ht).pow 2)) hEt y hy
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  exact eq_zero_on_closure_of_continuousOn (hslice t ht) hzero x hx

/-- A classical solution of `u_t − Δu + Σⱼ ∂ⱼu = f` in `Ω × (0,T)`, `u = 0` on `∂Ω × [0,T]`,
`u(·,0) = g`, with the continuity up to the boundary needed for the energy method. -/
structure IsDirichletDriftHeatSolution (Ω O : Set (EN m)) (b : EN m) (T : ℝ) (f : EN m → ℝ → ℝ)
    (g : EN m → ℝ) (u : EN m → ℝ → ℝ) : Prop where
  slice : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun y => u y t) O
  heat : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (u x)
    (laplacian (fun y => u y t) x - fderiv ℝ (fun y => u y t) x b + f x t) t
  bc : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, u x t = 0
  init : ∀ x ∈ Ω, u x 0 = g x
  cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T)
  lap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)
    (closure Ω ×ˢ Ioo 0 T)
  drift_cont : ContinuousOn (fun p : EN m × ℝ => fderiv ℝ (fun y => u y p.2) p.1 b)
    (closure Ω ×ˢ Ioo 0 T)

/-- **Uniqueness**: two classical solutions with the same data coincide on `closure Ω × [0,T]`. -/
theorem IsDirichletDriftHeatSolution.unique (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {b : EN m} {T : ℝ} (hT : 0 < T) {f : EN m → ℝ → ℝ} {g : EN m → ℝ}
    {u₁ u₂ : EN m → ℝ → ℝ} (h₁ : IsDirichletDriftHeatSolution Ω O b T f g u₁)
    (h₂ : IsDirichletDriftHeatSolution Ω O b T f g u₂) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have key := heat_dirichlet_drift_eq_zero b hm hΩ hb hC1 hO hΩO hν hT
    (w := fun x t => u₁ x t - u₂ x t)
    (fun t ht => (h₁.slice t ht).sub (h₂.slice t ht))
    (fun x hx t ht => by
      simp [h₁.bc x hx t (Ioo_subset_Icc_self ht), h₂.bc x hx t (Ioo_subset_Icc_self ht)])
    (fun x hx t ht => by
      have hd := (h₁.heat x hx t ht).sub (h₂.heat x hx t ht)
      have hd' : HasDerivAt (fun τ => u₁ x τ - u₂ x τ)
          ((laplacian (fun y => u₁ y t) x - fderiv ℝ (fun y => u₁ y t) x b + f x t) -
           (laplacian (fun y => u₂ y t) x - fderiv ℝ (fun y => u₂ y t) x b + f x t)) t := hd
      refine hd'.congr_deriv ?_
      have hxO : x ∈ O := hΩsub hx
      rw [Laplace.laplacian_sub_of_contDiffOn hO (h₁.slice t ht) (h₂.slice t ht) hxO,
        fderiv_fun_sub (differentiableAt_of_contDiffOn hO ((h₁.slice t ht).of_le one_le_two) hxO)
          (differentiableAt_of_contDiffOn hO ((h₂.slice t ht).of_le one_le_two) hxO)]
      simp only [sub_apply]
      ring)
    (fun x hx => by rw [h₁.init x hx, h₂.init x hx, sub_self])
    (h₁.cont.sub h₂.cont)
    (by
      refine (h₁.lap_cont.sub h₂.lap_cont).congr fun p hp => ?_
      show laplacian (fun y => u₁ y p.2 - u₂ y p.2) p.1 =
        laplacian (fun y => u₁ y p.2) p.1 - laplacian (fun y => u₂ y p.2) p.1
      exact Laplace.laplacian_sub_of_contDiffOn hO (h₁.slice p.2 hp.2) (h₂.slice p.2 hp.2)
        (hΩO hp.1))
    (by
      refine (h₁.drift_cont.sub h₂.drift_cont).congr fun p hp => ?_
      show fderiv ℝ (fun y => u₁ y p.2 - u₂ y p.2) p.1 b =
        fderiv ℝ (fun y => u₁ y p.2) p.1 b - fderiv ℝ (fun y => u₂ y p.2) p.1 b
      rw [fderiv_fun_sub
        (differentiableAt_of_contDiffOn hO ((h₁.slice p.2 hp.2).of_le one_le_two) (hΩO hp.1))
        (differentiableAt_of_contDiffOn hO ((h₂.slice p.2 hp.2).of_le one_le_two) (hΩO hp.1))]
      rfl)
  intro x hx t ht
  exact sub_eq_zero.mp (key x hx t ht)

end Parabolic

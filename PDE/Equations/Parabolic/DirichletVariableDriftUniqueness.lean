import PDE.Equations.Parabolic.DirichletDriftUniqueness

/-!
# Uniqueness for the heat equation with a variable drift `Δu + ⟨b, Du⟩ − uₜ = 0`

For `b = b(x,t)` a `C¹` vector field, on a bounded `C¹` domain `Ω ⊆ ℝⁿ` (`EN m`, `n = m+1`),
solutions of `Δu + ⟨b, Du⟩ − uₜ = 0` in `Ω × (0,∞)`, `u(·,0) = φ`, `u = ψ` on `∂Ω × (0,∞)`, are
unique provided the negative part of `div b` is small: `−div b ≤ C` with `C · P_Ω ≤ 2`, where
`P_Ω` is a Poincaré constant of `Ω` (`∫_Ω f² ≤ P_Ω ∫_Ω |Df|²` for `f ∈ C¹` vanishing on `∂Ω`).

* `integral_mul_inner_gradient_eq` — **integration by parts for the drift term**:
  `∫_Ω v ⟪B, ∇v⟫ = −½ ∫_Ω (div B) v²` when `v = 0` on `∂Ω` (divergence theorem for `X = v² B`).
* `hasDerivAt_energy_drift` — **energy identity**
  `d/dt ∫_Ω w² = −2∫_Ω |∇w|² − ∫_Ω (div b) w²` for `wₜ = Δw + ⟪b, ∇w⟫`, `w = 0` on `∂Ω`.
* `eq_zero_of_drift` — the **uniqueness engine**: with the Poincaré inequality and `−div b ≤ C`,
  `C P_Ω ≤ 2`, a solution of the homogeneous problem vanishes.
* `IsSolution`, `IsSolution.unique` — classical solutions of the nonhomogeneous problem and their
  uniqueness (with the source's constant `C = 1/P_Ω`, see `IsSolution.unique_of_inv`).
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Parabolic

namespace VariableDrift

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- `∇(v²) = 2v ∇v` at a point of differentiability. -/
lemma gradient_mul_self {v : EN m → ℝ} {x : EN m} (hv : DifferentiableAt ℝ v x) :
    gradient (fun y => v y * v y) x = (2 * v x) • gradient v x := by
  unfold gradient
  rw [fderiv_fun_mul hv hv, map_add, map_smul, ← add_smul, two_mul]

/-- **Integration by parts for the drift term**: if `v ∈ C¹(O)` vanishes on `∂Ω` and
`B ∈ C¹(O)`, then `∫_Ω v ⟪B, ∇v⟫ = −(1/2) ∫_Ω (div B) v²`. -/
theorem integral_mul_inner_gradient_eq (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {v : EN m → ℝ} (hv : ContDiffOn ℝ 1 v O)
    (hbc : ∀ x ∈ frontier Ω, v x = 0) {B : EN m → EN m} (hB : ContDiffOn ℝ 1 B O) :
    ∫ x in Ω, v x * ⟪B x, gradient v x⟫ = -(1 / 2) * ∫ x in Ω, div B x * v x ^ 2 := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  -- the vector field `X = v² B`
  have hX : ContDiffOn ℝ 1 (fun y => (v y * v y) • B y) O := (hv.mul hv).smul hB
  have hDT := divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO hX hν
  have hbdry : ∫ x in frontier Ω, ⟪(v x * v x) • B x, ν x⟫ ∂μHE[m] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hbc x hx, mul_zero, zero_smul, inner_zero_left]
  rw [hbdry] at hDT
  -- pointwise product rule on `Ω`
  have hpt : ∀ x ∈ Ω, div (fun y => (v y * v y) • B y) x =
      2 * (v x * ⟪B x, gradient v x⟫) + div B x * v x ^ 2 := by
    intro x hx
    have hvx : DifferentiableAt ℝ v x := differentiableAt_of_contDiffOn hO hv (hΩsub hx)
    have hBx : DifferentiableAt ℝ B x :=
      (hB.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hΩsub hx))
    have hvv : DifferentiableAt ℝ (fun y => v y * v y) x := hvx.mul hvx
    rw [div_smul_eq (u := fun y => v y * v y) hvv hBx, gradient_mul_self hvx,
      real_inner_smul_left, real_inner_comm (B x) (gradient v x)]
    ring
  -- integrability of the two pieces on `Ω`
  have hgradC : ContinuousOn (fun y => gradient v y) O := by
    have h : ContinuousOn (fderiv ℝ v) O := hv.continuousOn_fderiv_of_isOpen hO le_rfl
    exact (InnerProductSpace.toDual ℝ (EN m)).symm.continuous.comp_continuousOn h
  have hint1 : IntegrableOn (fun x => v x * ⟪B x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn hb hΩO (hv.continuousOn.mul (hB.continuousOn.inner hgradC))
  have hint2 : IntegrableOn (fun x => div B x * v x ^ 2) Ω :=
    integrableOn_of_continuousOn hb hΩO ((continuousOn_div hO hB).mul (hv.continuousOn.pow 2))
  rw [setIntegral_congr_fun hΩ.measurableSet hpt, integral_add (hint1.const_mul 2) hint2,
    integral_const_mul] at hDT
  linarith

variable {O : Set (EN m)} {b : EN m → ℝ → EN m} {w : EN m → ℝ → ℝ}

/-- **Energy identity with drift**: for `wₜ = Δw + ⟪b, ∇w⟫` in `Ω × (0,∞)`, `w = 0` on `∂Ω`,
`d/dt ∫_Ω w² = −2∫_Ω |∇w|² − ∫_Ω (div b(·,t)) w²`. -/
theorem hasDerivAt_energy_drift (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    (hb_slice : ∀ t, 0 < t → ContDiffOn ℝ 1 (fun y => b y t) O)
    (hb_cont : ContinuousOn (fun p : EN m × ℝ => b p.1 p.2) (closure Ω ×ˢ Ioi 0))
    (hw_slice : ∀ t, 0 < t → ContDiffOn ℝ 2 (fun y => w y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t, 0 < t → w x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t, 0 < t → HasDerivAt (w x)
      (laplacian (fun y => w y t) x + ⟪b x t, gradient (fun y => w y t) x⟫) t)
    (hw_cont : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2) (closure Ω ×ˢ Ioi 0))
    (hlap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioi 0))
    (hgrad_cont : ContinuousOn (fun p : EN m × ℝ => gradient (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ x in Ω, w x τ ^ 2)
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        ∫ x in Ω, div (fun y => b y t) x * w x t ^ 2) t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hδ : 0 < t / 2 := half_pos ht
  have hwin : Icc (t - t / 2) (t + t / 2) ⊆ Ioi 0 := fun τ hτ => by
    simp only [mem_Ioi]; linarith [hτ.1]
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hd := hasDerivAt_setIntegral_of_continuousOn (μ := volume) (K := Ω) (K' := closure Ω)
    hK' subset_closure hΩ.measurableSet hb.measure_lt_top
    (f := fun x τ => w x τ ^ 2)
    (f' := fun x τ => 2 * w x τ *
      (laplacian (fun y => w y τ) x + ⟪b x τ, gradient (fun y => w y τ) x⟫))
    hδ ((hw_cont.mono (prod_mono_right hwin)).pow 2)
    ((continuousOn_const.mul (hw_cont.mono (prod_mono_right hwin))).mul
      ((hlap_cont.mono (prod_mono_right hwin)).add
        ((hb_cont.mono (prod_mono_right hwin)).inner (hgrad_cont.mono (prod_mono_right hwin)))))
    (fun x hx τ hτ => by
      have h := (hheat x hx τ (by linarith [hτ.1])).fun_pow 2
      simpa using h)
  have hval : ∫ x in Ω, 2 * w x t *
      (laplacian (fun y => w y t) x + ⟪b x t, gradient (fun y => w y t) x⟫) =
      -2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        ∫ x in Ω, div (fun y => b y t) x * w x t ^ 2 := by
    have hlapC : ContinuousOn (laplacian (fun y => w y t)) O :=
      continuousOn_div hO (contDiffOn_gradient hO (hw_slice t ht))
    have hgradC : ContinuousOn (fun y => gradient (fun y => w y t) y) O :=
      (contDiffOn_gradient hO (hw_slice t ht)).continuousOn
    have hint_lap : IntegrableOn (fun x => w x t * laplacian (fun y => w y t) x) Ω :=
      integrableOn_of_continuousOn hb hΩO ((hw_slice t ht).continuousOn.mul hlapC)
    have hint_drift : IntegrableOn (fun x => w x t * ⟪b x t, gradient (fun y => w y t) x⟫) Ω :=
      integrableOn_of_continuousOn hb hΩO
        ((hw_slice t ht).continuousOn.mul ((hb_slice t ht).continuousOn.inner hgradC))
    have hsplit : ∫ x in Ω, 2 * w x t *
        (laplacian (fun y => w y t) x + ⟪b x t, gradient (fun y => w y t) x⟫) =
        2 * (∫ x in Ω, w x t * laplacian (fun y => w y t) x) +
          2 * (∫ x in Ω, w x t * ⟪b x t, gradient (fun y => w y t) x⟫) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_lap.const_mul 2) (hint_drift.const_mul 2)]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
    rw [hsplit,
      integral_mul_laplacian_of_dirichlet hm hΩ hb hC1 hO hΩO hν (hw_slice t ht)
        (fun x hx => hbc x hx t ht),
      integral_mul_inner_gradient_eq hm hΩ hb hC1 hO hΩO hν ((hw_slice t ht).of_le one_le_two)
        (fun x hx => hbc x hx t ht) (hb_slice t ht)]
    ring
  rw [hval] at hd
  exact hd

/-- **Uniqueness engine**: under the Poincaré inequality `∫_Ω f² ≤ P ∫_Ω |∇f|²` (for `C¹`
functions vanishing on `∂Ω`) and the smallness `−div b ≤ C` with `C · P ≤ 2`, a solution of the
homogeneous drift problem with zero data vanishes on `closure Ω × [0,∞)`. -/
theorem eq_zero_of_drift (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    {P C : ℝ} (hP : ∀ f : EN m → ℝ, ContDiffOn ℝ 1 f O → (∀ x ∈ frontier Ω, f x = 0) →
      ∫ x in Ω, f x ^ 2 ≤ P * ∫ x in Ω, ‖gradient f x‖ ^ 2)
    (hCP : C * P ≤ 2)
    (hb_slice : ∀ t, 0 < t → ContDiffOn ℝ 1 (fun y => b y t) O)
    (hb_cont : ContinuousOn (fun p : EN m × ℝ => b p.1 p.2) (closure Ω ×ˢ Ioi 0))
    (hdivb : ∀ x ∈ Ω, ∀ t, 0 < t → -(div (fun y => b y t) x) ≤ C)
    (hw_slice : ∀ t, 0 < t → ContDiffOn ℝ 2 (fun y => w y t) O)
    (hbc : ∀ x ∈ frontier Ω, ∀ t, 0 < t → w x t = 0)
    (hheat : ∀ x ∈ Ω, ∀ t, 0 < t → HasDerivAt (w x)
      (laplacian (fun y => w y t) x + ⟪b x t, gradient (fun y => w y t) x⟫) t)
    (hinit : ∀ x ∈ Ω, w x 0 = 0)
    (hw_cont : ContinuousOn (fun p : EN m × ℝ => w p.1 p.2) (closure Ω ×ˢ Ici 0))
    (hlap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioi 0))
    (hgrad_cont : ContinuousOn (fun p : EN m × ℝ => gradient (fun y => w y p.2) p.1)
      (closure Ω ×ˢ Ioi 0)) :
    ∀ x ∈ closure Ω, ∀ t, 0 ≤ t → w x t = 0 := by
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  set E : ℝ → ℝ := fun τ => ∫ x in Ω, w x τ ^ 2 with hE_def
  have hslice : ∀ t, 0 ≤ t → ContinuousOn (fun y => w y t) (closure Ω) := fun t ht =>
    hw_cont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      (fun x hx => mk_mem_prod hx ht)
  -- `E' ≤ 0` on `(0,∞)`
  have hEderiv : ∀ t, 0 < t → HasDerivAt E
      (-2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        ∫ x in Ω, div (fun y => b y t) x * w x t ^ 2) t := fun t ht =>
    hasDerivAt_energy_drift hm hΩ hb hC1 hO hΩO hν hb_slice hb_cont hw_slice hbc hheat
      (hw_cont.mono (prod_mono_right Ioi_subset_Ici_self)) hlap_cont hgrad_cont ht
  have hEderiv_nonpos : ∀ t, 0 < t →
      -2 * (∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2) -
        ∫ x in Ω, div (fun y => b y t) x * w x t ^ 2 ≤ 0 := by
    intro t ht
    set D := ∫ x in Ω, ‖gradient (fun y => w y t) x‖ ^ 2 with hD
    have hDnn : 0 ≤ D := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
    have hPoinc : E t ≤ P * D :=
      hP (fun y => w y t) ((hw_slice t ht).of_le one_le_two) (fun x hx => hbc x hx t ht)
    have hEnn : 0 ≤ E t := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
    -- `−∫ (div b) w² ≤ C ∫ w²`
    have hint1 : IntegrableOn (fun x => -(div (fun y => b y t) x * w x t ^ 2)) Ω :=
      (integrableOn_of_continuousOn hb hΩO
        ((continuousOn_div hO (hb_slice t ht)).mul ((hw_slice t ht).continuousOn.pow 2))).neg
    have hint2 : IntegrableOn (fun x => C * w x t ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hb (((hslice t ht.le).pow 2).const_smul C)
    have hmono : ∫ x in Ω, -(div (fun y => b y t) x * w x t ^ 2) ≤ ∫ x in Ω, C * w x t ^ 2 := by
      refine setIntegral_mono_on hint1 hint2 hΩ.measurableSet fun x hx => ?_
      have := hdivb x hx t ht
      nlinarith [sq_nonneg (w x t)]
    rw [MeasureTheory.integral_neg, integral_const_mul] at hmono
    -- the bound: `−2D − ∫ div b w² ≤ −2D + C E ≤ −2D + C P D ≤ 0`
    have hC_nonneg_or : C * E t ≤ C * (P * D) ∨ C < 0 := by
      rcases le_or_gt 0 C with hC0 | hC0
      · exact Or.inl (mul_le_mul_of_nonneg_left hPoinc hC0)
      · exact Or.inr hC0
    rcases hC_nonneg_or with hCE | hCneg
    · nlinarith
    · -- `C < 0`: then `−div b ≤ C < 0`, so `−∫ div b w² ≤ C E ≤ 0` and `E' ≤ −2D ≤ 0`
      have : C * E t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hCneg.le hEnn
      linarith
  -- `E` is continuous on `[0,T]`, antitone, `E(0) = 0`, `E ≥ 0`
  have hE0 : E 0 = 0 := by
    simp only [hE_def]
    rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ => (0 : ℝ))
      fun x hx => by simp [hinit x hx]]
    simp
  intro x hx t ht
  have hEt : E t = 0 := by
    have hEcont : ContinuousOn E (Icc 0 t) :=
      continuousOn_setIntegral_of_continuousOn hK' subset_closure hΩ.measurableSet
        hb.measure_lt_top isCompact_Icc
        ((hw_cont.mono (prod_mono_right Icc_subset_Ici_self)).pow 2)
    have hEanti : AntitoneOn E (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hEcont ?_ ?_
      · rw [interior_Icc]
        exact fun τ hτ => (hEderiv τ hτ.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro τ hτ
        rw [(hEderiv τ hτ.1).deriv]
        exact hEderiv_nonpos τ hτ.1
    have hle : E t ≤ E 0 := hEanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hge : 0 ≤ E t := setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
    linarith
  have hzero : ∀ y ∈ Ω, w y t = 0 := by
    intro y hy
    have h := Laplace.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
      (((hslice t ht).pow 2).mono subset_closure) (fun y _ => sq_nonneg _)
      (integrableOn_of_continuousOn_closure hb ((hslice t ht).pow 2)) hEt y hy
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  exact eq_zero_on_closure_of_continuousOn (hslice t ht) hzero x hx

/-- A classical solution `u ∈ C^{2,1}(Ω × [0,∞))` of `Δu + ⟨b, Du⟩ − uₜ = 0` in `Ω × (0,∞)`,
`u(·,0) = φ`, `u = ψ` on `∂Ω × (0,∞)`, with `u`, `Δu`, `∇u` continuous up to the boundary. -/
structure IsSolution (Ω O : Set (EN m)) (b : EN m → ℝ → EN m) (φ : EN m → ℝ)
    (ψ : EN m → ℝ → ℝ) (u : EN m → ℝ → ℝ) : Prop where
  slice : ∀ t, 0 < t → ContDiffOn ℝ 2 (fun y => u y t) O
  heat : ∀ x ∈ Ω, ∀ t, 0 < t → HasDerivAt (u x)
    (laplacian (fun y => u y t) x + ⟪b x t, gradient (fun y => u y t) x⟫) t
  bc : ∀ x ∈ frontier Ω, ∀ t, 0 < t → u x t = ψ x t
  init : ∀ x ∈ Ω, u x 0 = φ x
  cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (closure Ω ×ˢ Ici 0)
  lap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)
    (closure Ω ×ˢ Ioi 0)
  grad_cont : ContinuousOn (fun p : EN m × ℝ => gradient (fun y => u y p.2) p.1)
    (closure Ω ×ˢ Ioi 0)

/-- **Uniqueness** for the drift problem under the Poincaré inequality with constant `P` and the
smallness `−div b ≤ C`, `C · P ≤ 2`. -/
theorem IsSolution.unique (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    {P C : ℝ} (hP : ∀ f : EN m → ℝ, ContDiffOn ℝ 1 f O → (∀ x ∈ frontier Ω, f x = 0) →
      ∫ x in Ω, f x ^ 2 ≤ P * ∫ x in Ω, ‖gradient f x‖ ^ 2)
    (hCP : C * P ≤ 2)
    (hb_slice : ∀ t, 0 < t → ContDiffOn ℝ 1 (fun y => b y t) O)
    (hb_cont : ContinuousOn (fun p : EN m × ℝ => b p.1 p.2) (closure Ω ×ˢ Ioi 0))
    (hdivb : ∀ x ∈ Ω, ∀ t, 0 < t → -(div (fun y => b y t) x) ≤ C)
    {φ : EN m → ℝ} {ψ : EN m → ℝ → ℝ} {u₁ u₂ : EN m → ℝ → ℝ}
    (h₁ : IsSolution Ω O b φ ψ u₁) (h₂ : IsSolution Ω O b φ ψ u₂) :
    ∀ x ∈ closure Ω, ∀ t, 0 ≤ t → u₁ x t = u₂ x t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hlap : ∀ t, 0 < t → ∀ x ∈ O, laplacian (fun y => u₁ y t - u₂ y t) x =
      laplacian (fun y => u₁ y t) x - laplacian (fun y => u₂ y t) x := fun t ht x hx =>
    Laplace.laplacian_sub_of_contDiffOn hO (h₁.slice t ht) (h₂.slice t ht) hx
  have hgrad : ∀ t, 0 < t → ∀ x ∈ O, gradient (fun y => u₁ y t - u₂ y t) x =
      gradient (fun y => u₁ y t) x - gradient (fun y => u₂ y t) x := fun t ht x hx =>
    Laplace.gradient_sub_of_contDiffOn hO ((h₁.slice t ht).of_le one_le_two)
      ((h₂.slice t ht).of_le one_le_two) hx
  have key := eq_zero_of_drift hm hΩ hb hC1 hO hΩO hν hP hCP hb_slice hb_cont hdivb
    (w := fun x t => u₁ x t - u₂ x t)
    (fun t ht => (h₁.slice t ht).sub (h₂.slice t ht))
    (fun x hx t ht => by show u₁ x t - u₂ x t = 0; rw [h₁.bc x hx t ht, h₂.bc x hx t ht, sub_self])
    (fun x hx t ht => by
      have hd := (h₁.heat x hx t ht).sub (h₂.heat x hx t ht)
      have hd' : HasDerivAt (fun τ => u₁ x τ - u₂ x τ)
          ((laplacian (fun y => u₁ y t) x + ⟪b x t, gradient (fun y => u₁ y t) x⟫) -
            (laplacian (fun y => u₂ y t) x + ⟪b x t, gradient (fun y => u₂ y t) x⟫)) t := hd
      refine hd'.congr_deriv ?_
      rw [hlap t ht x (hΩsub hx), hgrad t ht x (hΩsub hx), inner_sub_right]
      ring)
    (fun x hx => by show u₁ x 0 - u₂ x 0 = 0; rw [h₁.init x hx, h₂.init x hx, sub_self])
    (h₁.cont.sub h₂.cont)
    (by
      refine (h₁.lap_cont.sub h₂.lap_cont).congr fun p hp => ?_
      exact hlap p.2 hp.2 p.1 (hΩO hp.1))
    (by
      refine (h₁.grad_cont.sub h₂.grad_cont).congr fun p hp => ?_
      exact hgrad p.2 hp.2 p.1 (hΩO hp.1))
  intro x hx t ht
  exact sub_eq_zero.mp (key x hx t ht)

/-- **The source's constant**: with `C = 1/P` (`P > 0` the Poincaré constant), `−div b ≤ C`
implies uniqueness. -/
theorem IsSolution.unique_of_inv (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    {P : ℝ} (hPpos : 0 < P)
    (hP : ∀ f : EN m → ℝ, ContDiffOn ℝ 1 f O → (∀ x ∈ frontier Ω, f x = 0) →
      ∫ x in Ω, f x ^ 2 ≤ P * ∫ x in Ω, ‖gradient f x‖ ^ 2)
    (hb_slice : ∀ t, 0 < t → ContDiffOn ℝ 1 (fun y => b y t) O)
    (hb_cont : ContinuousOn (fun p : EN m × ℝ => b p.1 p.2) (closure Ω ×ˢ Ioi 0))
    (hdivb : ∀ x ∈ Ω, ∀ t, 0 < t → -(div (fun y => b y t) x) ≤ 1 / P)
    {φ : EN m → ℝ} {ψ : EN m → ℝ → ℝ} {u₁ u₂ : EN m → ℝ → ℝ}
    (h₁ : IsSolution Ω O b φ ψ u₁) (h₂ : IsSolution Ω O b φ ψ u₂) :
    ∀ x ∈ closure Ω, ∀ t, 0 ≤ t → u₁ x t = u₂ x t :=
  IsSolution.unique hm hΩ hb hC1 hO hΩO hν hP (by rw [one_div, inv_mul_cancel₀ hPpos.ne']; norm_num)
    hb_slice hb_cont hdivb h₁ h₂

end VariableDrift

end Parabolic

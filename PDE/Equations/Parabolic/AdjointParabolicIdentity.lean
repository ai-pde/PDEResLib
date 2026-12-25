import PDE.Equations.Parabolic.DirichletVariableDriftUniqueness

/-!
# The adjoint identity for divergence-form parabolic problems (Evans §7.1, "adjoint dynamics")

On a bounded `C¹` domain `Ω ⊆ ℝⁿ` (`EN m`, `n = m + 1`), consider the second-order operator in
divergence form and its formal adjoint

  `L u = −div(A ∇u) + ⟪b, ∇u⟫ + c u`,   `L* v = −div(Aᵀ ∇v) − div(v b) + c v`,

with `A(x)` a linear map (`EN m →L[ℝ] EN m`), `Aᵀ(x)` its adjoint (`⟪A w, z⟫ = ⟪w, Aᵀ z⟫`),
`b(x)` a vector field and `c(x)` a scalar (`divFormOp`, `divFormAdjoint`).

* `integral_mul_divFormOp_eq` — **the adjoint identity**: for `u, v ∈ C²(O)`, `O ⊇ closure Ω`,
  vanishing on `∂Ω`, `∫_Ω v L u = ∫_Ω u L* v`. Proof: `v Lu − u L*v = div X` with
  `X = −v A∇u + u Aᵀ∇v + (uv) b`, and `X = 0` on `∂Ω`, so the divergence theorem
  (`divergence_theorem_vector_field`) kills the integral.
* `hasDerivAt_integral_mul` — for `u, v` jointly `C¹` on `O × J` (`J ⊆ ℝ` open),
  `d/dt ∫_Ω u v = ∫_Ω (u_t v + u v_t)`.
* `adjoint_dynamics` — **adjoint dynamics**: if `u_t + L u = 0`, `v_t − L* v = 0` in `Ω × (0,T)`
  (coefficients may depend on `t`), `u = v = 0` on `∂Ω × (0,T)`, and `u, v ∈ C²(O × J)` with
  `J ⊇ [0,T]` open, then `∫_Ω u(0) v(0) = ∫_Ω u(T) v(T)`; with `u(0) = g`, `v(T) = h` this is Evans'
  `∫_Ω g v(·,0) = ∫_Ω u(·,T) h`.

Also: `gradient_mul` (product rule for the gradient), `contDiffOn_slice`/`hasDerivAt_time`
(slice regularity of jointly `C²` functions), `continuousOn_divFormOp`,
`continuousOn_divFormAdjoint`.
-/

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Parabolic.Adjoint

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- The divergence-form operator `L u = −div(A ∇u) + ⟪b, ∇u⟫ + c u`. -/
noncomputable def divFormOp (A : EN m → EN m →L[ℝ] EN m) (b : EN m → EN m) (c : EN m → ℝ)
    (u : EN m → ℝ) (x : EN m) : ℝ :=
  -div (fun y => A y (gradient u y)) x + ⟪b x, gradient u x⟫ + c x * u x

/-- The formal adjoint `L* v = −div(A' ∇v) − div(v b) + c v` (with `A' = Aᵀ`). -/
noncomputable def divFormAdjoint (A' : EN m → EN m →L[ℝ] EN m) (b : EN m → EN m) (c : EN m → ℝ)
    (v : EN m → ℝ) (x : EN m) : ℝ :=
  -div (fun y => A' y (gradient v y)) x - div (fun y => v y • b y) x + c x * v x

/-- Product rule for the gradient: `∇(uv) = u ∇v + v ∇u`. -/
lemma gradient_mul {u v : EN m → ℝ} {x : EN m} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y => u y * v y) x = u x • gradient v x + v x • gradient u x := by
  unfold gradient
  rw [fderiv_fun_mul hu hv, map_add, map_smul, map_smul]

/-- `L u` is continuous on `O` for `u ∈ C²(O)`, `A, b ∈ C¹(O)`, `c ∈ C(O)`. -/
lemma continuousOn_divFormOp {O : Set (EN m)} (hO : IsOpen O)
    {A : EN m → EN m →L[ℝ] EN m} {b : EN m → EN m} {c : EN m → ℝ} (hA : ContDiffOn ℝ 1 A O)
    (hb : ContDiffOn ℝ 1 b O) (hc : ContinuousOn c O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ContinuousOn (divFormOp A b c u) O := by
  have hG : ContDiffOn ℝ 1 (fun y => A y (gradient u y)) O :=
    hA.clm_apply (contDiffOn_gradient hO hu)
  exact ((continuousOn_div hO hG).neg.add
    (hb.continuousOn.inner (contDiffOn_gradient hO hu).continuousOn)).add
    (hc.mul hu.continuousOn)

/-- `L* v` is continuous on `O` for `v ∈ C²(O)`, `A', b ∈ C¹(O)`, `c ∈ C(O)`. -/
lemma continuousOn_divFormAdjoint {O : Set (EN m)} (hO : IsOpen O)
    {A' : EN m → EN m →L[ℝ] EN m} {b : EN m → EN m} {c : EN m → ℝ} (hA' : ContDiffOn ℝ 1 A' O)
    (hb : ContDiffOn ℝ 1 b O) (hc : ContinuousOn c O) {v : EN m → ℝ} (hv : ContDiffOn ℝ 2 v O) :
    ContinuousOn (divFormAdjoint A' b c v) O := by
  have hG : ContDiffOn ℝ 1 (fun y => A' y (gradient v y)) O :=
    hA'.clm_apply (contDiffOn_gradient hO hv)
  have hvb : ContDiffOn ℝ 1 (fun y => v y • b y) O := (hv.of_le one_le_two).smul hb
  exact ((continuousOn_div hO hG).neg.sub (continuousOn_div hO hvb)).add (hc.mul hv.continuousOn)

/-- **The adjoint identity** `∫_Ω v L u = ∫_Ω u L* v` for `u, v ∈ C²(O)` vanishing on `∂Ω`. -/
theorem integral_mul_divFormOp_eq (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {A A' : EN m → EN m →L[ℝ] EN m} {b : EN m → EN m} {c : EN m → ℝ}
    (hA : ContDiffOn ℝ 1 A O) (hA' : ContDiffOn ℝ 1 A' O)
    (hAA' : ∀ x ∈ O, ∀ w z, ⟪A x w, z⟫ = ⟪w, A' x z⟫)
    (hb' : ContDiffOn ℝ 1 b O) (hc : ContinuousOn c O) {u v : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O)
    (hubc : ∀ x ∈ frontier Ω, u x = 0) (hvbc : ∀ x ∈ frontier Ω, v x = 0) :
    ∫ x in Ω, v x * divFormOp A b c u x = ∫ x in Ω, u x * divFormAdjoint A' b c v x := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hv1 : ContDiffOn ℝ 1 v O := hv.of_le one_le_two
  have hgu : ContDiffOn ℝ 1 (fun y => gradient u y) O := contDiffOn_gradient hO hu
  have hgv : ContDiffOn ℝ 1 (fun y => gradient v y) O := contDiffOn_gradient hO hv
  have hG : ContDiffOn ℝ 1 (fun y => A y (gradient u y)) O := hA.clm_apply hgu
  have hG' : ContDiffOn ℝ 1 (fun y => A' y (gradient v y)) O := hA'.clm_apply hgv
  -- the three vector fields (pinned in `fun` form) and their vanishing fluxes
  have hF₁ : ContDiffOn ℝ 1 (fun y => v y • A y (gradient u y)) O := hv1.smul hG
  have hF₂ : ContDiffOn ℝ 1 (fun y => u y • A' y (gradient v y)) O := hu1.smul hG'
  have huv1 : ContDiffOn ℝ 1 (fun y => u y * v y) O := hu1.mul hv1
  have hF₃ : ContDiffOn ℝ 1 (fun y => (u y * v y) • b y) O := huv1.smul hb'
  have hX₁ : ∫ x in Ω, div (fun y => v y • A y (gradient u y)) x = 0 := by
    rw [divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO hF₁ hν]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [hvbc x hx]
  have hX₂ : ∫ x in Ω, div (fun y => u y • A' y (gradient v y)) x = 0 := by
    rw [divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO hF₂ hν]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [hubc x hx]
  have hX₃ : ∫ x in Ω, div (fun y => (u y * v y) • b y) x = 0 := by
    rw [divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO hF₃ hν]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [hubc x hx]
  -- pointwise identity `v Lu − u L*v = −div X₁ + div X₂ + div X₃` on `Ω`
  have hpt : ∀ x ∈ Ω, v x * divFormOp A b c u x - u x * divFormAdjoint A' b c v x =
      -div (fun y => v y • A y (gradient u y)) x + div (fun y => u y • A' y (gradient v y)) x +
        div (fun y => (u y * v y) • b y) x := by
    intro x hx
    have hxO : x ∈ O := hΩsub hx
    have hux : DifferentiableAt ℝ u x := differentiableAt_of_contDiffOn hO hu1 hxO
    have hvx : DifferentiableAt ℝ v x := differentiableAt_of_contDiffOn hO hv1 hxO
    have hGx : DifferentiableAt ℝ (fun y => A y (gradient u y)) x :=
      differentiableAt_of_contDiffOn' hO hG hxO
    have hG'x : DifferentiableAt ℝ (fun y => A' y (gradient v y)) x :=
      differentiableAt_of_contDiffOn' hO hG' hxO
    have hbx : DifferentiableAt ℝ b x := differentiableAt_of_contDiffOn' hO hb' hxO
    have huvx : DifferentiableAt ℝ (fun y => u y * v y) x := hux.mul hvx
    unfold divFormOp divFormAdjoint
    rw [div_smul_eq hvx hGx, div_smul_eq hux hG'x, div_smul_eq huvx hbx,
      div_smul_eq hvx hbx, gradient_mul hux hvx]
    have h1 : ⟪gradient u x, A' x (gradient v x)⟫ = ⟪gradient v x, A x (gradient u x)⟫ := by
      rw [← hAA' x hxO, real_inner_comm]
    have h2 : ⟪b x, gradient u x⟫ = ⟪gradient u x, b x⟫ := real_inner_comm _ _
    have h3 : ⟪u x • gradient v x + v x • gradient u x, b x⟫ =
        u x * ⟪gradient v x, b x⟫ + v x * ⟪gradient u x, b x⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [h1, h2, h3]
    ring
  -- integrability of all pieces
  have hint1 : IntegrableOn (fun x => v x * divFormOp A b c u x) Ω :=
    integrableOn_of_continuousOn hb hΩO
      (hv1.continuousOn.mul (continuousOn_divFormOp hO hA hb' hc hu))
  have hint2 : IntegrableOn (fun x => u x * divFormAdjoint A' b c v x) Ω :=
    integrableOn_of_continuousOn hb hΩO
      (hu1.continuousOn.mul (continuousOn_divFormAdjoint hO hA' hb' hc hv))
  have hintX₁ : IntegrableOn (fun x => div (fun y => v y • A y (gradient u y)) x) Ω :=
    integrableOn_of_continuousOn hb hΩO (continuousOn_div hO hF₁)
  have hintX₁' : IntegrableOn (fun x => -div (fun y => v y • A y (gradient u y)) x) Ω :=
    hintX₁.neg
  have hintX₂ : IntegrableOn (fun x => div (fun y => u y • A' y (gradient v y)) x) Ω :=
    integrableOn_of_continuousOn hb hΩO (continuousOn_div hO hF₂)
  have hintX₁₂ : IntegrableOn (fun x => -div (fun y => v y • A y (gradient u y)) x +
      div (fun y => u y • A' y (gradient v y)) x) Ω := hintX₁'.add hintX₂
  have hintX₃ : IntegrableOn (fun x => div (fun y => (u y * v y) • b y) x) Ω :=
    integrableOn_of_continuousOn hb hΩO (continuousOn_div hO hF₃)
  have key := setIntegral_congr_fun (μ := volume) hΩ.measurableSet hpt
  rw [integral_sub hint1 hint2, integral_add hintX₁₂ hintX₃,
    integral_add hintX₁' hintX₂, integral_neg, hX₁, hX₂, hX₃] at key
  linarith

/-! ### Slice regularity of jointly smooth functions -/

variable {O : Set (EN m)} {J : Set ℝ} {u : EN m → ℝ → ℝ}

/-- Spatial slices of a jointly `C^k` function are `C^k`. -/
lemma contDiffOn_slice {k : ℕ} (hu : ContDiffOn ℝ k (Function.uncurry u) (O ×ˢ J)) {t : ℝ}
    (ht : t ∈ J) : ContDiffOn ℝ k (fun y => u y t) O :=
  hu.comp (contDiff_prodMk_left t).contDiffOn fun _ hy => mk_mem_prod hy ht

/-- Time slices of a jointly `C¹` function on the open set `O × J` are differentiable, with
derivative `∂ₜu(x,t) = D(u)(x,t)(0,1)`. -/
lemma hasDerivAt_time (hO : IsOpen O) (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (O ×ˢ J)) {x : EN m} (hx : x ∈ O) {t : ℝ}
    (ht : t ∈ J) :
    HasDerivAt (u x) (fderiv ℝ (Function.uncurry u) (x, t) ((0 : EN m), (1 : ℝ))) t := by
  have hd : DifferentiableAt ℝ (Function.uncurry u) (x, t) :=
    (hu.differentiableOn one_ne_zero).differentiableAt ((hO.prod hJ).mem_nhds ⟨hx, ht⟩)
  have h := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  exact h

/-- The time derivative of a jointly `C¹` function is jointly continuous on `O × J`. -/
lemma continuousOn_deriv_time (hO : IsOpen O) (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (O ×ˢ J)) :
    ContinuousOn (fun p : EN m × ℝ => deriv (u p.1) p.2) (O ×ˢ J) := by
  have hc : ContinuousOn (fun p : EN m × ℝ =>
      fderiv ℝ (Function.uncurry u) p ((0 : EN m), (1 : ℝ))) (O ×ˢ J) :=
    (hu.continuousOn_fderiv_of_isOpen (hO.prod hJ) le_rfl).clm_apply continuousOn_const
  refine hc.congr fun p hp => ?_
  exact (hasDerivAt_time hO hJ hu hp.1 hp.2).deriv

/-- **Differentiating `∫_Ω u v` in time**: for `u, v` jointly `C¹` on `O × J`,
`d/dt ∫_Ω u v = ∫_Ω (u_t v + u v_t)`. -/
theorem hasDerivAt_integral_mul (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) (hJ : IsOpen J) {v : EN m → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (O ×ˢ J))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (O ×ˢ J)) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun τ => ∫ x in Ω, u x τ * v x τ)
      (∫ x in Ω, (deriv (u x) t * v x t + u x t * deriv (v x) t)) t := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ t ht
  have hδ : 0 < ε / 2 := half_pos hε
  have hwin : Icc (t - ε / 2) (t + ε / 2) ⊆ J := fun τ hτ => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hsub : closure Ω ×ˢ Icc (t - ε / 2) (t + ε / 2) ⊆ O ×ˢ J := prod_mono hΩO hwin
  have hu_c : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (O ×ˢ J) := hu.continuousOn
  have hv_c : ContinuousOn (fun p : EN m × ℝ => v p.1 p.2) (O ×ˢ J) := hv.continuousOn
  exact hasDerivAt_setIntegral_of_continuousOn (μ := volume) (K := Ω) (K' := closure Ω) hK'
    subset_closure hΩ.measurableSet hb.measure_lt_top
    (f := fun x τ => u x τ * v x τ)
    (f' := fun x τ => deriv (u x) τ * v x τ + u x τ * deriv (v x) τ) hδ
    ((hu_c.mul hv_c).mono hsub)
    ((((continuousOn_deriv_time hO hJ hu).mul hv_c).add
      (hu_c.mul (continuousOn_deriv_time hO hJ hv))).mono hsub)
    (fun x hx τ hτ => by
      have hτJ : τ ∈ J := hwin (Ioo_subset_Icc_self hτ)
      have h1 := hasDerivAt_time hO hJ hu (hΩsub hx) hτJ
      have h2 := hasDerivAt_time hO hJ hv (hΩsub hx) hτJ
      have h := h1.mul h2
      rw [h1.deriv, h2.deriv]
      exact h)

/-- **Adjoint dynamics**: if `u_t + L u = 0` and `v_t − L* v = 0` in `Ω × (0,T)` with
`u = v = 0` on `∂Ω × (0,T)`, then `∫_Ω u(·,0) v(·,0) = ∫_Ω u(·,T) v(·,T)`. The coefficients
`A(x,t)`, `A'(x,t) = A(x,t)ᵀ`, `b(x,t)`, `c(x,t)` may depend on time. -/
theorem adjoint_dynamics (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) (hν : IsOutwardNormal Ω ν)
    {T : ℝ} (hT : 0 < T) (hJ : IsOpen J) (hTJ : Icc 0 T ⊆ J)
    {A A' : EN m → ℝ → EN m →L[ℝ] EN m} {b : EN m → ℝ → EN m} {c : EN m → ℝ → ℝ}
    (hA : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 1 (fun y => A y t) O)
    (hA' : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 1 (fun y => A' y t) O)
    (hAA' : ∀ x ∈ O, ∀ t ∈ Ioo 0 T, ∀ w z, ⟪A x t w, z⟫ = ⟪w, A' x t z⟫)
    (hb' : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 1 (fun y => b y t) O)
    (hc : ∀ t ∈ Ioo 0 T, ContinuousOn (fun y => c y t) O)
    {v : EN m → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (O ×ˢ J))
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (O ×ˢ J))
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      deriv (u x) t + divFormOp (fun y => A y t) (fun y => b y t) (fun y => c y t)
        (fun y => u y t) x = 0)
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      deriv (v x) t - divFormAdjoint (fun y => A' y t) (fun y => b y t) (fun y => c y t)
        (fun y => v y t) x = 0)
    (hubc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, u x t = 0)
    (hvbc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, v x t = 0) :
    ∫ x in Ω, u x 0 * v x 0 = ∫ x in Ω, u x T * v x T := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (O ×ˢ J) := hu.of_le one_le_two
  have hv1 : ContDiffOn ℝ 1 (Function.uncurry v) (O ×ˢ J) := hv.of_le one_le_two
  have hK' : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  set F : ℝ → ℝ := fun τ => ∫ x in Ω, u x τ * v x τ with hF_def
  -- `F` is continuous on `[0,T]`
  have hFcont : ContinuousOn F (Icc 0 T) :=
    continuousOn_setIntegral_of_continuousOn hK' subset_closure hΩ.measurableSet
      hb.measure_lt_top isCompact_Icc
      ((hu1.continuousOn.mul hv1.continuousOn).mono (prod_mono hΩO hTJ))
  -- `F' = 0` on `(0,T)`
  have hFderiv : ∀ t ∈ Ioo 0 T, HasDerivAt F 0 t := by
    intro t ht
    have htJ : t ∈ J := hTJ (Ioo_subset_Icc_self ht)
    have hd := hasDerivAt_integral_mul hΩ hb hO hΩO hJ hu1 hv1 htJ
    have hzero : ∫ x in Ω, (deriv (u x) t * v x t + u x t * deriv (v x) t) = 0 := by
      have hpt : ∀ x ∈ Ω, deriv (u x) t * v x t + u x t * deriv (v x) t =
          -(v x t * divFormOp (fun y => A y t) (fun y => b y t) (fun y => c y t)
              (fun y => u y t) x) +
            u x t * divFormAdjoint (fun y => A' y t) (fun y => b y t) (fun y => c y t)
              (fun y => v y t) x := by
        intro x hx
        have h1 := hu_pde x hx t ht
        have h2 := hv_pde x hx t ht
        have e1 : deriv (u x) t = -divFormOp (fun y => A y t) (fun y => b y t) (fun y => c y t)
            (fun y => u y t) x := by linarith
        have e2 : deriv (v x) t = divFormAdjoint (fun y => A' y t) (fun y => b y t)
            (fun y => c y t) (fun y => v y t) x := by linarith
        rw [e1, e2]; ring
      rw [setIntegral_congr_fun hΩ.measurableSet hpt]
      have hus : ContDiffOn ℝ 2 (fun y => u y t) O := contDiffOn_slice hu htJ
      have hvs : ContDiffOn ℝ 2 (fun y => v y t) O := contDiffOn_slice hv htJ
      have hint1 : IntegrableOn (fun x => v x t * divFormOp (fun y => A y t) (fun y => b y t)
          (fun y => c y t) (fun y => u y t) x) Ω :=
        integrableOn_of_continuousOn hb hΩO (hvs.continuousOn.mul
          (continuousOn_divFormOp hO (hA t ht) (hb' t ht) (hc t ht) hus))
      have hint2 : IntegrableOn (fun x => u x t * divFormAdjoint (fun y => A' y t)
          (fun y => b y t) (fun y => c y t) (fun y => v y t) x) Ω :=
        integrableOn_of_continuousOn hb hΩO (hus.continuousOn.mul
          (continuousOn_divFormAdjoint hO (hA' t ht) (hb' t ht) (hc t ht) hvs))
      have hint1' : IntegrableOn (fun x => -(v x t * divFormOp (fun y => A y t) (fun y => b y t)
          (fun y => c y t) (fun y => u y t) x)) Ω := hint1.neg
      rw [integral_add hint1' hint2, integral_neg,
        integral_mul_divFormOp_eq hm hΩ hb hC1 hO hΩO hν (hA t ht) (hA' t ht)
          (fun x hx w z => hAA' x hx t ht w z) (hb' t ht) (hc t ht) hus hvs
          (fun x hx => hubc x hx t ht) (fun x hx => hvbc x hx t ht)]
      ring
    rw [hzero] at hd
    exact hd
  -- a function with zero derivative on `(0,T)`, continuous on `[0,T]`, is constant
  have hdiff : DifferentiableOn ℝ F (interior (Icc 0 T)) := by
    rw [interior_Icc]; exact fun t ht => (hFderiv t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn F (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hFcont hdiff (by
      rw [interior_Icc]; intro t ht; rw [(hFderiv t ht).deriv])
  have hanti : AntitoneOn F (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hFcont hdiff (by
      rw [interior_Icc]; intro t ht; rw [(hFderiv t ht).deriv])
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hTT : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  exact le_antisymm (hmono h0T hTT hT.le) (hanti h0T hTT hT.le)

end Parabolic.Adjoint

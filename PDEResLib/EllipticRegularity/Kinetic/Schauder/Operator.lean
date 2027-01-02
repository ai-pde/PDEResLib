import PDEResLib.EllipticRegularity.Kinetic.Geometry.ForwardCovering
import PDEResLib.EllipticRegularity.Kinetic.Geometry.GalileanGroup
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Caloric

/-!
# The Kolmogorov operator with a constant matrix

The operator `L = ∂ₜ + v·∇ₓ − tr(A D²_v)` for functions `f(t, x, v)`. The derivative
`∂ₜ + v·∇ₓ` is taken along the free flow, so `L` is defined for functions which are not
differentiable in `x`. In the coordinates `(s, w) ↦ (t + s, x + s v, w)` the operator at the point
`(t, x, v)` is the parabolic operator `∂ₛ − tr(A D²_w)`, and its algebraic rules follow from those
of the parabolic operator.

The derivatives `∂ₜ`, `∂_{x_e}` and `∂_{v_e} + (t − t₀) ∂_{x_e}` commute with `L`. So they map
smooth solutions of `L h = 0` to solutions.

## Main definitions

* `flowDeriv f`, `vFDeriv f`: the derivative along the free flow and the differential in `v`.
* `kolmogorovOp A f`: the function `L f`.
* `IsKineticC2On f U`: `f`, `∇ᵥ f`, `∇ᵥ² f` and the derivative along the free flow are continuous.
* `IsKolmogorov A h U`: `h` is smooth on `U` and `L h = 0` there.

## Main results

* `kolmogorovOp_mul`: the product rule.
* `IsKolmogorov.kolmogorovOp_fderiv_apply`: the equation of the directional derivatives.
* `IsKolmogorov.fderiv_apply`, `IsKolmogorov.galileanDeriv`: the derivatives which are solutions.
-/

open Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The derivative along the free flow, `∂ₜ + v·∇ₓ` for differentiable functions. -/
def flowDeriv (f : Phase d → F) (z : Phase d) : F := deriv (fun s ↦ f (freeFlow z s)) 0

/-- The differential in the velocity. -/
def vFDeriv (f : Phase d → F) (z : Phase d) : EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
  fderiv ℝ (fun w ↦ f (z.1, z.2.1, w)) z.2.2

/-- The **Kolmogorov operator** `L f = (∂ₜ + v·∇ₓ) f − tr(A D²_v f)`. -/
def kolmogorovOp (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (f : Phase d → ℝ)
    (z : Phase d) : ℝ :=
  flowDeriv f z - hessianTrace A (vFDeriv (vFDeriv f) z)

/-- The coordinates `(s, w) ↦ (t + s, x + s v, w)` at the point `(t, x, v)`. -/
private def flowCoord (z : Phase d) (q : ℝ × EuclideanSpace ℝ (Fin d)) : Phase d :=
  (z.1 + q.1, z.2.1 + q.1 • z.2.2, q.2)

/-- The coordinates give the point `z` at `(0, v)`. -/
private theorem flowCoord_self (z : Phase d) : flowCoord z (0, z.2.2) = z := by simp [flowCoord]

/-- In the coordinates along the free flow the operator is the parabolic operator. -/
private theorem kolmogorovOp_eq (f : Phase d → ℝ) (z : Phase d) :
    kolmogorovOp A f z = caloricOp A (f ∘ flowCoord z) (0, z.2.2) := by
  simp only [kolmogorovOp, caloricOp, timeDeriv, spaceFDeriv, flowDeriv, vFDeriv, flowCoord,
    freeFlow, Function.comp_def, zero_smul, add_zero]

/-- The differential in the velocity in the coordinates along the free flow. -/
private theorem vFDeriv_eq (f : Phase d → F) (z : Phase d) :
    vFDeriv f z = spaceFDeriv (f ∘ flowCoord z) (0, z.2.2) := by
  simp only [spaceFDeriv, vFDeriv, flowCoord, Function.comp_def, zero_smul, add_zero]

/-- Smoothness in the coordinates along the free flow. -/
private theorem contDiffAt_comp_flowCoord {f : Phase d → F} {z : Phase d} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (f ∘ flowCoord z) (0, z.2.2) :=
  .comp _ (by rwa [flowCoord_self]) (by unfold flowCoord; fun_prop)

/-- **The product rule** `L(f g) = f L g + g L f − ⟪A∇f, ∇g⟫ − ⟪A∇g, ∇f⟫`, with the gradients in the
velocity. -/
theorem kolmogorovOp_mul {f g : Phase d → ℝ} {z : Phase d} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    kolmogorovOp A (fun y ↦ f y * g y) z = f z * kolmogorovOp A g z + g z * kolmogorovOp A f z -
      gradForm A (vFDeriv f z) (vFDeriv g z) := by
  have h := caloricOp_mul A (contDiffAt_comp_flowCoord hf) (contDiffAt_comp_flowCoord hg)
  simp only [Function.comp_apply, flowCoord_self] at h
  rw [kolmogorovOp_eq, kolmogorovOp_eq, kolmogorovOp_eq, vFDeriv_eq, vFDeriv_eq]
  exact h

/-- The product rule for the differential in the velocity. -/
theorem vFDeriv_mul {f g : Phase d → ℝ} {z : Phase d} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    vFDeriv (fun y ↦ f y * g y) z = f z • vFDeriv g z + g z • vFDeriv f z := by
  have hs : ∀ {f : Phase d → ℝ}, ContDiffAt ℝ 2 f z →
      DifferentiableAt ℝ (fun w ↦ f (z.1, z.2.1, w)) z.2.2 := fun hf ↦
    (ContDiffAt.comp z.2.2 (f := fun w ↦ (z.1, z.2.1, w)) hf (by fun_prop)).differentiableAt
      two_ne_zero
  exact fderiv_fun_mul (hs hf) (hs hg)

/-- The operator applied to `f + K g`. -/
theorem kolmogorovOp_add_const_mul {f g : Phase d → ℝ} {z : Phase d} (K : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    kolmogorovOp A (fun y ↦ f y + K * g y) z = kolmogorovOp A f z + K * kolmogorovOp A g z := by
  simp only [kolmogorovOp_eq]
  exact caloricOp_add_const_mul A K (contDiffAt_comp_flowCoord hf) (contDiffAt_comp_flowCoord hg)

/-- The free flow is continuous in the time. -/
theorem continuous_freeFlow (z : Phase d) : Continuous (freeFlow z) := by
  unfold freeFlow
  fun_prop

/-- The derivative along the free flow of a differentiable function. -/
theorem flowDeriv_eq_fderiv {f : Phase d → F} {z : Phase d} (hf : DifferentiableAt ℝ f z) :
    flowDeriv f z = fderiv ℝ f z (1, z.2.2, 0) := by
  have h : HasDerivAt (freeFlow z) (1, z.2.2, 0) 0 := by
    unfold freeFlow
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add z.1).prodMk
      ((((hasDerivAt_id' (0 : ℝ)).smul_const z.2.2).const_add z.2.1).prodMk
        (hasDerivAt_const (0 : ℝ) z.2.2))
  rw [← freeFlow_zero z] at hf
  exact (hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).deriv.trans (by rw [freeFlow_zero])

/-- The map `(t, x, v) ↦ (0, v, 0)`, the nilpotent part of the free flow. -/
def flowShift (d : ℕ) : Phase d →L[ℝ] Phase d :=
  (ContinuousLinearMap.inr ℝ ℝ _).comp ((ContinuousLinearMap.inl ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

/-- The embedding of the velocities into the phase space. -/
private def vEmb (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] Phase d :=
  (ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ _ _)

/-- The differential in the velocity as a restriction of the differential. -/
private theorem vFDeriv_eq_comp {f : Phase d → F} {z : Phase d} (hf : DifferentiableAt ℝ f z) :
    vFDeriv f z = (fderiv ℝ f z).comp (vEmb d) :=
  (HasFDerivAt.comp z.2.2 (g := f) hf.hasFDerivAt
    ((hasFDerivAt_prodMk_right z.1 z.2).comp z.2.2 (hasFDerivAt_prodMk_right z.2.1 z.2.2))).fderiv

/-- The differential in the velocity of a differentiable function. -/
theorem vFDeriv_apply {f : Phase d → F} {z : Phase d} (hf : DifferentiableAt ℝ f z)
    (a : EuclideanSpace ℝ (Fin d)) : vFDeriv f z a = fderiv ℝ f z (0, 0, a) := by
  rw [vFDeriv_eq_comp hf]
  rfl

/-- The differential in the velocity of a function of class `C^{n+1}` is of class `C^n`. -/
theorem contDiffAt_vFDeriv {f : Phase d → F} {z : Phase d} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (vFDeriv f) z := by
  have h1 : vFDeriv f =ᶠ[𝓝 z] fun w ↦ (fderiv ℝ f w).comp (vEmb d) := by
    filter_upwards [(hf.of_le (le_add_self.trans hmn)).eventually (by simp)] with w hw
    exact vFDeriv_eq_comp (hw.differentiableAt one_ne_zero)
  exact ((hf.fderiv_right hmn).clm_comp contDiffAt_const).congr_of_eventuallyEq h1

/-- The derivative of a directional derivative. -/
theorem fderiv_fderiv_apply {f : Phase d → F} {z : Phase d} (hf : ContDiffAt ℝ 2 f z)
    (a b : Phase d) : fderiv ℝ (fun w ↦ fderiv ℝ f w b) z a = fderiv ℝ (fderiv ℝ f) z a b := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (differentiableAt_const _)]
  simp

/-- The second differential in the velocity of a function of class `C²`. -/
theorem vFDeriv_vFDeriv_apply {f : Phase d → F} {z : Phase d} (hf : ContDiffAt ℝ 2 f z)
    (a b : EuclideanSpace ℝ (Fin d)) :
    vFDeriv (vFDeriv f) z a b = fderiv ℝ (fderiv ℝ f) z (0, 0, a) (0, 0, b) := by
  have h2 : (fun w ↦ vFDeriv f w b) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ f w (0, 0, b) := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact vFDeriv_apply (hw.differentiableAt two_ne_zero) b
  have h3 := (contDiffAt_vFDeriv (m := 1) hf (by norm_num)).differentiableAt one_ne_zero
  rw [vFDeriv_apply h3, ← fderiv_fderiv_apply hf, ← h2.fderiv_eq,
    fderiv_clm_apply h3 (differentiableAt_const _)]
  simp

/-- The second differential in the velocity is symmetric. -/
theorem vFDeriv_vFDeriv_comm {f : Phase d → ℝ} {z : Phase d} (hf : ContDiffAt ℝ 2 f z)
    (a b : EuclideanSpace ℝ (Fin d)) : vFDeriv (vFDeriv f) z a b = vFDeriv (vFDeriv f) z b a := by
  simpa only [vFDeriv_vFDeriv_apply hf] using hf.isSymmSndFDerivAt (by simp) _ _

/-- The operator in terms of the differentials of a function of class `C²`. -/
theorem kolmogorovOp_eq_fderiv {f : Phase d → ℝ} {z : Phase d} (hf : ContDiffAt ℝ 2 f z) :
    kolmogorovOp A f z = fderiv ℝ f z (1, z.2.2, 0) -
      ∑ i, fderiv ℝ (fderiv ℝ f) z (0, 0, stdOrthonormalBasis ℝ _ i)
        (0, 0, A (stdOrthonormalBasis ℝ _ i)) := by
  simp only [kolmogorovOp, flowDeriv_eq_fderiv (hf.differentiableAt two_ne_zero), hessianTrace,
    vFDeriv_vFDeriv_apply hf]

/-! ### The kinetic class -/

/-- The **kinetic class `C²`** on a set `U`: the function `f`, its differentials `∇ᵥ f` and `∇ᵥ² f`
and the derivative `(∂ₜ + v·∇ₓ) f` along the free flow exist and are continuous on `U`. -/
structure IsKineticC2On (f : Phase d → ℝ) (U : Set (Phase d)) : Prop where
  /-- The function is differentiable along the free flow. -/
  differentiableAt_flow : ∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ f (freeFlow z s)) 0
  /-- The function is differentiable in the velocity. -/
  differentiableAt_v : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ f (z.1, z.2.1, w)) z.2.2
  /-- The differential in the velocity is differentiable in the velocity. -/
  differentiableAt_vFDeriv : ∀ z ∈ U,
    DifferentiableAt ℝ (fun w ↦ vFDeriv f (z.1, z.2.1, w)) z.2.2
  /-- The function is continuous. -/
  continuousOn : ContinuousOn f U
  /-- The derivative along the free flow is continuous. -/
  continuousOn_flowDeriv : ContinuousOn (flowDeriv f) U
  /-- The differential in the velocity is continuous. -/
  continuousOn_vFDeriv : ContinuousOn (vFDeriv f) U
  /-- The second differential in the velocity is continuous. -/
  continuousOn_vFDeriv_two : ContinuousOn (vFDeriv (vFDeriv f)) U

/-- Functions of class `C²` belong to the kinetic class. -/
theorem _root_.ContDiff.isKineticC2On {f : Phase d → ℝ} {U : Set (Phase d)}
    (hf : ContDiff ℝ 2 f) : IsKineticC2On f U := by
  have hd : ∀ z, DifferentiableAt ℝ f z := hf.differentiable two_ne_zero
  have h1 : ContDiff ℝ 1 (vFDeriv f) := contDiff_iff_contDiffAt.2 fun z ↦
    contDiffAt_vFDeriv hf.contDiffAt (by norm_num)
  have h2 : ContDiff ℝ 0 (vFDeriv (vFDeriv f)) := contDiff_iff_contDiffAt.2 fun z ↦
    contDiffAt_vFDeriv h1.contDiffAt (by norm_num)
  exact ⟨fun z _ ↦ (hd _).comp 0 (by unfold freeFlow; fun_prop),
    fun z _ ↦ (hd _).comp z.2.2 (by fun_prop),
    fun z _ ↦ (h1.differentiable one_ne_zero _).comp z.2.2 (by fun_prop),
    hf.continuous.continuousOn, ((hf.continuous_fderiv two_ne_zero).clm_apply
      (by fun_prop)).continuousOn.congr fun z _ ↦ flowDeriv_eq_fderiv (hd z),
    h1.continuous.continuousOn, h2.continuous.continuousOn⟩

/-! ### Solutions -/

/-- **Smooth solutions** of `(∂ₜ + v·∇ₓ) h = tr(A D²_v h)` on a set `U`. -/
structure IsKolmogorov (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (h : Phase d → ℝ) (U : Set (Phase d)) : Prop where
  /-- The function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ h U
  /-- The equation. -/
  eq_zero : ∀ z ∈ U, kolmogorovOp A h z = 0

variable {h : Phase d → ℝ} {U V : Set (Phase d)} {z : Phase d}

/-- Solutions are of class `C^n` at the points of the open set, for every `n`. -/
theorem IsKolmogorov.contDiffAt (h1 : IsKolmogorov A h U) (hU : IsOpen U) (hz : z ∈ U) (n : ℕ∞) :
    ContDiffAt ℝ n h z :=
  (h1.contDiffOn.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)

/-- The second differential of a directional derivative. -/
private theorem fderiv_fderiv_fderiv_apply (hh : ContDiffAt ℝ 3 h z) (a b c : Phase d) :
    fderiv ℝ (fderiv ℝ fun w ↦ fderiv ℝ h w a) z b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ h)) z a b c := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ h) z := hh.fderiv_right (by norm_num)
  have h2 : (fun w ↦ fderiv ℝ (fun w ↦ fderiv ℝ h w a) w c) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ (fderiv ℝ h) w c a := by
    filter_upwards [hh.eventually (by simp)] with w hw
    exact fderiv_fderiv_apply (hw.of_le (by norm_num)) c a
  have h3 := (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [← fderiv_fderiv_apply (h1.clm_apply contDiffAt_const), h2.fderiv_eq,
    (hasFDerivAt_apply_apply h3.hasFDerivAt c a).fderiv, fderiv_three_rotate hh b c a]
  rfl

/-- **The equation of the directional derivatives**: `L (∂_a h) = −∂_{(0, a_v, 0)} h` for a solution
`h` and a vector `a = (a_t, a_x, a_v)`. -/
theorem IsKolmogorov.kolmogorovOp_fderiv_apply (h1 : IsKolmogorov A h U) (hU : IsOpen U)
    (hz : z ∈ U) (a : Phase d) :
    kolmogorovOp A (fun w ↦ fderiv ℝ h w a) z = -fderiv ℝ h z (0, a.2.2, 0) := by
  have h2 : ∀ w ∈ U, ContDiffAt ℝ 2 h w := fun w hw ↦ h1.contDiffAt hU hw 2
  have h3 : ContDiffAt ℝ 3 h z := h1.contDiffAt hU hz 3
  have h4 : ContDiffAt ℝ 2 (fderiv ℝ h) z := h3.fderiv_right (by norm_num)
  have hD2 := ((h4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hY : HasFDerivAt (fun w : Phase d ↦ ((1, w.2.2, 0) : Phase d)) (flowShift d) z := by
    simpa [flowShift] using ((flowShift d).hasFDerivAt (x := z)).const_add (1, 0, 0)
  -- the derivative of the equation
  have h5 := (((h4.differentiableAt two_ne_zero).hasFDerivAt.clm_apply hY).fun_sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasFDerivAt_apply_apply hD2
      (0, 0, stdOrthonormalBasis ℝ _ i) (0, 0, A (stdOrthonormalBasis ℝ _ i)))).unique
        ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq (by
          filter_upwards [hU.mem_nhds hz] with w hw
          rw [← kolmogorovOp_eq_fderiv (h2 w hw), h1.eq_zero w hw]))
  have h6 := congrArg (fun L ↦ L a) h5
  rw [kolmogorovOp_eq_fderiv (h4.clm_apply contDiffAt_const), fderiv_fderiv_apply (h2 z hz),
    (h2 z hz).isSymmSndFDerivAt (by simp) _ a]
  simp only [fderiv_fderiv_fderiv_apply h3]
  simp [flowShift] at h6
  linarith

/-- The derivatives in directions without a velocity component are solutions. -/
theorem IsKolmogorov.fderiv_apply (h1 : IsKolmogorov A h U) (hU : IsOpen U) {a : Phase d}
    (ha : a.2.2 = 0) : IsKolmogorov A (fun w ↦ fderiv ℝ h w a) U where
  contDiffOn := (h1.contDiffOn.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  eq_zero z hz := by
    rw [h1.kolmogorovOp_fderiv_apply hU hz, ha, neg_eq_zero]
    exact map_zero _

/-- **The Galilean derivatives** `∂_{v_e} h + (t − t₀) ∂_{x_e} h` of a solution are solutions. -/
theorem IsKolmogorov.galileanDeriv (h1 : IsKolmogorov A h U) (hU : IsOpen U) (t₀ : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) :
    IsKolmogorov A (fun w ↦ fderiv ℝ h w (0, (w.1 - t₀) • e, e)) U where
  contDiffOn := (h1.contDiffOn.fderiv_of_isOpen hU (by simp)).clm_apply (by fun_prop)
  eq_zero z hz := by
    have hD (a : Phase d) : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ h w a) z :=
      ((h1.contDiffAt hU hz 3).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have ht : ContDiffAt ℝ 2 (fun w : Phase d ↦ w.1 - t₀) z := by fun_prop
    have h2 : (fun w ↦ fderiv ℝ h w (0, (w.1 - t₀) • e, e)) =
        fun w ↦ fderiv ℝ h w (0, 0, e) + 1 * ((w.1 - t₀) * fderiv ℝ h w (0, e, 0)) := by
      ext w
      rw [one_mul, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    have h3 : vFDeriv (fun w : Phase d ↦ w.1 - t₀) = 0 := funext fun w ↦ by simp [vFDeriv]
    have h4 : kolmogorovOp A (fun w : Phase d ↦ w.1 - t₀) z = 1 := by
      simp [kolmogorovOp, vFDeriv, hessianTrace, flowDeriv, freeFlow]
    rw [h2, kolmogorovOp_add_const_mul 1 (hD _) (ht.mul (hD _)), kolmogorovOp_mul ht (hD _),
      h1.kolmogorovOp_fderiv_apply hU hz, (h1.fderiv_apply hU rfl).eq_zero z hz, h3, h4]
    simp [gradForm]

/-- The differential of a Galilean derivative in directions without a time component. -/
theorem fderiv_galileanDeriv (hh : ContDiffAt ℝ 2 h z) (t₀ : ℝ) (b : EuclideanSpace ℝ (Fin d))
    {q : Phase d} (hq : q.1 = 0) :
    fderiv ℝ (fun w ↦ fderiv ℝ h w (0, (w.1 - t₀) • b, b)) z q =
      fderiv ℝ (fderiv ℝ h) z q (0, (z.1 - t₀) • b, b) := by
  have h1 : HasFDerivAt (fun w : Phase d ↦ ((0, (w.1 - t₀) • b, b) : Phase d))
      ((ContinuousLinearMap.fst ℝ ℝ _).smulRight ((0, b, 0) : Phase d)) z := by
    simpa [sub_eq_add_neg, add_smul] using ((ContinuousLinearMap.fst ℝ ℝ _).smulRight
      ((0, b, 0) : Phase d)).hasFDerivAt (x := z) |>.add_const (0, -t₀ • b, b)
  rw [(((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    h1).fderiv]
  simp [hq]

end EllipticRegularity.Kinetic

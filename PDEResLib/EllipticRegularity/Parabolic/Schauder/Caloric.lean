import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.EllipticRegularity.Parabolic.Schauder.MaximumPrinciple

/-!
# Smooth solutions of equations with constant coefficients

Smooth solutions of `∂ₜv = tr(A₀ D²v)` with a constant elliptic matrix `A₀`. Their derivatives in
space are again solutions, and the gradient is bounded in the interior by the maximum of `|v|` on a
backward cylinder. The proof of the gradient bound is the method of Bernstein: the maximum principle
is applied to `φ² (∂_e v)² + K v²` with a cutoff function `φ`, and the product rule for the operator
`∂ₜ − tr(A D²)` gives the differential inequality. No heat kernel is used.

## Main definitions

* `IsCaloric A₀ v U`: `v` is smooth on the open set `U` and solves the equation there.
* `gradForm A l l'`: the symmetric form `⟪A∇f, ∇g⟫ + ⟪A∇g, ∇f⟫` in terms of the differentials.
* `caloricOp A w`: the function `∂ₜw − tr(A D²w)`.

## Main results

* `hessianTrace_fderiv_mul`, `caloricOp_mul`: the product rules for `tr(A D²(f g))` and for the
  operator `∂ₜ − tr(A D²)`.
* `IsCaloric.spaceFDeriv_apply`: directional derivatives in space are solutions.
* `exists_abs_spaceFDeriv_le_of_isCaloric`: the **interior gradient bound**.

## References

* S. Bernstein, *Sur la généralisation du problème de Dirichlet*, Mathematische Annalen 62 (1906).
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
-/

open Set Filter Metric Module
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The product rule -/

/-- The symmetric form `⟪A∇f, ∇g⟫ + ⟪A∇g, ∇f⟫` in terms of the differentials `l = Df`, `l' = Dg`. -/
def gradForm (A : E →L[ℝ] E) (l l' : E →L[ℝ] ℝ) : ℝ :=
  l' (A (dualVector E l)) + l (A (dualVector E l'))

/-- The trace `∑_i l(e_i) l'(A e_i)`. -/
theorem sum_apply_mul_apply (A : E →L[ℝ] E) (l l' : E →L[ℝ] ℝ) :
    ∑ i, l (stdOrthonormalBasis ℝ E i) * l' (A (stdOrthonormalBasis ℝ E i)) =
      l' (A (dualVector E l)) :=
  (apply_dualVector_eq_sum (l'.comp A) l).symm

/-- The form is quadratic. -/
theorem gradForm_smul_add_smul (A : E →L[ℝ] E) (a b : ℝ) (l l' : E →L[ℝ] ℝ) :
    gradForm A (a • l + b • l') (a • l + b • l') =
      a ^ 2 * gradForm A l l + 2 * (a * b) * gradForm A l l' + b ^ 2 * gradForm A l' l' := by
  simp only [gradForm, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The lower bound of the form. -/
theorem le_gradForm {A : E →L[ℝ] E} {lam : ℝ} (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ)
    (l : E →L[ℝ] ℝ) : 2 * lam * ‖l‖ ^ 2 ≤ gradForm A l l := by
  have h1 := hA (dualVector E l)
  have h2 : inner ℝ (A (dualVector E l)) (dualVector E l) = l (A (dualVector E l)) := by
    rw [real_inner_comm, dualVector_apply, InnerProductSpace.toDual_symm_apply]
  have h3 : ‖dualVector E l‖ = ‖l‖ := LinearIsometryEquiv.norm_map _ _
  rw [h2, h3] at h1
  rw [gradForm]
  linarith

/-- The upper bound of the form. -/
theorem gradForm_le {A : E →L[ℝ] E} {Lam : ℝ} (hA : ‖A‖ ≤ Lam) (l : E →L[ℝ] ℝ) :
    gradForm A l l ≤ 2 * Lam * ‖l‖ ^ 2 := by
  have h3 : ‖dualVector E l‖ = ‖l‖ := LinearIsometryEquiv.norm_map _ _
  have h1 : l (A (dualVector E l)) ≤ ‖l‖ * (Lam * ‖l‖) := by
    refine (le_abs_self _).trans ((l.le_opNorm _).trans ?_)
    gcongr
    exact (A.le_of_opNorm_le hA _).trans_eq (by rw [h3])
  rw [gradForm]
  linarith

/-- **The product rule** `tr(A D²(f g)) = f tr(A D²g) + g tr(A D²f) + ⟪A∇f, ∇g⟫ + ⟪A∇g, ∇f⟫`. -/
theorem hessianTrace_fderiv_mul (A : E →L[ℝ] E) {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    hessianTrace A (fderiv ℝ (fderiv ℝ fun y ↦ f y * g y) x) =
      f x * hessianTrace A (fderiv ℝ (fderiv ℝ g) x) +
        g x * hessianTrace A (fderiv ℝ (fderiv ℝ f) x) +
          gradForm A (fderiv ℝ f x) (fderiv ℝ g x) := by
  have h1 : fderiv ℝ (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y h1 h2
    exact fderiv_fun_mul (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero)
  have df := (hf.differentiableAt two_ne_zero).hasFDerivAt
  have dg := (hg.differentiableAt two_ne_zero).hasFDerivAt
  have df2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dg2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : ∀ v w, fderiv ℝ (fderiv ℝ fun y ↦ f y * g y) x v w =
      f x * fderiv ℝ (fderiv ℝ g) x v w + fderiv ℝ f x v * fderiv ℝ g x w +
        (g x * fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ g x v * fderiv ℝ f x w) := fun v w ↦ by
    rw [h1.fderiv_eq, (HasFDerivAt.fun_add (df.fun_smul dg2) (dg.fun_smul df2)).fderiv]
    simp
  simp only [hessianTrace, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_apply_mul_apply, sum_apply_mul_apply, gradForm]
  ring

/-- The form is symmetric. -/
theorem gradForm_comm (A : E →L[ℝ] E) (l l' : E →L[ℝ] ℝ) : gradForm A l l' = gradForm A l' l :=
  add_comm _ _

/-- The trace `tr(A D²(f + K g))`. -/
theorem hessianTrace_fderiv_add_const_mul (A : E →L[ℝ] E) {f g : E → ℝ} {x : E} (K : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianTrace A (fderiv ℝ (fderiv ℝ fun y ↦ f y + K * g y) x) =
      hessianTrace A (fderiv ℝ (fderiv ℝ f) x) + K * hessianTrace A (fderiv ℝ (fderiv ℝ g) x) := by
  have h1 : fderiv ℝ (fun y ↦ f y + K * g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y + K • fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y h1 h2
    exact ((h1.differentiableAt two_ne_zero).hasFDerivAt.add
      ((h2.differentiableAt two_ne_zero).hasFDerivAt.const_mul K)).fderiv
  have df2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dg2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [h1.fderiv_eq, (df2.fun_add (dg2.fun_const_smul K)).fderiv, hessianTrace_add,
    hessianTrace_smul]

/-- The function `∂ₜw − tr(A D²w)`. -/
def caloricOp (A : E →L[ℝ] E) (w : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  timeDeriv w z - hessianTrace A (spaceFDeriv (spaceFDeriv w) z)

/-- **The product rule** `L(f g) = f L g + g L f − ⟪A∇f, ∇g⟫ − ⟪A∇g, ∇f⟫` for
`L = ∂ₜ − tr(A D²)`. -/
theorem caloricOp_mul (A : E →L[ℝ] E) {f g : ℝ × E → ℝ} {z : ℝ × E} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    caloricOp A (fun y ↦ f y * g y) z = f z * caloricOp A g z + g z * caloricOp A f z -
      gradForm A (spaceFDeriv f z) (spaceFDeriv g z) := by
  have h1 : timeDeriv (fun y ↦ f y * g y) z = timeDeriv f z * g z + f z * timeDeriv g z :=
    deriv_fun_mul ((contDiffAt_slice_time hf).differentiableAt two_ne_zero)
      ((contDiffAt_slice_time hg).differentiableAt two_ne_zero)
  have h2 : hessianTrace A (spaceFDeriv (spaceFDeriv fun y ↦ f y * g y) z) =
      f z * hessianTrace A (spaceFDeriv (spaceFDeriv g) z) +
        g z * hessianTrace A (spaceFDeriv (spaceFDeriv f) z) +
          gradForm A (spaceFDeriv f z) (spaceFDeriv g z) :=
    hessianTrace_fderiv_mul A (f := fun x ↦ f (z.1, x)) (g := fun x ↦ g (z.1, x))
      (contDiffAt_slice hf) (contDiffAt_slice hg)
  rw [caloricOp, h1, h2, caloricOp, caloricOp]
  ring

/-- The operator `∂ₜ − tr(A D²)` applied to `f + K g`. -/
theorem caloricOp_add_const_mul (A : E →L[ℝ] E) {f g : ℝ × E → ℝ} {z : ℝ × E} (K : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    caloricOp A (fun y ↦ f y + K * g y) z = caloricOp A f z + K * caloricOp A g z := by
  have h1 : timeDeriv (fun y ↦ f y + K * g y) z = timeDeriv f z + K * timeDeriv g z :=
    (((contDiffAt_slice_time hf).differentiableAt two_ne_zero).hasDerivAt.fun_add
      (((contDiffAt_slice_time hg).differentiableAt two_ne_zero).hasDerivAt.const_mul K)).deriv
  have h2 : hessianTrace A (spaceFDeriv (spaceFDeriv fun y ↦ f y + K * g y) z) =
      hessianTrace A (spaceFDeriv (spaceFDeriv f) z) +
        K * hessianTrace A (spaceFDeriv (spaceFDeriv g) z) :=
    hessianTrace_fderiv_add_const_mul A (f := fun x ↦ f (z.1, x)) (g := fun x ↦ g (z.1, x)) K
      (contDiffAt_slice hf) (contDiffAt_slice hg)
  rw [caloricOp, h1, h2, caloricOp, caloricOp]
  ring

/-! ### Solutions of the equation with constant coefficients -/

/-- **Smooth solutions** of `∂ₜv = tr(A₀ D²v)` on an open set `U` of the space-time. -/
structure IsCaloric (A₀ : E →L[ℝ] E) (v : ℝ × E → ℝ) (U : Set (ℝ × E)) : Prop where
  /-- The function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ v U
  /-- The equation. -/
  timeDeriv_eq : ∀ z ∈ U, timeDeriv v z = hessianTrace A₀ (spaceFDeriv (spaceFDeriv v) z)

variable {A₀ : E →L[ℝ] E} {v : ℝ × E → ℝ} {U V : Set (ℝ × E)}

/-- The derivative of a map with values in the bilinear maps, evaluated at two vectors. -/
theorem hasFDerivAt_apply_apply {X Y Z G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {W : X → Y →L[ℝ] Z →L[ℝ] G}
    {W' : X →L[ℝ] Y →L[ℝ] Z →L[ℝ] G} {x : X} (h : HasFDerivAt W W' x) (a : Y) (b : Z) :
    HasFDerivAt (fun y ↦ W y a b) ((ContinuousLinearMap.apply ℝ G b).comp
      ((ContinuousLinearMap.apply ℝ (Z →L[ℝ] G) a).comp W')) x :=
  (ContinuousLinearMap.apply ℝ G b).hasFDerivAt.comp x
    ((ContinuousLinearMap.apply ℝ (Z →L[ℝ] G) a).hasFDerivAt.comp x h)

/-- Solutions are of class `C^n` at the points of the open set, for every `n`. -/
theorem IsCaloric.contDiffAt (h : IsCaloric A₀ v U) (hU : IsOpen U) {z : ℝ × E} (hz : z ∈ U)
    (n : ℕ∞) : ContDiffAt ℝ n v z :=
  (h.contDiffOn.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)

/-- Directional derivatives commute. -/
theorem fderiv_fderiv_apply_comm {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {x : X} (hf : ContDiffAt ℝ 2 f x)
    (a b : X) : fderiv ℝ (fun y ↦ fderiv ℝ f y a) x b = fderiv ℝ (fun y ↦ fderiv ℝ f y b) x a := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa [fderiv_clm_apply h (differentiableAt_const _)] using
    (hf.isSymmSndFDerivAt (by simp)) b a

/-- The third differential is symmetric in the first and in the last argument. -/
theorem fderiv_three_rotate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : X → ℝ}
    {z : X} (hv : ContDiffAt ℝ 3 v z) (a b c : X) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z c a b = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a b c := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ v) z := hv.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) z :=
    (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z c a = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a c :=
    (h1.isSymmSndFDerivAt (by simp)) c a
  have h4 : (fun w ↦ fderiv ℝ (fderiv ℝ v) w c b) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fderiv ℝ v) w b c := by
    filter_upwards [hv.eventually (by simp)] with w hw
    exact ((hw.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)) c b
  have h5 : ∀ b c : X, fderiv ℝ (fun w ↦ fderiv ℝ (fderiv ℝ v) w c b) z a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a c b := fun b c ↦ by
    rw [(hasFDerivAt_apply_apply h2.hasFDerivAt c b).fderiv]
    rfl
  rw [h3, ← h5 b c, h4.fderiv_eq, h5 c b]

/-- **The directional derivatives in space** of a solution are solutions. -/
theorem IsCaloric.spaceFDeriv_apply (h : IsCaloric A₀ v U) (hU : IsOpen U) (e : E) :
    IsCaloric A₀ (fun z ↦ spaceFDeriv v z e) U := by
  have hD : ∀ a, ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ v w a) z := fun a z hz ↦
    ((h.contDiffAt hU hz ⊤).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hp : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z ↦ spaceFDeriv v z e) z := fun z hz ↦
    (contDiffAt_spaceFDeriv (h.contDiffAt hU hz ⊤) (by simp)).clm_apply contDiffAt_const
  refine ⟨fun z hz ↦ (hp z hz).contDiffWithinAt, fun z hz ↦ ?_⟩
  have h2 : ∀ w ∈ U, ContDiffAt ℝ 2 v w := fun w hw ↦ h.contDiffAt hU hw 2
  have hpD : (fun z ↦ spaceFDeriv v z e) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ v w (0, e) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [spaceFDeriv_eq_fderiv ((h2 w hw).differentiableAt two_ne_zero)]
    rfl
  -- the equation in terms of derivatives in space-time
  set ε := stdOrthonormalBasis ℝ E
  have h3 : (fun w ↦ fderiv ℝ v w (1, 0)) =ᶠ[𝓝 z]
      fun w ↦ ∑ i, fderiv ℝ (fun w ↦ fderiv ℝ v w (0, A₀ (ε i))) w (0, ε i) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [← timeDeriv_eq_fderiv ((h2 w hw).differentiableAt two_ne_zero), h.timeDeriv_eq w hw]
    exact Finset.sum_congr rfl fun i _ ↦ spaceFDeriv_spaceFDeriv_eq_fderiv (h2 w hw) _ _
  have hD2 : ∀ a, ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ v w a) z := fun a ↦
    (hD a z hz).of_le (WithTop.coe_le_coe.2 le_top)
  have h4 : ∀ a b : ℝ × E, DifferentiableAt ℝ (fun w ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w a) w b) z :=
    fun a b ↦ (((hD2 a).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have h5 : ∀ a, (fun w ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w a) w (0, e)) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ (fun z ↦ spaceFDeriv v z e) w a := fun a ↦ by
    filter_upwards [hU.mem_nhds hz, hpD.fderiv (𝕜 := ℝ)] with w hw h6
    rw [fderiv_fderiv_apply_comm (h2 w hw), h6]
  have hp2 : ContDiffAt ℝ 2 (fun z ↦ spaceFDeriv v z e) z :=
    (hp z hz).of_le (WithTop.coe_le_coe.2 le_top)
  refine (timeDeriv_eq_fderiv (hp2.differentiableAt two_ne_zero)).trans
    ((h5 (1, 0)).self_of_nhds.symm.trans ?_)
  beta_reduce
  rw [h3.fderiv_eq, fderiv_fun_sum fun i _ ↦ h4 _ _, sum_apply, hessianTrace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spaceFDeriv_spaceFDeriv_eq_fderiv hp2, fderiv_fderiv_apply_comm (hD2 _), (h5 _).fderiv_eq]

/-! ### The interior gradient bound -/

/-- **Bernstein's computation** for `L = ∂ₜ − tr(A D²)` with a nonnegative matrix `A`: if `L p = 0`
and `L v = 0`, then `L(φ² p² + K v²) ≤ 0` at the points where
`p² (2 φ Lφ + 6 ⟪A∇φ, ∇φ⟫) ≤ 2 K ⟪A∇v, ∇v⟫`. -/
theorem caloricOp_bernstein_nonpos {A : E →L[ℝ] E} (hA : ∀ ξ, 0 ≤ inner ℝ (A ξ) ξ)
    {φ p v : ℝ × E → ℝ} {y : ℝ × E} {K : ℝ} (hφ : ContDiffAt ℝ 2 φ y) (hp : ContDiffAt ℝ 2 p y)
    (hv : ContDiffAt ℝ 2 v y) (hp0 : caloricOp A p y = 0) (hv0 : caloricOp A v y = 0)
    (h : p y ^ 2 * (2 * (φ y * caloricOp A φ y) +
      3 * gradForm A (spaceFDeriv φ y) (spaceFDeriv φ y)) ≤
        K * gradForm A (spaceFDeriv v y) (spaceFDeriv v y)) :
    caloricOp A (fun y ↦ φ y * p y * (φ y * p y) + K * (v y * v y)) y ≤ 0 := by
  have hD : spaceFDeriv (fun y ↦ φ y * p y) y = φ y • spaceFDeriv p y + p y • spaceFDeriv φ y :=
    fderiv_fun_mul ((contDiffAt_slice hφ).differentiableAt two_ne_zero)
      ((contDiffAt_slice hp).differentiableAt two_ne_zero)
  have h0 := le_gradForm (lam := 0) (fun ξ ↦ by simpa using hA ξ)
    (φ y • spaceFDeriv p y + (2 * p y) • spaceFDeriv φ y)
  rw [gradForm_smul_add_smul] at h0
  rw [caloricOp_add_const_mul A K ((hφ.mul hp).mul (hφ.mul hp)) (hv.mul hv),
    caloricOp_mul A (hφ.mul hp) (hφ.mul hp), caloricOp_mul A hφ hp, caloricOp_mul A hv hv, hD,
    gradForm_smul_add_smul, hp0, hv0, gradForm_comm A (spaceFDeriv φ y) (spaceFDeriv p y)]
  linarith

/-- The cutoff function `(t − t₀ + ρ²) (ρ² − |x − x₀|²) / ρ⁴` in the variables `x`. -/
private def cutoffPoly (z : ℝ × E) (ρ : ℝ) (t : ℝ) : E → ℝ :=
  quadPoly z.2 ((t - z.1 + ρ ^ 2) / ρ ^ 2) 0
    ((-2 * ((t - z.1 + ρ ^ 2) / ρ ^ 2) / ρ ^ 2) • innerSL ℝ)

omit [FiniteDimensional ℝ E] in
/-- The value of the cutoff function. -/
private theorem cutoffPoly_apply (z : ℝ × E) (ρ t : ℝ) (x : E) :
    cutoffPoly z ρ t x = (t - z.1 + ρ ^ 2) / ρ ^ 2 * (1 - ‖x - z.2‖ ^ 2 / ρ ^ 2) := by
  have h1 : innerSL ℝ (x - z.2) (x - z.2) = ‖x - z.2‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [cutoffPoly, quadPoly, zero_apply, add_zero, smul_apply, h1, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- The cutoff function has derivatives of all orders in space-time. -/
private theorem contDiff_cutoffPoly (z : ℝ × E) (ρ : ℝ) :
    ContDiff ℝ 2 fun y : ℝ × E ↦ cutoffPoly z ρ y.1 y.2 := by
  simp only [cutoffPoly_apply]
  exact (((contDiff_fst.sub contDiff_const).add contDiff_const).div_const _).mul
    (contDiff_const.sub (((contDiff_snd.sub contDiff_const).norm_sq ℝ).div_const _))

/-- The properties of the cutoff function on the cylinder. -/
private theorem cutoffPoly_bounds {A : E →L[ℝ] E} {Lam : ℝ} (hA : ‖A‖ ≤ Lam) {z y : ℝ × E} {ρ : ℝ}
    (hρ : 0 < ρ) (hy : y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ) :
    cutoffPoly z ρ y.1 y.2 ∈ Icc 0 1 ∧
      caloricOp A (fun y ↦ cutoffPoly z ρ y.1 y.2) y ≤ (1 + 2 * (finrank ℝ E * Lam)) / ρ ^ 2 ∧
      gradForm A (spaceFDeriv (fun y ↦ cutoffPoly z ρ y.1 y.2) y)
        (spaceFDeriv (fun y ↦ cutoffPoly z ρ y.1 y.2) y) ≤ 8 * Lam / ρ ^ 2 := by
  have hLam : 0 ≤ Lam := (norm_nonneg A).trans hA
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hτ0 : 0 ≤ (y.1 - z.1 + ρ ^ 2) / ρ ^ 2 := div_nonneg (by linarith [hy.1.1]) hρ2.le
  have hτ1 : (y.1 - z.1 + ρ ^ 2) / ρ ^ 2 ≤ 1 := (div_le_one hρ2).2 (by linarith [hy.1.2])
  have hyρ : ‖y.2 - z.2‖ ≤ ρ := mem_closedBall_iff_norm.1 hy.2
  have hq0 := div_nonneg (sq_nonneg ‖y.2 - z.2‖) hρ2.le
  have hq1 : ‖y.2 - z.2‖ ^ 2 / ρ ^ 2 ≤ 1 := (div_le_one hρ2).2 (by gcongr)
  set c := -2 * ((y.1 - z.1 + ρ ^ 2) / ρ ^ 2) / ρ ^ 2 with hc
  have hc2 : |c| ≤ 2 / ρ ^ 2 := by
    rw [hc, abs_div, abs_of_pos hρ2]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsymm : ∀ v w : E, (c • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v w =
      (c • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) w v := fun v w ↦
    congrArg (c * ·) (real_inner_comm w v)
  refine ⟨?_, ?_, ?_⟩
  · rw [cutoffPoly_apply]
    exact ⟨mul_nonneg hτ0 (by linarith),
      (mul_le_of_le_one_left (by linarith) hτ1).trans (by linarith)⟩
  · have h1 : timeDeriv (fun y ↦ cutoffPoly z ρ y.1 y.2) y =
        1 / ρ ^ 2 * (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2) := by
      simp only [cutoffPoly_apply]
      exact (((((hasDerivAt_id' y.1).sub_const z.1).add_const (ρ ^ 2)).div_const (ρ ^ 2)).mul_const
        (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2)).deriv
    have h2 : hessianTrace A (spaceFDeriv (spaceFDeriv fun y ↦ cutoffPoly z ρ y.1 y.2) y) =
        c * hessianTrace A (innerSL ℝ) := by
      rw [← hessianTrace_smul]
      exact congrArg (hessianTrace A) (fderiv_fderiv_quadPoly hsymm _)
    have h3 : |hessianTrace A (innerSL ℝ)| ≤ finrank ℝ E * (Lam * 1) := by
      refine (abs_hessianTrace_le _ _).trans ?_
      gcongr
      exact norm_innerSL_le ℝ
    have h4 : |c * hessianTrace A (innerSL ℝ)| ≤ 2 / ρ ^ 2 * (finrank ℝ E * (Lam * 1)) := by
      rw [abs_mul]
      gcongr
    have h5 : 1 / ρ ^ 2 * (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2) ≤ 1 / ρ ^ 2 :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    rw [caloricOp, h1, h2, add_div]
    linarith [neg_abs_le (c * hessianTrace A (innerSL ℝ)),
      (by ring : 2 / ρ ^ 2 * (finrank ℝ E * (Lam * 1)) = 2 * (finrank ℝ E * Lam) / ρ ^ 2)]
  · have h1 : ‖spaceFDeriv (fun y ↦ cutoffPoly z ρ y.1 y.2) y‖ ≤ 2 / ρ := by
      have h2 : spaceFDeriv (fun y ↦ cutoffPoly z ρ y.1 y.2) y = c • innerSL ℝ (y.2 - z.2) :=
        (hasFDerivAt_quadPoly hsymm _).fderiv.trans (zero_add _)
      rw [h2, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
      calc _ ≤ 2 / ρ ^ 2 * ρ := by gcongr
        _ = _ := by field_simp
    refine (gradForm_le hA _).trans ?_
    calc _ ≤ 2 * Lam * (2 / ρ) ^ 2 := by gcongr
      _ = _ := by ring

/-- **Bernstein's inequality with the cutoff function** `φ`: for a solution `v` and its derivative
`p = ∂_e v`, the function `φ² p² + K v²` with `K = K₀ |e|²/ρ²` satisfies `L(φ² p² + K v²) ≤ 0` on
the cylinder. -/
private theorem caloricOp_cutoffPoly_nonpos {lam Lam ρ : ℝ} (hlam : 0 < lam) {A₀ : E →L[ℝ] E}
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (hup : ‖A₀‖ ≤ Lam) {v : ℝ × E → ℝ}
    (hU : IsOpen U) (hv : IsCaloric A₀ v U) (hρ : 0 < ρ) (e : E) {y z : ℝ × E} (hyU : y ∈ U)
    (hy : y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ) :
    caloricOp A₀ (fun y ↦ cutoffPoly z ρ y.1 y.2 * spaceFDeriv v y e *
      (cutoffPoly z ρ y.1 y.2 * spaceFDeriv v y e) +
        (1 + 2 * (finrank ℝ E * Lam) + 12 * Lam) / lam / ρ ^ 2 * ‖e‖ ^ 2 * (v y * v y)) y ≤ 0 := by
  have hLam : 0 ≤ Lam := (norm_nonneg A₀).trans hup
  have hpc := hv.spaceFDeriv_apply hU e
  obtain ⟨hφ01, hφL, hφG⟩ := cutoffPoly_bounds hup hρ hy
  refine caloricOp_bernstein_nonpos (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ))
    (contDiff_cutoffPoly z ρ).contDiffAt (hpc.contDiffAt hU hyU 2) (hv.contDiffAt hU hyU 2)
    (sub_eq_zero.2 (hpc.timeDeriv_eq y hyU)) (sub_eq_zero.2 (hv.timeDeriv_eq y hyU)) ?_
  have h1 : spaceFDeriv v y e ^ 2 ≤ (‖spaceFDeriv v y‖ * ‖e‖) ^ 2 :=
    sq_le_sq.2 (((spaceFDeriv v y).le_opNorm e).trans (le_abs_self _))
  have h2 := (mul_le_mul_of_nonneg_left hφL hφ01.1).trans
    (mul_le_of_le_one_left (by positivity) hφ01.2)
  calc _ ≤ spaceFDeriv v y e ^ 2 *
        (2 * ((1 + 2 * (finrank ℝ E * Lam)) / ρ ^ 2) + 3 * (8 * Lam / ρ ^ 2)) := by gcongr
    _ ≤ (‖spaceFDeriv v y‖ * ‖e‖) ^ 2 *
        (2 * ((1 + 2 * (finrank ℝ E * Lam)) / ρ ^ 2) + 3 * (8 * Lam / ρ ^ 2)) := by gcongr
    _ = (1 + 2 * (finrank ℝ E * Lam) + 12 * Lam) / lam / ρ ^ 2 * ‖e‖ ^ 2 *
          (2 * lam * ‖spaceFDeriv v y‖ ^ 2) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_gradForm hlow _) (by positivity)

/-- **The interior gradient bound.** A solution `v` with `|v| ≤ N` on the closed backward cylinder
`[t₀ − ρ², t₀] × B̄_ρ(x₀)` satisfies `|∇v(t₀, x₀)| ≤ C N/ρ`. The constant depends only on the
dimension and on the ellipticity constants. -/
theorem exists_abs_spaceFDeriv_le_of_isCaloric {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (ρ N : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < ρ → Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ ⊆ U →
      (∀ y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ, |v y| ≤ N) →
      ∀ e, |spaceFDeriv v z e| ≤ C * N / ρ * ‖e‖ := by
  set K₀ := (1 + 2 * (finrank ℝ E * Lam) + 12 * Lam) / lam with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨√K₀, Real.sqrt_pos.2 hK₀0, fun A₀ hlow hup U v z ρ N hU hv hρ hsub hN e ↦ ?_⟩
  have hzc : z ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ :=
    ⟨⟨by linarith [sq_nonneg ρ], le_rfl⟩, mem_closedBall_self hρ.le⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z hzc)
  set K := K₀ / ρ ^ 2 * ‖e‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set W : ℝ × E → ℝ := fun y ↦ cutoffPoly z ρ y.1 y.2 * spaceFDeriv v y e *
    (cutoffPoly z ρ y.1 y.2 * spaceFDeriv v y e) + K * (v y * v y) with hW
  have hWs : ∀ y ∈ U, ContDiffAt ℝ 2 W y := fun y hy ↦ by
    have h1 := (contDiff_cutoffPoly z ρ).contDiffAt.mul
      ((hv.spaceFDeriv_apply hU e).contDiffAt hU hy 2)
    exact (h1.mul h1).add
      (contDiffAt_const.mul ((hv.contDiffAt hU hy 2).mul (hv.contDiffAt hU hy 2)))
  have hcyl : Ioc (z.1 - ρ ^ 2) z.1 ×ˢ ball z.2 ρ ⊆ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ :=
    prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hcl : closure (ball z.2 ρ) = closedBall z.2 ρ := closure_ball _ hρ.ne'
  have hbd : ∀ y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ, cutoffPoly z ρ y.1 y.2 = 0 →
      W y ≤ K * N ^ 2 := fun y hy h ↦ by
    simp only [hW, h, zero_mul, zero_add]
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hN y hy)).1 (abs_le.1 (hN y hy)).2) hK0
  have key := le_of_timeDeriv_le (w := W) (A := fun _ ↦ A₀) (b := 0) (T₀ := z.1 - ρ ^ 2) (T₁ := z.1)
    (M := K * N ^ 2) (isOpen_ball (x := z.2) (ε := ρ)) isBounded_ball
    (fun y hy ↦ (hWs y (hsub (by rwa [hcl] at hy))).continuousAt.continuousWithinAt)
    (fun _ _ ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ))
    (fun y hy ↦ (contDiffAt_slice_time (hWs y (hsub (hcyl hy)))).differentiableAt two_ne_zero)
    (fun y hy ↦ contDiffAt_slice (hWs y (hsub (hcyl hy)))) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    (fun t ht x hx ↦ ?_) z (by rw [hcl]; exact hzc)
  · have h1 : cutoffPoly z ρ z.1 z.2 = 1 := by simp [cutoffPoly_apply, hρ.ne']
    simp only [hW, h1, one_mul] at key
    refine (Real.abs_le_sqrt (y := K * N ^ 2)
      (by nlinarith [mul_nonneg hK0 (mul_self_nonneg (v z))])).trans_eq ?_
    rw [show K * N ^ 2 = K₀ * (N / ρ * ‖e‖) ^ 2 by rw [hK]; ring, Real.sqrt_mul hK₀0.le,
      Real.sqrt_sq (by positivity)]
    ring
  · rw [Pi.zero_apply, map_zero, add_zero]
    exact sub_nonpos.1 (caloricOp_cutoffPoly_nonpos hlam hlow hup hU hv hρ e (hsub (hcyl hy))
      (hcyl hy))
  · refine hbd _ ⟨⟨le_rfl, by linarith [sq_nonneg ρ]⟩, by rwa [← hcl]⟩ ?_
    simp [cutoffPoly_apply]
  · have h1 : x ∈ sphere z.2 ρ := by rwa [frontier_ball _ hρ.ne'] at hx
    refine hbd _ ⟨ht, sphere_subset_closedBall h1⟩ ?_
    rw [cutoffPoly_apply, mem_sphere_iff_norm.1 h1, div_self (by positivity), sub_self, mul_zero]

end EllipticRegularity.Parabolic

import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.EllipticRegularity.Parabolic.Schauder.MaximumPrinciple

/-!
# Smooth solutions of equations with constant coefficients

Smooth solutions of `∂ₜv = tr(A₀ D²v)` with a constant elliptic matrix `A₀`. Their derivatives in
space are again solutions, and the gradient is bounded in the interior by the maximum of `|v|` on a
backward cylinder. The proof of the gradient bound is the method of Bernstein: the maximum principle
is applied to `φ² (∂_e v)² + K v²` with a cutoff function `φ`. No heat kernel is used.

## Main definitions

* `IsCaloric A₀ v U`: `v` is smooth on the open set `U` and solves the equation there.
* `gradForm A l l'`: the symmetric form `⟪A∇f, ∇g⟫ + ⟪A∇g, ∇f⟫` in terms of the differentials.

## Main results

* `hessianTrace_fderiv_mul`: the product rule for `tr(A D²(f g))`.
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
      l' (A (dualVector E l)) := by
  set e := stdOrthonormalBasis ℝ E
  have h1 : dualVector E l = ∑ i, l (e i) • e i := by
    conv_lhs => rw [← e.sum_repr' (dualVector E l)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualVector_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [h1]
  simp [map_sum]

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

omit [FiniteDimensional ℝ E] in
/-- The third differential is symmetric in the first and in the last argument. -/
theorem fderiv_three_rotate {z : ℝ × E} (hv : ContDiffAt ℝ 3 v z) (a b c : ℝ × E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z c a b = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a b c := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ v) z := hv.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) z :=
    (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z c a = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a c :=
    (h1.isSymmSndFDerivAt (by simp)) c a
  have h4 : (fun w ↦ fderiv ℝ (fderiv ℝ v) w c b) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fderiv ℝ v) w b c := by
    filter_upwards [hv.eventually (by simp)] with w hw
    exact ((hw.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)) c b
  have h5 : ∀ b c : ℝ × E, fderiv ℝ (fun w ↦ fderiv ℝ (fderiv ℝ v) w c b) z a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a c b := fun b c ↦ by
    rw [(hasFDerivAt_apply_apply h2.hasFDerivAt c b).fderiv]
    rfl
  rw [h3, ← h5 b c, h4.fderiv_eq, h5 c b]

/-- **The directional derivatives in space** of a solution are solutions. -/
theorem IsCaloric.spaceFDeriv_apply (h : IsCaloric A₀ v U) (hU : IsOpen U) (e : E) :
    IsCaloric A₀ (fun z ↦ spaceFDeriv v z e) U := by
  have hs : ∀ z ∈ U, ContDiffAt ℝ ∞ v z := fun z hz ↦ h.contDiffOn.contDiffAt (hU.mem_nhds hz)
  have hs3 : ∀ z ∈ U, ContDiffAt ℝ 3 v z := fun z hz ↦
    (hs z hz).of_le (WithTop.coe_le_coe.2 le_top)
  have hp : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z ↦ spaceFDeriv v z e) z := fun z hz ↦
    (contDiffAt_spaceFDeriv (hs z hz) (by simp)).clm_apply contDiffAt_const
  refine ⟨fun z hz ↦ (hp z hz).contDiffWithinAt, fun z hz ↦ ?_⟩
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ v) z := (hs3 z hz).fderiv_right (by norm_num)
  have h2 : ∀ w ∈ U, DifferentiableAt ℝ (fderiv ℝ v) w := fun w hw ↦
    ((hs3 w hw).fderiv_right (m := 2) (by norm_num)).differentiableAt two_ne_zero
  have h3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) z :=
    (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- the derivatives of the directional derivative
  have hpe : ∀ w ∈ U, (fun z ↦ spaceFDeriv v z e) =ᶠ[𝓝 w] fun z ↦ fderiv ℝ v z (0, e) :=
    fun w hw ↦ by
      filter_upwards [hU.mem_nhds hw] with y hy
      rw [spaceFDeriv_eq_fderiv ((hs3 y hy).differentiableAt (by norm_num))]
      rfl
  have hp1 : ∀ w ∈ U, ∀ a, fderiv ℝ (fun z ↦ spaceFDeriv v z e) w a =
      fderiv ℝ (fderiv ℝ v) w a (0, e) := fun w hw a ↦ by
    rw [(hpe w hw).fderiv_eq, ((h2 w hw).hasFDerivAt.clm_apply (hasFDerivAt_const _ w)).fderiv]
    simp
  have hp2 : ∀ a b, fderiv ℝ (fderiv ℝ fun z ↦ spaceFDeriv v z e) z a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z a b (0, e) := fun a b ↦ by
    have h4 : DifferentiableAt ℝ (fderiv ℝ fun z ↦ spaceFDeriv v z e) z :=
      ((hp z hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h5 : (fun w ↦ fderiv ℝ (fun z ↦ spaceFDeriv v z e) w b) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℝ (fderiv ℝ v) w b (0, e) := by
      filter_upwards [hU.mem_nhds hz] with y hy using hp1 y hy b
    have h6 := h5.fderiv_eq (𝕜 := ℝ)
    rw [(h4.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv,
      (hasFDerivAt_apply_apply h3.hasFDerivAt b (0, e)).fderiv] at h6
    simpa using congrArg (fun L : ℝ × E →L[ℝ] ℝ ↦ L a) h6
  -- the differentiated equation
  set ε := stdOrthonormalBasis ℝ E with hε
  have h4 : (fun w ↦ fderiv ℝ v w (1, 0)) =ᶠ[𝓝 z]
      fun w ↦ ∑ i, fderiv ℝ (fderiv ℝ v) w (0, ε i) (0, A₀ (ε i)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have h5 := h.timeDeriv_eq w hw
    rw [timeDeriv_eq_fderiv ((hs3 w hw).differentiableAt (by norm_num))] at h5
    rw [h5, hessianTrace]
    exact Finset.sum_congr rfl fun i _ ↦
      spaceFDeriv_spaceFDeriv_apply ((hs3 w hw).of_le (by norm_num)) _ _
  have h5 := congrArg (fun L : ℝ × E →L[ℝ] ℝ ↦ L (0, e)) h4.fderiv_eq
  have h6 := fun i ↦ hasFDerivAt_apply_apply h3.hasFDerivAt ((0 : ℝ), ε i) ((0 : ℝ), A₀ (ε i))
  rw [((h2 z hz).hasFDerivAt.clm_apply (hasFDerivAt_const _ z)).fderiv,
    (HasFDerivAt.fun_sum fun i _ ↦ h6 i).fderiv] at h5
  simp only [sum_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h5
  have hsym : fderiv ℝ (fderiv ℝ v) z (0, e) (1, 0) = fderiv ℝ (fderiv ℝ v) z (1, 0) (0, e) :=
    (((hs3 z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)) _ _
  rw [timeDeriv_eq_fderiv ((hp z hz).differentiableAt (by simp)), hp1 z hz, ← hsym, h5,
    hessianTrace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spaceFDeriv_spaceFDeriv_apply ((hp z hz).of_le (WithTop.coe_le_coe.2 le_top)), hp2,
    fderiv_three_rotate (hs3 z hz)]

/-! ### The interior gradient bound -/

/-- The algebra of Bernstein's method: `p`, `φ` and `α`, `β`, `γ` stand for the derivative, the
cutoff and the quadratic form of their gradients, `s` and `T` for `∂ₜφ` and `tr(A D²φ)`. -/
private theorem bernstein_algebra {p φ s T α β γ δ K m : ℝ}
    (h0 : 0 ≤ 4 * p ^ 2 * α + 4 * (p * φ) * β + φ ^ 2 * γ) (hδ : m * p ^ 2 ≤ δ) (hK : 0 ≤ K)
    (h1 : 2 * (φ * (s - T)) + 3 * α ≤ K * m) :
    2 * (φ * p) * (s * p) - 2 * (φ * p) * (p * T + β) -
      (p ^ 2 * α + 2 * (p * φ) * β + φ ^ 2 * γ) - K * δ ≤ 0 := by
  have h2 : p ^ 2 * (2 * (φ * (s - T)) + 3 * α) ≤ p ^ 2 * (K * m) := by gcongr
  have h3 : K * (m * p ^ 2) ≤ K * δ := by gcongr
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

/-- The properties of the cutoff function on the cylinder. -/
private theorem cutoffPoly_bounds {A : E →L[ℝ] E} {Lam : ℝ} (hA : ‖A‖ ≤ Lam) {z : ℝ × E} {ρ t : ℝ}
    {x : E} (hρ : 0 < ρ) (ht : t ∈ Icc (z.1 - ρ ^ 2) z.1) (hx : x ∈ closedBall z.2 ρ) :
    cutoffPoly z ρ t x ∈ Icc 0 1 ∧ (1 - ‖x - z.2‖ ^ 2 / ρ ^ 2) / ρ ^ 2 ≤ 1 / ρ ^ 2 ∧
      |hessianTrace A (fderiv ℝ (fderiv ℝ (cutoffPoly z ρ t)) x)| ≤
        2 * (finrank ℝ E * Lam) / ρ ^ 2 ∧
      gradForm A (fderiv ℝ (cutoffPoly z ρ t) x) (fderiv ℝ (cutoffPoly z ρ t) x) ≤
        8 * Lam / ρ ^ 2 := by
  have hLam : 0 ≤ Lam := (norm_nonneg A).trans hA
  set τ := (t - z.1 + ρ ^ 2) / ρ ^ 2 with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith [ht.1]) (by positivity)
  have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).2 (by linarith [ht.2])
  have hxρ : ‖x - z.2‖ ≤ ρ := mem_closedBall_iff_norm.1 hx
  have hq0 : 0 ≤ ‖x - z.2‖ ^ 2 / ρ ^ 2 := by positivity
  have hq1 : ‖x - z.2‖ ^ 2 / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
  have hI : ∀ v w : E, innerSL ℝ v w = inner ℝ v w := fun _ _ ↦ rfl
  have hsymm : ∀ v w : E, ((-2 * τ / ρ ^ 2) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v w =
      ((-2 * τ / ρ ^ 2) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) w v := fun v w ↦ by
    simp only [smul_apply, hI, real_inner_comm]
  have hc : |(-2 * τ / ρ ^ 2)| ≤ 2 / ρ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hτ0, abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 2)]
    gcongr
    norm_num
    linarith
  refine ⟨?_, by gcongr; linarith, ?_, ?_⟩
  · rw [cutoffPoly_apply]
    exact ⟨mul_nonneg hτ0 (by linarith), 
      (mul_le_of_le_one_left (by linarith) hτ1).trans (by linarith)⟩
  · rw [cutoffPoly, fderiv_fderiv_quadPoly hsymm, hessianTrace_smul, abs_mul]
    have h1 : |hessianTrace A (innerSL ℝ)| ≤ finrank ℝ E * (Lam * 1) := by
      refine (abs_hessianTrace_le _ _).trans ?_
      gcongr
      exact norm_innerSL_le ℝ
    calc _ ≤ 2 / ρ ^ 2 * (finrank ℝ E * (Lam * 1)) := by gcongr
      _ = _ := by ring
  · have h1 : fderiv ℝ (cutoffPoly z ρ t) x = (-2 * τ / ρ ^ 2) • innerSL ℝ (x - z.2) := by
      have h2 : cutoffPoly z ρ t = fun x ↦ τ + (-τ / ρ ^ 2) * ‖x - z.2‖ ^ 2 := by
        ext x
        rw [cutoffPoly_apply]
        ring
      have h3 : HasFDerivAt (fun x : E ↦ ‖x - z.2‖ ^ 2) (2 • innerSL ℝ (x - z.2)) x := by
        simpa using ((hasFDerivAt_id x).sub_const z.2).norm_sq
      rw [h2, ((h3.const_mul (-τ / ρ ^ 2)).const_add τ).fderiv]
      ext v
      simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      ring
    refine (gradForm_le hA _).trans ?_
    have h2 : ‖fderiv ℝ (cutoffPoly z ρ t) x‖ ≤ 2 / ρ := by
      rw [h1, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
      calc _ ≤ 2 / ρ ^ 2 * ρ := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 2 * Lam * (2 / ρ) ^ 2 := by gcongr
      _ = _ := by ring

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
  -- unit vectors suffice
  suffices h : ∀ e : E, ‖e‖ = 1 → |spaceFDeriv v z e| ≤ √K₀ * N / ρ by
    rcases eq_or_ne e 0 with rfl | he
    · simp
    · have h1 := h (‖e‖⁻¹ • e) (norm_smul_inv_norm he)
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀
        (by positivity)] at h1
      linarith
  intro e he
  set K := K₀ / ρ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set p : ℝ × E → ℝ := fun y ↦ spaceFDeriv v y e with hp
  have hpc : IsCaloric A₀ p U := hv.spaceFDeriv_apply hU e
  have hs : ∀ y ∈ U, ContDiffAt ℝ 2 v y := fun y hy ↦
    (hv.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hps : ∀ y ∈ U, ContDiffAt ℝ 2 p y := fun y hy ↦
    (hpc.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  set φ : ℝ × E → ℝ := fun y ↦ cutoffPoly z ρ y.1 y.2 with hφ
  have hφe : ∀ y, φ y = (y.1 - z.1 + ρ ^ 2) / ρ ^ 2 * (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2) := fun y ↦
    cutoffPoly_apply z ρ y.1 y.2
  have hφs : ContDiff ℝ 2 φ := by
    rw [funext hφe]
    exact (((contDiff_fst.sub contDiff_const).add contDiff_const).div_const _).mul
      (contDiff_const.sub (((contDiff_snd.sub contDiff_const).norm_sq ℝ).div_const _))
  set W : ℝ × E → ℝ := fun y ↦ φ y * p y * (φ y * p y) + K * (v y * v y) with hW
  have hWs : ∀ y ∈ U, ContDiffAt ℝ 2 W y := fun y hy ↦
    ((hφs.contDiffAt.mul (hps y hy)).mul (hφs.contDiffAt.mul (hps y hy))).add
      (contDiffAt_const.mul ((hs y hy).mul (hs y hy)))
  have hcyl : Ioc (z.1 - ρ ^ 2) z.1 ×ˢ ball z.2 ρ ⊆ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ :=
    prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hcl : closure (ball z.2 ρ) = closedBall z.2 ρ := closure_ball _ hρ.ne'
  have hvv : ∀ y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ, K * (v y * v y) ≤ K * N ^ 2 :=
    fun y hy ↦ by
      have h1 := abs_le.1 (hN y hy)
      gcongr
      nlinarith
  have hbd : ∀ y ∈ Icc (z.1 - ρ ^ 2) z.1 ×ˢ closedBall z.2 ρ, φ y = 0 → W y ≤ K * N ^ 2 :=
    fun y hy h ↦ by
      simp only [hW, h, zero_mul, zero_add]
      exact hvv y hy
  have key := le_of_timeDeriv_le (w := W) (A := fun _ ↦ A₀) (b := 0) (T₀ := z.1 - ρ ^ 2) (T₁ := z.1)
    (M := K * N ^ 2) (isOpen_ball (x := z.2) (ε := ρ)) isBounded_ball
    (fun y hy ↦ (hWs y (hsub (by rwa [hcl] at hy))).continuousAt.continuousWithinAt)
    (fun _ _ ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ))
    (fun y hy ↦ (contDiffAt_slice_time (hWs y (hsub (hcyl hy)))).differentiableAt two_ne_zero)
    (fun y hy ↦ contDiffAt_slice (hWs y (hsub (hcyl hy)))) ?_ (fun x hx ↦ ?_) (fun t ht x hx ↦ ?_)
    z (by rw [hcl]; exact hzc)
  · have h1 : φ z = 1 := by
      rw [hφe]
      simp [hρ.ne']
    simp only [hW, h1, one_mul] at key
    have h2 : p z ^ 2 ≤ K * N ^ 2 := by nlinarith [mul_nonneg hK0.le (mul_self_nonneg (v z))]
    refine (Real.abs_le_sqrt h2).trans_eq ?_
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_div hK₀0.le, Real.sqrt_sq hN0,
      Real.sqrt_sq hρ.le]
    ring
  · intro y hy
    have hyU := hsub (hcyl hy)
    obtain ⟨hφ01, hφt, hφT, hφG⟩ := cutoffPoly_bounds hup hρ (hcyl hy).1 (hcyl hy).2
    have dv := contDiffAt_slice (hs y hyU)
    have dp := contDiffAt_slice (hps y hyU)
    have dφ : ContDiffAt ℝ 2 (fun x ↦ φ (y.1, x)) y.2 := contDiffAt_slice hφs.contDiffAt
    have df := dφ.mul dp
    -- the derivative in time
    have tv := (contDiffAt_slice_time (hs y hyU)).differentiableAt two_ne_zero |>.hasDerivAt
    have tp := (contDiffAt_slice_time (hps y hyU)).differentiableAt two_ne_zero |>.hasDerivAt
    have tφ : HasDerivAt (fun s ↦ φ (s, y.2)) ((1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2) / ρ ^ 2) y.1 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - z.1 + ρ ^ 2) / ρ ^ 2 * (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2))
          (1 / ρ ^ 2 * (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2)) y.1 :=
        ((((hasDerivAt_id y.1).sub_const z.1).add_const _).div_const _).mul_const _
      refine (h1.congr_of_eventuallyEq (.of_forall fun s ↦ hφe (s, y.2))).congr_deriv ?_
      ring
    have tW := ((tφ.fun_mul tp).fun_mul (tφ.fun_mul tp)).fun_add ((tv.fun_mul tv).const_mul K)
    set s := (1 - ‖y.2 - z.2‖ ^ 2 / ρ ^ 2) / ρ ^ 2 with hs'
    have e1 : timeDeriv W y = 2 * (φ y * p y) * (s * p y + φ y * timeDeriv p y) +
        2 * K * (v y * timeDeriv v y) := tW.deriv.trans (by simp only [timeDeriv]; ring)
    -- the trace
    set T := hessianTrace A₀ (fderiv ℝ (fderiv ℝ (cutoffPoly z ρ y.1)) y.2) with hT
    set Dφ := fderiv ℝ (cutoffPoly z ρ y.1) y.2 with hDφ
    have e2 : hessianTrace A₀ (spaceFDeriv (spaceFDeriv W) y) =
        2 * (φ y * p y) * (φ y * hessianTrace A₀ (spaceFDeriv (spaceFDeriv p) y) + p y * T +
          gradForm A₀ Dφ (spaceFDeriv p y)) + gradForm A₀ (φ y • spaceFDeriv p y + p y • Dφ)
            (φ y • spaceFDeriv p y + p y • Dφ) +
        K * (2 * (v y * hessianTrace A₀ (spaceFDeriv (spaceFDeriv v) y)) +
          gradForm A₀ (spaceFDeriv v y) (spaceFDeriv v y)) := by
      refine (hessianTrace_fderiv_add_const_mul A₀ K (df.mul df) (dv.mul dv)).trans ?_
      have h1 : fderiv ℝ (fun x ↦ φ (y.1, x) * p (y.1, x)) y.2 =
          φ y • spaceFDeriv p y + p y • Dφ :=
        fderiv_fun_mul (dφ.differentiableAt two_ne_zero) (dp.differentiableAt two_ne_zero)
      rw [hessianTrace_fderiv_mul A₀ df df, hessianTrace_fderiv_mul A₀ dφ dp,
        hessianTrace_fderiv_mul A₀ dv dv, h1]
      change φ y * p y * (φ y * hessianTrace A₀ (spaceFDeriv (spaceFDeriv p) y) + p y * T +
        gradForm A₀ Dφ (spaceFDeriv p y)) + φ y * p y * (φ y *
          hessianTrace A₀ (spaceFDeriv (spaceFDeriv p) y) + p y * T +
            gradForm A₀ Dφ (spaceFDeriv p y)) + _ + K * (v y *
              hessianTrace A₀ (spaceFDeriv (spaceFDeriv v) y) + v y *
                hessianTrace A₀ (spaceFDeriv (spaceFDeriv v) y) +
                  gradForm A₀ (spaceFDeriv v y) (spaceFDeriv v y)) = _
      ring
    -- the inequality
    have h0 : 0 ≤ gradForm A₀ (φ y • spaceFDeriv p y + (2 * p y) • Dφ)
        (φ y • spaceFDeriv p y + (2 * p y) • Dφ) :=
      (by positivity : 0 ≤ 2 * lam * _ ^ 2).trans (le_gradForm hlow _)
    have h1 : 2 * lam * p y ^ 2 ≤ gradForm A₀ (spaceFDeriv v y) (spaceFDeriv v y) := by
      refine le_trans ?_ (le_gradForm hlow _)
      have h2 : |p y| ≤ ‖spaceFDeriv v y‖ := by
        simpa [he] using (spaceFDeriv v y).le_opNorm e
      rw [← sq_abs (p y)]
      gcongr
    have h2 : 2 * (φ y * (s - T)) + 3 * gradForm A₀ Dφ Dφ ≤ K * (2 * lam) := by
      have h3 : φ y * (s - T) ≤ 1 / ρ ^ 2 + 2 * (finrank ℝ E * Lam) / ρ ^ 2 := by
        have h4 : s - T ≤ 1 / ρ ^ 2 + 2 * (finrank ℝ E * Lam) / ρ ^ 2 := by
          linarith [neg_abs_le T]
        exact (mul_le_mul_of_nonneg_left h4 hφ01.1).trans
          (mul_le_of_le_one_left (by positivity) hφ01.2)
      calc _ ≤ 2 * (1 / ρ ^ 2 + 2 * (finrank ℝ E * Lam) / ρ ^ 2) + 3 * (8 * Lam / ρ ^ 2) := by
            gcongr
        _ = K * (2 * lam) := by
            rw [hK, hK₀]
            field_simp
            ring
    rw [gradForm_smul_add_smul] at h0
    have h3 := bernstein_algebra (p := p y) (φ := φ y) (s := s) (T := T)
      (α := gradForm A₀ Dφ Dφ) (β := gradForm A₀ (spaceFDeriv p y) Dφ)
      (γ := gradForm A₀ (spaceFDeriv p y) (spaceFDeriv p y)) (by linarith) h1 hK0.le h2
    rw [e1, e2, gradForm_smul_add_smul, gradForm_comm A₀ Dφ, hpc.timeDeriv_eq y hyU,
      hv.timeDeriv_eq y hyU, Pi.zero_apply, map_zero, add_zero]
    linarith
  · refine hbd _ ⟨⟨le_rfl, by linarith [sq_nonneg ρ]⟩, by rwa [← hcl]⟩ ?_
    simp [hφe]
  · have h1 : x ∈ sphere z.2 ρ := by rwa [frontier_ball _ hρ.ne'] at hx
    refine hbd _ ⟨ht, sphere_subset_closedBall h1⟩ ?_
    rw [hφe, mem_sphere_iff_norm.1 h1, div_self (by positivity), sub_self, mul_zero]

end EllipticRegularity.Parabolic

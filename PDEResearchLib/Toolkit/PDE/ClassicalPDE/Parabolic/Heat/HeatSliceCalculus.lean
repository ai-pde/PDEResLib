import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Slice calculus for jointly smooth functions of space and time

For `U : V × ℝ → ℝ` on the product of a finite-dimensional real inner product space `V` with the
time line: the time slice derivative `∂ₜU(x,t) = DU(x,t)[(0,1)]` (`deriv_slice_eq_fderiv`), the
spatial derivatives of a slice (`fderiv_slice_x`, `fderiv2_slice_x_apply`), the spatial Laplacian of
a slice `Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(bᵢ,0),(bᵢ,0)]` (`laplacian_slice_eq_sum_fderiv2`), and the
commutation `∂ₜ(ΔₓU) = Δₓ(∂ₜU)` for `U` `C³` at `(x,t)` (`hasDerivAt_laplacian_slice`) — the
ingredients of the scaling symmetry `v = x·∇u + 2t uₜ` of the heat equation. `Δ` is Mathlib's
Laplacian.
-/

open InnerProductSpace Filter Topology PDEResLib.Laplace
open scoped Laplacian

namespace Heat

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : V × ℝ → ℝ} {x : V} {t : ℝ}

/-- The slice `τ ↦ (x, τ)` has derivative `(0, 1)`. -/
theorem hasDerivAt_slice_map (x : V) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => ((x, τ) : V × ℝ)) ((0 : V), (1 : ℝ)) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id t)

/-- Time slice derivative: `∂ₜU(x,t) = DU(x,t)[(0,1)]`. -/
theorem hasDerivAt_slice_t (hU : DifferentiableAt ℝ U (x, t)) :
    HasDerivAt (fun τ => U (x, τ)) (fderiv ℝ U (x, t) (0, 1)) t :=
  hU.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_map x t)

/-- If `U` is differentiable at `(x, t)`, then the derivative of `fun τ => U (x, τ)` at `t` equals
`fderiv ℝ U (x, t) (0, 1)`. -/
theorem deriv_slice_eq_fderiv (hU : DifferentiableAt ℝ U (x, t)) :
    deriv (fun τ => U (x, τ)) t = fderiv ℝ U (x, t) (0, 1) :=
  (hasDerivAt_slice_t hU).deriv

/-- Spatial slice derivative: `Dₓ G(·,t)(x) = DG(x,t) ∘ inl` (vector-valued `G`). -/
theorem fderiv_slice_x' {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : V × ℝ → W} (hG : DifferentiableAt ℝ G (x, t)) :
    fderiv ℝ (fun y => G (y, t)) x =
      (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ (V) ℝ) := by
  have h : HasFDerivAt (fun y => G (y, t))
      ((fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ (V) ℝ)) x :=
    hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  exact h.fderiv

/-- Spatial slice derivative: `Dₓ U(·,t)(x) = DU(x,t) ∘ inl`. -/
theorem fderiv_slice_x (hU : DifferentiableAt ℝ U (x, t)) :
    fderiv ℝ (fun y => U (y, t)) x =
      (fderiv ℝ U (x, t)).comp (ContinuousLinearMap.inl ℝ (V) ℝ) :=
  fderiv_slice_x' hU

/-- If `U` is differentiable at `(x, t)`, then `fderiv ℝ (fun y => U (y, t)) x v` equals `fderiv ℝ
U (x, t) (v, 0)`. -/
theorem fderiv_slice_x_apply (hU : DifferentiableAt ℝ U (x, t)) (v : V) :
    fderiv ℝ (fun y => U (y, t)) x v = fderiv ℝ U (x, t) (v, 0) := by
  rw [fderiv_slice_x hU]; simp

/-- `C^k` regularity of the spatial slice. -/
theorem contDiffAt_slice_x {k : WithTop ℕ∞} (hU : ContDiffAt ℝ k U (x, t)) :
    ContDiffAt ℝ k (fun y => U (y, t)) x :=
  hU.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- `C^k` regularity of the time slice. -/
theorem contDiffAt_slice_t {k : WithTop ℕ∞} (hU : ContDiffAt ℝ k U (x, t)) :
    ContDiffAt ℝ k (fun τ => U (x, τ)) t :=
  hU.comp t (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ V] in
/-- Nearby points on the spatial slice inherit a local property. -/
theorem eventually_slice_x {P : V × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x, t), P p) :
    ∀ᶠ y in 𝓝 x, P (y, t) :=
  ((continuous_id.prodMk continuous_const).tendsto x).eventually h

omit [NormedSpace ℝ V] in
/-- Nearby points on the time slice inherit a local property. -/
theorem eventually_slice_t {P : V × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x, t), P p) :
    ∀ᶠ τ in 𝓝 t, P (x, τ) :=
  ((continuous_const.prodMk continuous_id).tendsto t).eventually h

/-- Second spatial slice derivative: `D²ₓU(·,t)(x)[a][b] = D²U(x,t)[(a,0)][(b,0)]`. -/
theorem fderiv2_slice_x_apply (hU : ContDiffAt ℝ 2 U (x, t)) (a b : V) :
    fderiv ℝ (fderiv ℝ (fun y => U (y, t))) x a b = fderiv ℝ (fderiv ℝ U) (x, t) (a, 0) (b, 0) := by
  have hs : ContDiffAt ℝ 2 (fun y => U (y, t)) x := contDiffAt_slice_x hU
  have hDs : DifferentiableAt ℝ (fderiv ℝ (fun y => U (y, t))) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hι : DifferentiableAt ℝ (fun y : V => ((y, t) : V × ℝ)) x :=
    (hasFDerivAt_prodMk_left x t).differentiableAt
  have hG : DifferentiableAt ℝ (fun y => fderiv ℝ U (y, t)) x :=
      DifferentiableAt.comp (g := fderiv ℝ U) x hDU hι
  have hev : (fun y => fderiv ℝ (fun y => U (y, t)) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ U (y, t) (b, 0) := by
    filter_upwards [eventually_slice_x (hU.eventually (by simp))] with y hy
    exact fderiv_slice_x_apply (hy.differentiableAt (by norm_num)) b
  rw [← fderiv_apply_const hDs a b, hev.fderiv_eq, fderiv_apply_const hG a (b, 0),
    fderiv_slice_x' hDU]
  simp

/-- **Mixed derivatives commute**: `∂ₜ(∂ᵥU(·,t))(x) = ∂ᵥ(∂ₜU)(x,t)` for `C²` `U`
(as a `HasDerivAt` statement in `t`). -/
theorem hasDerivAt_fderiv_slice (hU : ContDiffAt ℝ 2 U (x, t)) (v : V) :
    HasDerivAt (fun τ => fderiv ℝ (fun y => U (y, τ)) x v)
      (fderiv ℝ (fun y => deriv (fun τ => U (y, τ)) t) x v) t := by
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : (fun τ => fderiv ℝ (fun y => U (y, τ)) x v) =ᶠ[𝓝 t]
      fun τ => fderiv ℝ U (x, τ) (v, 0) := by
    filter_upwards [eventually_slice_t (hU.eventually (by simp))] with τ hτ
    exact fderiv_slice_x_apply (hτ.differentiableAt (by norm_num)) v
  have hF : HasFDerivAt (fun p => fderiv ℝ U p (v, 0))
      (fderiv ℝ (fun p => fderiv ℝ U p (v, 0)) (x, t)) (x, t) :=
    (hDU.clm_apply (differentiableAt_const _)).hasFDerivAt
  have h1 : HasDerivAt (fun τ => fderiv ℝ U (x, τ) (v, 0))
      (fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (v, 0)) t := by
    have := hF.comp_hasDerivAt t (hasDerivAt_slice_map x t)
    rw [fderiv_apply_const hDU] at this
    exact this
  -- identify the derivative value
  have hval : fderiv ℝ (fun y => deriv (fun τ => U (y, τ)) t) x v =
      fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (v, 0) := by
    have hev' : (fun y => deriv (fun τ => U (y, τ)) t) =ᶠ[𝓝 x]
        fun y => fderiv ℝ U (y, t) (0, 1) := by
      filter_upwards [eventually_slice_x (hU.eventually (by simp))] with y hy
      exact deriv_slice_eq_fderiv (hy.differentiableAt (by norm_num))
    have hι : DifferentiableAt ℝ (fun y : V => ((y, t) : V × ℝ)) x :=
      (hasFDerivAt_prodMk_left x t).differentiableAt
    have hG : DifferentiableAt ℝ (fun y => fderiv ℝ U (y, t)) x :=
      DifferentiableAt.comp (g := fderiv ℝ U) x hDU hι
    rw [hev'.fderiv_eq, fderiv_apply_const hG v (0, 1), fderiv_slice_x' hDU]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact (hU.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, 1)
  rw [hval]
  exact h1.congr_of_eventuallyEq hev

end Normed

section Laplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : V × ℝ → ℝ} {x : V} {t : ℝ}

/-- **Spatial Laplacian of a slice**: `Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(bᵢ,0)][(bᵢ,0)]` for any
orthonormal basis `b`. -/
theorem laplacian_slice_eq_sum_fderiv2 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (hU : ContDiffAt ℝ 2 U (x, t)) :
    Δ (fun y => U (y, t)) x = ∑ i, fderiv ℝ (fderiv ℝ U) (x, t) (b i, 0) (b i, 0) := by
  rw [laplacian_eq_sum_fderiv2 b]
  exact Finset.sum_congr rfl fun i _ => fderiv2_slice_x_apply hU _ _

/-- **The time derivative commutes with the spatial Laplacian**: for `C³` `U`,
`∂ₜ(ΔₓU)(x,t) = Δₓ(∂ₜU)(x,t)` (as a `HasDerivAt` statement in `t`). -/
theorem hasDerivAt_laplacian_slice (hU : ContDiffAt ℝ 3 U (x, t)) :
    HasDerivAt (fun τ => Δ (fun y => U (y, τ)) x)
      (Δ (fun y => deriv (fun τ => U (y, τ)) t) x) t := by
  have hU2 : ContDiffAt ℝ 2 U (x, t) := hU.of_le (by norm_num)
  have hD2U : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) :=
    ((hU.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  set b := stdOrthonormalBasis ℝ V
  have hev : (fun τ => Δ (fun y => U (y, τ)) x) =ᶠ[𝓝 t]
      fun τ => ∑ i, fderiv ℝ (fderiv ℝ U) (x, τ) (b i, 0) (b i, 0) := by
    filter_upwards [eventually_slice_t (hU2.eventually (by simp))] with τ hτ
    exact laplacian_slice_eq_sum_fderiv2 b hτ
  -- derivative of each summand
  have hterm : ∀ a : V × ℝ, HasDerivAt (fun τ => fderiv ℝ (fderiv ℝ U) (x, τ) a a)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) (0, 1) a a) t := by
    intro a
    have hF : HasFDerivAt (fun p => fderiv ℝ (fderiv ℝ U) p a a)
        (fderiv ℝ (fun p => fderiv ℝ (fderiv ℝ U) p a a) (x, t)) (x, t) :=
      ((hD2U.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)).hasFDerivAt
    have := hF.comp_hasDerivAt t (hasDerivAt_slice_map x t)
    rw [fderiv_apply_const (hD2U.clm_apply (differentiableAt_const _)),
      fderiv_apply_const hD2U] at this
    exact this
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hterm ((b i : V), (0 : ℝ)))
  -- identify the derivative value
  have hval : Δ (fun y => deriv (fun τ => U (y, τ)) t) x =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) (0, 1) (b i, 0) (b i, 0) := by
    have hev' : (fun y => deriv (fun τ => U (y, τ)) t) =ᶠ[𝓝 x]
        fun y => fderiv ℝ U (y, t) (0, 1) := by
      filter_upwards [eventually_slice_x (hU2.eventually (by simp))] with y hy
      exact deriv_slice_eq_fderiv (hy.differentiableAt (by norm_num))
    have hV : ContDiffAt ℝ 2 (fun p => fderiv ℝ U p (0, 1)) (x, t) :=
      (hU.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    rw [(laplacian_congr_nhds hev').eq_of_nhds, laplacian_slice_eq_sum_fderiv2 b hV]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv2_fderiv_apply hU]
    exact fderiv3_cycle hU _ _ _
  rw [hval]
  exact hsum.congr_of_eventuallyEq hev

end Laplacian


end Heat

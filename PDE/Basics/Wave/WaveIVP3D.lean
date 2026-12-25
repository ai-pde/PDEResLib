import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.Calculus.FDeriv.Congr
import PDE.Basics.LaplacianBridge
import PDE.Basics.Laplace.FundamentalSolutionND
import PDE.Background.CalculusMeasureTheory.SphereProjectionIntegral

/-!
# The Initial Value Problem for the 3D Wave Equation: Radial Solutions

This file introduces the classical-solution predicate for the initial value
problem for the wave equation in three space dimensions,

  `u_tt = c² Δu`,  `u(𝐱, 0) = φ(𝐱)`,  `u_t(𝐱, 0) = ψ(𝐱)`,  `𝐱 ∈ ℝ³`,

together with the **radial reduction** to the one-dimensional wave equation:
away from the origin, a radial function `u(𝐱, t) = W(‖𝐱‖, t) / ‖𝐱‖` solves the
3D wave equation if and only if `W` solves the 1D wave equation `W_tt = c² W_rr`
(Choksi, *PDE: A First Course*, §4.2: the substitution `W = r ū` behind the
Euler–Poisson–Darboux reduction and Kirchhoff's formula). In particular the
incoming/outgoing spherical waves `u = F(t ± ‖𝐱‖)/‖𝐱‖` are solutions away from
the origin.

## Main declarations

* `Wave.IsSolutionWaveIVP3D` — the classical-solution predicate for the 3D
  whole-space IVP.
* radial Laplacian and radial reduction lemmas (see below).

## Conventions

Space is `EuclideanSpace ℝ (Fin 3)`; functions of space-time are curried,
`u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ` with time second, time derivatives are
one-variable `deriv`s with the space point frozen, and the spatial Laplacian is
Mathlib's `InnerProductSpace` Laplacian `Δ` — all matching the conventions of
`PDE/Basics/Wave/WaveIVP2D.lean`.

## Reference

§4.1–4.3, ["Partial Differential Equations, A First Course"](https://bookstore.ams.org/amstext-54/)
by Rustum Choksi.
-/

open Real MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace Wave

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `u` is a classical solution of the initial value problem for the 3D wave
equation on the whole space with wave speed `c`, initial displacement `φ`, and
initial velocity `ψ`:

  `u_tt = c² Δu` for `t > 0`,  `u(𝐱, 0) = φ(𝐱)`,  `u_t(𝐱, 0) = ψ(𝐱)`.

Here `u x t` is the displacement at the point `x ∈ ℝ³` and time `t`, `u` is
required to be `C²` jointly in `(x, t)`, and `Δ` is the spatial Laplacian. -/
structure IsSolutionWaveIVP3D (c : ℝ) (φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  /-- The solution is twice continuously differentiable jointly in `(x, t)`. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  /-- The wave equation `u_tt = c² Δu` holds for positive times. -/
  waveEq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), 0 < t →
    deriv (deriv (u x)) t = c ^ 2 * Δ (fun y => u y t) x
  /-- Initial displacement: `u(𝐱, 0) = φ(𝐱)`. -/
  initPos : ∀ x : EuclideanSpace ℝ (Fin 3), u x 0 = φ x
  /-- Initial velocity: `u_t(𝐱, 0) = ψ(𝐱)`. -/
  initVel : ∀ x : EuclideanSpace ℝ (Fin 3), deriv (u x) 0 = ψ x

/-- **Radial Laplacian in `ℝ³`.** If `V : ℝ → ℝ` is `C²` near `r = ‖x‖` and
`x ≠ 0`, then the Laplacian of the radial function `y ↦ V ‖y‖` is
`V''(r) + (2/r) V'(r)` — the classical radial form `Δ = ∂_rr + (2/r) ∂_r`
of the three-dimensional Laplacian. -/
theorem laplacian_radial {V : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hV : ContDiffAt ℝ 2 V ‖x‖) :
    Δ (fun y : E3 => V ‖y‖) x = deriv (deriv V) ‖x‖ + (2 / ‖x‖) * deriv V ‖x‖ := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  -- an open neighborhood of `‖x‖` on which `V` is `C²`
  obtain ⟨u, hu_mem, hVu⟩ := hV.contDiffOn le_rfl (by simp)
  have hs_open : IsOpen (interior u) := isOpen_interior
  have hxs : ‖x‖ ∈ interior u := mem_interior_iff_mem_nhds.mpr hu_mem
  have hVs : ContDiffOn ℝ 2 V (interior u) := hVu.mono interior_subset
  have hV1 : ContDiffOn ℝ 1 (deriv V) (interior u) :=
    hVs.deriv_of_isOpen hs_open (by norm_num)
  -- the radial coefficient of the gradient field
  set g : ℝ → ℝ := fun r => deriv V r / r with hg_def
  -- the gradient of `y ↦ V ‖y‖` is the radial field `y ↦ g ‖y‖ • y` near `x`
  have hgrad_eq : gradient (fun y : E3 => V ‖y‖) =ᶠ[𝓝 x] fun y : E3 => g ‖y‖ • y := by
    have hopen : IsOpen {y : E3 | y ≠ 0 ∧ ‖y‖ ∈ interior u} :=
      isOpen_ne.inter (hs_open.preimage continuous_norm)
    filter_upwards [hopen.mem_nhds ⟨hx, hxs⟩] with y hy
    have hVy : HasDerivAt V (deriv V ‖y‖) ‖y‖ :=
      ((hVs.differentiableOn (by norm_num)).differentiableAt
        (hs_open.mem_nhds hy.2)).hasDerivAt
    exact (Laplace.hasGradientAt_comp_norm hy.1 hVy).gradient
  -- derivative of the radial coefficient at `r = ‖x‖`
  have hV'x : HasDerivAt (deriv V) (deriv (deriv V) ‖x‖) ‖x‖ :=
    ((hV1.differentiableOn (by norm_num)).differentiableAt
      (hs_open.mem_nhds hxs)).hasDerivAt
  have hg' : HasDerivAt g
      ((deriv (deriv V) ‖x‖ * ‖x‖ - deriv V ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hV'x.div (hasDerivAt_id ‖x‖) hr.ne'
  -- compute the Laplacian as the trace of the derivative of the gradient field
  rw [← Basics.laplacian_eq_mathlib]
  unfold Heat.laplacian Heat.div_field
  rw [Filter.EventuallyEq.fderiv_eq hgrad_eq,
    (Laplace.hasFDerivAt_radial_field hx hg').fderiv,
    Laplace.trace_radial_field_deriv]
  -- arithmetic: 3 V'/r + ((V'' r - V')/r²) r² / r · … = V'' + 2 V'/r
  rw [hg_def]
  field_simp
  ring

/-- **Radial Laplacian of `V(r)/r` in `ℝ³`.** If `V : ℝ → ℝ` is `C²` near
`r = ‖x‖` and `x ≠ 0`, then `Δ (V ‖y‖ / ‖y‖) = V''(r) / r` at `x` — the
classical identity behind the substitution `W = r ū` reducing the radial 3D
Laplacian to a second derivative. -/
theorem laplacian_radial_div_norm {V : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hV : ContDiffAt ℝ 2 V ‖x‖) :
    Δ (fun y : E3 => V ‖y‖ / ‖y‖) x = deriv (deriv V) ‖x‖ / ‖x‖ := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  -- the quotient profile
  set W : ℝ → ℝ := fun r => V r / r with hW_def
  have hW : ContDiffAt ℝ 2 W ‖x‖ := hV.div contDiffAt_id hr.ne'
  -- an open set around `‖x‖`, avoiding `0`, on which `V` is `C²`
  obtain ⟨u, hu_mem, hVu⟩ := hV.contDiffOn le_rfl (by simp)
  set s : Set ℝ := interior u ∩ {r : ℝ | r ≠ 0} with hs_def
  have hs_open : IsOpen s := isOpen_interior.inter isOpen_ne
  have hxs : ‖x‖ ∈ s := ⟨mem_interior_iff_mem_nhds.mpr hu_mem, hr.ne'⟩
  have hVs : ContDiffOn ℝ 2 V s :=
    hVu.mono (Set.inter_subset_left.trans interior_subset)
  have hV1 : ContDiffOn ℝ 1 (deriv V) s :=
    hVs.deriv_of_isOpen hs_open (by norm_num)
  have hV'at : ∀ r ∈ s, HasDerivAt V (deriv V r) r := fun r hrs =>
    ((hVs.differentiableOn (by norm_num)).differentiableAt
      (hs_open.mem_nhds hrs)).hasDerivAt
  -- first derivative of `W` on `s` (quotient rule)
  have hW'at : ∀ r ∈ s, HasDerivAt W ((deriv V r * r - V r * 1) / r ^ 2) r :=
    fun r hrs => (hV'at r hrs).div (hasDerivAt_id r) hrs.2
  have hW'eq : deriv W =ᶠ[𝓝 ‖x‖] fun r => (deriv V r * r - V r) / r ^ 2 := by
    filter_upwards [hs_open.mem_nhds hxs] with r hrs
    simpa using (hW'at r hrs).deriv
  -- second derivative of `W` at `‖x‖` (quotient rule again)
  have hV''x : HasDerivAt (deriv V) (deriv (deriv V) ‖x‖) ‖x‖ :=
    ((hV1.differentiableOn (by norm_num)).differentiableAt
      (hs_open.mem_nhds hxs)).hasDerivAt
  have hnum : HasDerivAt (fun r => deriv V r * r - V r)
      (deriv (deriv V) ‖x‖ * ‖x‖ + deriv V ‖x‖ * 1 - deriv V ‖x‖) ‖x‖ :=
    (hV''x.mul (hasDerivAt_id ‖x‖)).sub (hV'at ‖x‖ hxs)
  have hden : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ‖x‖) ‖x‖ := by
    simpa using hasDerivAt_pow 2 ‖x‖
  have hW''x : deriv (deriv W) ‖x‖ =
      ((deriv (deriv V) ‖x‖ * ‖x‖ + deriv V ‖x‖ * 1 - deriv V ‖x‖) * ‖x‖ ^ 2 -
        (deriv V ‖x‖ * ‖x‖ - V ‖x‖) * (2 * ‖x‖)) / (‖x‖ ^ 2) ^ 2 := by
    rw [hW'eq.deriv_eq]
    exact (hnum.div hden (pow_ne_zero 2 hr.ne')).deriv
  -- assemble via the radial Laplacian formula
  have hfun : (fun y : E3 => V ‖y‖ / ‖y‖) = fun y : E3 => W ‖y‖ := rfl
  rw [hfun, laplacian_radial hx hW, hW''x, (hW'at ‖x‖ hxs).deriv]
  field_simp
  ring

/-- **Radial reduction to the 1D wave equation (two profiles).** For a `C²`
profile `F`, the radial function `u(𝐱, t) = (F(t + ‖𝐱‖) - F(t - ‖𝐱‖)) / ‖𝐱‖`
satisfies the wave equation `u_tt = Δu` (wave speed `c = 1`) away from the
origin: the 1D solution `W(r, t) = F(t + r) - F(t - r)` of `W_tt = W_rr`
transports to a 3D solution via the substitution `u = W / r`. -/
theorem waveEq_radial_of_1d {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {x : E3}
    (hx : x ≠ 0) (t : ℝ) :
    deriv (deriv (fun τ : ℝ => (F (τ + ‖x‖) - F (τ - ‖x‖)) / ‖x‖)) t =
      Δ (fun y : E3 => (F (t + ‖y‖) - F (t - ‖y‖)) / ‖y‖) x := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hFd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hFd1 : Differentiable ℝ (deriv F) := hFd.differentiable (by norm_num)
  -- time side: `u_tt = (F''(t + r) - F''(t - r)) / r` with `r = ‖x‖` frozen
  have ht1 : deriv (fun τ : ℝ => (F (τ + ‖x‖) - F (τ - ‖x‖)) / ‖x‖) =
      fun τ => (deriv F (τ + ‖x‖) - deriv F (τ - ‖x‖)) / ‖x‖ := by
    funext τ
    exact ((((hF1 (τ + ‖x‖)).hasDerivAt.comp_add_const τ ‖x‖).sub
      ((hF1 (τ - ‖x‖)).hasDerivAt.comp_sub_const τ ‖x‖)).div_const ‖x‖).deriv
  have ht2 : deriv (deriv (fun τ : ℝ => (F (τ + ‖x‖) - F (τ - ‖x‖)) / ‖x‖)) t =
      (deriv (deriv F) (t + ‖x‖) - deriv (deriv F) (t - ‖x‖)) / ‖x‖ := by
    rw [ht1]
    exact ((((hFd1 (t + ‖x‖)).hasDerivAt.comp_add_const t ‖x‖).sub
      ((hFd1 (t - ‖x‖)).hasDerivAt.comp_sub_const t ‖x‖)).div_const ‖x‖).deriv
  -- space side: the radial profile `V ρ = F (t + ρ) - F (t - ρ)`
  set V : ℝ → ℝ := fun ρ => F (t + ρ) - F (t - ρ) with hV_def
  have hVc : ContDiffAt ℝ 2 V ‖x‖ := by
    have : ContDiff ℝ 2 V :=
      (hF.comp (contDiff_const.add contDiff_id)).sub
        (hF.comp (contDiff_const.sub contDiff_id))
    exact this.contDiffAt
  have hV' : deriv V = fun ρ => deriv F (t + ρ) + deriv F (t - ρ) := by
    funext ρ
    have h1 : HasDerivAt (fun ρ => F (t + ρ)) (deriv F (t + ρ)) ρ :=
      (hF1 (t + ρ)).hasDerivAt.comp_const_add t ρ
    have h2 : HasDerivAt (fun ρ => F (t - ρ)) (-deriv F (t - ρ)) ρ :=
      (hF1 (t - ρ)).hasDerivAt.comp_const_sub t ρ
    simpa [hV_def, sub_neg_eq_add] using (h1.fun_sub h2).deriv
  have hV'' : deriv (deriv V) ‖x‖ =
      deriv (deriv F) (t + ‖x‖) - deriv (deriv F) (t - ‖x‖) := by
    rw [hV']
    have h1 : HasDerivAt (fun ρ => deriv F (t + ρ)) (deriv (deriv F) (t + ‖x‖)) ‖x‖ :=
      (hFd1 (t + ‖x‖)).hasDerivAt.comp_const_add t ‖x‖
    have h2 : HasDerivAt (fun ρ => deriv F (t - ρ)) (-deriv (deriv F) (t - ‖x‖)) ‖x‖ :=
      (hFd1 (t - ‖x‖)).hasDerivAt.comp_const_sub t ‖x‖
    simpa [sub_eq_add_neg] using (h1.fun_add h2).deriv
  -- combine via the radial Laplacian of `V(r)/r`
  rw [ht2, ← hV'', ← laplacian_radial_div_norm hx hVc]

/-- **Radial reduction to the 1D wave equation (single profile).** For a `C²`
profile `F`, the incoming spherical wave `u(𝐱, t) = F(t + ‖𝐱‖) / ‖𝐱‖`
satisfies the wave equation `u_tt = Δu` (wave speed `c = 1`) away from the
origin. -/
theorem waveEq_radial_single_of_1d {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {x : E3}
    (hx : x ≠ 0) (t : ℝ) :
    deriv (deriv (fun τ : ℝ => F (τ + ‖x‖) / ‖x‖)) t =
      Δ (fun y : E3 => F (t + ‖y‖) / ‖y‖) x := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hFd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hFd1 : Differentiable ℝ (deriv F) := hFd.differentiable (by norm_num)
  -- time side: `u_tt = F''(t + r) / r` with `r = ‖x‖` frozen
  have ht1 : deriv (fun τ : ℝ => F (τ + ‖x‖) / ‖x‖) =
      fun τ => deriv F (τ + ‖x‖) / ‖x‖ := by
    funext τ
    exact (((hF1 (τ + ‖x‖)).hasDerivAt.comp_add_const τ ‖x‖).div_const ‖x‖).deriv
  have ht2 : deriv (deriv (fun τ : ℝ => F (τ + ‖x‖) / ‖x‖)) t =
      deriv (deriv F) (t + ‖x‖) / ‖x‖ := by
    rw [ht1]
    exact (((hFd1 (t + ‖x‖)).hasDerivAt.comp_add_const t ‖x‖).div_const ‖x‖).deriv
  -- space side: the radial profile `V ρ = F (t + ρ)`
  set V : ℝ → ℝ := fun ρ => F (t + ρ) with hV_def
  have hVc : ContDiffAt ℝ 2 V ‖x‖ :=
    (hF.comp (contDiff_const.add contDiff_id)).contDiffAt
  have hV' : deriv V = fun ρ => deriv F (t + ρ) := by
    funext ρ
    exact ((hF1 (t + ρ)).hasDerivAt.comp_const_add t ρ).deriv
  have hV'' : deriv (deriv V) ‖x‖ = deriv (deriv F) (t + ‖x‖) := by
    rw [hV']
    exact ((hFd1 (t + ‖x‖)).hasDerivAt.comp_const_add t ‖x‖).deriv
  -- combine via the radial Laplacian of `V(r)/r`
  rw [ht2, ← hV'', ← laplacian_radial_div_norm hx hVc]

/-- **Focusing spherical wave.** The classical spherical wave
`u(𝐱, t) = (F(t + ‖𝐱‖) - F(t - ‖𝐱‖)) / ‖𝐱‖` with the removable singularity at
the origin filled by its limiting value `2 F'(t)` (Choksi §4.2–4.3; this is the
shape of the continuation `W = r ū` behind Kirchhoff's formula). -/
noncomputable def sphericalWave (F : ℝ → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
  fun x t => if x = 0 then 2 * deriv F t else (F (t + ‖x‖) - F (t - ‖x‖)) / ‖x‖

/-- Away from the origin the spherical wave is given by the two-profile
radial formula `(F(t + ‖x‖) - F(t - ‖x‖)) / ‖x‖`. -/
theorem sphericalWave_apply_of_ne_zero (F : ℝ → ℝ) {x : E3} (hx : x ≠ 0) (t : ℝ) :
    sphericalWave F x t = (F (t + ‖x‖) - F (t - ‖x‖)) / ‖x‖ := if_neg hx

/-- At the origin the spherical wave takes its limiting value `2 F'(t)`. -/
@[simp]
theorem sphericalWave_apply_zero (F : ℝ → ℝ) (t : ℝ) :
    sphericalWave F 0 t = 2 * deriv F t := if_pos rfl

/-- **Integral representation of the spherical wave.** For a `C¹` profile `F`,
the spherical wave equals the average `∫ θ in -1..1, F'(t + θ ‖x‖)` at every
point, *including* the origin — this exhibits the singularity at `𝐱 = 0` as
removable and shows joint continuity. -/
theorem sphericalWave_eq_integral {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (x : E3) (t : ℝ) :
    sphericalWave F x t = ∫ θ in (-1 : ℝ)..1, deriv F (t + θ * ‖x‖) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [intervalIntegral.integral_const]
    norm_num
  · have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
    have hderiv : ∀ θ ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun θ : ℝ => F (t + θ * ‖x‖) / ‖x‖) (deriv F (t + θ * ‖x‖)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun θ : ℝ => t + θ * ‖x‖) ‖x‖ θ := by
        simpa using ((hasDerivAt_id θ).mul_const ‖x‖).const_add t
      have h2 := ((hF1 (t + θ * ‖x‖)).hasDerivAt.comp θ h1).div_const ‖x‖
      simpa [mul_div_assoc, div_self hr.ne'] using h2
    have hcont : IntervalIntegrable (fun θ : ℝ => deriv F (t + θ * ‖x‖))
        MeasureTheory.volume (-1 : ℝ) 1 :=
      ((hF.continuous_deriv le_rfl).comp
        (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
    rw [key, sphericalWave_apply_of_ne_zero F hx, one_mul, neg_one_mul,
      ← sub_eq_add_neg, sub_div]

/-- **Time derivative of the spherical wave** away from the origin: for a
differentiable profile `F` and `x ≠ 0`,
`∂ₜ (sphericalWave F x) t = (F'(t + ‖x‖) - F'(t - ‖x‖)) / ‖x‖`. -/
theorem deriv_sphericalWave_of_ne_zero {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    {x : E3} (hx : x ≠ 0) (t : ℝ) :
    deriv (sphericalWave F x) t = (deriv F (t + ‖x‖) - deriv F (t - ‖x‖)) / ‖x‖ := by
  have hfun : sphericalWave F x = fun τ => (F (τ + ‖x‖) - F (τ - ‖x‖)) / ‖x‖ :=
    funext fun τ => sphericalWave_apply_of_ne_zero F hx τ
  rw [hfun]
  exact ((((hF (t + ‖x‖)).hasDerivAt.comp_add_const t ‖x‖).sub
    ((hF (t - ‖x‖)).hasDerivAt.comp_sub_const t ‖x‖)).div_const ‖x‖).deriv

/-- Away from the origin, the fixed-time slice of the spherical wave is the
composition of the radial profile `r ↦ (F(t + r) - F(t - r)) / r` with the
norm. -/
theorem sphericalWave_eq_radialProfile_comp_norm (F : ℝ → ℝ) (t : ℝ) {y : E3}
    (hy : y ≠ 0) :
    sphericalWave F y t = (fun r : ℝ => (F (t + r) - F (t - r)) / r) ‖y‖ :=
  sphericalWave_apply_of_ne_zero F hy t

/-- **Radial derivative of the spherical wave profile** (`HasDerivAt` form):
for a differentiable profile `F` and `r ≠ 0`, the radial profile
`ρ ↦ (F(t + ρ) - F(t - ρ)) / ρ` has derivative
`(F'(t + r) + F'(t - r)) / r - (F(t + r) - F(t - r)) / r²` at `r` —
the radial component of the spatial gradient of the spherical wave. -/
theorem hasDerivAt_sphericalWave_radialProfile {F : ℝ → ℝ}
    (hF : Differentiable ℝ F) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ : ℝ => (F (t + ρ) - F (t - ρ)) / ρ)
      ((deriv F (t + r) + deriv F (t - r)) / r - (F (t + r) - F (t - r)) / r ^ 2)
      r := by
  have h1 : HasDerivAt (fun ρ : ℝ => F (t + ρ)) (deriv F (t + r)) r :=
    (hF (t + r)).hasDerivAt.comp_const_add t r
  have h2 : HasDerivAt (fun ρ : ℝ => F (t - ρ)) (-deriv F (t - r)) r :=
    (hF (t - r)).hasDerivAt.comp_const_sub t r
  have h : HasDerivAt (fun ρ : ℝ => (F (t + ρ) - F (t - ρ)) / ρ)
      (((deriv F (t + r) - -deriv F (t - r)) * r - (F (t + r) - F (t - r)) * 1) / r ^ 2)
      r := (h1.fun_sub h2).div (hasDerivAt_id r) hr
  have hval : ((deriv F (t + r) - -deriv F (t - r)) * r - (F (t + r) - F (t - r)) * 1) / r ^ 2 =
      (deriv F (t + r) + deriv F (t - r)) / r - (F (t + r) - F (t - r)) / r ^ 2 := by
    field_simp
    ring
  exact hval ▸ h

/-- **Radial derivative of the spherical wave profile** (`deriv` form). -/
theorem deriv_sphericalWave_radialProfile {F : ℝ → ℝ}
    (hF : Differentiable ℝ F) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun ρ : ℝ => (F (t + ρ) - F (t - ρ)) / ρ) r =
      (deriv F (t + r) + deriv F (t - r)) / r - (F (t + r) - F (t - r)) / r ^ 2 :=
  (hasDerivAt_sphericalWave_radialProfile hF t hr).deriv

/-- **The spherical wave solves the wave equation away from the origin.** For
a `C²` profile `F` and `x ≠ 0`, the spherical wave satisfies `u_tt = Δu`
(wave speed `c = 1`) at `(x, t)` for every time `t`. -/
theorem sphericalWave_waveEq {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {x : E3}
    (hx : x ≠ 0) (t : ℝ) :
    deriv (deriv (sphericalWave F x)) t = Δ (fun y => sphericalWave F y t) x := by
  -- at fixed `x ≠ 0` the time slices are literally the raw radial formula
  have htime : sphericalWave F x = fun τ => (F (τ + ‖x‖) - F (τ - ‖x‖)) / ‖x‖ :=
    funext fun τ => sphericalWave_apply_of_ne_zero F hx τ
  -- near `x` the space slices agree with the raw radial formula
  have hspace : (fun y : E3 => sphericalWave F y t) =ᶠ[𝓝 x]
      fun y : E3 => (F (t + ‖y‖) - F (t - ‖y‖)) / ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact sphericalWave_apply_of_ne_zero F hy t
  rw [htime, (InnerProductSpace.laplacian_congr_nhds hspace).self_of_nhds]
  exact waveEq_radial_of_1d hF hx t

/-- **Pure outgoing regime.** When the backward contribution vanishes,
`F (t - ‖x‖) = 0`, the spherical wave reduces to the outgoing wave
`F(t + ‖x‖) / ‖x‖` at `x ≠ 0`. -/
theorem sphericalWave_apply_of_forward_zero {F : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    {t : ℝ} (h : F (t - ‖x‖) = 0) :
    sphericalWave F x t = F (t + ‖x‖) / ‖x‖ := by
  rw [sphericalWave_apply_of_ne_zero F hx, h, sub_zero]

/-- **Spherical-mean representation of the spherical wave.** For a `C¹`
profile, the spherical wave is `1/(2π)` times the integral of `F'` over the
unit sphere of directions:

  `sphericalWave F x t = (1/(2π)) ∫_{S²} F'(t + ⟪ω, x⟫) dσ(ω)`.

This upgrades the one-dimensional integral representation
`sphericalWave_eq_integral` via the projection formula
`SphereIntegral.integral_sphere_inner_eq`. -/
theorem sphericalWave_eq_sphere_integral {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (x : E3) (t : ℝ) :
    sphericalWave F x t
      = (1 / (2 * π)) *
        ∫ ω in Metric.sphere (0 : E3) 1, deriv F (t + ⟪ω, x⟫)
          ∂surfaceArea := by
  have hg : Continuous fun s : ℝ => deriv F (t + s) :=
    (hF.continuous_deriv le_rfl).comp (continuous_const.add continuous_id)
  have hproj := SphereIntegral.integral_sphere_inner_eq
    (g := fun s : ℝ => deriv F (t + s)) hg x
  rw [sphericalWave_eq_integral hF x t]
  have h2π : (2 * π) ≠ 0 := by positivity
  rw [hproj, one_div, inv_mul_cancel_left₀ h2π]

/-- **Joint `C^{k-1}` regularity of the spherical wave, including at the
origin.** If the profile is `C^{k}` (`k = m + 1`), the spherical wave is
jointly `C^{m}` on all of `ℝ³ × ℝ` — one derivative is lost relative to the
profile, and by `contDiff_deriv_of_contDiff`-style converses this loss is in
general sharp (the restriction to the center line is `2 F'(t)`). This is the
regularity statement behind the "focusing" analysis of spherical waves. -/
theorem contDiff_uncurry_sphericalWave {F : ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ (m + 1) F) :
    ContDiff ℝ m (Function.uncurry (sphericalWave F)) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero m))
  have hderiv : ContDiff ℝ m (deriv F) :=
    (contDiff_succ_iff_deriv.mp hF).2.2
  have hint := SphereIntegral.contDiff_integral_sphere_inner m hderiv
  have heq : Function.uncurry (sphericalWave F)
      = fun p : E3 × ℝ =>
        (1 / (2 * π)) *
          ∫ ω in Metric.sphere (0 : E3) 1, deriv F (p.2 + ⟪ω, p.1⟫)
            ∂surfaceArea := by
    funext p
    exact sphericalWave_eq_sphere_integral hF1 p.1 p.2
  rw [heq]
  simpa [smul_eq_mul] using hint.const_smul ((1 : ℝ) / (2 * π))

/-!
### Time derivatives of slices of a jointly `C²` function
-/

section SliceDerivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For `u` jointly `C¹`, `∂ₜ u(p, τ) = D(uncurry u)(p, τ) (0, 1)`. -/
theorem deriv_slice_eq_fderiv_uncurry {u : V → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (p : V) (τ : ℝ) :
    deriv (u p) τ = fderiv ℝ (Function.uncurry u) (p, τ) ((0 : V), (1 : ℝ)) := by
  exact ((hu.differentiable one_ne_zero (p, τ)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_const τ p).prodMk (hasDerivAt_id τ))).deriv

/-- For `u` jointly `C¹`, `(p, τ) ↦ ∂ₜ u(p, τ)` is continuous. -/
theorem continuous_deriv_slice {u : V → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (fun q : V × ℝ => deriv (u q.1) q.2) := by
  have heq : (fun q : V × ℝ => deriv (u q.1) q.2) =
      fun q : V × ℝ => fderiv ℝ (Function.uncurry u) q ((0 : V), (1 : ℝ)) := by
    ext q; exact deriv_slice_eq_fderiv_uncurry hu q.1 q.2
  rw [heq]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- For `u` jointly `C²`, `(p, τ) ↦ ∂ₜ u(p, τ)` is jointly `C¹`. -/
theorem contDiff_uncurry_deriv_slice {u : V → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun p => deriv (u p)) := by
  have heq : Function.uncurry (fun p => deriv (u p)) =
      fun q : V × ℝ => fderiv ℝ (Function.uncurry u) q ((0 : V), (1 : ℝ)) := by
    ext q
    exact deriv_slice_eq_fderiv_uncurry (hu.of_le (by norm_num)) q.1 q.2
  rw [heq]
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- For `u` jointly `C²`, `(p, τ) ↦ ∂ₜₜ u(p, τ)` is continuous. -/
theorem continuous_deriv_deriv_slice {u : V → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun q : V × ℝ => deriv (deriv (u q.1)) q.2) :=
  continuous_deriv_slice (contDiff_uncurry_deriv_slice hu)

end SliceDerivatives

/-- Time derivative of the spherical wave on the centre line: `∂ₜ (2F'(t)) = 2F''(t)`. -/
theorem deriv_sphericalWave_zero (F : ℝ → ℝ) (t : ℝ) :
    deriv (sphericalWave F 0) t = 2 * deriv (deriv F) t := by
  have heq : sphericalWave F 0 = fun t => 2 * deriv F t :=
    funext (sphericalWave_apply_zero F)
  rw [heq, deriv_const_mul_field]

/-- **The spherical wave solves the wave equation everywhere, including at the origin.**
For a `C³` profile the identity `∂ₜₜ u = Δ u` holds on the dense set `x ≠ 0`
(`sphericalWave_waveEq`) and both sides are continuous in `x` (`continuous_deriv_deriv_slice`
with `contDiff_uncurry_sphericalWave`, `Basics.continuous_laplacian_of_contDiff`), hence everywhere. -/
theorem sphericalWave_waveEq_all {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (x : E3) (t : ℝ) :
    deriv (deriv (sphericalWave F x)) t = Δ (fun y => sphericalWave F y t) x := by
  -- Both sides are continuous in x; they agree on {x | x ≠ 0} which is dense
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have huc : ContDiff ℝ 2 (Function.uncurry (sphericalWave F)) :=
    contDiff_uncurry_sphericalWave (m := 2) hF
  -- LHS is continuous in x
  have hLHS : Continuous (fun y : E3 => deriv (deriv (sphericalWave F y)) t) :=
    (continuous_deriv_deriv_slice huc).comp (continuous_id.prodMk continuous_const)
  -- RHS is continuous in x: the fixed-time slice is C²
  have hslice : ContDiff ℝ 2 (fun y : E3 => sphericalWave F y t) :=
    huc.comp (contDiff_id.prodMk contDiff_const)
  have hRHS : Continuous (fun y : E3 => Δ (fun z => sphericalWave F z t) y) := by
    have := Basics.continuous_laplacian_of_contDiff hslice
    rwa [show Heat.laplacian (fun y => sphericalWave F y t) =
      Δ (fun y => sphericalWave F y t) from
      funext (Basics.laplacian_eq_mathlib _)] at this
  -- They agree on the dense set {x | x ≠ 0}
  have hdense : Dense ({(0 : E3)}ᶜ : Set E3) := dense_compl_singleton 0
  have hagree : Set.EqOn (fun y => deriv (deriv (sphericalWave F y)) t)
      (fun y => Δ (fun z => sphericalWave F z t) y) {(0 : E3)}ᶜ :=
    fun y (hy : y ≠ 0) => sphericalWave_waveEq hF2 hy t
  exact congrFun (Continuous.ext_on hdense hLHS hRHS hagree) x

end Wave

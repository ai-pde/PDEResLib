import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic.FinCases
import PDE.Basics.Wave.WaveKirchhoff3D

/-!
# The Initial Value Problem for the 2D Wave Equation: Solution Formula

This file formalizes the solution formula for the initial value problem for the
wave equation in two space dimensions,

  `u_tt = c² Δu`,  `u(𝐱, 0) = φ(𝐱)`,  `u_t(𝐱, 0) = ψ(𝐱)`,  `𝐱 ∈ ℝ²`,

following Rustum Choksi's *Partial Differential Equations: A First Course*
(Theorem 4.2). The solution is given by the 2D Poisson expression

  `u(𝐱,t) = (2 / 4πct) ∬_{B(𝐱, ct)} (φ(𝐲) + ∇φ(𝐲)·(𝐲-𝐱) + t ψ(𝐲))
            / √(c²t² - |𝐲-𝐱|²) d𝐲`,

an integral over the *solid* disk `B(𝐱, ct)` — in contrast with Kirchhoff's
formula in 3D, which integrates over a sphere. The informal proof is the
*method of descent*: extend the data trivially to `ℝ³`, apply Kirchhoff's
formula, and evaluate the resulting sphere integral by parametrizing the two
hemispheres over their common projection, the disk `B(𝐱, ct)`.

## Main declarations

* `Wave.IsSolutionWaveIVP2D` — the classical-solution predicate for the 2D
  whole-space IVP.
* `Wave.poisson2D` — the 2D Poisson expression (the right-hand side of the
  solution formula).
* `Wave.IsSolutionWaveIVP2D.eq_poisson2D` — Theorem 4.2: every classical
  solution with smooth data is given by the 2D Poisson expression.

## Conventions

Space is `EuclideanSpace ℝ (Fin 2)`; functions of space-time are curried,
`u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ` with time as the second argument, and
time derivatives are one-variable `deriv`s with the space point frozen —
matching the convention of the 1D wave files. The spatial Laplacian is
Mathlib's `InnerProductSpace` Laplacian `Δ`, and `∇φ` is Mathlib's `gradient`.
Classical solutions are taken jointly `C²` on all of
`EuclideanSpace ℝ (Fin 2) × ℝ`, with the PDE imposed for `t > 0` and the data
read off at `t = 0`, as in the 1D IVP files.

## Reference

Theorem 4.2, ["Partial Differential Equations, A First Course"](https://bookstore.ams.org/amstext-54/)
by Rustum Choksi.
-/

open Real MeasureTheory InnerProductSpace Laplacian Module EuclideanSpace
open scoped RealInnerProductSpace

namespace Wave

/-- The plane `ℝ²` as a Euclidean space. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinate projection and embedding between ℝ² and ℝ³ -/

/-- The coordinate projection `ℝ³ → ℝ²`, `(x₁, x₂, x₃) ↦ (x₁, x₂)`,
as a continuous linear map. -/
noncomputable def coordProj : E3 →L[ℝ] E2 where
  toFun := fun x => (EuclideanSpace.equiv (ι := Fin 2) ℝ).symm (fun i => x (Fin.castSucc i))
  map_add' := fun _ _ => by ext; simp [EuclideanSpace.equiv]
  map_smul' := fun _ _ => by ext; simp [EuclideanSpace.equiv]
  cont := by
    apply continuous_induced_rng.mpr
    apply continuous_pi; intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous

@[simp] lemma coordProj_apply (x : E3) (i : Fin 2) :
    coordProj x i = x (Fin.castSucc i) := by
  simp [coordProj, EuclideanSpace.equiv]

/-- The embedding `ℝ² ↪ ℝ³`, `(x₁, x₂) ↦ (x₁, x₂, 0)`, as a continuous linear map. -/
noncomputable def coordEmbed : E2 →L[ℝ] E3 where
  toFun := fun x => (EuclideanSpace.equiv (ι := Fin 3) ℝ).symm
    (fun i => if h : (i : ℕ) ≤ 1 then x ⟨i.val, by omega⟩ else 0)
  map_add' := fun _ _ => by
    ext i; simp [EuclideanSpace.equiv]; split_ifs with h <;> simp
  map_smul' := fun _ _ => by
    ext i; simp [EuclideanSpace.equiv]
  cont := by
    apply continuous_induced_rng.mpr
    apply continuous_pi; intro i
    by_cases h : (i : ℕ) ≤ 1
    · exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨i.val, by omega⟩).continuous.congr
        (fun x => by simp [EuclideanSpace.equiv, h])
    · convert continuous_const (y := (0 : ℝ))
      simp [EuclideanSpace.equiv, h]

lemma coordProj_coordEmbed (x : E2) : coordProj (coordEmbed x) = x := by
  ext i
  simp only [coordProj_apply, coordEmbed, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, EuclideanSpace.equiv]
  simp [Fin.castSucc, Fin.castAdd, show (i : ℕ) ≤ 1 from by omega]

lemma coordEmbed_coordProj_sub (x y : E3) :
    coordProj y - coordProj x = coordProj (y - x) := by
  ext i; simp

/-! ### L1: Laplacian commutes with coordinate projection -/

lemma coordProj_basisFun_castSucc (i : Fin 2) :
    coordProj (basisFun (Fin 3) ℝ (Fin.castSucc i)) = basisFun (Fin 2) ℝ i := by
  ext j; simp [basisFun_apply, Fin.ext_iff, Fin.castSucc]

lemma coordProj_basisFun_last :
    coordProj (basisFun (Fin 3) ℝ (Fin.last 2)) = 0 := by
  ext j; simp [basisFun_apply, Fin.ext_iff]; omega

set_option maxHeartbeats 800000 in
/-- **L1: Laplacian of precomposition with the coordinate projection.**
For `f : ℝ² → ℝ` of class `C²`, `Δ(f ∘ P)(x) = Δf(P x)` where
`P : ℝ³ → ℝ²` is the coordinate projection. -/
theorem laplacian_comp_coordProj (f : E2 → ℝ)
    (hf : ContDiff ℝ 2 f) (x : E3) :
    Δ (f ∘ coordProj) x = Δ f (coordProj x) := by
  set b₃ := basisFun (Fin 3) ℝ
  set b₂ := basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ coordProj) b₃,
      laplacian_eq_iteratedFDeriv_orthonormalBasis f b₂]
  have hcomp : iteratedFDeriv ℝ 2 (f ∘ coordProj) x =
      (iteratedFDeriv ℝ 2 f (coordProj x)).compContinuousLinearMap
        (fun _ => coordProj) :=
    ContinuousLinearMap.iteratedFDeriv_comp_right coordProj hf x le_rfl
  have h_eq : ∀ (v w : E3),
      (iteratedFDeriv ℝ 2 (f ∘ coordProj) x) ![v, w] =
      (iteratedFDeriv ℝ 2 f (coordProj x)) ![coordProj v, coordProj w] := by
    intro v w
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext j; fin_cases j <;> rfl
  conv_lhs => simp only [h_eq]
  rw [Fin.sum_univ_castSucc, coordProj_basisFun_last,
    show (iteratedFDeriv ℝ 2 f (coordProj x)) ![0, 0] = 0 from
      (iteratedFDeriv ℝ 2 f (coordProj x)).map_coord_zero 0 rfl,
    add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [coordProj_basisFun_castSucc]

/-! ### L3: gradient inner product under projection -/

/-- **L3: gradient inner product under projection.**
`⟪gradient (φ ∘ P) y, v⟫ = ⟪gradient φ (P y), P v⟫`. -/
theorem inner_gradient_comp_coordProj (φ : E2 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (y v : E3) :
    ⟪gradient (φ ∘ coordProj) y, v⟫_ℝ =
      ⟪gradient φ (coordProj y), coordProj v⟫_ℝ := by
  simp only [inner_gradient_left]
  have hd : DifferentiableAt ℝ φ (coordProj y) :=
    hφ.differentiable (by norm_num) (coordProj y)
  have hchain : HasFDerivAt (φ ∘ ⇑coordProj)
      ((fderiv ℝ φ (coordProj y)).comp (↑coordProj)) y :=
    hd.hasFDerivAt.comp y coordProj.hasFDerivAt
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply]

/-- `u` is a classical solution of the initial value problem for the 2D wave
equation on the whole plane with wave speed `c`, initial displacement `φ`, and
initial velocity `ψ`:

  `u_tt = c² Δu` for `t > 0`,  `u(𝐱, 0) = φ(𝐱)`,  `u_t(𝐱, 0) = ψ(𝐱)`.

Here `u x t` is the displacement at the point `x ∈ ℝ²` and time `t`, `u` is
required to be `C²` jointly in `(x, t)`, and `Δ` is the spatial Laplacian. -/
structure IsSolutionWaveIVP2D (c : ℝ) (φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop where
  /-- The solution is twice continuously differentiable jointly in `(x, t)`. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  /-- The wave equation `u_tt = c² Δu` holds for positive times. -/
  waveEq : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 < t →
    deriv (deriv (u x)) t = c ^ 2 * Δ (fun y => u y t) x
  /-- Initial displacement: `u(𝐱, 0) = φ(𝐱)`. -/
  initPos : ∀ x : EuclideanSpace ℝ (Fin 2), u x 0 = φ x
  /-- Initial velocity: `u_t(𝐱, 0) = ψ(𝐱)`. -/
  initVel : ∀ x : EuclideanSpace ℝ (Fin 2), deriv (u x) 0 = ψ x

/-- **The 2D Poisson expression.** For wave speed `c`, initial displacement `φ`,
and initial velocity `ψ`, this is the right-hand side of the solution formula
for the 2D wave equation (Choksi (4.23)):

  `(2 / 4πct) ∬_{B(𝐱, ct)} (φ(𝐲) + ∇φ(𝐲)·(𝐲-𝐱) + t ψ(𝐲)) / √(c²t² - |𝐲-𝐱|²) d𝐲`,

a Lebesgue ("bulk") integral over the solid open disk of radius `ct`
centered at `𝐱`. -/
noncomputable def poisson2D (c : ℝ) (φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (2 / (4 * π * c * t)) *
    ∫ y in Metric.ball x (c * t),
      (φ y + ⟪gradient φ y, y - x⟫ + t * ψ y) / Real.sqrt (c ^ 2 * t ^ 2 - ‖y - x‖ ^ 2)

/-! ### L2: Lifting a 2D solution to a 3D solution -/

set_option maxHeartbeats 1600000 in
/-- **L2: Lifting a 2D solution to 3D.** If `u` solves the 2D wave IVP with
data `φ, ψ`, then `(x, t) ↦ u(P x, t)` solves the 3D wave IVP with
data `φ ∘ P, ψ ∘ P`. -/
theorem IsSolutionWaveIVP2D.lift
    {c : ℝ} {φ ψ : E2 → ℝ} {u : E2 → ℝ → ℝ}
    (hu : IsSolutionWaveIVP2D c φ ψ u) :
    IsSolutionWaveIVP3D c (φ ∘ coordProj) (ψ ∘ coordProj)
      (fun x t => u (coordProj x) t) where
  contDiff := hu.contDiff.comp (coordProj.contDiff.prodMap contDiff_id)
  waveEq := by
    intro x t ht
    rw [hu.waveEq (coordProj x) t ht]
    congr 1
    have hut : ContDiff ℝ 2 (fun z => u z t) :=
      hu.contDiff.comp (contDiff_id.prodMk contDiff_const)
    exact (laplacian_comp_coordProj _ hut x).symm
  initPos := fun x => hu.initPos (coordProj x)
  initVel := fun x => hu.initVel (coordProj x)

/-! ### L4: Sphere-to-disk integral collapse -/

/-- **L4: Sphere-to-disk integral collapse.** For continuous `G : ℝ² → ℝ`,
center `x₀ ∈ ℝ³`, and `ρ > 0`, the surface integral of `G(P y)` over the
sphere `∂B(x₀, ρ) ⊂ ℝ³` equals twice the disk integral with the descent
weight:
  `∫_{∂B(x₀,ρ)} G(P y) dσ(y) = 2 ∫_{B(P x₀, ρ)} G(z) · ρ/√(ρ²−‖z−P x₀‖²) dz`.

The factor `ρ/√(ρ² − ‖z − P x₀‖²)` is the Jacobian of the hemisphere
parametrization: each disk point is covered by exactly two sphere points
(upper and lower hemispheres), and the surface area element picks up the
factor `ρ/√(ρ² − r²)` where `r = ‖z − P x₀‖`.

This is proved by change of variables to center `0`, isometry transport
from `EuclideanSpace ℝ (Fin 3)` to the product model
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`, the hemisphere surface integrals
`surface_integral_upperHemisphere` / `surface_integral_lowerHemisphere`,
the sphere decomposition `sphere_eq_union_graphs`, and the
lintegral-to-Bochner transfer `integral_ball_polar_transfer`. -/
theorem integral_sphere_cylindrical_collapse
    {G : E2 → ℝ} (hG : Continuous G)
    (x₀ : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ y in Metric.sphere x₀ ρ, G (coordProj y) ∂surfaceArea =
      2 * ∫ z in Metric.ball (coordProj x₀) ρ,
        G z * (ρ / Real.sqrt (ρ ^ 2 - ‖z - coordProj x₀‖ ^ 2)) := by
  -- Step 1: Set up translated function G'(z) = G(z + coordProj x₀), centered at 0
  set G' : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => G (z + coordProj x₀) with hG'_def
  have hG' : Continuous G' := hG.comp (continuous_id.add continuous_const)
  -- Step 2: Translate sphere integral from center x₀ to center 0
  -- Using: map (· + x₀) surfaceArea = surfaceArea (translation invariance)
  have h_sa_mp : MeasurePreserving (· + x₀ : E3 → E3) surfaceArea surfaceArea := by
    refine ⟨(Homeomorph.addRight x₀).continuous.measurable, ?_⟩
    unfold surfaceArea
    have h := (isometry_add_right x₀).map_euclideanHausdorffMeasure (d := 2)
    rwa [Set.range_eq_univ.mpr (fun y => ⟨y - x₀, sub_add_cancel y x₀⟩),
      Measure.restrict_univ] at h
  have h_sa_emb : MeasurableEmbedding (· + x₀ : E3 → E3) :=
    (Homeomorph.addRight x₀).measurableEmbedding
  have h_sphere_pre : (· + x₀) ⁻¹' Metric.sphere x₀ ρ = Metric.sphere 0 ρ := by
    ext y; simp [dist_eq_norm]
  -- Use setIntegral_preimage_emb: ∫ x in f⁻¹' s, g(f x) ∂μ = ∫ y in s, g y ∂ν
  have h_sphere_cov := h_sa_mp.setIntegral_preimage_emb h_sa_emb
    (fun y => G (coordProj y)) (Metric.sphere x₀ ρ)
  rw [h_sphere_pre] at h_sphere_cov
  -- h_sphere_cov : ∫ x in sphere 0 ρ, G(coordProj(x + x₀)) ∂sA = ∫ y in sphere x₀ ρ, G(coordProj y) ∂sA
  -- Rewrite LHS using coordProj(x + x₀) = coordProj x + coordProj x₀ = G'(coordProj x)
  have h_sphere_translate :
      ∫ y in Metric.sphere x₀ ρ, G (coordProj y) ∂surfaceArea =
      ∫ y in Metric.sphere (0 : E3) ρ, G' (coordProj y) ∂surfaceArea := by
    rw [← h_sphere_cov]
    apply setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
    intro y _; simp only [hG'_def, map_add]
  -- Step 3: Translate ball integral from center coordProj x₀ to center 0
  have h_vol_mp : MeasurePreserving (· + coordProj x₀ : E2 → E2) volume volume := by
    refine ⟨(Homeomorph.addRight (coordProj x₀)).continuous.measurable, ?_⟩
    exact Measure.IsAddRightInvariant.map_add_right_eq_self _
  have h_vol_emb : MeasurableEmbedding (· + coordProj x₀ : E2 → E2) :=
    (Homeomorph.addRight (coordProj x₀)).measurableEmbedding
  have h_ball_pre : (· + coordProj x₀) ⁻¹' Metric.ball (coordProj x₀) ρ =
      Metric.ball 0 ρ := by ext z; simp [dist_eq_norm]
  have h_ball_cov := h_vol_mp.setIntegral_preimage_emb h_vol_emb
    (fun z => G z * (ρ / Real.sqrt (ρ ^ 2 - ‖z - coordProj x₀‖ ^ 2)))
    (Metric.ball (coordProj x₀) ρ)
  rw [h_ball_pre] at h_ball_cov
  have h_ball_translate :
      ∫ z in Metric.ball (coordProj x₀) ρ,
        G z * (ρ / Real.sqrt (ρ ^ 2 - ‖z - coordProj x₀‖ ^ 2)) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
        G' z * (ρ / Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2)) := by
    rw [← h_ball_cov]
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro z _; simp only [hG'_def, add_sub_cancel_right]
  rw [h_sphere_translate, h_ball_translate]
  -- Step 4: Transport sphere integral from E3 to EN 2 via E_to_EN2 isometry
  have h_en2_mp : MeasurePreserving E_to_EN2 surfaceArea
      (μHE[2] : Measure (GeneralizedGraphFull.EN 2)) := by
    refine ⟨E_to_EN2.continuous.measurable, ?_⟩
    unfold surfaceArea
    have h := E_to_EN2.isometry.map_euclideanHausdorffMeasure (d := 2)
    rw [Set.range_eq_univ.mpr E_to_EN2.surjective, Measure.restrict_univ] at h; exact h
  have h_en2_emb : MeasurableEmbedding E_to_EN2 :=
    E_to_EN2.toHomeomorph.measurableEmbedding
  have h_sphere_en2 : E_to_EN2 ⁻¹' Metric.sphere (0 : GeneralizedGraphFull.EN 2) ρ =
      Metric.sphere (0 : E3) ρ := by
    ext x; simp [dist_eq_norm]
  -- Key bridge: coordProj x = (WithLp.ofLp (E_to_EN2 x)).1
  have h_proj_fwd : ∀ x : E3,
      coordProj x = (WithLp.ofLp (E_to_EN2 x)).1 := fun x => by ext i; rfl
  have h_en2_cov := h_en2_mp.setIntegral_preimage_emb h_en2_emb
    (fun y => G' ((WithLp.ofLp y).1))
    (Metric.sphere (0 : GeneralizedGraphFull.EN 2) ρ)
  rw [h_sphere_en2] at h_en2_cov
  -- h_en2_cov : ∫ x in sphere(0:E3) ρ, G'((ofLp(E_to_EN2 x)).1) ∂sA = ∫ y in sphere(0:EN2) ρ, G'((ofLp y).1) ∂μHE
  have h_sphere_transport :
      ∫ y in Metric.sphere (0 : E3) ρ, G' (coordProj y) ∂surfaceArea =
      ∫ y in Metric.sphere (0 : GeneralizedGraphFull.EN 2) ρ,
        G' ((WithLp.ofLp y).1) ∂μHE[2] := by
    rw [show (fun y : E3 => G' (coordProj y)) =
      (fun y => G' ((WithLp.ofLp (E_to_EN2 y)).1)) from funext fun x => by rw [h_proj_fwd]]
    exact h_en2_cov
  -- Step 5: Apply integral_sphere_horizontal_collapse_EN2
  -- baseBall 2 ρ = Metric.ball 0 ρ in EM 2 = E2
  rw [h_sphere_transport]
  exact integral_sphere_horizontal_collapse_EN2 ρ hρ hG'

/-! ### Main theorem -/

set_option maxHeartbeats 4800000 in
/-- **Solution formula for the 2D wave equation** (Choksi, Theorem 4.2), general form.
If `c > 0`, the datum `φ` is `C¹`, `ψ` is continuous, and `u` is a classical solution of the
initial value problem for the 2D wave equation, then for every `𝐱 ∈ ℝ²` and
`t > 0`,

  `u(𝐱,t) = (2 / 4πct) ∬_{B(𝐱, ct)} (φ(𝐲) + ∇φ(𝐲)·(𝐲-𝐱) + t ψ(𝐲))
            / √(c²t² - |𝐲-𝐱|²) d𝐲`.

The informal proof is the method of descent from Kirchhoff's formula in 3D.  The data
regularity assumed here is exactly what the descent uses (`∇φ` continuous for the
sphere-to-disk collapse); it is implied by the `C²` regularity of the solution, see
`IsSolutionWaveIVP2D.eq_poisson2D'`. -/
theorem IsSolutionWaveIVP2D.eq_poisson2D_of_contDiff_one {c : ℝ} (hc : 0 < c)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : Continuous ψ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hu : IsSolutionWaveIVP2D c φ ψ u)
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    u x t = poisson2D c φ ψ x t := by
  -- Step 1: Lift to a 3D solution
  set u₃ : E3 → ℝ → ℝ := fun y s => u (coordProj y) s with hu₃_def
  set ι := (coordEmbed : E2 →L[ℝ] E3) with hι_def
  have hu₃ : IsSolutionWaveIVP3D c (φ ∘ coordProj) (ψ ∘ coordProj) u₃ := hu.lift
  have hct : 0 < c * t := mul_pos hc ht
  have hPι : coordProj (ι x) = x := coordProj_coordEmbed x
  have hval : u₃ (ι x) t = u x t := by simp [hu₃_def, hPι]
  -- Step 2: Apply Kirchhoff's formula to the lifted 3D solution
  rw [← hval, hu₃.eq_kirchhoff hc (ι x) ht]
  -- Step 3: Rewrite the integrand using L3
  set F : E2 → ℝ := fun z => φ z + ⟪gradient φ z, z - x⟫ + t * ψ z with hF_def
  have h_integrand : ∀ y : E3,
      (φ ∘ coordProj) y + ⟪gradient (φ ∘ coordProj) y, y - ι x⟫ +
        t * (ψ ∘ coordProj) y = F (coordProj y) := by
    intro y
    simp only [Function.comp_apply, hF_def]
    congr 1; congr 1
    rw [inner_gradient_comp_coordProj φ hφ y (y - ι x)]
    congr 1
    rw [show coordProj (y - ι x) = coordProj y - coordProj (ι x) from
      map_sub coordProj y (ι x), hPι]
  have hF_cont : Continuous F := by
    apply ((hφ.continuous).add ?_).add (continuous_const.mul hψ)
    have hgrad : Continuous (gradient φ) := by
      show Continuous fun x =>
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ φ x)
      exact (LinearIsometryEquiv.continuous _).comp (hφ.continuous_fderiv (by norm_num))
    exact hgrad.inner (continuous_id.sub continuous_const)
  -- Rewrite sphere integral
  have h_rw : ∫ y in Metric.sphere (ι x) (c * t),
        ((φ ∘ coordProj) y + ⟪gradient (φ ∘ coordProj) y, y - ι x⟫ +
          t * (ψ ∘ coordProj) y) ∂surfaceArea =
      ∫ y in Metric.sphere (ι x) (c * t), F (coordProj y) ∂surfaceArea :=
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun y _ => h_integrand y
  rw [h_rw]
  -- Step 4: Apply L4 (sphere-to-disk collapse)
  rw [integral_sphere_cylindrical_collapse hF_cont (ι x) hct, hPι]
  -- Step 5: Coefficient algebra
  unfold poisson2D
  -- Factor ct out of the disk integral
  simp_rw [show ∀ z : E2, F z * (c * t / Real.sqrt ((c * t) ^ 2 - ‖z - x‖ ^ 2)) =
      c * t * (F z / Real.sqrt ((c * t) ^ 2 - ‖z - x‖ ^ 2)) from fun z => by ring]
  rw [integral_const_mul, show (c * t) ^ 2 = c ^ 2 * t ^ 2 from by ring]
  have hcne : (c : ℝ) ≠ 0 := hc.ne'
  have htne : (t : ℝ) ≠ 0 := ht.ne'
  field_simp
  ring

/-- **Solution formula for the 2D wave equation** (Choksi, Theorem 4.2) for smooth data:
the special case of `eq_poisson2D_of_contDiff_one` in which `φ, ψ` are `C^∞`. -/
theorem IsSolutionWaveIVP2D.eq_poisson2D {c : ℝ} (hc : 0 < c)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hu : IsSolutionWaveIVP2D c φ ψ u)
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    u x t = poisson2D c φ ψ x t :=
  hu.eq_poisson2D_of_contDiff_one hc (hφ.of_le (by norm_cast)) hψ.continuous x ht

/-! ### Regularity of the data of a classical solution -/

/-- The initial displacement `φ = u(·, 0)` of a classical (`C²`) solution is `C²`. -/
theorem IsSolutionWaveIVP2D.contDiff_initPos {c : ℝ} {φ ψ : E2 → ℝ} {u : E2 → ℝ → ℝ}
    (hu : IsSolutionWaveIVP2D c φ ψ u) : ContDiff ℝ 2 φ := by
  have : φ = fun x => u x 0 := funext fun x => (hu.initPos x).symm
  rw [this]; exact hu.contDiff.comp (contDiff_id.prodMk contDiff_const)

/-! ### Zero initial displacement: Poisson's formula with only continuous velocity data -/

/-- The initial velocity `ψ = u_t(·, 0)` of a classical (`C²`) solution is continuous. -/
theorem IsSolutionWaveIVP2D.continuous_initVel {c : ℝ} {φ ψ : E2 → ℝ} {u : E2 → ℝ → ℝ}
    (hu : IsSolutionWaveIVP2D c φ ψ u) : Continuous ψ := by
  have : ψ = fun x => deriv (u x) 0 := funext fun x => (hu.initVel x).symm
  rw [this]
  have hd : ∀ x, DifferentiableAt ℝ (Function.uncurry u) (x, 0) :=
    fun x => hu.contDiff.differentiable (by norm_num) (x, 0)
  have heq : (fun x => deriv (u x) 0) = fun x =>
      fderiv ℝ (Function.uncurry u) (x, 0) (0, 1) := by
    funext x
    have hline : HasDerivAt (fun τ : ℝ => ((x : E2), τ)) (0, 1) (0 : ℝ) :=
      (hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)
    have h := (hd x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    simp only [Function.uncurry, Function.comp_def] at h
    exact h.deriv
  rw [heq]
  exact ((hu.contDiff.continuous_fderiv (by norm_num)).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

/-- **Solution formula for the 2D wave equation without data hypotheses**: every classical
solution of the 2D wave IVP is given by the Poisson expression for `t > 0`; the regularity of
the data needed by the method of descent (`φ ∈ C¹`, `ψ` continuous) is extracted from the `C²`
regularity of the solution. -/
theorem IsSolutionWaveIVP2D.eq_poisson2D' {c : ℝ} (hc : 0 < c) {φ ψ : E2 → ℝ} {u : E2 → ℝ → ℝ}
    (hu : IsSolutionWaveIVP2D c φ ψ u) (x : E2) {t : ℝ} (ht : 0 < t) :
    u x t = poisson2D c φ ψ x t :=
  hu.eq_poisson2D_of_contDiff_one hc (hu.contDiff_initPos.of_le (by norm_num))
    hu.continuous_initVel x ht

set_option maxHeartbeats 1600000 in
/-- **Poisson's formula for zero initial displacement.** If `c > 0` and `u` is a classical
solution of the 2D wave IVP with `u(𝐱,0) = 0` and `u_t(𝐱,0) = ψ(𝐱)`, then for `t > 0`

  `u(𝐱,t) = (1 / 2πc) ∬_{B(𝐱, ct)} ψ(𝐲) / √(c²t² − |𝐲−𝐱|²) d𝐲`.

Unlike `eq_poisson2D`, no smoothness of the data is assumed: with `φ = 0` the gradient
term vanishes and only the continuity of `ψ`, which follows from the `C²` regularity of the
solution, is needed. Proved by the method of descent (lift, Kirchhoff's formula,
`integral_sphere_cylindrical_collapse`). -/
theorem IsSolutionWaveIVP2D.eq_poisson2D_of_initPos_zero {c : ℝ} (hc : 0 < c)
    {ψ : E2 → ℝ} {u : E2 → ℝ → ℝ} (hu : IsSolutionWaveIVP2D c (fun _ => 0) ψ u)
    (x : E2) {t : ℝ} (ht : 0 < t) :
    u x t = (1 / (2 * π * c)) *
      ∫ y in Metric.ball x (c * t), ψ y / Real.sqrt (c ^ 2 * t ^ 2 - ‖y - x‖ ^ 2) := by
  have hψ : Continuous ψ := hu.continuous_initVel
  set u₃ : E3 → ℝ → ℝ := fun y s => u (coordProj y) s with hu₃_def
  set ι := (coordEmbed : E2 →L[ℝ] E3) with hι_def
  have hu₃ : IsSolutionWaveIVP3D c ((fun _ => 0) ∘ coordProj) (ψ ∘ coordProj) u₃ := hu.lift
  have hct : 0 < c * t := mul_pos hc ht
  have hPι : coordProj (ι x) = x := coordProj_coordEmbed x
  have hval : u₃ (ι x) t = u x t := by simp [hu₃_def, hPι]
  rw [← hval, hu₃.eq_kirchhoff hc (ι x) ht]
  have h_integrand : ∀ y : E3,
      ((fun _ => (0:ℝ)) ∘ coordProj) y + ⟪gradient ((fun _ => (0:ℝ)) ∘ coordProj) y, y - ι x⟫ +
        t * (ψ ∘ coordProj) y = (fun z => t * ψ z) (coordProj y) := by
    intro y
    have hg : gradient ((fun _ : E2 => (0:ℝ)) ∘ coordProj) y = 0 := gradient_fun_const y 0
    rw [hg, inner_zero_left]
    simp only [Function.comp_apply, zero_add]
  have hF_cont : Continuous (fun z : E2 => t * ψ z) := continuous_const.mul hψ
  have h_rw : ∫ y in Metric.sphere (ι x) (c * t),
        (((fun _ => (0:ℝ)) ∘ coordProj) y + ⟪gradient ((fun _ => (0:ℝ)) ∘ coordProj) y, y - ι x⟫ +
          t * (ψ ∘ coordProj) y) ∂surfaceArea =
      ∫ y in Metric.sphere (ι x) (c * t), (fun z => t * ψ z) (coordProj y) ∂surfaceArea :=
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun y _ => h_integrand y
  rw [h_rw, integral_sphere_cylindrical_collapse hF_cont (ι x) hct, hPι]
  simp_rw [show ∀ z : E2, (fun z => t * ψ z) z * (c * t / Real.sqrt ((c * t) ^ 2 - ‖z - x‖ ^ 2)) =
      (c * t * t) * (ψ z / Real.sqrt ((c * t) ^ 2 - ‖z - x‖ ^ 2)) from fun z => by ring]
  rw [integral_const_mul, show (c * t) ^ 2 = c ^ 2 * t ^ 2 from by ring]
  have hcne : (c : ℝ) ≠ 0 := hc.ne'
  have htne : (t : ℝ) ≠ 0 := ht.ne'
  field_simp
  ring

end Wave

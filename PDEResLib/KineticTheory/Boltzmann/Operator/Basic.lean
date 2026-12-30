import PDEResLib.KineticTheory.Foundations.Basic.MaxwellianMoments
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The Boltzmann collision operator: collision geometry and kernels

For pre-collisional velocities `v, v⋆` and a unit vector `σ`, the post-collisional velocities in
the **σ-representation** are

  `v' = (v + v⋆)/2 + |v − v⋆|/2 σ`,   `v⋆' = (v + v⋆)/2 − |v − v⋆|/2 σ`.

A **collision kernel** `B(z, σ) = Φ(|z|) b(⟪ẑ, σ⟫)` has a kinetic part `Φ` and an angular part
`b`. The collision operator is defined in weak form, formally

  `⟨Q(f, g), φ⟩ = ∫∫∫ B(v − v⋆, σ) f(v⋆) g(v) (φ(v') − φ(v)) dσ dv⋆ dv`.

This integral converges absolutely only under an angular cutoff (`Cutoff.weakCollision`); the
general definition, in cancellation form, is `weakCollision` in `Boltzmann/Operator/WeakForm`.
Angular cutoff (`Boltzmann/Cutoff`) and non-cutoff (`Boltzmann/NonCutoff`) kernels are classes of
`CollisionKernel`.

## Main definitions

* `postVel v vs σ`, `postVelStar v vs σ`: the post-collisional velocities;
* `sphereMeasure d`: surface measure on `S^{d−1}`;
* `CollisionKernel d`, `CollisionKernel.B`.

## Main statements

* `postVel_add_postVelStar`: conservation of momentum;
* `norm_sq_postVel_add`: conservation of energy;
* `norm_postVel_sub_postVelStar`: `|v' − v⋆'| = |v − v⋆|`.
-/

open MeasureTheory Real Metric

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The post-collisional velocity `v' = (v + v⋆)/2 + |v − v⋆|/2 σ`. -/
def postVel (v vs σ : Vel d) : Vel d := (1 / 2 : ℝ) • (v + vs) + (‖v - vs‖ / 2) • σ

/-- The post-collisional velocity `v⋆' = (v + v⋆)/2 − |v − v⋆|/2 σ`. -/
def postVelStar (v vs σ : Vel d) : Vel d := (1 / 2 : ℝ) • (v + vs) - (‖v - vs‖ / 2) • σ

/-- Surface measure on the unit sphere `S^{d−1}`. -/
def sphereMeasure (d : ℕ) : Measure (sphere (0 : Vel d) 1) := (volume : Measure (Vel d)).toSphere

/-- `sphereMeasure d` has finite total mass. -/
instance (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  unfold sphereMeasure
  infer_instance

/-- A collision kernel `B(z, σ) = Φ(|z|) b(⟪ẑ, σ⟫)`. -/
structure CollisionKernel (d : ℕ) where
  /-- The kinetic part `Φ(|v − v⋆|)`. -/
  kin : ℝ → ℝ
  /-- The angular part `b(cos θ)`. -/
  ang : ℝ → ℝ
  /-- For every `r`, `kin r` is nonnegative. -/
  kin_nonneg : ∀ r, 0 ≤ kin r
  /-- For every `s`, `ang s` is nonnegative. -/
  ang_nonneg : ∀ s, 0 ≤ ang s

/-- The collision kernel `B(z, σ) = Φ(|z|) b(⟪z, σ⟫/|z|)`. -/
def CollisionKernel.B (K : CollisionKernel d) (z σ : Vel d) : ℝ :=
  K.kin ‖z‖ * K.ang (⟪z, σ⟫ / ‖z‖)

/-- Assume `a` is continuous, `b` is continuous, and `c` is continuous. Then the map `fun x ↦
KineticTheory.Boltzmann.postVel (a x) (b x) (c x)` is continuous. -/
@[fun_prop]
theorem _root_.Continuous.postVel {α : Type*} [TopologicalSpace α] {a b c : α → Vel d}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x ↦ KineticTheory.Boltzmann.postVel (a x) (b x) (c x) := by
  unfold KineticTheory.Boltzmann.postVel
  fun_prop

/-- Assume `a` is continuous, `b` is continuous, and `c` is continuous. Then the map `fun x ↦
KineticTheory.Boltzmann.postVelStar (a x) (b x) (c x)` is continuous. -/
@[fun_prop]
theorem _root_.Continuous.postVelStar {α : Type*} [TopologicalSpace α] {a b c : α → Vel d}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x ↦ KineticTheory.Boltzmann.postVelStar (a x) (b x) (c x) := by
  unfold KineticTheory.Boltzmann.postVelStar
  fun_prop

/-- `K.B z σ` is nonnegative. -/
theorem CollisionKernel.B_nonneg (K : CollisionKernel d) (z σ : Vel d) : 0 ≤ K.B z σ :=
  mul_nonneg (K.kin_nonneg _) (K.ang_nonneg _)

/-- Assume `K.kin` is measurable, `K.ang` is measurable, `a` is measurable, and `c` is measurable.
Then the map `fun x ↦ K.B (a x) (c x)` is measurable. -/
theorem CollisionKernel.measurable_B_comp (K : CollisionKernel d) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {α : Type*} [MeasurableSpace α] {a c : α → Vel d}
    (ha : Measurable a) (hc : Measurable c) : Measurable fun x ↦ K.B (a x) (c x) :=
  (hk.comp ha.norm).mul (hb.comp
    ((continuous_inner.measurable.comp (ha.prodMk hc)).div ha.norm))

variable {v vs σ : Vel d}

/-- Conservation of momentum. -/
theorem postVel_add_postVelStar (v vs σ : Vel d) :
    postVel v vs σ + postVelStar v vs σ = v + vs := by
  simp only [postVel, postVelStar]
  module

/-- Conservation of energy. -/
theorem norm_sq_postVel_add (hσ : ‖σ‖ = 1) :
    ‖postVel v vs σ‖ ^ 2 + ‖postVelStar v vs σ‖ ^ 2 = ‖v‖ ^ 2 + ‖vs‖ ^ 2 := by
  have hd : ‖v - vs‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, vs⟫ + ‖vs‖ ^ 2 := norm_sub_sq_real v vs
  have hσ2 : ⟪σ, σ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hσ]; norm_num
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (postVelStar v vs σ),
    ← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq vs]
  simp only [postVel, postVelStar, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hσ2]
  rw [real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq vs]
  have hc : ⟪v, vs⟫ = ⟪vs, v⟫ := real_inner_comm _ _
  linear_combination (1 / 2 : ℝ) * hd - (1 / 2 : ℝ) * hc

/-- If `‖σ‖ = 1`, then the norm of `postVel v vs σ - postVelStar v vs σ` equals the norm of `v -
vs`. -/
theorem norm_postVel_sub_postVelStar (hσ : ‖σ‖ = 1) :
    ‖postVel v vs σ - postVelStar v vs σ‖ = ‖v - vs‖ := by
  have h : postVel v vs σ - postVelStar v vs σ = ‖v - vs‖ • σ := by
    simp only [postVel, postVelStar]
    module
  rw [h, norm_smul, hσ, mul_one, norm_norm]

section ProductIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An iterated integral over `ℝᵈ × ℝᵈ × S^{d−1}` of an integrable function is the integral over
the product measure. -/
theorem integral_integral_integral_eq_integral_prod
    {F : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E}
    (hF : Integrable F (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d))) :
    ∫ v, ∫ vs, ∫ σ, F ((v, vs), σ) ∂(sphereMeasure d) =
      ∫ x, F x ∂(((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) := by
  rw [integral_prod F hF, integral_prod _ hF.integral_prod_left]

/-- The outer integrand of an integrable function on `ℝᵈ × ℝᵈ × S^{d−1}` is integrable. -/
theorem integrable_integral_integral_of_integrable_prod
    {F : (Vel d × Vel d) × sphere (0 : Vel d) 1 → E}
    (hF : Integrable F (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d))) :
    Integrable (fun v ↦ ∫ vs, ∫ σ, F ((v, vs), σ) ∂(sphereMeasure d)) :=
  hF.integral_prod_left.integral_prod_left

end ProductIntegrals

end KineticTheory.Boltzmann

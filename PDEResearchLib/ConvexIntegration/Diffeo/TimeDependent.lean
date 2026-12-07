import PDEResearchLib.ConvexIntegration.Diffeo.Pullback
import PDEResearchLib.ConvexIntegration.Transport.SpaceTime
import PDEResearchLib.ConvexIntegration.Operators.BilinearAntidivergence
import PDEResearchLib.ConvexIntegration.Transport.SmoothFamilies

/-!
# Smooth time-dependent families of volume-preserving diffeomorphisms

Convex-integration schemes with Lagrangian corrections use a diffeomorphism `Φ(t)` for every time
`t`, depending smoothly on `t` (typically the inverse flow map of the current velocity field).
`Torus.SFlow ι` is such a family: `Φ t : SDiff ι` for every `t ∈ ℝ`, with `(t, x) ↦ Φ t x` and
`(t, y) ↦ (Φ t)⁻¹ y` jointly smooth.

Main results:

* `SFlow.isSmoothPeriodic_comp`, `SFlow.isSmoothPeriodic_pullback`,
  `SFlow.isSmoothPeriodic_pushforward`: composition with `Φ`, pullback of vector fields by `Φ` and
  push-forward of vector fields by `Φ` preserve the class `IsSmoothPeriodic` of smooth periodic
  space-time functions;
* `SFlow.fderiv_slice_apply`, `SFlow.dt_comp`: the chain rule
  `∂ₜ[θ(t, Φ(t, x))] = (∂ₜθ)(t, Φ(t, x)) + Dθ(t)(Φ(t, x))[∂ₜΦ(t, x)]`;
* `SFlow.dt_add_div_comp` — **the transport identity**: if `Φ` is transported by a
  divergence-free field `u`, i.e. `∂ₜΦ + DΦ u = 0`, then
  `∂ₜϑ + div(ϑ u) = (∂ₜθ) ∘ Φ` for `ϑ(t, x) = θ(t, Φ(t, x))`. This is the mechanism by which the
  flow maps of Modena–Székelyhidi (2019), Section 2.3, absorb the transport term;
* `SFlow.exists_bound_normD`, `SFlow.exists_bound_normDinv`, `SFlow.exists_bound_normD2inv`: the
  norms `‖DΦ(t)‖_{C⁰}`, `‖DΨ(t)‖_{C⁰}`, `‖D²Ψ(t)‖_{C⁰}` are bounded on compact time intervals.
-/

open MeasureTheory Set Filter Topology ConvexIntegration
open scoped ENNReal ContDiff

/-! ### Bounds for smooth periodic families -/

namespace ConvexIntegration.IsSmoothPeriodic

open Torus

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ConvexIntegration.IsSmoothPeriodic

namespace Torus

/-! ### The structure -/

variable {ι : Type*} [Fintype ι]

/-- A **smooth family of volume-preserving diffeomorphisms** of `𝕋^ι`: `Φ t : SDiff ι` for every
`t`, with `(t, x) ↦ Φ t x` and `(t, y) ↦ (Φ t)⁻¹ y` jointly `C^∞`. -/
structure SFlow (ι : Type*) [Fintype ι] where
  /-- the diffeomorphism at time `t` -/
  toFun : ℝ → SDiff ι
  /-- `fun p : ℝ × (ι → ℝ) => toFun p.1 p.2` is smooth. -/
  contDiff_toFun : ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => toFun p.1 p.2
  /-- `fun p : ℝ × (ι → ℝ) => (toFun p.1).invFun p.2` is smooth. -/
  contDiff_invFun : ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => (toFun p.1).invFun p.2

namespace SFlow

/-- Elements of `SFlow ι` can be evaluated as functions of type `ℝ → SDiff ι`. -/
instance : CoeFun (SFlow ι) fun _ => ℝ → SDiff ι := ⟨SFlow.toFun⟩

variable (Φ : SFlow ι)

/-- The family of inverses `Ψ t = (Φ t)⁻¹`, again a smooth family. -/
def symm : SFlow ι where
  toFun t := (Φ t).symm
  contDiff_toFun := Φ.contDiff_invFun
  contDiff_invFun := Φ.contDiff_toFun

/-- `Φ.symm t` equals `(Φ t).symm`. -/
@[simp] theorem symm_apply (t : ℝ) : Φ.symm t = (Φ t).symm := rfl

/-- `Φ t x`, as a map of space-time. -/
theorem contDiff_uncurry : ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => Φ p.1 p.2 := Φ.contDiff_toFun

/-- The spatial derivative of a slice of a jointly differentiable map. -/
theorem fderiv_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × (ι → ℝ) → E} (hF : Differentiable ℝ F) (t : ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun y => F (t, y)) x = (fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) := by
  have h := ((hF (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x))
  exact h.fderiv

/-- `(t, x) ↦ DΦ(t)(x)` is jointly smooth. -/
theorem contDiff_fderiv : ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => fderiv ℝ (Φ p.1) p.2 := by
  have hd : Differentiable ℝ fun p : ℝ × (ι → ℝ) => Φ p.1 p.2 :=
    Φ.contDiff_uncurry.differentiable (by simp)
  have e : (fun p : ℝ × (ι → ℝ) => fderiv ℝ (Φ p.1) p.2)
      = fun p => (fderiv ℝ (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) := by
    funext p
    exact fderiv_slice_eq (F := fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) hd p.1 p.2
  rw [e]
  exact (Φ.contDiff_uncurry.fderiv_right (by simp)).clm_comp contDiff_const

/-- `(t, y) ↦ DΨ(t)(y)` is jointly smooth. -/
theorem contDiff_fderiv_invFun :
    ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => fderiv ℝ (Φ p.1).invFun p.2 :=
  Φ.symm.contDiff_fderiv

/-- `(t, y) ↦ D²Ψ(t)(y)` is jointly smooth. -/
theorem contDiff_fderiv_fderiv_invFun :
    ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => fderiv ℝ (fderiv ℝ (Φ p.1).invFun) p.2 := by
  have hd : Differentiable ℝ fun p : ℝ × (ι → ℝ) => fderiv ℝ (Φ p.1).invFun p.2 :=
    Φ.contDiff_fderiv_invFun.differentiable (by simp)
  have e : (fun p : ℝ × (ι → ℝ) => fderiv ℝ (fderiv ℝ (Φ p.1).invFun) p.2)
      = fun p => (fderiv ℝ (fun p : ℝ × (ι → ℝ) => fderiv ℝ (Φ p.1).invFun p.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) := by
    funext p
    exact fderiv_slice_eq (F := fun p : ℝ × (ι → ℝ) => fderiv ℝ (Φ p.1).invFun p.2) hd p.1 p.2
  rw [e]
  exact (Φ.contDiff_fderiv_invFun.fderiv_right (by simp)).clm_comp contDiff_const

/-! ### Smoothness of compositions, pullbacks and push-forwards -/

section smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(t, x) ↦ θ(t, Φ(t, x))` is smooth periodic for smooth periodic `θ`. -/
theorem isSmoothPeriodic_comp {θ : ℝ → (ι → ℝ) → E} (hθ : IsSmoothPeriodic θ) :
    IsSmoothPeriodic fun t x => θ t (Φ t x) where
  contDiff := hθ.contDiff.comp (contDiff_fst.prodMk Φ.contDiff_uncurry)
  periodic t := (Φ t).isPeriodic_comp (hθ.periodic t)

/-- `(t, y) ↦ θ(t, Ψ(t, y))` is smooth periodic for smooth periodic `θ`. -/
theorem isSmoothPeriodic_comp_invFun {θ : ℝ → (ι → ℝ) → E} (hθ : IsSmoothPeriodic θ) :
    IsSmoothPeriodic fun t y => θ t ((Φ t).invFun y) :=
  Φ.symm.isSmoothPeriodic_comp hθ

/-- The pullback `(t, x) ↦ (Φ t)^* (B t) (x)` of a smooth periodic family of vector fields is
smooth periodic. -/
theorem isSmoothPeriodic_pullback {B : ℝ → (ι → ℝ) → ι → ℝ} (hB : IsSmoothPeriodic B) :
    IsSmoothPeriodic fun t => (Φ t).pullback (B t) where
  contDiff := by
    show ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) =>
      fderiv ℝ (Φ p.1).invFun (Φ p.1 p.2) (B p.1 (Φ p.1 p.2))
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (ι → ℝ) => ((p.1, Φ p.1 p.2) : ℝ × (ι → ℝ)) :=
      contDiff_fst.prodMk Φ.contDiff_uncurry
    exact (Φ.contDiff_fderiv_invFun.comp h1).clm_apply (hB.contDiff.comp h1)
  periodic t := (Φ t).isPeriodic_pullback (hB.periodic t)

/-- The push-forward `(t, y) ↦ DΦ(t)(Ψ y) R(t, Ψ y)` of a smooth periodic family of vector fields
is smooth periodic; it is the pullback by the inverse family. -/
theorem isSmoothPeriodic_pushforward {R : ℝ → (ι → ℝ) → ι → ℝ} (hR : IsSmoothPeriodic R) :
    IsSmoothPeriodic fun t y => fderiv ℝ (Φ t) ((Φ t).invFun y) (R t ((Φ t).invFun y)) :=
  Φ.symm.isSmoothPeriodic_pullback hR

end smooth

/-! ### The chain rule in time -/

section chain

/-- The spatial derivative of a slice: `Dθ(t)(y)[v] = Dθ(t, y)[(0, v)]`. -/
theorem fderiv_slice_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ → (ι → ℝ) → E} (hθ : Differentiable ℝ (Function.uncurry θ)) (t : ℝ) (y v : ι → ℝ) :
    fderiv ℝ (θ t) y v = fderiv ℝ (Function.uncurry θ) (t, y) (0, v) := by
  have h := fderiv_slice_eq (F := Function.uncurry θ) hθ t y
  have e : (fun y => Function.uncurry θ (t, y)) = θ t := rfl
  rw [e] at h
  rw [h]
  rfl

/-- **Chain rule in time**: `∂ₜ[θ(t, Φ(t, x))] = (∂ₜθ)(t, Φ(t, x)) + Dθ(t)(Φ(t, x))[∂ₜΦ(t, x)]`. -/
theorem dt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ → (ι → ℝ) → E}
    (hθ : IsSmoothPeriodic θ) (t : ℝ) (x : ι → ℝ) :
    dt (fun t x => θ t (Φ t x)) t x
      = dt θ t (Φ t x) + fderiv ℝ (θ t) (Φ t x) (dt (fun t x => Φ t x) t x) := by
  have hd : Differentiable ℝ (Function.uncurry θ) := hθ.contDiff.differentiable (by simp)
  have hΦt : HasDerivAt (fun s => Φ s x) (dt (fun t x => Φ t x) t x) t :=
    ((Φ.contDiff_uncurry.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      t).hasDerivAt
  have hc : HasDerivAt (fun s : ℝ => ((s, Φ s x) : ℝ × (ι → ℝ)))
      ((1 : ℝ), dt (fun t x => Φ t x) t x) t := (hasDerivAt_id t).prodMk hΦt
  have h := (hd (t, Φ t x)).hasFDerivAt.comp_hasDerivAt t hc
  have e0 : dt (fun t x => θ t (Φ t x)) t x
      = deriv (Function.uncurry θ ∘ fun s => ((s, Φ s x) : ℝ × (ι → ℝ))) t := rfl
  rw [e0, h.deriv]
  have e1 : ((1 : ℝ), dt (fun t x => Φ t x) t x) = ((1 : ℝ), (0 : ι → ℝ))
      + ((0 : ℝ), dt (fun t x => Φ t x) t x) := by simp
  rw [e1, map_add, ← hθ.dt_eq_fderiv t (Φ t x), ← fderiv_slice_apply hd]

end chain

/-! ### The transport identity -/

section transport

variable {d : ℕ} (Φ : SFlow (Fin d))

/-- `div (f u) = Df[u]` for a divergence-free `u`. -/
theorem div_smul_eq_fderiv {f : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → Fin d → ℝ}
    (hf : Differentiable ℝ f) (hu : Differentiable ℝ u) (hdiv : ∀ x, div u x = 0)
    (x : Fin d → ℝ) : div (fun y => f y • u y) x = fderiv ℝ f x (u x) := by
  have h : div (fun y => f y • u y) x = grad f x ⬝ᵥ u x + f x * div u x :=
    congrFun (div_smul hf hu) x
  rw [h, hdiv x, mul_zero, add_zero, fderiv_apply_eq_sum_pd]
  simp only [dotProduct, grad_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The transport identity.** Let `u` be smooth and divergence free, and let `Φ` be transported
by `u` at every time `t` where `θ(t) ≠ 0`: `∂ₜΦ + DΦ u = 0`. Then for `ϑ(t, x) = θ(t, Φ(t, x))`,
`∂ₜϑ + div (ϑ u) = (∂ₜθ)(t, Φ(t, x))`. -/
theorem dt_add_div_comp {θ : ℝ → (Fin d → ℝ) → ℝ} (hθ : IsSmoothPeriodic θ)
    {u : ℝ → (Fin d → ℝ) → Fin d → ℝ} (hu : IsSmoothPeriodic u) (hdiv : ∀ t x, div (u t) x = 0)
    (htr : ∀ t, θ t = 0 ∨ ∀ x, dt (fun t x => Φ t x) t x + fderiv ℝ (Φ t) x (u t x) = 0)
    (t : ℝ) (x : Fin d → ℝ) :
    dt (fun t x => θ t (Φ t x)) t x + div (fun y => θ t (Φ t y) • u t y) x = dt θ t (Φ t x) := by
  have hθd : Differentiable ℝ (θ t) := (hθ.contDiff_slice t).differentiable (by simp)
  have hcomp : Differentiable ℝ fun y => θ t (Φ t y) := hθd.comp (Φ t).differentiable
  have hud : Differentiable ℝ (u t) := (hu.contDiff_slice t).differentiable (by simp)
  rw [Φ.dt_comp hθ t x, div_smul_eq_fderiv hcomp hud (hdiv t) x, (Φ t).fderiv_comp_apply hθd x,
    ContinuousLinearMap.comp_apply, add_assoc, ← map_add]
  rcases htr t with h | h
  · have : fderiv ℝ (θ t) = 0 := by rw [h]; exact fderiv_const (0 : ℝ)
    simp [this]
  · rw [h x, map_zero, add_zero]

end transport

/-! ### Uniform bounds on compact time intervals -/

section bounds

/-- There exists `K` such that `K` is nonnegative and for every `t ∈ Icc a b`, `(Φ t).normD` is
bounded above by `K`. -/
theorem exists_bound_normD (a b : ℝ) : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, (Φ t).normD ≤ K := by
  have hF : IsSmoothPeriodic fun t x => fderiv ℝ (Φ t) x :=
    ⟨Φ.contDiff_fderiv, fun t => (Φ t).isPeriodic_fderiv⟩
  exact hF.exists_bound_supNorm a b

/-- There exists `K` such that `K` is nonnegative and for every `t ∈ Icc a b`, `(Φ t).normDinv` is
bounded above by `K`. -/
theorem exists_bound_normDinv (a b : ℝ) : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, (Φ t).normDinv ≤ K :=
  Φ.symm.exists_bound_normD a b

/-- There exists `K` such that `K` is nonnegative and for every `t ∈ Icc a b`, `(Φ t).normD2inv`
is bounded above by `K`. -/
theorem exists_bound_normD2inv (a b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, (Φ t).normD2inv ≤ K := by
  have hF : IsSmoothPeriodic fun t y => fderiv ℝ (fderiv ℝ (Φ t).invFun) y :=
    ⟨Φ.contDiff_fderiv_fderiv_invFun, fun t => (Φ t).symm.isPeriodic_fderiv.fderiv⟩
  exact hF.exists_bound_supNorm a b

end bounds

end SFlow

end Torus

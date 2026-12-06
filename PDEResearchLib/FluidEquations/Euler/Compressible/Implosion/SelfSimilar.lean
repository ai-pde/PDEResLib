import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.Profile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-similar compressible Euler (BCGJVY §2.1–2.2)

Bedrossian–Chen–Gualdani–Ji–Vicol–Yang (arXiv 2602.05981, "BCGJVY") work with the full
compressible Euler equations for a monatomic gas (`κ = 5/3`) in self-similar variables

  `s = −log(1 − t)`,   `X = x / (1 − t)^{c_x}`,   `c_x = c_v + 1`                     (2.1)

(the velocity variable `V = v/(1 − t)^{c_v}` only matters on the kinetic side). Taking moments of
the kinetic ansatz `f = (1 − t)^{c_f} F(s, X, V)`, the physical hydrodynamic fields are

  `ρ = (1 − t)^{c_f + 3c_v} ρ̂(s, X)`,   `u = (1 − t)^{c_v} Û(s, X)`,
  `p = (1 − t)^{c_f + 5c_v} P̂(s, X)`.

This file proves, pointwise for classical fields:

* **(a)** `resRhoPhys_ansatz`, `resVelPhys_ansatz`, `resPresPhys_ansatz`,
  `isEulerAt_ansatz_iff`: the physical compressible Euler equations (primitive form, `κ = 5/3`)

    `∂ₜρ + u·∇ρ + ρ∇·u = 0`,  `∂ₜu + (u·∇)u + ρ⁻¹∇p = 0`,  `∂ₜp + u·∇p + (5/3)p∇·u = 0`

  hold at `(t, x)` (`t < 1`) iff the self-similar system (2.6b) holds at `(s, X)`:

    `[∂ₛ + (c_x X + U)·∇]ρ + ρ(∇·U) = (c_f + 3c_v)ρ`,
    `[∂ₛ + (c_x X + U)·∇]U + ρ⁻¹∇P = c_v U`,
    `[∂ₛ + (c_x X + U)·∇]P + (5/3)P(∇·U) = (c_f + 5c_v)P`;

  in fact each physical residual is an explicit positive power of `1 − t` times the self-similar
  one. Conversely every physical field is the ansatz of its self-similar transform
  (`physScalar_ssScalar`, `physVector_ssVector`), so the equivalence covers all fields:
  `isEulerAt_iff_ss` (physical Euler at `(t, x)` ⇔ (2.6b) for the transformed fields at `(s, X)`).
* **(b)** `isSelfSimilarEulerAt_iff_isUCBSystemAt`: for `ρ, P > 0`, (2.6b) is equivalent to the
  `(U, C, B)` system (2.8) with `κ = 5/3`,

    `[∂ₛ + (c_x X + U)·∇]C + (1/3)C(∇·U) = c_v C`,
    `[∂ₛ + (c_x X + U)·∇]U + 3C∇C = c_v U + (9/10)C²∇B/B`,
    `[∂ₛ + (c_x X + U)·∇]B = −(2/3)c_f B`,

  where `C = √(κP/ρ) = ρ^{(κ−1)/2}B^{1/2}` (sound speed (2.7b), `soundOf`) and `B = κPρ^{−κ}`
  (pseudo-entropy (2.7a), `entropyOf`).
* **(c)** `isUCBSystemAt_one_iff`: with `B ≡ 1`, `c_f = 0`, (2.8) is the isentropic system (2.9);
  `ImplodingProfile.isIsentropicAt` and `ImplodingProfile.isSelfSimilarEulerAt`: the imploding
  profile is a stationary solution of (2.9), and `(ρ̄, Ū, P̄) = (C̄³, Ū, (3/5)C̄⁵)` (2.12c) a
  stationary solution of (2.6b) with `c_f = 0`.

Auxiliary: first-order jets `jetCLM` (the derivative of a field on `ℝ × ℝ³`), `dS_of_joint`,
`fderiv_of_joint`, `gradient_apply_e3`, used here and in `Implosion/Linearized.lean`.

Time derivatives are `deriv` in the time variable at a fixed point, space derivatives are
`fderiv`/`gradient`/`div3` at a fixed time. For (a) the self-similar fields are assumed jointly
(Fréchet) differentiable in `(s, X)` (the chain rule in `t` moves both `s` and `X`).
-/

open PDEResLib (bracket)
open Real
open scoped RealInnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

/-! ### Partial derivatives of time-dependent fields -/

section Partials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative `∂ₛf(s, X)` of a time-dependent field. -/
def dS (f : ℝ → R3 → F) (s : ℝ) (X : R3) : F := deriv (fun τ => f τ X) s

/-- Joint differentiability gives the time derivative: `∂ₛf = L(1, 0)`. -/
theorem hasDerivAt_of_joint {f : ℝ → R3 → F} {L : ℝ × R3 →L[ℝ] F} {s : ℝ} {X : R3}
    (h : HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) L (s, X)) :
    HasDerivAt (fun τ => f τ X) (L (1, 0)) s := by
  have hg : HasDerivAt (fun τ : ℝ => (τ, X)) ((1 : ℝ), (0 : R3)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s X)
  exact h.comp_hasDerivAt (f := fun τ : ℝ => (τ, X)) s hg

/-- Joint differentiability gives the space derivative: `∇ₓf · v = L(0, v)`. -/
theorem hasFDerivAt_of_joint {f : ℝ → R3 → F} {L : ℝ × R3 →L[ℝ] F} {s : ℝ} {X : R3}
    (h : HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) L (s, X)) :
    HasFDerivAt (f s) (L.comp (ContinuousLinearMap.inr ℝ ℝ R3)) X := by
  have hg : HasFDerivAt (fun Y : R3 => (s, Y)) (ContinuousLinearMap.inr ℝ ℝ R3) X :=
    (hasFDerivAt_const s X).prodMk (hasFDerivAt_id X)
  exact h.comp (f := fun Y : R3 => (s, Y)) X hg

/-- `∂ₛf = L(1, 0)` for the joint derivative `L`. -/
theorem dS_of_joint {f : ℝ → R3 → F} {L : ℝ × R3 →L[ℝ] F} {s : ℝ} {X : R3}
    (h : HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) L (s, X)) : dS f s X = L (1, 0) :=
  (hasDerivAt_of_joint h).deriv

/-- `∇ₓf · v = L(0, v)` for the joint derivative `L`. -/
theorem fderiv_of_joint {f : ℝ → R3 → F} {L : ℝ × R3 →L[ℝ] F} {s : ℝ} {X : R3}
    (h : HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) L (s, X)) (v : R3) :
    fderiv ℝ (f s) X v = L (0, v) := by
  rw [(hasFDerivAt_of_joint h).fderiv]
  rfl

end Partials

/-- The standard basis vector `e_j` of `ℝ³`. -/
abbrev e3 (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-! ### First-order jets -/

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous linear map `(a, v) ↦ a • f_s + Σⱼ vⱼ • f_j` (a first-order jet). -/
def jetCLM (fS : F) (fX : Fin 3 → F) : ℝ × R3 →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ R3).smulRight fS +
    ∑ j, ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ R3)).smulRight (fX j)

/-- Evaluation of `jetCLM`. -/
@[simp] theorem jetCLM_apply (fS : F) (fX : Fin 3 → F) (a : ℝ) (v : R3) :
    jetCLM fS fX (a, v) = a • fS + ∑ j, v j • fX j := by
  simp [jetCLM]

/-- Expansion in the standard basis. -/
theorem R3_eq_sum (v : R3) : v = ∑ j, v j • e3 j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp

/-- Every continuous linear map on `ℝ × ℝ³` is a jet map. -/
theorem eq_jetCLM (L : ℝ × R3 →L[ℝ] F) : L = jetCLM (L (1, 0)) (fun j => L (0, e3 j)) := by
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨a, v⟩ := p
  rw [jetCLM_apply]
  have hp : ((a, v) : ℝ × R3) = a • ((1 : ℝ), (0 : R3)) + ∑ j, v j • ((0 : ℝ), e3 j) := by
    conv_lhs => rw [R3_eq_sum v]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hp, map_add, map_smul, map_sum]
  simp only [map_smul]

/-- Joint differentiability provides first-order jets. -/
theorem exists_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → R3 → F}
    {s : ℝ} {X : R3} (h : DifferentiableAt ℝ (fun p : ℝ × R3 => f p.1 p.2) (s, X)) :
    ∃ fS fX, HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) (jetCLM fS fX) (s, X) :=
  ⟨_, _, by
    have h' := h.hasFDerivAt
    rwa [eq_jetCLM (fderiv ℝ (fun p : ℝ × R3 => f p.1 p.2) (s, X))] at h'⟩

/-- A linear map on `ℝ³` is determined by its values on the basis. -/
theorem clm_eq_sum (L : R3 →L[ℝ] F) (v : R3) : L v = ∑ j, v j • L (e3 j) := by
  conv_lhs => rw [R3_eq_sum v]
  simp [map_sum]

end Jets

/-- The continuous linear map `v ↦ Σⱼ vⱼ • f_j`. -/
def jet3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (fX : Fin 3 → F) : R3 →L[ℝ] F :=
  ∑ j, (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).smulRight (fX j)

/-- Evaluation of `jet3`. -/
@[simp] theorem jet3_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (fX : Fin 3 → F)
    (v : R3) : jet3 fX v = ∑ j, v j • fX j := by
  simp [jet3]

/-- Every continuous linear map on `ℝ³` is a `jet3`. -/
theorem eq_jet3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : R3 →L[ℝ] F) :
    L = jet3 (fun j => L (e3 j)) := by
  ext1 v
  rw [jet3_apply, clm_eq_sum L v]

/-- The components of a gradient on `ℝ³` are the partial derivatives. -/
theorem gradient_apply_e3 (g : R3 → ℝ) (X : R3) (i : Fin 3) :
    gradient g X i = fderiv ℝ g X (e3 i) := by
  have h := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient g X)
  simp only [gradient, InnerProductSpace.toDual_symm_apply, one_mul, conj_trivial] at h
  exact h.symm

/-- Derivative of `y ↦ (c y)⁻¹` for a real-valued `c`. -/
theorem HasFDerivAt.inv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    {c' : E →L[ℝ] ℝ} {x : E} (hc : HasFDerivAt c c' x) (hx : c x ≠ 0) :
    HasFDerivAt (fun y => (c y)⁻¹) (-(c x ^ 2)⁻¹ • c') x := by
  refine ((hasFDerivAt_inv hx).comp x hc).congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- If `fderiv g x = c • fderiv f X`, then `∇g(x) = c ∇f(X)`. -/
theorem gradient_eq_smul_of_fderiv {f g : R3 → ℝ} {x X : R3} {c : ℝ}
    (h : fderiv ℝ g x = c • fderiv ℝ f X) : gradient g x = c • gradient f X := by
  simp only [gradient, h, map_smul]

/-! ### The self-similar system (2.6b) -/

/-- The transport field `c_x X + U(s, X)`. -/
def transport (cx : ℝ) (U : ℝ → R3 → R3) (s : ℝ) (X : R3) : R3 := cx • X + U s X

/-- Residual of the self-similar continuity equation (2.6b):
`[∂ₛ + (c_x X + U)·∇]ρ + ρ(∇·U) − (c_f + 3c_v)ρ`. -/
def resRho (cf cx cv : ℝ) (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (s : ℝ) (X : R3) : ℝ :=
  dS ρ s X + fderiv ℝ (ρ s) X (transport cx U s X) + ρ s X * div3 (U s) X -
    (cf + 3 * cv) * ρ s X

/-- Residual of the self-similar momentum equation (2.6b):
`[∂ₛ + (c_x X + U)·∇]U + ρ⁻¹∇P − c_v U`. -/
def resVel (cx cv : ℝ) (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ)
    (X : R3) : R3 :=
  dS U s X + fderiv ℝ (U s) X (transport cx U s X) + (ρ s X)⁻¹ • gradient (P s) X -
    cv • U s X

/-- Residual of the self-similar pressure equation (2.6b):
`[∂ₛ + (c_x X + U)·∇]P + (5/3)P(∇·U) − (c_f + 5c_v)P`. -/
def resPres (cf cx cv : ℝ) (U : ℝ → R3 → R3) (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  dS P s X + fderiv ℝ (P s) X (transport cx U s X) + 5 / 3 * P s X * div3 (U s) X -
    (cf + 5 * cv) * P s X

/-- The self-similar compressible Euler system (2.6b) holds at `(s, X)`. -/
def IsSelfSimilarEulerAt (cf cx cv : ℝ) (ρ : ℝ → R3 → ℝ) (U : ℝ → R3 → R3)
    (P : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : Prop :=
  resRho cf cx cv ρ U s X = 0 ∧ resVel cx cv ρ U P s X = 0 ∧ resPres cf cx cv U P s X = 0

/-! ### (a) Physical Euler and the self-similar change of variables (2.1) -/

/-- Residual of the physical continuity equation `∂ₜρ + u·∇ρ + ρ∇·u`. -/
def resRhoPhys (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3) (t : ℝ) (x : R3) : ℝ :=
  dS ρ t x + fderiv ℝ (ρ t) x (u t x) + ρ t x * div3 (u t) x

/-- Residual of the physical momentum equation `∂ₜu + (u·∇)u + ρ⁻¹∇p`. -/
def resVelPhys (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3) (p : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : R3 :=
  dS u t x + fderiv ℝ (u t) x (u t x) + (ρ t x)⁻¹ • gradient (p t) x

/-- Residual of the physical pressure equation `∂ₜp + u·∇p + (5/3)p∇·u` (`κ = 5/3`). -/
def resPresPhys (u : ℝ → R3 → R3) (p : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : ℝ :=
  dS p t x + fderiv ℝ (p t) x (u t x) + 5 / 3 * p t x * div3 (u t) x

/-- The compressible Euler equations for a monatomic ideal gas (`κ = 5/3`), in the primitive
variables `(ρ, u, p)`, hold at `(t, x)`. -/
def IsEulerAt (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3) (p : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : Prop :=
  resRhoPhys ρ u t x = 0 ∧ resVelPhys ρ u p t x = 0 ∧ resPresPhys u p t x = 0

/-- The self-similar time `s = −log(1 − t)` (2.1). -/
def ssTime (t : ℝ) : ℝ := -Real.log (1 - t)

/-- The self-similar point `X = (1 − t)^{−c_x} x` (2.1). -/
def ssPoint (cx t : ℝ) (x : R3) : R3 := (1 - t) ^ (-cx) • x

/-- The physical scalar field `(1 − t)^a f(s, X)` of a self-similar field `f` (ansatz (2.1)). -/
def physScalar (a cx : ℝ) (f : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : ℝ :=
  (1 - t) ^ a * f (ssTime t) (ssPoint cx t x)

/-- The physical vector field `(1 − t)^a U(s, X)` of a self-similar field `U`. -/
def physVector (a cx : ℝ) (U : ℝ → R3 → R3) (t : ℝ) (x : R3) : R3 :=
  (1 - t) ^ a • U (ssTime t) (ssPoint cx t x)

/-- The self-similar transform `e^{as} f(1 − e^{−s}, e^{−c_x s}X)` of a physical field. -/
def ssScalar (a cx : ℝ) (f : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  Real.exp (a * s) * f (1 - Real.exp (-s)) (Real.exp (-(cx * s)) • X)

/-- The self-similar transform of a physical vector field. -/
def ssVector (a cx : ℝ) (u : ℝ → R3 → R3) (s : ℝ) (X : R3) : R3 :=
  Real.exp (a * s) • u (1 - Real.exp (-s)) (Real.exp (-(cx * s)) • X)

namespace ImplodingProfile

variable (P : ImplodingProfile)

/-- The profile sound speed is positive: `C̄ ≳ ⟨X⟩^{−r+1} > 0` (3.1a). -/
theorem soundField_pos (X : R3) : 0 < soundField P.C X := by
  obtain ⟨c, K, hc, h⟩ := P.sound_comparable
  have hj : 0 < bracket X := Real.sqrt_pos.2 (by positivity)
  exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hj _)) (h X).1

end ImplodingProfile

section Ansatz

variable {cx : ℝ} {t : ℝ} {x : R3}

/-- The curve `t ↦ (s(t), X(t))` of (2.1) has velocity `(1 − t)⁻¹(1, c_x X)`. -/
theorem hasDerivAt_ssCurve (ht : t < 1) :
    HasDerivAt (fun τ => (ssTime τ, ssPoint cx τ x))
      ((1 - t)⁻¹, ((1 - t)⁻¹ * cx) • ssPoint cx t x) t := by
  have h1 : 0 < 1 - t := by linarith
  have hs : HasDerivAt ssTime (1 - t)⁻¹ t := by
    have := (((hasDerivAt_id t).const_sub 1).log h1.ne').neg
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  have hX : HasDerivAt (ssPoint cx · x) (((1 - t)⁻¹ * cx) • ssPoint cx t x) t := by
    have := (((hasDerivAt_id t).const_sub 1).rpow_const (p := -cx) (Or.inl h1.ne')).smul_const x
    refine this.congr_deriv ?_
    simp only [id, ssPoint, smul_smul]
    rw [Real.rpow_sub_one h1.ne']
    congr 1
    field_simp
  exact hs.prodMk hX

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time derivative of an ansatz field `(1 − t)^a f(s(t), X(t))` (chain rule for (2.1)). -/
theorem hasDerivAt_ansatz {a : ℝ} {f : ℝ → R3 → F} {L : ℝ × R3 →L[ℝ] F} (ht : t < 1)
    (hf : HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) L (ssTime t, ssPoint cx t x)) :
    HasDerivAt (fun τ => (1 - τ) ^ a • f (ssTime τ) (ssPoint cx τ x))
      (((1 - t) ^ a * (1 - t)⁻¹) • (L (1, 0) + cx • L (0, ssPoint cx t x) -
        a • f (ssTime t) (ssPoint cx t x))) t := by
  have h1 : 0 < 1 - t := by linarith
  have hc := hf.comp_hasDerivAt (f := fun τ => (ssTime τ, ssPoint cx τ x)) t
    (hasDerivAt_ssCurve ht)
  have hr := ((hasDerivAt_id t).const_sub 1).rpow_const (p := a) (Or.inl h1.ne')
  refine (hr.smul hc).congr_deriv ?_
  have hL : L ((1 - t)⁻¹, ((1 - t)⁻¹ * cx) • ssPoint cx t x) =
      (1 - t)⁻¹ • (L (1, 0) + cx • L (0, ssPoint cx t x)) := by
    rw [show (((1 - t)⁻¹, ((1 - t)⁻¹ * cx) • ssPoint cx t x) : ℝ × R3) =
      (1 - t)⁻¹ • (((1 : ℝ), (0 : R3)) + cx • ((0 : ℝ), ssPoint cx t x)) by
        ext <;> simp [smul_smul], map_smul, map_add, map_smul]
  simp only [id, Function.comp_apply, hL]
  rw [Real.rpow_sub_one h1.ne']
  module

/-- Space derivative of an ansatz field `(1 − t)^a f(s, (1 − t)^{−c_x}y)`. -/
theorem hasFDerivAt_ansatz {a : ℝ} {f : ℝ → R3 → F} {L : ℝ × R3 →L[ℝ] F}
    (hf : HasFDerivAt (fun p : ℝ × R3 => f p.1 p.2) L (ssTime t, ssPoint cx t x)) :
    HasFDerivAt (fun y => (1 - t) ^ a • f (ssTime t) (ssPoint cx t y))
      (((1 - t) ^ a * (1 - t) ^ (-cx)) • L.comp (ContinuousLinearMap.inr ℝ ℝ R3)) x := by
  have h := ((hasFDerivAt_of_joint hf).comp x
    ((hasFDerivAt_id x).const_smul ((1 - t) ^ (-cx)))).const_smul ((1 - t) ^ a)
  refine h.congr_fderiv ?_
  ext1 v
  simp [smul_smul]

/-- `∂ₜ[(1 − t)^a f(s, X)] = (1 − t)^{a−1}(∂ₛf + c_x X·∇f − a f)`. -/
theorem dS_ansatz {a : ℝ} {f : ℝ → R3 → F} (ht : t < 1)
    (hf : DifferentiableAt ℝ (fun p : ℝ × R3 => f p.1 p.2) (ssTime t, ssPoint cx t x)) :
    dS (fun τ y => (1 - τ) ^ a • f (ssTime τ) (ssPoint cx τ y)) t x =
      ((1 - t) ^ a * (1 - t)⁻¹) • (dS f (ssTime t) (ssPoint cx t x) +
        cx • fderiv ℝ (f (ssTime t)) (ssPoint cx t x) (ssPoint cx t x) -
        a • f (ssTime t) (ssPoint cx t x)) := by
  rw [dS, (hasDerivAt_ansatz ht hf.hasFDerivAt).deriv, dS_of_joint hf.hasFDerivAt,
    fderiv_of_joint hf.hasFDerivAt]

/-- `∇ₓ[(1 − t)^a f(s, X)] = (1 − t)^{a − c_x}∇_X f`. -/
theorem fderiv_ansatz {a : ℝ} {f : ℝ → R3 → F}
    (hf : DifferentiableAt ℝ (fun p : ℝ × R3 => f p.1 p.2) (ssTime t, ssPoint cx t x)) :
    fderiv ℝ (fun y => (1 - t) ^ a • f (ssTime t) (ssPoint cx t y)) x =
      ((1 - t) ^ a * (1 - t) ^ (-cx)) • fderiv ℝ (f (ssTime t)) (ssPoint cx t x) := by
  rw [(hasFDerivAt_ansatz hf.hasFDerivAt).fderiv, (hasFDerivAt_of_joint hf.hasFDerivAt).fderiv]

end Ansatz

section AnsatzEuler

variable {cf cx cv t : ℝ} {x : R3} {ρ P : ℝ → R3 → ℝ} {U : ℝ → R3 → R3}

/-- `(1 − t)^{−c_x} = (1 − t)⁻¹(1 − t)^{−c_v}` when `c_x = c_v + 1`. -/
private theorem rpow_aux (hc : cx = cv + 1) (ht : t < 1) :
    (1 - t) ^ (-cx) = (1 - t)⁻¹ * ((1 - t) ^ cv)⁻¹ := by
  have h1 : 0 < 1 - t := by linarith
  rw [hc, neg_add, Real.rpow_add h1, Real.rpow_neg h1.le, Real.rpow_neg_one, mul_comm]

/-- **(2.1) ⇒ (2.6b), continuity**: the physical continuity residual of the ansatz is
`(1 − t)^{c_f + 3c_v − 1}` times the self-similar one. -/
theorem resRhoPhys_ansatz (hc : cx = cv + 1) (ht : t < 1)
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 => ρ p.1 p.2) (ssTime t, ssPoint cx t x))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 => U p.1 p.2) (ssTime t, ssPoint cx t x)) :
    resRhoPhys (physScalar (cf + 3 * cv) cx ρ) (physVector cv cx U) t x =
      (1 - t) ^ (cf + 3 * cv - 1) * resRho cf cx cv ρ U (ssTime t) (ssPoint cx t x) := by
  have h1 : 0 < 1 - t := by linarith
  have e1 := dS_ansatz (a := cf + 3 * cv) ht hρ
  have e2 := fderiv_ansatz (a := cf + 3 * cv) hρ
  have e3 := fderiv_ansatz (a := cv) hU
  have hm : 0 < (1 - t) ^ cv := Real.rpow_pos_of_pos h1 _
  rw [rpow_aux hc ht] at e2 e3
  simp only [smul_eq_mul] at e1 e2
  rw [resRhoPhys, resRho, show physScalar (cf + 3 * cv) cx ρ = fun τ y =>
    (1 - τ) ^ (cf + 3 * cv) * ρ (ssTime τ) (ssPoint cx τ y) from rfl, e1,
    show physVector cv cx U t = fun y => (1 - t) ^ cv • U (ssTime t) (ssPoint cx t y) from rfl,
    e2, div3, div3, e3, Real.rpow_sub_one h1.ne']
  simp only [transport, FunLike.coe_smul, Pi.smul_apply, map_add, map_smul,
    smul_eq_mul, PiLp.smul_apply, ← Finset.mul_sum]
  field_simp
  ring

/-- **(2.1) ⇒ (2.6b), momentum**: the physical momentum residual of the ansatz is
`(1 − t)^{c_v − 1}` times the self-similar one. -/
theorem resVelPhys_ansatz (hc : cx = cv + 1) (ht : t < 1)
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 => U p.1 p.2) (ssTime t, ssPoint cx t x))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 => P p.1 p.2) (ssTime t, ssPoint cx t x)) :
    resVelPhys (physScalar (cf + 3 * cv) cx ρ) (physVector cv cx U)
        (physScalar (cf + 5 * cv) cx P) t x =
      (1 - t) ^ (cv - 1) • resVel cx cv ρ U P (ssTime t) (ssPoint cx t x) := by
  have h1 : 0 < 1 - t := by linarith
  have hm : 0 < (1 - t) ^ cv := Real.rpow_pos_of_pos h1 _
  have ha : 0 < (1 - t) ^ (cf + 3 * cv) := Real.rpow_pos_of_pos h1 _
  have e1 := dS_ansatz (a := cv) ht hU
  have e2 := fderiv_ansatz (a := cv) hU
  have e3 := fderiv_ansatz (a := cf + 5 * cv) hP
  rw [rpow_aux hc ht] at e2 e3
  simp only [smul_eq_mul] at e3
  have hg : gradient (physScalar (cf + 5 * cv) cx P t) x =
      ((1 - t) ^ (cf + 5 * cv) * ((1 - t)⁻¹ * ((1 - t) ^ cv)⁻¹)) •
        gradient (P (ssTime t)) (ssPoint cx t x) :=
    gradient_eq_smul_of_fderiv e3
  have hp : (1 - t) ^ (cf + 5 * cv) = (1 - t) ^ (cf + 3 * cv) * (1 - t) ^ cv * (1 - t) ^ cv := by
    rw [← Real.rpow_add h1, ← Real.rpow_add h1]
    ring_nf
  rw [resVelPhys, resVel, show physVector cv cx U = fun τ y =>
    (1 - τ) ^ cv • U (ssTime τ) (ssPoint cx τ y) from rfl, e1, e2, hg, hp,
    Real.rpow_sub_one h1.ne']
  ext i
  simp only [physScalar, transport, FunLike.coe_smul, Pi.smul_apply, map_add, map_smul,
    smul_eq_mul, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply]
  field_simp
  ring

/-- **(2.1) ⇒ (2.6b), pressure**: the physical pressure residual of the ansatz is
`(1 − t)^{c_f + 5c_v − 1}` times the self-similar one. -/
theorem resPresPhys_ansatz (hc : cx = cv + 1) (ht : t < 1)
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 => U p.1 p.2) (ssTime t, ssPoint cx t x))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 => P p.1 p.2) (ssTime t, ssPoint cx t x)) :
    resPresPhys (physVector cv cx U) (physScalar (cf + 5 * cv) cx P) t x =
      (1 - t) ^ (cf + 5 * cv - 1) * resPres cf cx cv U P (ssTime t) (ssPoint cx t x) := by
  have h1 : 0 < 1 - t := by linarith
  have hm : 0 < (1 - t) ^ cv := Real.rpow_pos_of_pos h1 _
  have e1 := dS_ansatz (a := cf + 5 * cv) ht hP
  have e2 := fderiv_ansatz (a := cf + 5 * cv) hP
  have e3 := fderiv_ansatz (a := cv) hU
  rw [rpow_aux hc ht] at e2 e3
  simp only [smul_eq_mul] at e1 e2
  rw [resPresPhys, resPres, show physScalar (cf + 5 * cv) cx P = fun τ y =>
    (1 - τ) ^ (cf + 5 * cv) * P (ssTime τ) (ssPoint cx τ y) from rfl, e1,
    show physVector cv cx U t = fun y => (1 - t) ^ cv • U (ssTime t) (ssPoint cx t y) from rfl,
    e2, div3, div3, e3, Real.rpow_sub_one h1.ne']
  simp only [transport, FunLike.coe_smul, Pi.smul_apply, map_add, map_smul,
    smul_eq_mul, PiLp.smul_apply, ← Finset.mul_sum]
  field_simp
  ring

/-- **The self-similar change of variables (2.1)**: for `t < 1` and `c_x = c_v + 1`, the physical
compressible Euler equations hold at `(t, x)` for the ansatz fields
`((1 − t)^{c_f+3c_v}ρ, (1 − t)^{c_v}U, (1 − t)^{c_f+5c_v}P)` iff the self-similar system (2.6b)
holds at `(s, X) = (−log(1 − t), (1 − t)^{−c_x}x)`. -/
theorem isEulerAt_ansatz_iff (hc : cx = cv + 1) (ht : t < 1)
    (hρ : DifferentiableAt ℝ (fun p : ℝ × R3 => ρ p.1 p.2) (ssTime t, ssPoint cx t x))
    (hU : DifferentiableAt ℝ (fun p : ℝ × R3 => U p.1 p.2) (ssTime t, ssPoint cx t x))
    (hP : DifferentiableAt ℝ (fun p : ℝ × R3 => P p.1 p.2) (ssTime t, ssPoint cx t x)) :
    IsEulerAt (physScalar (cf + 3 * cv) cx ρ) (physVector cv cx U)
        (physScalar (cf + 5 * cv) cx P) t x ↔
      IsSelfSimilarEulerAt cf cx cv ρ U P (ssTime t) (ssPoint cx t x) := by
  have h1 : 0 < 1 - t := by linarith
  unfold IsEulerAt IsSelfSimilarEulerAt
  rw [resRhoPhys_ansatz hc ht hρ hU, resVelPhys_ansatz hc ht hU hP,
    resPresPhys_ansatz hc ht hU hP]
  simp only [mul_eq_zero, smul_eq_zero, (Real.rpow_pos_of_pos h1 _).ne', false_or]

end AnsatzEuler



section Converse

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {cx : ℝ}

/-- The ansatz of the self-similar transform is the identity on `{t < 1}`. -/
theorem ansatz_ss (a : ℝ) (f : ℝ → R3 → F) {t : ℝ} (ht : t < 1) (x : R3) :
    (1 - t) ^ a • (Real.exp (a * ssTime t) •
      f (1 - Real.exp (-ssTime t)) (Real.exp (-(cx * ssTime t)) • ssPoint cx t x)) = f t x := by
  have h1 : 0 < 1 - t := by linarith
  have e1 : Real.exp (-ssTime t) = 1 - t := by rw [ssTime, neg_neg, Real.exp_log h1]
  have e2 : Real.exp (-(cx * ssTime t)) = (1 - t) ^ cx := by
    rw [ssTime, Real.rpow_def_of_pos h1]; congr 1; ring
  have e3 : Real.exp (a * ssTime t) = (1 - t) ^ (-a) := by
    rw [ssTime, Real.rpow_def_of_pos h1]; congr 1; ring
  rw [e1, e2, e3, ssPoint, smul_smul, ← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero,
    one_smul, smul_smul, ← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero, one_smul,
    sub_sub_cancel]

/-- The physical scalar field is the ansatz of its self-similar transform (`t < 1`). -/
theorem physScalar_ssScalar (a : ℝ) (f : ℝ → R3 → ℝ) {t : ℝ} (ht : t < 1) (x : R3) :
    physScalar a cx (ssScalar a cx f) t x = f t x :=
  ansatz_ss a f ht x

/-- The physical vector field is the ansatz of its self-similar transform (`t < 1`). -/
theorem physVector_ssVector (a : ℝ) (u : ℝ → R3 → R3) {t : ℝ} (ht : t < 1) (x : R3) :
    physVector a cx (ssVector a cx u) t x = u t x :=
  ansatz_ss a u ht x

/-- The self-similar transform of a jointly differentiable field is jointly differentiable. -/
theorem differentiableAt_ss (a : ℝ) {f : ℝ → R3 → F} {t : ℝ} (ht : t < 1) {x : R3}
    (hf : DifferentiableAt ℝ (fun p : ℝ × R3 => f p.1 p.2) (t, x)) :
    DifferentiableAt ℝ (fun p : ℝ × R3 => Real.exp (a * p.1) •
      f (1 - Real.exp (-p.1)) (Real.exp (-(cx * p.1)) • p.2)) (ssTime t, ssPoint cx t x) := by
  have hg : DifferentiableAt ℝ (fun p : ℝ × R3 =>
      ((1 - Real.exp (-p.1), Real.exp (-(cx * p.1)) • p.2) : ℝ × R3))
      (ssTime t, ssPoint cx t x) := by fun_prop
  have hpt : ((1 - Real.exp (-(ssTime t)), Real.exp (-(cx * ssTime t)) • ssPoint cx t x) :
      ℝ × R3) = (t, x) := by
    have h := ansatz_ss (cx := cx) 0 (fun τ y => ((τ, y) : ℝ × R3)) ht x
    simpa using h
  have hf' : DifferentiableAt ℝ (fun p : ℝ × R3 => f p.1 p.2)
      ((1 - Real.exp (-(ssTime t)), Real.exp (-(cx * ssTime t)) • ssPoint cx t x)) := by
    rw [hpt]; exact hf
  have hc := hf'.comp (ssTime t, ssPoint cx t x) hg
  exact (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × R3 => Real.exp (a * p.1))
    (ssTime t, ssPoint cx t x)).smul hc

/-- The physical Euler equations at `(t, x)`, `t < 1`, only see the fields on `{t < 1}`. -/
theorem isEulerAt_congr {ρ ρ' p p' : ℝ → R3 → ℝ} {u u' : ℝ → R3 → R3} {t : ℝ} (ht : t < 1)
    {x : R3} (hρ : ∀ τ < 1, ρ τ = ρ' τ) (hu : ∀ τ < 1, u τ = u' τ) (hp : ∀ τ < 1, p τ = p' τ) :
    IsEulerAt ρ u p t x ↔ IsEulerAt ρ' u' p' t x := by
  have hev : ∀ᶠ τ in nhds t, τ < 1 := Iio_mem_nhds ht
  have eρ : dS ρ t x = dS ρ' t x :=
    Filter.EventuallyEq.deriv_eq (hev.mono fun τ hτ => by simp only [hρ τ hτ])
  have eu : dS u t x = dS u' t x :=
    Filter.EventuallyEq.deriv_eq (hev.mono fun τ hτ => by simp only [hu τ hτ])
  have ep : dS p t x = dS p' t x :=
    Filter.EventuallyEq.deriv_eq (hev.mono fun τ hτ => by simp only [hp τ hτ])
  unfold IsEulerAt resRhoPhys resVelPhys resPresPhys
  rw [eρ, eu, ep, hρ t ht, hu t ht, hp t ht]

/-- **Converse of (2.1)**: every classical solution of the physical Euler equations at `(t, x)`,
`t < 1`, is the ansatz of its self-similar transform, which solves (2.6b) at `(s, X)`, and
conversely. -/
theorem isEulerAt_iff_ss {cf cv : ℝ} (hc : cx = cv + 1) {ρ p : ℝ → R3 → ℝ} {u : ℝ → R3 → R3}
    {t : ℝ} (ht : t < 1) {x : R3}
    (hρ : DifferentiableAt ℝ (fun q : ℝ × R3 => ρ q.1 q.2) (t, x))
    (hu : DifferentiableAt ℝ (fun q : ℝ × R3 => u q.1 q.2) (t, x))
    (hp : DifferentiableAt ℝ (fun q : ℝ × R3 => p q.1 q.2) (t, x)) :
    IsEulerAt ρ u p t x ↔ IsSelfSimilarEulerAt cf cx cv (ssScalar (cf + 3 * cv) cx ρ)
      (ssVector cv cx u) (ssScalar (cf + 5 * cv) cx p) (ssTime t) (ssPoint cx t x) := by
  rw [← isEulerAt_ansatz_iff hc ht (differentiableAt_ss _ ht hρ) (differentiableAt_ss _ ht hu)
    (differentiableAt_ss _ ht hp)]
  exact isEulerAt_congr ht (fun τ hτ => funext fun y => (physScalar_ssScalar _ ρ hτ y).symm)
    (fun τ hτ => funext fun y => (physVector_ssVector _ u hτ y).symm)
    (fun τ hτ => funext fun y => (physScalar_ssScalar _ p hτ y).symm)

end Converse

/-! ### (b) The `(U, C, B)` form (2.7)–(2.8) -/

/-- The sound speed `C = √(dP/dρ) = √(κP/ρ)` (2.7b), `κ = 5/3`. -/
def soundOf (ρ P : ℝ) : ℝ := √(5 / 3 * P * ρ⁻¹)

/-- The pseudo-entropy `B = κPρ^{−κ}` (2.7a), `κ = 5/3`. -/
def entropyOf (ρ P : ℝ) : ℝ := 5 / 3 * P * ρ ^ (-(5 / 3 : ℝ))

/-- Residual of the sound-speed equation (2.8): `[∂ₛ + (c_x X + U)·∇]C + ⅓C(∇·U) − c_v C`. -/
def resSound (cx cv : ℝ) (U : ℝ → R3 → R3) (C : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  dS C s X + fderiv ℝ (C s) X (transport cx U s X) + 1 / 3 * C s X * div3 (U s) X -
    cv * C s X

/-- Residual of the momentum equation (2.8):
`[∂ₛ + (c_x X + U)·∇]U + 3C∇C − c_v U − (9/10)C²∇B/B`. -/
def resVelUCB (cx cv : ℝ) (U : ℝ → R3 → R3) (C B : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : R3 :=
  dS U s X + fderiv ℝ (U s) X (transport cx U s X) + (3 * C s X) • gradient (C s) X -
    cv • U s X - (9 / 10 * C s X ^ 2 / B s X) • gradient (B s) X

/-- Residual of the entropy equation (2.8): `[∂ₛ + (c_x X + U)·∇]B − (1 − κ)c_f B`. -/
def resEntropy (cf cx : ℝ) (U : ℝ → R3 → R3) (B : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : ℝ :=
  dS B s X + fderiv ℝ (B s) X (transport cx U s X) + 2 / 3 * cf * B s X

/-- The self-similar Euler system in the variables `(U, C, B)` (2.8), `κ = 5/3`, holds at
`(s, X)`. -/
def IsUCBSystemAt (cf cx cv : ℝ) (U : ℝ → R3 → R3) (C B : ℝ → R3 → ℝ) (s : ℝ) (X : R3) :
    Prop :=
  resSound cx cv U C s X = 0 ∧ resVelUCB cx cv U C B s X = 0 ∧ resEntropy cf cx U B s X = 0

section UCB

variable {cf cx cv s : ℝ} {X : R3} {ρ P : ℝ → R3 → ℝ} {U : ℝ → R3 → R3}

/-- **(2.6b) ⇔ (2.8)**: for `ρ, P > 0` at `(s, X)`, the self-similar Euler system in `(ρ, U, P)`
is equivalent to the system (2.8) for `(U, C, B)` with `C = √(κP/ρ)`, `B = κPρ^{−κ}` (2.7). -/
theorem isSelfSimilarEulerAt_iff_isUCBSystemAt (hρ0 : 0 < ρ s X) (hP0 : 0 < P s X)
    (hρt : DifferentiableAt ℝ (fun τ => ρ τ X) s) (hρx : DifferentiableAt ℝ (ρ s) X)
    (hPt : DifferentiableAt ℝ (fun τ => P τ X) s) (hPx : DifferentiableAt ℝ (P s) X) :
    IsSelfSimilarEulerAt cf cx cv ρ U P s X ↔
      IsUCBSystemAt cf cx cv U (fun τ Y => soundOf (ρ τ Y) (P τ Y))
        (fun τ Y => entropyOf (ρ τ Y) (P τ Y)) s X := by
  have hg0 : 5 / 3 * P s X * (ρ s X)⁻¹ ≠ 0 := by positivity
  have hcpos : 0 < soundOf (ρ s X) (P s X) := Real.sqrt_pos.2 (by positivity)
  have hc2 : soundOf (ρ s X) (P s X) ^ 2 = 5 / 3 * P s X * (ρ s X)⁻¹ :=
    Real.sq_sqrt (by positivity)
  have hqpos : 0 < ρ s X ^ (-(5 / 3 : ℝ)) := Real.rpow_pos_of_pos hρ0 _
  have hq1 : ρ s X ^ (-(5 / 3 : ℝ) - 1) = ρ s X ^ (-(5 / 3 : ℝ)) * (ρ s X)⁻¹ := by
    rw [Real.rpow_sub_one hρ0.ne', div_eq_mul_inv]
  -- derivatives of `C` and `B`
  have hCt : HasDerivAt (fun τ => √(5 / 3 * P τ X * (ρ τ X)⁻¹)) _ s :=
    ((hPt.hasDerivAt.const_mul (5 / 3 : ℝ)).mul (hρt.hasDerivAt.inv hρ0.ne')).sqrt hg0
  have hCx : HasFDerivAt (fun Y => √(5 / 3 * P s Y * (ρ s Y)⁻¹)) _ X :=
    ((hPx.hasFDerivAt.const_mul (5 / 3 : ℝ)).fun_mul
      (HasFDerivAt.inv_real hρx.hasFDerivAt hρ0.ne')).sqrt hg0
  have hBt : HasDerivAt (fun τ => 5 / 3 * P τ X * ρ τ X ^ (-(5 / 3 : ℝ))) _ s :=
    (hPt.hasDerivAt.const_mul (5 / 3 : ℝ)).mul (hρt.hasDerivAt.rpow_const (Or.inl hρ0.ne'))
  have hBx : HasFDerivAt (fun Y => 5 / 3 * P s Y * ρ s Y ^ (-(5 / 3 : ℝ))) _ X :=
    (hPx.hasFDerivAt.const_mul (5 / 3 : ℝ)).fun_mul
      (hρx.hasFDerivAt.rpow_const (Or.inl hρ0.ne'))
  have eCt : dS (fun τ Y => soundOf (ρ τ Y) (P τ Y)) s X = _ := hCt.deriv
  have eBt : dS (fun τ Y => entropyOf (ρ τ Y) (P τ Y)) s X = _ := hBt.deriv
  have eCx : fderiv ℝ (fun Y => soundOf (ρ s Y) (P s Y)) X = _ := hCx.fderiv
  have eBx : fderiv ℝ (fun Y => entropyOf (ρ s Y) (P s Y)) X = _ := hBx.fderiv
  -- the scalar identities
  have hS : resSound cx cv U (fun τ Y => soundOf (ρ τ Y) (P τ Y)) s X =
      soundOf (ρ s X) (P s X) / 2 * (resPres cf cx cv U P s X / P s X -
        resRho cf cx cv ρ U s X / ρ s X) := by
    rw [resSound, eCt, eCx, resPres, resRho, dS, dS]
    simp only [soundOf] at hc2 hcpos ⊢
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Pi.inv_apply]
    generalize √(5 / 3 * P s X * (ρ s X)⁻¹) = c at hc2 hcpos ⊢
    have hP : P s X = 3 / 5 * c ^ 2 * ρ s X := by
      rw [hc2]; field_simp
    rw [hP]
    field_simp
    ring
  have hE : resEntropy cf cx U (fun τ Y => entropyOf (ρ τ Y) (P τ Y)) s X =
      entropyOf (ρ s X) (P s X) * (resPres cf cx cv U P s X / P s X -
        5 / 3 * (resRho cf cx cv ρ U s X / ρ s X)) := by
    rw [resEntropy, eBt, eBx, resPres, resRho, dS, dS]
    simp only [entropyOf, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hq1]
    generalize ρ s X ^ (-(5 / 3 : ℝ)) = q at hqpos ⊢
    field_simp
    ring
  have hV : resVelUCB cx cv U (fun τ Y => soundOf (ρ τ Y) (P τ Y))
      (fun τ Y => entropyOf (ρ τ Y) (P τ Y)) s X = resVel cx cv ρ U P s X := by
    rw [resVelUCB, resVel]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_e3,
      eCx, eBx]
    simp only [soundOf, entropyOf] at hc2 hcpos ⊢
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hq1]
    generalize √(5 / 3 * P s X * (ρ s X)⁻¹) = c at hc2 hcpos ⊢
    generalize ρ s X ^ (-(5 / 3 : ℝ)) = q at hqpos ⊢
    have hP : P s X = 3 / 5 * c ^ 2 * ρ s X := by
      rw [hc2]; field_simp
    rw [hP]
    field_simp
    ring
  unfold IsSelfSimilarEulerAt IsUCBSystemAt
  rw [hS, hE, hV]
  have hB0 : 0 < entropyOf (ρ s X) (P s X) := by unfold entropyOf; positivity
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]
  · rintro ⟨h1, h2, h3⟩
    have k1 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    have k3 := (mul_eq_zero.1 h3).resolve_left hB0.ne'
    have hr : resRho cf cx cv ρ U s X / ρ s X = 0 := by linarith
    have hp : resPres cf cx cv U P s X / P s X = 0 := by linarith
    refine ⟨?_, h2, ?_⟩
    · simpa [hρ0.ne'] using hr
    · simpa [hP0.ne'] using hp


end UCB

/-! ### (c) The isentropic reduction (2.9) -/

/-- Residual of the momentum equation of (2.9): `[∂ₛ + (c_x X + U)·∇]U + 3C∇C − c_v U`. -/
def resVelIsen (cx cv : ℝ) (U : ℝ → R3 → R3) (C : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : R3 :=
  dS U s X + fderiv ℝ (U s) X (transport cx U s X) + (3 * C s X) • gradient (C s) X -
    cv • U s X

/-- The self-similar isentropic Euler system (2.9) holds at `(s, X)`. -/
def IsIsentropicAt (cx cv : ℝ) (U : ℝ → R3 → R3) (C : ℝ → R3 → ℝ) (s : ℝ) (X : R3) : Prop :=
  resSound cx cv U C s X = 0 ∧ resVelIsen cx cv U C s X = 0

/-- **(2.8) ⇒ (2.9)**: with `B ≡ 1` and `c_f = 0`, the `(U, C, B)` system is the isentropic
system (2.9). -/
theorem isUCBSystemAt_one_iff {cx cv s : ℝ} {X : R3} {U : ℝ → R3 → R3} {C : ℝ → R3 → ℝ} :
    IsUCBSystemAt 0 cx cv U C (fun _ _ => 1) s X ↔ IsIsentropicAt cx cv U C s X := by
  have h1 : resEntropy 0 cx U (fun _ _ => 1) s X = 0 := by
    simp [resEntropy, dS]
  have h2 : resVelUCB cx cv U C (fun _ _ => 1) s X = resVelIsen cx cv U C s X := by
    simp [resVelUCB, resVelIsen, gradient]
  unfold IsUCBSystemAt IsIsentropicAt
  rw [h1, h2]
  simp

namespace ImplodingProfile

variable (P : ImplodingProfile)

/-- **The imploding profile is a stationary solution of (2.9)** with `(c_x, c_v) = (1/r, 1/r − 1)`
(2.10), (2.12b). -/
theorem isIsentropicAt (s : ℝ) (X : R3) :
    IsIsentropicAt P.cx P.cv (fun _ => velField P.U) (fun _ => soundField P.C) s X := by
  have hs := P.euler_sound X
  have hv := P.euler_vel X
  refine ⟨?_, ?_⟩
  · simp only [resSound, dS, deriv_const, transport, zero_add]
    exact sub_eq_zero.2 hs
  · simp only [resVelIsen, dS, deriv_const, transport, zero_add]
    exact sub_eq_zero.2 hv

/-- **The profile in `(ρ̄, Ū, P̄)` variables**: `(ρ̄, Ū, P̄) = (C̄³, Ū, (3/5)C̄⁵)` (2.12c) is a
stationary solution of the self-similar Euler system (2.6b) with `c̄_f = 0`. -/
theorem isSelfSimilarEulerAt (s : ℝ) (X : R3) :
    IsSelfSimilarEulerAt 0 P.cx P.cv (fun _ => P.rho) (fun _ => P.vel)
      (fun _ Y => 3 / 5 * soundField P.C Y ^ 5) s X := by
  have hC := P.contDiff_sound.differentiable (by simp)
  have hpos := P.soundField_pos
  have hsound : ∀ Y, soundOf (P.rho Y) (3 / 5 * soundField P.C Y ^ 5) = soundField P.C Y :=
    fun Y => by
      have h := (hpos Y).ne'
      rw [soundOf, rho, show 5 / 3 * (3 / 5 * soundField P.C Y ^ 5) * (soundField P.C Y ^ 3)⁻¹ =
        soundField P.C Y ^ 2 by field_simp]
      exact Real.sqrt_sq (hpos Y).le
  have hent : ∀ Y, entropyOf (P.rho Y) (3 / 5 * soundField P.C Y ^ 5) = 1 := fun Y => by
    have h := hpos Y
    rw [entropyOf, rho, ← Real.rpow_natCast (soundField P.C Y) 3, ← Real.rpow_mul h.le]
    rw [show ((3 : ℕ) : ℝ) * (-(5 / 3 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg h.le,
      Real.rpow_natCast]
    field_simp
  rw [isSelfSimilarEulerAt_iff_isUCBSystemAt (pow_pos (hpos X) 3)
    (by have := hpos X; positivity)
    (differentiableAt_const _) ((hC X).pow 3) (differentiableAt_const _)
    (((hC X).pow 5).const_mul _)]
  simp only [hsound, hent]
  exact isUCBSystemAt_one_iff.2 (P.isIsentropicAt s X)

end ImplodingProfile

end FluidEquations.CompressibleEuler.Implosion

end

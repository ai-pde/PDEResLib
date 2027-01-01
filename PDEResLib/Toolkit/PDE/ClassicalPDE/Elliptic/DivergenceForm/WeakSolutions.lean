import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.ParabolicFormProperties
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Weak Solutions of Divergence-Form Elliptic Equations

For an open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` and `L∞` coefficients `aᵢⱼ`, the operator

  `Lu = −Σᵢⱼ ∂ᵢ(aᵢⱼ(x) ∂ⱼu)`

with homogeneous Dirichlet boundary conditions. This file defines weak
solutions on the zero-trace space `H¹₀(Ω) = H1Zero volume Ω ℝ` via the bilinear form

  `B(u, v) = ∫_Ω Σᵢⱼ aᵢⱼ ∂ⱼu ∂ᵢv dx`,

proves existence and uniqueness under uniform ellipticity and boundedness via
the Lax–Milgram theorem, and derives the energy estimate
`∫ |∇u|² ≤ C ∫ (f² + u²)` with `C` depending only on the ellipticity constant.

## Design notes

* The coefficient bookkeeping reuses `ParabolicCoeffs`
  (`Toolkit/PDE/ClassicalPDE/Parabolic/ParabolicOperator.lean`)
  with `b ≡ 0`, `c ≡ 0` — the elliptic operator is the spatial part of the
  parabolic one, and its bilinear form is `parabilinform`. Continuity of the
  form comes from `parabilinform_bound` and the principal lower bound from
  `parabilinform_principal_lower`.
* The `H¹₀` norm is the **full** `H¹` norm
  (`WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum : ‖u‖² = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²`), so coercivity of
  the gradient-only form requires a Poincaré inequality. The existence theorem takes the
  Poincaré constant as an explicit hypothesis `hP : ∀ u, ‖u‖²_{L²} ≤ C_P ‖Du‖²_{L²}` — a property
  of the domain, not of the operator `L` (for bounded `Ω` it holds by
  `HkZero.exists_norm_toLp_sq_le_of_isBounded`).
* The energy estimate (part (c)) is Poincaré-free, as in the source.
* The data functional `v ↦ (f, v)_{L²}` is represented through the Riesz isometry
  `HkZero.riesz` of `H¹₀(Ω)` applied to `HkNeg.ofLp f`.
-/

open MeasureTheory Filter TopologicalSpace ParabolicCoeffs PDEResLib

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Divergence-form elliptic coefficients: a coefficient matrix packaged as
`ParabolicCoeffs` with vanishing lower-order terms. -/
def IsSecondOrderOnly (P : ParabolicCoeffs d) : Prop :=
  (∀ i x, P.b i x = 0) ∧ (∀ x, P.c x = 0)

/-- **Weak solution** (part (a) of the source problem): `u ∈ H¹₀(Ω)` is a weak
solution of `Lu = f in Ω`, `u = 0 on ∂Ω`, for `f ∈ L²(Ω)`, when the bilinear
form of `L` against every test function `v ∈ H¹₀(Ω)` reproduces the `L²`
pairing `(f, v)`:

  `∀ v ∈ H¹₀(Ω), B(u, v) = (f, v)_{L²}`. -/
def IsWeakSolution (P : ParabolicCoeffs d)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : H1Zero volume Ω ℝ) : Prop :=
  ∀ v : H1Zero volume Ω ℝ, parabilinform P u v = inner ℝ f (v.val.toLp)

/-- The bilinear form `B(u,v) = parabilinform P u v` packaged as a continuous
bilinear map `H¹₀ →L H¹₀ →L ℝ`, for Lax–Milgram. Bilinearity comes from
`parabilinform_add_left/right`, `parabilinform_smul_left/right`; continuity
from `parabilinform_bound`. -/
noncomputable def bilinCLM (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M) :
    H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (parabilinform P)
      (fun u₁ u₂ v ↦ parabilinform_add_left P hM u₁ u₂ v)
      (fun k u v ↦ (parabilinform_smul_left P k u v).trans (smul_eq_mul k _).symm)
      (fun u v₁ v₂ ↦ parabilinform_add_right P hM u v₁ v₂)
      (fun k u v ↦ (parabilinform_smul_right P k u v).trans (smul_eq_mul k _).symm))
    (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1))
    (fun u v ↦ by
      change ‖parabilinform P u v‖ ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact parabilinform_bound P M hM u v)

/-- If `M` is bounded, then `bilinCLM (Ω := Ω) P hM u v` equals `parabilinform P u v`. -/
@[simp] lemma bilinCLM_apply (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M)
    (u v : H1Zero volume Ω ℝ) :
    bilinCLM (Ω := Ω) P hM u v = parabilinform P u v := rfl

/-- For a second-order-only operator the bilinear form reduces to its
principal part. -/
lemma parabilinform_of_secondOrderOnly (P : ParabolicCoeffs d)
    (h2 : IsSecondOrderOnly P) (u v : H1Zero volume Ω ℝ) :
    parabilinform P u v = ∫ x in Ω, (∑ i, ∑ j,
      P.a i j x * u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp j le_rfl x) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [h2.1, h2.2]

/-- The principal lower bound `θ Σᵢ ‖∂ᵢu‖² ≤ B(u,u)` for a second-order-only operator. -/
private lemma le_parabilinform_self (P : ParabolicCoeffs d) {M θ : ℝ} (hM : P.IsBounded M)
    (h2 : IsSecondOrderOnly P) (hP_ell : P.IsUniformlyParabolic Ω θ) (u : H1Zero volume Ω ℝ) :
    θ * ∑ i, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 ≤ parabilinform P u u := by
  have h := parabilinform_principal_lower P hP_ell hM.1 u
  simp_rw [← norm_sq_eq_integral_mul_self] at h
  rw [parabilinform_of_secondOrderOnly P h2 u u]
  exact h

/-- **Coercivity from a gradient lower bound and the Poincaré inequality.** If `κ > 0`,
`κ Σᵢ ‖∂ᵢu‖² ≤ B(u,u)` and `‖u‖²_{L²} ≤ C_P ‖Du‖²_{L²}` on `H¹₀(Ω)`, then `B` is coercive on
`H¹₀(Ω)` with constant `κ / (1 + C_P)`. -/
theorem bilinCLM_isCoercive_of_mul_gradient_le (P : ParabolicCoeffs d) {M κ Cp : ℝ}
    (hM : P.IsBounded M) (hκ : 0 < κ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (hlow : ∀ u : H1Zero volume Ω ℝ,
      κ * ∑ i, ‖u.val.partialDerivLp i le_rfl‖ ^ 2 ≤ parabilinform P u u) :
    IsCoercive (bilinCLM (Ω := Ω) P hM) := by
  have h1Cp : 0 < 1 + Cp := by linarith
  refine ⟨κ / (1 + Cp), div_pos hκ h1Cp, fun u ↦ le_trans ?_ (hlow u)⟩
  have hsplit : ‖u‖ ^ 2 = _ := WkpSpace.norm_sq_eq_norm_toLp_sq_add_sum u.val
  have hPoin := hPoincare u
  rw [WkpSpace.norm_derivLp_one_sq_eq_sum] at hPoin
  rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ h1Cp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hκ.le

/-- **Coercivity of the elliptic form under the Poincaré inequality** (the
key hypothesis check for Lax–Milgram, part (b)). For a second-order-only,
uniformly elliptic (`θ`), bounded (`M`) operator, and a domain satisfying the
Poincaré inequality `‖u‖²_{L²} ≤ C_P ‖Du‖²_{L²}` (a hypothesis on the domain),
the form `B` is coercive with constant `θ / (1 + Cp)`. -/
theorem bilinCLM_isCoercive (P : ParabolicCoeffs d) {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic Ω θ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2) :
    IsCoercive (bilinCLM (Ω := Ω) P hM) :=
  bilinCLM_isCoercive_of_mul_gradient_le P hM hP_ell.1 hCp hPoincare
    (le_parabilinform_self P hM h2 hP_ell)

/-- **Existence and uniqueness of the weak solution** (part (b) of the source
problem, via Lax–Milgram). Conditions on `L`: second-order-only, uniformly
elliptic with constant `θ`, coefficients bounded by `M`; the domain's
Poincaré inequality (constant `Cp`) is taken as an explicit hypothesis
(see the design notes). The data functional `F(v) = (f, v)_{L²}`
is `HkNeg.ofLp f`; its Riesz representative and the Lax–Milgram equivalence
of the coercive form produce the unique `u` with `B(u, v) = (f, v)` for all
`v ∈ H¹₀(Ω)`. -/
theorem existsUnique_weakSolution (P : ParabolicCoeffs d) {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic Ω θ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolution P f u := by
  have hcoer := bilinCLM_isCoercive P hM h2 hP_ell hCp hPoincare
  set r := (HkZero.riesz volume Ω 1 ℝ).symm (HkNeg.ofLp volume Ω 1 ℝ f) with hr
  have hrep : ∀ w, inner ℝ r w = inner ℝ f w.val.toLp := fun w ↦ by
    rw [hr, HkZero.inner_riesz_symm_apply, HkNeg.ofLp_apply]
  refine ⟨hcoer.continuousLinearEquivOfBilin.symm r, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · -- `B(u₀, v) = ⟪equiv u₀, v⟫ = ⟪r, v⟫ = (f, v)_{L²}`
    have h1 := hcoer.continuousLinearEquivOfBilin_apply
      (hcoer.continuousLinearEquivOfBilin.symm r) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    calc parabilinform P (hcoer.continuousLinearEquivOfBilin.symm r) v
        = bilinCLM (Ω := Ω) P hM (hcoer.continuousLinearEquivOfBilin.symm r) v := rfl
      _ = inner ℝ r v := h1.symm
      _ = inner ℝ f v.val.toLp := hrep v
  · -- uniqueness via the Lax–Milgram uniqueness lemma
    have hrep' : ∀ w, inner ℝ r w = bilinCLM (Ω := Ω) P hM u' w := fun w ↦ by
      rw [hrep w, bilinCLM_apply, hu' w]
    have huniq := hcoer.unique_continuousLinearEquivOfBilin hrep'
    rw [huniq, ContinuousLinearEquiv.symm_apply_apply]

/-- **Energy estimate** (part (c) of the source problem, Poincaré-free):
if `u` is a weak solution of `Lu = f` for a second-order-only, uniformly
elliptic (`θ`), bounded operator, then

  `∫_Ω |∇u|² dx  =  Σᵢ ∫ (∂ᵢu)²  ≤  (1/(2θ)) (∫ f² + ∫ u²)`,

i.e. `∫|∇u|² ≤ C ∫(f² + u²)` with `C = 1/(2θ)` depending only on the
ellipticity constant (`‖f‖² = ∫ f²` and `‖u‖²_{L²} = ∫ u²` are the `L²`
norms). Proof: take `v = u` in the weak formulation, use the ellipticity
lower bound and Cauchy–Schwarz + Young. -/
theorem energy_estimate (P : ParabolicCoeffs d) {M θ : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic Ω θ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (u : H1Zero volume Ω ℝ)
    (hu : IsWeakSolution P f u) :
    ∑ i : Fin d, ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x
      ≤ 1 / (2 * θ) * (‖f‖ ^ 2 + ‖u.val.toLp‖ ^ 2) := by
  have hθ : 0 < θ := hP_ell.1
  -- θ Σᵢ ∫ (∂ᵢu)² ≤ B(u,u) = (f, u)_{L²} ≤ ‖f‖‖u‖_{L²} ≤ (‖f‖² + ‖u‖²_{L²})/2
  have hlow := parabilinform_principal_lower P hP_ell hM.1 u
  have hCS : inner ℝ f u.val.toLp ≤ ‖f‖ * ‖u.val.toLp‖ := real_inner_le_norm f u.val.toLp
  have hyoung : ‖f‖ * ‖u.val.toLp‖ ≤ (‖f‖ ^ 2 + ‖u.val.toLp‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f‖ - ‖u.val.toLp‖)]
  have hchain : θ * (∑ i : Fin d,
      ∫ x in Ω, u.val.partialDerivLp i le_rfl x * u.val.partialDerivLp i le_rfl x)
      ≤ (‖f‖ ^ 2 + ‖u.val.toLp‖ ^ 2) / 2 := by
    refine hlow.trans ?_
    rw [← parabilinform_of_secondOrderOnly P h2 u u, hu u]
    exact hCS.trans hyoung
  have h2θ : (0 : ℝ) < 2 * θ := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h2θ]
  nlinarith [hchain]

end Elliptic

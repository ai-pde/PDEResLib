import PDE.Methods.Galerkin.Parabolic.ParabolicFormProperties
import PDE.FunctionSpaces.SobolevSpace.GelfandTripleCompact
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Weak Solutions of Divergence-Form Elliptic Equations

For a bounded domain `U ⊆ ℝᵈ` and `L∞` coefficients `aᵢⱼ`, the operator

  `Lu = −Σᵢⱼ ∂ᵢ(aᵢⱼ(x) ∂ⱼu)`

with homogeneous Dirichlet boundary conditions. This file defines weak
solutions on the zero-trace space `H¹₀(U)` via the bilinear form

  `B(u, v) = ∫_U Σᵢⱼ aᵢⱼ ∂ⱼu ∂ᵢv dx`,

proves existence and uniqueness under uniform ellipticity and boundedness via
the Lax–Milgram theorem, and derives the energy estimate
`∫ |∇u|² ≤ C ∫ (f² + u²)` with `C` depending only on the ellipticity constant.

## Design notes

* The coefficient bookkeeping reuses the Galerkin layer's
  `ParabolicCoeffs` (`PDE/Methods/Galerkin/Parabolic/ParabolicOperator.lean`)
  with `b ≡ 0`, `c ≡ 0` — the elliptic operator is the spatial part of the
  parabolic one, and its bilinear form is `parabilinform`. Continuity of the
  form comes from `parabilinform_bound` and the principal lower bound from
  `parabilinform_principal_lower`.
* The library's `H¹₀` norm is the **full** `H¹` norm
  (`H1_norm_sq_split : ‖u‖² = ‖u‖²_{L²} + Σᵢ ‖∂ᵢu‖²`), so coercivity of the
  gradient-only form requires the Poincaré inequality for the bounded domain.
  The Poincaré inequality is not yet in the library (recorded gap); the
  existence theorem therefore takes the Poincaré constant as an explicit
  hypothesis `hP : ∀ u, ‖toLp u‖² ≤ C_P * Σᵢ ‖∂ᵢu‖²` — a property of the
  bounded domain, not of the operator `L`, exactly as in the informal text
  where it is invoked as a known fact.
* The energy estimate (part (c)) is Poincaré-free, as in the source.
-/

open MeasureTheory Filter ParabolicCoeffs

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- Divergence-form elliptic coefficients: a coefficient matrix packaged as
`ParabolicCoeffs` with vanishing lower-order terms. -/
def IsSecondOrderOnly (P : ParabolicCoeffs d) : Prop :=
  (∀ i x, P.b i x = 0) ∧ (∀ x, P.c x = 0)

/-- **Weak solution** (part (a) of the source problem): `u ∈ H¹₀(U)` is a weak
solution of `Lu = f in U`, `u = 0 on ∂U`, for `f ∈ L²(U)`, when the bilinear
form of `L` against every test function `v ∈ H¹₀(U)` reproduces the `L²`
pairing `(f, v)`:

  `∀ v ∈ H¹₀(U), B(u, v) = (f, v)_{L²}`. -/
def IsWeakSolution (P : ParabolicCoeffs d) (f : Lp ℝ 2 (μU d U))
    (u : H1U0 d U hU) : Prop :=
  ∀ v : H1U0 d U hU, parabilinform P u v = inner ℝ f (WkpU.toLp v.val)

/-- The bilinear form `B(u,v) = parabilinform P u v` packaged as a continuous
bilinear map `H¹₀ →L H¹₀ →L ℝ`, for Lax–Milgram. Bilinearity comes from
`parabilinform_add_left/right`, `parabilinform_smul_left/right`; continuity
from `parabilinform_bound`. -/
noncomputable def bilinCLM (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M) :
    H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (parabilinform P)
      (fun u₁ u₂ v => parabilinform_add_left P hM u₁ u₂ v)
      (fun k u v => (parabilinform_smul_left P k u v).trans (smul_eq_mul k _).symm)
      (fun u v₁ v₂ => parabilinform_add_right P hM u v₁ v₂)
      (fun k u v => (parabilinform_smul_right P k u v).trans (smul_eq_mul k _).symm))
    (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1))
    (fun u v => by
      show ‖parabilinform P u v‖ ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact parabilinform_bound P M hM u v)

@[simp] lemma bilinCLM_apply (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M)
    (u v : H1U0 d U hU) :
    bilinCLM (hU := hU) P hM u v = parabilinform P u v := rfl

/-- For a second-order-only operator the bilinear form reduces to its
principal part. -/
lemma parabilinform_of_secondOrderOnly (P : ParabolicCoeffs d)
    (h2 : IsSecondOrderOnly P) (u v : H1U0 d U hU) :
    parabilinform P u v
      = ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x) ∂(μU d U) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [h2.1, h2.2]

/-- **Coercivity of the elliptic form under the Poincaré inequality** (the
key hypothesis check for Lax–Milgram, part (b)). For a second-order-only,
uniformly elliptic (`θ`), bounded (`M`) operator, and a domain satisfying the
Poincaré inequality with constant `Cp` (taken as a hypothesis — library gap),
the form `B` is coercive with constant `θ / (1 + Cp)`. -/
theorem bilinCLM_isCoercive (P : ParabolicCoeffs d) {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic U θ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2) :
    IsCoercive (bilinCLM (hU := hU) P hM) := by
  have hθ : 0 < θ := hP_ell.1
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  refine ⟨θ / (1 + Cp), div_pos hθ h1Cp, fun u => ?_⟩
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  -- the gradient part of the H¹ norm
  set T := ∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2 with hT
  -- principal lower bound: θ T ≤ B u u
  have hgrad : θ * T ≤ bilinCLM (hU := hU) P hM u u := by
    have h := parabilinform_principal_lower P hP_ell hM.1 u
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (norm_toLp_sq (partialU i u) (hpu i)).symm)] at h
    rw [bilinCLM_apply, parabilinform_of_secondOrderOnly P h2 u u]
    exact h
  -- norm split and Poincaré, both reindexed over `Fin d`
  have hsplit : ‖u‖ ^ 2 = ‖WkpU.toLp u.val‖ ^ 2 + T := by
    rw [H1_norm_sq_split u,
        sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)]
    exact congrArg (‖WkpU.toLp u.val‖ ^ 2 + ·) (Finset.sum_congr rfl (fun i _ => rfl))
  have hPoin : ‖WkpU.toLp u.val‖ ^ 2 ≤ Cp * T := by
    have h := hPoincare u
    rw [sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)] at h
    exact h.trans (le_of_eq (congrArg (Cp * ·) (Finset.sum_congr rfl (fun i _ => rfl))))
  -- combine: ‖u‖² ≤ (1 + Cp) T, hence (θ/(1+Cp)) ‖u‖² ≤ θ T ≤ B u u
  have hkey : ‖u‖ ^ 2 ≤ (1 + Cp) * T := by rw [hsplit]; linarith
  calc θ / (1 + Cp) * ‖u‖ * ‖u‖
      = θ / (1 + Cp) * ‖u‖ ^ 2 := by ring
    _ ≤ θ / (1 + Cp) * ((1 + Cp) * T) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg hθ.le h1Cp.le)
    _ = θ * T := by field_simp
    _ ≤ bilinCLM (hU := hU) P hM u u := hgrad

/-- **Existence and uniqueness of the weak solution** (part (b) of the source
problem, via Lax–Milgram). Conditions on `L`: second-order-only, uniformly
elliptic with constant `θ`, coefficients bounded by `M`; the bounded domain's
Poincaré inequality (constant `Cp`) is taken as an explicit hypothesis
(library gap — see the design notes). The data functional `F(v) = (f, v)_{L²}`
is `L2ToHinvCLM f`; its Riesz representative and the Lax–Milgram equivalence
of the coercive form produce the unique `u` with `B(u, v) = (f, v)` for all
`v ∈ H¹₀(U)`. -/
theorem existsUnique_weakSolution (P : ParabolicCoeffs d) {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic U θ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    (f : Lp ℝ 2 (μU d U)) :
    ∃! u : H1U0 d U hU, IsWeakSolution P f u := by
  have hcoer := bilinCLM_isCoercive P hM h2 hP_ell hCp hPoincare
  refine ⟨hcoer.continuousLinearEquivOfBilin.symm (rieszRepL2 f), fun v => ?_, fun u' hu' => ?_⟩
  · -- `B(u₀, v) = ⟪equiv u₀, v⟫ = ⟪rieszRepL2 f, v⟫ = (f, v)_{L²}`
    have h1 := hcoer.continuousLinearEquivOfBilin_apply
      (hcoer.continuousLinearEquivOfBilin.symm (rieszRepL2 f)) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2' := rieszRepL2_spec f v
    rw [L2ToHinvCLM_apply] at h2'
    calc parabilinform P (hcoer.continuousLinearEquivOfBilin.symm (rieszRepL2 f)) v
        = bilinCLM (hU := hU) P hM (hcoer.continuousLinearEquivOfBilin.symm (rieszRepL2 f)) v :=
          rfl
      _ = inner ℝ (rieszRepL2 f) v := h1.symm
      _ = inner ℝ f (WkpU.toLp v.val) := h2'.symm
  · -- uniqueness via the Lax–Milgram uniqueness lemma
    have hrep : ∀ w, inner ℝ (rieszRepL2 f) w = bilinCLM (hU := hU) P hM u' w := fun w => by
      have h2' := rieszRepL2_spec f w
      rw [L2ToHinvCLM_apply] at h2'
      calc inner ℝ (rieszRepL2 f) w
          = inner ℝ f (WkpU.toLp w.val) := h2'.symm
        _ = parabilinform P u' w := (hu' w).symm
        _ = bilinCLM (hU := hU) P hM u' w := rfl
    have huniq := hcoer.unique_continuousLinearEquivOfBilin hrep
    rw [huniq, ContinuousLinearEquiv.symm_apply_apply]

/-- **Energy estimate** (part (c) of the source problem, Poincaré-free):
if `u` is a weak solution of `Lu = f` for a second-order-only, uniformly
elliptic (`θ`), bounded operator, then

  `∫_U |∇u|² dx  =  Σᵢ ∫ (∂ᵢu)²  ≤  (1/(2θ)) (∫ f² + ∫ u²)`,

i.e. `∫|∇u|² ≤ C ∫(f² + u²)` with `C = 1/(2θ)` depending only on the
ellipticity constant (`‖f‖² = ∫ f²` and `‖toLp u‖² = ∫ u²` are the `L²`
norms). Proof: take `v = u` in the weak formulation, use the ellipticity
lower bound and Cauchy–Schwarz + Young. -/
theorem energy_estimate (P : ParabolicCoeffs d) {M θ : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic U θ)
    (f : Lp ℝ 2 (μU d U)) (u : H1U0 d U hU) (hu : IsWeakSolution P f u) :
    ∑ i : Fin d, ∫ x, partialU i u x * partialU i u x ∂(μU d U)
      ≤ 1 / (2 * θ) * (‖f‖ ^ 2 + ‖WkpU.toLp u.val‖ ^ 2) := by
  have hθ : 0 < θ := hP_ell.1
  -- θ Σᵢ ∫ (∂ᵢu)² ≤ B(u,u) = (f, u)_{L²} ≤ ‖f‖‖u‖_{L²} ≤ (‖f‖² + ‖u‖²_{L²})/2
  have hlow := parabilinform_principal_lower P hP_ell hM.1 u
  have hCS : inner ℝ f (WkpU.toLp u.val) ≤ ‖f‖ * ‖WkpU.toLp u.val‖ :=
    real_inner_le_norm f (WkpU.toLp u.val)
  have hyoung : ‖f‖ * ‖WkpU.toLp u.val‖ ≤ (‖f‖ ^ 2 + ‖WkpU.toLp u.val‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f‖ - ‖WkpU.toLp u.val‖)]
  have hchain : θ * (∑ i : Fin d, ∫ x, partialU i u x * partialU i u x ∂(μU d U))
      ≤ (‖f‖ ^ 2 + ‖WkpU.toLp u.val‖ ^ 2) / 2 := by
    refine hlow.trans ?_
    rw [← parabilinform_of_secondOrderOnly P h2 u u, hu u]
    exact hCS.trans hyoung
  have h2θ : (0 : ℝ) < 2 * θ := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h2θ]
  nlinarith [hchain]

end Elliptic

import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.RayleighQuotient
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.LaxMilgramVariants
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.SolutionOperator

/-!
# The weak Dirichlet problem for Poisson's equation on `H¹₀(Ω)`

For a bounded open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) and `f ∈ L²(Ω)`, the weak
formulation of

  `−Δu = f in Ω`, `u = 0 on ∂Ω`

is: `u ∈ H¹₀(Ω)` (`H1Zero volume Ω ℝ`) and `∫_Ω Du · Dv = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`
(`Elliptic.IsWeakSolutionPoisson`). This file packages the Dirichlet form
`a(u,v) = Σᵢ ⟪∂ᵢu, ∂ᵢv⟫_{L²}` of `DirichletPrinciple.lean` as a continuous bilinear map on the
Hilbert space `H¹₀(Ω)` (`dirichletFormCLM`), proves its coercivity from the `L²` Poincaré
inequality (`dirichletFormCLM_isCoercive`), and derives existence and uniqueness of the weak
solution via Lax–Milgram (`existsUnique_weakSolutionPoisson`), together with the **solution
operator** `poissonSolOp : L²(Ω) →L H¹₀(Ω)`.

We also record

* `abs_dirichletForm_le_sqrt` — the Cauchy–Schwarz inequality `|a(u,v)|² ≤ E(u) E(v)`;
* `isWeakSolutionPoisson_iff_isWeakSolution` — agreement with the divergence-form notion
  `Elliptic.IsWeakSolution` for the Laplace coefficients `aᵢⱼ = δᵢⱼ`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### The Dirichlet form as a continuous bilinear map on `H¹₀(Ω)` -/

/-- `dirichletForm` preserves addition in the first argument. -/
theorem dirichletForm_add_left (u v w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm (u + v) w = dirichletForm u w + dirichletForm v w := by
  rw [dirichletForm_comm, dirichletForm_add_right, dirichletForm_comm w u, dirichletForm_comm w v]

/-- `dirichletForm (c • u) w` equals `c * dirichletForm u w`. -/
theorem dirichletForm_smul_left (c : ℝ) (u w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm (c • u) w = c * dirichletForm u w := by
  rw [dirichletForm_comm, dirichletForm_smul_right, dirichletForm_comm]

/-- `E(c • u) = c² E(u)`. -/
theorem dirichletEnergy_smul (c : ℝ) (u : WkpSpace volume Ω 2 1 ℝ) :
    dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
  rw [← dirichletForm_self, dirichletForm_smul_left, dirichletForm_smul_right,
    dirichletForm_self]; ring

/-- **Cauchy–Schwarz for the Dirichlet form**: `a(u,v)² ≤ E(u) E(v)`. -/
theorem sq_dirichletForm_le (u v : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u v ^ 2 ≤ dirichletEnergy u * dirichletEnergy v := by
  rw [dirichletForm_eq_inner_derivLp, dirichletEnergy_eq_norm_derivLp_sq,
    dirichletEnergy_eq_norm_derivLp_sq, ← mul_pow]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- The Dirichlet form on the Hilbert space `H¹₀(Ω)`, as a continuous bilinear map. -/
noncomputable def dirichletFormCLM : H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H1Zero volume Ω ℝ ↦ dirichletForm u.val v.val)
      (fun u₁ u₂ v ↦ dirichletForm_add_left u₁.val u₂.val v.val)
      (fun c u v ↦ (dirichletForm_smul_left c u.val v.val).trans (smul_eq_mul c _).symm)
      (fun u v₁ v₂ ↦ dirichletForm_add_right u.val v₁.val v₂.val)
      (fun c u v ↦ (dirichletForm_smul_right u.val c v.val).trans (smul_eq_mul c _).symm))
    (Fintype.card (Fin d))
    (fun u v ↦ by
      change ‖dirichletForm u.val v.val‖ ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact (abs_dirichletForm_le u.val v.val).trans_eq (by rw [finrank_euclideanSpace]; rfl))

/-- `dirichletFormCLM (Ω := Ω) u v` equals `dirichletForm u.1 v.1`. -/
@[simp] theorem dirichletFormCLM_apply (u v : H1Zero volume Ω ℝ) :
    dirichletFormCLM (Ω := Ω) u v = dirichletForm u.val v.val := rfl

/-- `‖u‖²_{L²} = ⟪u,u⟫_{L²}` for the `L²` part of an `H¹` element. -/
theorem l2Inner_self_eq_norm_sq (u : WkpSpace volume Ω 2 1 ℝ) :
    l2Inner u u = ‖u.toLp‖ ^ 2 := by
  unfold l2Inner; exact real_inner_self_eq_norm_sq _

/-- Under the Poincaré inequality `‖u‖²_{L²} ≤ C_P ‖Du‖²_{L²}`, the full `H¹` norm is controlled by
the Dirichlet energy: `‖u‖²_{H¹} ≤ (1 + C_P) E(u)`. -/
theorem norm_sq_le_one_add_mul_dirichletEnergy_of_norm_toLp_sq_le {Cp : ℝ} (u : H1Zero volume Ω ℝ)
    (hP : ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2) :
    ‖u‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy u.val := by
  rw [← dirichletEnergy_eq_norm_derivLp_sq] at hP
  have h := norm_sq_eq_toLp_add_dirichletEnergy u.val
  rw [← HkZero.norm_def] at h
  rw [h]
  linarith

/-- **Coercivity of the Dirichlet form** on `H¹₀(Ω)` from the Poincaré inequality with constant
`C_P`: `a(u,u) ≥ (1 + C_P)⁻¹ ‖u‖²_{H¹}`. -/
theorem dirichletFormCLM_isCoercive {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.val.toLp‖ ^ 2 ≤ Cp * ‖u.val.derivLp 1 le_rfl‖ ^ 2) :
    IsCoercive (dirichletFormCLM (Ω := Ω)) := by
  have h1 : (0 : ℝ) < 1 + Cp := by linarith
  refine ⟨(1 + Cp)⁻¹, inv_pos.mpr h1, fun u ↦ ?_⟩
  have hk := norm_sq_le_one_add_mul_dirichletEnergy_of_norm_toLp_sq_le u (hPoincare u)
  rw [dirichletFormCLM_apply, dirichletForm_self]
  calc (1 + Cp)⁻¹ * ‖u‖ * ‖u‖ = (1 + Cp)⁻¹ * ‖u‖ ^ 2 := by ring
    _ ≤ (1 + Cp)⁻¹ * ((1 + Cp) * dirichletEnergy u.val) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr h1.le)
    _ = dirichletEnergy u.val := by field_simp

/-- For bounded `Ω`, the Dirichlet form is coercive on `H¹₀(Ω)`. -/
theorem dirichletFormCLM_isCoercive_of_isBounded [NeZero d]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCoercive (dirichletFormCLM (Ω := Ω)) := by
  obtain ⟨Cp, hCp, hP⟩ := HkZero.exists_norm_toLp_sq_le_of_isBounded (μ := volume) (F := ℝ) hb
  exact dirichletFormCLM_isCoercive hCp.le hP

/-! ### Weak solutions of `−Δu = f`, `u = 0` on `∂Ω` -/

/-- **Weak solution of the Poisson–Dirichlet problem**: `u ∈ H¹₀(Ω)` with
`∫_Ω Du · Dv = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. -/
def IsWeakSolutionPoisson (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : H1Zero volume Ω ℝ) : Prop :=
  ∀ v : H1Zero volume Ω ℝ, dirichletForm u.val v.val = ⟪f, v.val.toLp⟫_ℝ

/-- The coefficients of `−Δ`: `aᵢⱼ = δᵢⱼ`, `b = 0`, `c = 0`. -/
noncomputable def laplaceCoeffs (d : ℕ) : ParabolicCoeffs d :=
  laplaceDriftCoeffs (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ measurable_const)

/-- `laplaceCoeffs d` has only a second-order part. -/
theorem laplaceCoeffs_isSecondOrderOnly : IsSecondOrderOnly (laplaceCoeffs d) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The coefficients of the Laplacian are uniformly bounded by one. -/
theorem laplaceCoeffs_isBounded : (laplaceCoeffs d).IsBounded 1 := by
  have h := laplaceDriftCoeffs_isBounded (d := d) (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ measurable_const)
    (Mb := 0) (fun _ _ ↦ by simp)
  have hmax : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  rw [hmax] at h
  exact h

/-- The Laplace coefficients are uniformly parabolic with ellipticity constant one. -/
theorem laplaceCoeffs_isUniformlyParabolic : (laplaceCoeffs d).IsUniformlyParabolic Ω 1 :=
  laplaceDriftCoeffs_isUniformlyParabolic _ _

/-- `⟪∂ᵢu, ∂ᵢv⟫_{L²} = ∫_Ω ∂ᵢu ∂ᵢv`. -/
theorem inner_partialDerivLp_eq_integral (u v : H1Zero volume Ω ℝ) (i : Fin d) :
    ⟪u.val.partialDerivLp i le_rfl, v.val.partialDerivLp i le_rfl⟫_ℝ
      = ∫ x in Ω, u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.inner_apply]

/-- The Dirichlet form is the bilinear form of the Laplace coefficients. -/
theorem dirichletForm_eq_parabilinform_laplace (u v : H1Zero volume Ω ℝ) :
    dirichletForm u.val v.val = parabilinform (laplaceCoeffs d) u v := by
  rw [laplaceCoeffs, parabilinform_laplaceDriftCoeffs]
  have hint : ∀ i : Fin d, Integrable
      (fun x ↦ u.val.partialDerivLp i le_rfl x * v.val.partialDerivLp i le_rfl x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun i ↦ by
      have hu := Lp.memLp (u.val.partialDerivLp i le_rfl)
      have hv := Lp.memLp (v.val.partialDerivLp i le_rfl)
      exact hu.integrable_mul hv
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  rw [dirichletForm_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_partialDerivLp_eq_integral u v i

/-- `IsWeakSolutionPoisson` agrees with the divergence-form notion `Elliptic.IsWeakSolution` for
the Laplace coefficients. -/
theorem isWeakSolutionPoisson_iff_isWeakSolution
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (u : H1Zero volume Ω ℝ) :
    IsWeakSolutionPoisson f u ↔ IsWeakSolution (laplaceCoeffs d) f u :=
  forall_congr' fun v ↦ by rw [dirichletForm_eq_parabilinform_laplace]

/-- Testing the weak formulation with `v = u`: `E(u) = ⟪f, u⟫_{L²}`. -/
theorem IsWeakSolutionPoisson.dirichletEnergy_eq
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} {u : H1Zero volume Ω ℝ}
    (hu : IsWeakSolutionPoisson f u) : dirichletEnergy u.val = ⟪f, u.val.toLp⟫_ℝ := by
  rw [← dirichletForm_self]; exact hu u

variable [NeZero d]

/-- **Existence and uniqueness of the weak solution** of `−Δu = f`, `u = 0` on `∂Ω`, for bounded
`Ω` and `f ∈ L²(Ω)` (Lax–Milgram for the coercive Dirichlet form). -/
theorem existsUnique_weakSolutionPoisson
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : H1Zero volume Ω ℝ, IsWeakSolutionPoisson f u :=
  (dirichletFormCLM_isCoercive_of_isBounded hb).existsUnique_forall_eq
    (HkNeg.ofLp volume Ω 1 ℝ f)

/-! ### The solution operator -/

/-- **The solution operator** `S : L²(Ω) →L H¹₀(Ω)` of the Poisson–Dirichlet problem on a bounded
domain: `S f` is the unique weak solution of `−Δu = f`, `u = 0` on `∂Ω`. It is the composite of the
Riesz representer `HkZero.solutionOperator f` of `v ↦ ⟪f, v⟫_{L²}` with the inverse of the
Lax–Milgram isomorphism of the Dirichlet form. -/
noncomputable def poissonSolOp (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] H1Zero volume Ω ℝ :=
  (dirichletFormCLM_isCoercive_of_isBounded (Ω := Ω)
    hb).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
      (HkZero.solutionOperator volume Ω 1 ℝ)

/-- `S f` is a weak solution. -/
theorem poissonSolOp_isWeakSolution
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsWeakSolutionPoisson f (poissonSolOp hb f) := by
  intro v
  set hcoer := dirichletFormCLM_isCoercive_of_isBounded (Ω := Ω) hb
  set r := HkZero.solutionOperator volume Ω 1 ℝ f
  have h1 := hcoer.continuousLinearEquivOfBilin_apply (hcoer.continuousLinearEquivOfBilin.symm r) v
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  have hS : poissonSolOp hb f = hcoer.continuousLinearEquivOfBilin.symm r := rfl
  rw [hS, ← dirichletFormCLM_apply (hcoer.continuousLinearEquivOfBilin.symm r) v]
  exact h1.symm.trans (HkZero.inner_solutionOperator (μ := volume) (Ω := Ω) (k := 1) f v)

/-- The weak solution is `S f`. -/
theorem IsWeakSolutionPoisson.eq_poissonSolOp
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : H1Zero volume Ω ℝ} (hu : IsWeakSolutionPoisson f u) : u = poissonSolOp hb f :=
  (existsUnique_weakSolutionPoisson hb f).unique hu (poissonSolOp_isWeakSolution hb f)

/-- `a(S f, v) = ⟪f, v⟫_{L²}`. -/
theorem dirichletForm_poissonSolOp
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : H1Zero volume Ω ℝ) :
    dirichletForm (poissonSolOp hb f).val v.val = ⟪f, v.val.toLp⟫_ℝ :=
  poissonSolOp_isWeakSolution hb f v

end Elliptic

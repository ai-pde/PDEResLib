import PDE.Equations.Elliptic.RayleighQuotient
import PDE.Equations.Elliptic.DivergenceForm.LaxMilgramVariants
import PDE.FunctionSpaces.SobolevSpace.PoincareInequalityL2

/-!
# The weak Dirichlet problem for Poisson's equation on `H¹₀(U)`

For a bounded open set `U ⊆ ℝᵈ` and `f ∈ L²(U)`, the weak formulation of

  `−Δu = f in U`, `u = 0 on ∂U`

is: `u ∈ H¹₀(U)` and `∫_U Du · Dv = ∫_U f v` for every `v ∈ H¹₀(U)`
(`Elliptic.IsWeakSolutionPoisson`). This file packages the Dirichlet form
`a(u,v) = Σᵢ ⟪∂ᵢu, ∂ᵢv⟫_{L²}` of `DirichletPrinciple.lean` as a continuous bilinear map on the
Hilbert space `H¹₀(U)` (`dirichletFormCLM`), proves its coercivity from the `L²` Poincaré
inequality (`dirichletFormCLM_isCoercive`), and derives existence and uniqueness of the weak
solution via Lax–Milgram (`existsUnique_weakSolutionPoisson`), together with the **solution
operator** `poissonSolOp : L²(U) →L H¹₀(U)`.

We also record

* `gradComp_ae_eq_of_repr` — for `w ∈ H¹(U)` a.e. equal to a test function `φ ∈ C_c^∞(U)`, the
  weak partial `∂ᵢw` is the classical partial `∂ᵢφ` a.e.;
* `abs_dirichletForm_le_sqrt` — the Cauchy–Schwarz inequality `|a(u,v)|² ≤ E(u) E(v)`;
* `isWeakSolutionPoisson_iff_isWeakSolution` — agreement with the divergence-form notion
  `Elliptic.IsWeakSolution` for the Laplace coefficients `aᵢⱼ = δᵢⱼ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Weak partials of test-function representatives -/

/-- For `w ∈ H¹(U)` a.e. equal to `φ ∈ C_c^∞(U)`, the `i`-th weak partial of `w` is `∂ᵢφ` a.e. -/
theorem gradComp_ae_eq_of_repr (w : WkpU d 1 2 U hU) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hw : ⇑w =ᵐ[μU d U] φ) (i : Fin d) :
    ((gradComp w i : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hDCc := FderivCcinfty (fun _ : Fin 1 => i) hφ
  have hIs : IsWeakMultiDerivU U (fun _ : Fin 1 => i) w.val
      (ccClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ (fun _ => i) hw
      (ccClass_coe hDCc.2.2.continuous hDCc.1)
  have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => i) w.val
      (WkpU.hasWeakDeriv w 1 le_rfl (fun _ => i))
      (ccClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  have h1 : ((gradComp w i : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv w 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).coeFn_toLp
  refine h1.trans (huniq.trans ((ccClass_coe hDCc.2.2.continuous hDCc.1).trans
    (.of_forall fun x => ?_)))
  show (iteratedFDeriv ℝ 1 φ x) (unitSeq (fun _ : Fin 1 => i)) = fderiv ℝ φ x (Pi.single i 1)
  rw [iteratedFDeriv_one_apply]; rfl

/-! ### The Dirichlet form as a continuous bilinear map on `H¹₀(U)` -/

theorem dirichletForm_add_left (u v w : WkpU d 1 2 U hU) :
    dirichletForm (u + v) w = dirichletForm u w + dirichletForm v w := by
  rw [dirichletForm_comm, dirichletForm_add_right, dirichletForm_comm w u, dirichletForm_comm w v]

theorem dirichletForm_smul_left (c : ℝ) (u w : WkpU d 1 2 U hU) :
    dirichletForm (c • u) w = c * dirichletForm u w := by
  rw [dirichletForm_comm, dirichletForm_smul_right, dirichletForm_comm]

/-- `E(c • u) = c² E(u)`. -/
theorem dirichletEnergy_smul (c : ℝ) (u : WkpU d 1 2 U hU) :
    dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
  rw [← dirichletForm_self, dirichletForm_smul_left, dirichletForm_smul_right,
    dirichletForm_self]; ring

/-- **Cauchy–Schwarz for the Dirichlet form**: `a(u,v)² ≤ E(u) E(v)`. -/
theorem sq_dirichletForm_le (u v : WkpU d 1 2 U hU) :
    dirichletForm u v ^ 2 ≤ dirichletEnergy u * dirichletEnergy v := by
  unfold dirichletForm dirichletEnergy
  have h : |∑ i, ⟪gradComp u i, gradComp v i⟫_ℝ| ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp v i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
  calc (∑ i, ⟪gradComp u i, gradComp v i⟫_ℝ) ^ 2
      = |∑ i, ⟪gradComp u i, gradComp v i⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, ‖gradComp u i‖ * ‖gradComp v i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ ≤ (∑ i, ‖gradComp u i‖ ^ 2) * ∑ i, ‖gradComp v i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The Dirichlet form on the Hilbert space `H¹₀(U)`, as a continuous bilinear map. -/
noncomputable def dirichletFormCLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H1U0 d U hU => dirichletForm u.val v.val)
      (fun u₁ u₂ v => dirichletForm_add_left u₁.val u₂.val v.val)
      (fun c u v => (dirichletForm_smul_left c u.val v.val).trans (smul_eq_mul c _).symm)
      (fun u v₁ v₂ => dirichletForm_add_right u.val v₁.val v₂.val)
      (fun c u v => (dirichletForm_smul_right u.val c v.val).trans (smul_eq_mul c _).symm))
    (Fintype.card (Fin d))
    (fun u v => by
      show ‖dirichletForm u.val v.val‖ ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact abs_dirichletForm_le u.val v.val)

@[simp] theorem dirichletFormCLM_apply (u v : H1U0 d U hU) :
    dirichletFormCLM (hU := hU) u v = dirichletForm u.val v.val := rfl

/-- `E(u) = Σₛ ‖∂ₛu‖²` over the first-order multi-indices `s : Fin 1 → Fin d` (the form of the
gradient norm used by the Poincaré inequality). -/
theorem dirichletEnergy_eq_sum_multiIndex (u : WkpU d 1 2 U hU) :
    dirichletEnergy u = ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u 1 le_rfl s‖ ^ 2 := by
  rw [sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u 1 le_rfl s‖ ^ 2)]; rfl

/-- `‖u‖²_{L²} = ⟪u,u⟫_{L²}` for the `L²` part of an `H¹` element. -/
theorem l2Inner_self_eq_norm_sq (u : WkpU d 1 2 U hU) :
    l2Inner u u = ‖WkpU.toLp u‖ ^ 2 := by
  unfold l2Inner; exact real_inner_self_eq_norm_sq _

/-- Under the Poincaré inequality `‖u‖²_{L²} ≤ C_P E(u)`, the full `H¹` norm is controlled by the
Dirichlet energy: `‖u‖²_{H¹} ≤ (1 + C_P) E(u)`. -/
theorem norm_sq_le_dirichletEnergy_of_poincare {Cp : ℝ} (u : H1U0 d U hU)
    (hP : ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2) :
    ‖u‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy u.val := by
  rw [H1_norm_sq_split u, ← dirichletEnergy_eq_sum_multiIndex] at *
  linarith

/-- **Coercivity of the Dirichlet form** on `H¹₀(U)` from the Poincaré inequality with constant
`C_P`: `a(u,u) ≥ (1 + C_P)⁻¹ ‖u‖²_{H¹}`. -/
theorem dirichletFormCLM_isCoercive {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2) :
    IsCoercive (dirichletFormCLM (hU := hU)) := by
  have h1 : (0 : ℝ) < 1 + Cp := by linarith
  refine ⟨(1 + Cp)⁻¹, inv_pos.mpr h1, fun u => ?_⟩
  have hk := norm_sq_le_dirichletEnergy_of_poincare u (hPoincare u)
  rw [dirichletFormCLM_apply, dirichletForm_self]
  calc (1 + Cp)⁻¹ * ‖u‖ * ‖u‖ = (1 + Cp)⁻¹ * ‖u‖ ^ 2 := by ring
    _ ≤ (1 + Cp)⁻¹ * ((1 + Cp) * dirichletEnergy u.val) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr h1.le)
    _ = dirichletEnergy u.val := by field_simp

/-- For bounded `U`, the Dirichlet form is coercive on `H¹₀(U)`. -/
theorem dirichletFormCLM_isCoercive_of_isBounded (hb : Bornology.IsBounded U) :
    IsCoercive (dirichletFormCLM (d := d) (U := U) (hU := hU)) := by
  obtain ⟨Cp, hCp, hP⟩ := Sobolev.exists_poincare_const_sq (hU := hU) hb
  exact dirichletFormCLM_isCoercive hCp hP

/-! ### Weak solutions of `−Δu = f`, `u = 0` on `∂U` -/

/-- **Weak solution of the Poisson–Dirichlet problem**: `u ∈ H¹₀(U)` with
`∫_U Du · Dv = ∫_U f v` for every `v ∈ H¹₀(U)`. -/
def IsWeakSolutionPoisson (f : Lp ℝ 2 (μU d U)) (u : H1U0 d U hU) : Prop :=
  ∀ v : H1U0 d U hU, dirichletForm u.val v.val = ⟪f, WkpU.toLp v.val⟫_ℝ

/-- The coefficients of `−Δ`: `aᵢⱼ = δᵢⱼ`, `b = 0`, `c = 0`. -/
noncomputable def laplaceCoeffs (d : ℕ+) : ParabolicCoeffs d :=
  laplaceDriftCoeffs (fun _ _ => (0 : ℝ)) (fun _ => measurable_const)

theorem laplaceCoeffs_isSecondOrderOnly : IsSecondOrderOnly (laplaceCoeffs d) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem laplaceCoeffs_isBounded : (laplaceCoeffs d).IsBounded 1 := by
  have h := laplaceDriftCoeffs_isBounded (d := d) (fun _ _ => (0 : ℝ)) (fun _ => measurable_const)
    (Mb := 0) (fun _ _ => by simp)
  have hmax : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  rw [hmax] at h
  exact h

theorem laplaceCoeffs_isUniformlyParabolic : (laplaceCoeffs d).IsUniformlyParabolic U 1 :=
  laplaceDriftCoeffs_isUniformlyParabolic _ _

/-- `⟪∂ᵢu, ∂ᵢv⟫_{L²} = ∫_U ∂ᵢu ∂ᵢv` in terms of the Galerkin layer's `partialU`. -/
theorem inner_gradComp_eq_integral (u v : H1U0 d U hU) (i : Fin d) :
    ⟪gradComp u.val i, gradComp v.val i⟫_ℝ = ∫ x, partialU i u x * partialU i v x ∂(μU d U) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(WkpU.weakDeriv_memLp u.val 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp v.val 1 le_rfl (fun _ => i)).coeFn_toLp] with x hx hy
  simp only [gradComp, WkpU.derivtoLp, RCLike.inner_apply, RCLike.conj_to_real] at hx hy ⊢
  rw [hx, hy, partialU, partialU]; ring

/-- The Dirichlet form is the bilinear form of the Laplace coefficients. -/
theorem dirichletForm_eq_parabilinform_laplace (u v : H1U0 d U hU) :
    dirichletForm u.val v.val = parabilinform (laplaceCoeffs d) u v := by
  rw [laplaceCoeffs, parabilinform_laplaceDriftCoeffs]
  have hint : ∀ i : Fin d, Integrable (fun x => partialU i u x * partialU i v x) (μU d U) :=
    fun i => HkU.integrable_weakDeriv_mul u.val v.val 1 le_rfl (fun _ => i)
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  unfold dirichletForm
  exact Finset.sum_congr rfl fun i _ => inner_gradComp_eq_integral u v i

/-- `IsWeakSolutionPoisson` agrees with the divergence-form notion `Elliptic.IsWeakSolution` for
the Laplace coefficients. -/
theorem isWeakSolutionPoisson_iff_isWeakSolution (f : Lp ℝ 2 (μU d U)) (u : H1U0 d U hU) :
    IsWeakSolutionPoisson f u ↔ IsWeakSolution (laplaceCoeffs d) f u :=
  forall_congr' fun v => by rw [dirichletForm_eq_parabilinform_laplace]

/-- **Existence and uniqueness of the weak solution** of `−Δu = f`, `u = 0` on `∂U`, for bounded
`U` and `f ∈ L²(U)` (Lax–Milgram for the coercive Dirichlet form). -/
theorem existsUnique_weakSolutionPoisson (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U)) :
    ∃! u : H1U0 d U hU, IsWeakSolutionPoisson f u := by
  exact laxMilgram (dirichletFormCLM (hU := hU))
    (dirichletFormCLM_isCoercive_of_isBounded hb) (L2ToHinvCLM f)

/-- Testing the weak formulation with `v = u`: `E(u) = ⟪f, u⟫_{L²}`. -/
theorem IsWeakSolutionPoisson.dirichletEnergy_eq {f : Lp ℝ 2 (μU d U)} {u : H1U0 d U hU}
    (hu : IsWeakSolutionPoisson f u) : dirichletEnergy u.val = ⟪f, WkpU.toLp u.val⟫_ℝ := by
  rw [← dirichletForm_self]; exact hu u

/-! ### The solution operator -/

/-- **The solution operator** `S : L²(U) →L H¹₀(U)` of the Poisson–Dirichlet problem on a bounded
domain: `S f` is the unique weak solution of `−Δu = f`, `u = 0` on `∂U`. It is the composite of the
Riesz representer `solOp f` of `v ↦ ⟪f, v⟫_{L²}` with the inverse of the Lax–Milgram isomorphism of
the Dirichlet form. -/
noncomputable def poissonSolOp (hb : Bornology.IsBounded U) :
    Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU :=
  ((dirichletFormCLM_isCoercive_of_isBounded (hU := hU) hb).continuousLinearEquivOfBilin.symm :
    H1U0 d U hU →L[ℝ] H1U0 d U hU).comp (solOp (hU := hU))

/-- `S f` is a weak solution. -/
theorem poissonSolOp_isWeakSolution (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U)) :
    IsWeakSolutionPoisson f (poissonSolOp (hU := hU) hb f) := by
  intro v
  set hcoer := dirichletFormCLM_isCoercive_of_isBounded (hU := hU) hb
  have h1 := hcoer.continuousLinearEquivOfBilin_apply
    (hcoer.continuousLinearEquivOfBilin.symm (solOp (hU := hU) f)) v
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [← dirichletFormCLM_apply]
  show dirichletFormCLM (hcoer.continuousLinearEquivOfBilin.symm (solOp (hU := hU) f)) v = _
  rw [← h1, solOp_inner, H1U0.toL2CLM_apply]

/-- The weak solution is `S f`. -/
theorem IsWeakSolutionPoisson.eq_poissonSolOp (hb : Bornology.IsBounded U) {f : Lp ℝ 2 (μU d U)}
    {u : H1U0 d U hU} (hu : IsWeakSolutionPoisson f u) : u = poissonSolOp (hU := hU) hb f :=
  (existsUnique_weakSolutionPoisson hb f).unique hu (poissonSolOp_isWeakSolution hb f)

/-- `a(S f, v) = ⟪f, v⟫_{L²}`. -/
theorem dirichletForm_poissonSolOp (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U))
    (v : H1U0 d U hU) :
    dirichletForm (poissonSolOp (hU := hU) hb f).val v.val = ⟪f, WkpU.toLp v.val⟫_ℝ :=
  poissonSolOp_isWeakSolution hb f v

end Elliptic

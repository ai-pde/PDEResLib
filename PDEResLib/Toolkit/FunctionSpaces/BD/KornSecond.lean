import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import PDEResLib.Toolkit.FunctionSpaces.BD.HarmonicKorn
import PDEResLib.Toolkit.FunctionSpaces.BD.Korn
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.DirichletPrinciple
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Weyl
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Localization

/-!
# Korn's second inequality

Let `Ω` be a bounded open convex set of a finite-dimensional inner product space `E`. For
`u ∈ W^{1,2}(Ω; E)`, without boundary condition,
`‖Du‖_{L²(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖sym Du‖_{L²(Ω)})`.

The proof is that of Kondratiev and Oleinik. In an orthonormal basis `b`, the component `uᵢ`
satisfies `Δuᵢ = div (2 e bᵢ - (tr e) bᵢ)`, with `e = sym Du`. If `wᵢ ∈ H¹₀(Ω)` solves the same
equation, then `u - w` has harmonic components, and `w` is bounded in `H¹(Ω)` by `e` in `L²(Ω)`.
The inequality for `u - w` is `PDEResLib.exists_lintegral_fderiv_sq_le_of_harmonic`.

## Main results

* `PDEResLib.exists_weakSolution_divergence`: the weak solution of `Δw = div G` in `H¹₀(Ω)`.
* `PDEResLib.integral_mul_laplacian_eq_strain`: the equation for the components of `u`.
* `PDEResLib.exists_eLpNorm_fderiv_le`: **Korn's second inequality** on bounded convex sets.
* `PDEResLib.exists_eLpNorm_fderiv_le_of_iUnion`: the inequality on finite unions of such sets.
  General Lipschitz domains are not covered.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Module InnerProductSpace
open scoped ENNReal NNReal ContDiff Laplacian RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-! ### The Dirichlet problem with a divergence on the right-hand side -/

variable (Ω) in
/-- The Dirichlet form on `H¹₀(Ω)` as a continuous bilinear map. -/
private def dirichletCLM : H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H1Zero volume Ω ℝ ↦ Elliptic.dirichletForm u.val v.val)
      (fun u₁ u₂ v ↦ by
        rw [Elliptic.dirichletForm_comm, Elliptic.dirichletForm_comm u₁.val,
          Elliptic.dirichletForm_comm u₂.val]
        exact Elliptic.dirichletForm_add_right v.val u₁.val u₂.val)
      (fun c u v ↦ by
        rw [Elliptic.dirichletForm_comm, Elliptic.dirichletForm_comm u.val]
        exact Elliptic.dirichletForm_smul_right v.val c u.val)
      (fun u v₁ v₂ ↦ Elliptic.dirichletForm_add_right u.val v₁.val v₂.val)
      (fun c u v ↦ Elliptic.dirichletForm_smul_right u.val c v.val))
    (finrank ℝ E) (fun u v ↦ Elliptic.abs_dirichletForm_le u.val v.val)

/-- The Dirichlet form is coercive on `H¹₀(Ω)` for bounded `Ω`. -/
private theorem dirichletCLM_isCoercive [Nontrivial E]
    (hb : Bornology.IsBounded (Ω : Set E)) : IsCoercive (dirichletCLM Ω) := by
  obtain ⟨Cp, hCp, hP⟩ := HkZero.exists_norm_toLp_sq_le_of_isBounded (μ := volume) (F := ℝ) hb
  have h1 : (0 : ℝ) < 1 + Cp := by linarith
  refine ⟨(1 + Cp)⁻¹, inv_pos.mpr h1, fun u ↦ ?_⟩
  have h2 := Elliptic.norm_sq_eq_toLp_add_dirichletEnergy u.val
  have h3 := hP u
  rw [← Elliptic.dirichletEnergy_eq_norm_derivLp_sq] at h3
  have h4 : ‖u‖ = ‖u.val‖ := rfl
  change (1 + Cp)⁻¹ * ‖u‖ * ‖u‖ ≤ Elliptic.dirichletForm u.val u.val
  rw [Elliptic.dirichletForm_self, h4, mul_assoc, ← sq, inv_mul_le_iff₀ h1, h2]
  linarith

/-- **The weak solution of `Δw = div G` in `H¹₀(Ω)`**, `Ω` bounded and `G ∈ L²(Ω; E)`: it is
bounded in `H¹(Ω)` by the `L²` norm of `G`. -/
theorem exists_weakSolution_divergence [Nontrivial E] (hb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ G : Lp E 2 (volume.restrict (Ω : Set E)), ∃ w : H1Zero volume Ω ℝ,
      ‖w‖ ≤ C * ‖G‖ ∧ ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in Ω, (w : WkpSpace volume Ω 2 1 ℝ) x * Δ (φ : E → ℝ) x =
          -∫ x in Ω, fderiv ℝ φ x (G x) := by
  let L := (dirichletCLM_isCoercive hb).continuousLinearEquivOfBilin
  let R : H1Neg volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ :=
    { toFun := (InnerProductSpace.toDual ℝ (H1Zero volume Ω ℝ)).symm
      map_add' := map_add _
      map_smul' := fun c ℓ ↦ by rw [map_smulₛₗ, conj_trivial, RingHom.id_apply]
      cont := LinearIsometryEquiv.continuous _ }
  let T : Lp E 2 (volume.restrict (Ω : Set E)) →L[ℝ] H1Zero volume Ω ℝ :=
    -((L.symm : H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ) ∘L R ∘L H1Neg.divergence volume Ω)
  refine ⟨‖T‖₊, fun G ↦ ⟨T G, T.le_opNorm G, fun φ ↦ ?_⟩⟩
  let ψ : H1Zero volume Ω ℝ :=
    ⟨testFunctionToWkpSpace volume Ω 2 1 ℝ φ, testFunctionToWkpSpace_mem_WkpZero φ⟩
  have h1 : Elliptic.dirichletForm (T G).val ψ.val = -H1Neg.divergence volume Ω G ψ := by
    have h2 : ⟪L (T G), ψ⟫ = Elliptic.dirichletForm (T G).val ψ.val :=
      (dirichletCLM_isCoercive hb).continuousLinearEquivOfBilin_apply (T G) ψ
    have h3 : L (T G) = -R (H1Neg.divergence volume Ω G) := by
      change L (-(L.symm (R (H1Neg.divergence volume Ω G)))) = _
      rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
    rw [← h2, h3, inner_neg_left]
    refine congrArg Neg.neg ?_
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := ψ) (y := H1Neg.divergence volume Ω G)
  have h4 := Elliptic.dirichletForm_testFunctionToWkpSpace_eq_neg_integral_mul_laplacian (T G).val φ
  have h5 : ∫ x in Ω, weakFDeriv volume Ω (ψ : WkpSpace volume Ω 2 1 ℝ) x (G x) =
      ∫ x in Ω, fderiv ℝ φ x (G x) := by
    refine integral_congr_ae ?_
    have hφ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    filter_upwards [weakFDeriv_congr_ae
      (coeFn_testFunctionToWkpSpace (μ := volume) (p := 2) (k := 1) φ),
      weakFDeriv_ae_eq_fderiv hφ.contDiffOn] with x h6 h7
    rw [← h7, ← h6]
  rw [h1, H1Neg.divergence_apply, h5, neg_neg] at h4
  rw [h4, neg_neg]

/-! ### The equation for the components -/

section Equation

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u : E → E} {Du : E → E →L[ℝ] E}

/-- The field `2 e bᵢ - (tr e) bᵢ`, `e = sym A`, whose divergence is `Δuᵢ` for `A = Du`. -/
def strainField (i : ι) (A : E →L[ℝ] E) : E :=
  (∑ j, (⟪b j, A (b i)⟫ + ⟪b i, A (b j)⟫) • b j) - (∑ j, ⟪b j, A (b j)⟫) • b i

/-- `∫ ∂_a f ∂_c φ = ∫ ∂_c f ∂_a φ` for a weakly differentiable `f` and a test function `φ`. -/
theorem HasWeakFDeriv.integral_apply_mul_fderiv_comm {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}
    (hf : HasWeakFDeriv volume Ω f Df) (φ : 𝓓(Ω, ℝ)) (a c : E) :
    ∫ x in Ω, fderiv ℝ φ x c * Df x a = ∫ x in Ω, fderiv ℝ φ x a * Df x c := by
  have h1 := (hf.2 a).2.2 (H1Neg.testLineDeriv φ c)
  have h2 := (hf.2 c).2.2 (H1Neg.testLineDeriv φ a)
  have hs (x : E) : fderiv ℝ (H1Neg.testLineDeriv φ c) x a =
      fderiv ℝ (H1Neg.testLineDeriv φ a) x c := by
    have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have hd : Differentiable ℝ (fderiv ℝ (φ : E → ℝ)) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have e (p q : E) : fderiv ℝ (H1Neg.testLineDeriv φ p) x q = fderiv ℝ (fderiv ℝ φ) x q p := by
      change fderiv ℝ (fun y ↦ fderiv ℝ φ y p) x q = _
      rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
      simp
    rw [e, e]
    exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) a c
  simp only [hs, smul_eq_mul] at h1 h2
  exact neg_injective (h1.symm.trans h2)

/-- **The equation `Δuᵢ = div (2 e bᵢ - (tr e) bᵢ)`** in weak form. -/
theorem integral_mul_laplacian_eq_strain (hu : HasWeakFDeriv volume Ω u Du) (i : ι)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, ⟪b i, u x⟫ * Δ (φ : E → ℝ) x =
      -∫ x in Ω, fderiv ℝ φ x (strainField b i (Du x)) := by
  have hc (j : ι) : HasWeakFDeriv volume Ω (fun x ↦ ⟪b j, u x⟫)
      (fun x ↦ (innerSL ℝ (b j)).comp (Du x)) := hu.continuousLinearMap_comp (innerSL ℝ (b j))
  have hint (j : ι) (a c : E) :
      Integrable (fun x ↦ fderiv ℝ φ x c * ⟪b j, Du x a⟫) (volume.restrict Ω) :=
    (integrable_testFunction_smul (H1Neg.testLineDeriv φ c) ((hc j).2 a).2.1).integrableOn
  have hint' (j : ι) :
      Integrable (fun x ↦ fderiv ℝ (H1Neg.testLineDeriv φ (b j)) x (b j) * ⟪b i, u x⟫)
        (volume.restrict Ω) :=
    (integrable_testFunction_smul (H1Neg.testLineDeriv (H1Neg.testLineDeriv φ (b j)) (b j))
      ((hc i).2 0).1).integrableOn
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hd : Differentiable ℝ (fderiv ℝ (φ : E → ℝ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have e1 (x : E) : ⟪b i, u x⟫ * Δ (φ : E → ℝ) x =
      ∑ j, fderiv ℝ (H1Neg.testLineDeriv φ (b j)) x (b j) * ⟪b i, u x⟫ := by
    rw [Laplace.laplacian_eq_sum_fderiv2 b, mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
    change _ = fderiv ℝ (fun y ↦ fderiv ℝ φ y (b j)) x (b j)
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  have e2 (x : E) : fderiv ℝ φ x (strainField b i (Du x)) =
      (∑ j, fderiv ℝ φ x (b j) * ⟪b i, Du x (b j)⟫) +
        ((∑ j, fderiv ℝ φ x (b j) * ⟪b j, Du x (b i)⟫) -
          ∑ j, fderiv ℝ φ x (b i) * ⟪b j, Du x (b j)⟫) := by
    simp only [strainField, map_sub, map_sum, map_smul, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    have h1 : ∑ j, ⟪b j, Du x (b i)⟫ * fderiv ℝ φ x (b j) =
        ∑ j, fderiv ℝ φ x (b j) * ⟪b j, Du x (b i)⟫ :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h2 : ∑ j, ⟪b i, Du x (b j)⟫ * fderiv ℝ φ x (b j) =
        ∑ j, fderiv ℝ φ x (b j) * ⟪b i, Du x (b j)⟫ :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h3 : ∑ j, ⟪b j, Du x (b j)⟫ * fderiv ℝ φ x (b i) =
        ∑ j, fderiv ℝ φ x (b i) * ⟪b j, Du x (b j)⟫ :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h1, h2, h3]
    ring
  have h1 : ∫ x in Ω, ((∑ j, fderiv ℝ φ x (b j) * ⟪b j, Du x (b i)⟫) -
      ∑ j, fderiv ℝ φ x (b i) * ⟪b j, Du x (b j)⟫) = 0 := by
    rw [integral_sub (integrable_finsetSum _ fun j _ ↦ hint j _ _)
      (integrable_finsetSum _ fun j _ ↦ hint j _ _),
      integral_finsetSum _ fun j _ ↦ hint j _ _, integral_finsetSum _ fun j _ ↦ hint j _ _,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ ↦
      sub_eq_zero.2 ((hc j).integral_apply_mul_fderiv_comm φ (b i) (b j))
  simp only [e1, e2]
  have i1 : Integrable (fun x ↦ (∑ j, fderiv ℝ φ x (b j) * ⟪b j, Du x (b i)⟫) -
      ∑ j, fderiv ℝ φ x (b i) * ⟪b j, Du x (b j)⟫) (volume.restrict Ω) :=
    (integrable_finsetSum _ fun j _ ↦ hint j _ _).sub
      (integrable_finsetSum _ fun j _ ↦ hint j _ _)
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hint i _ _) i1, h1, add_zero,
    integral_finsetSum _ fun j _ ↦ hint' j, integral_finsetSum _ fun j _ ↦ hint i _ _,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ ((hc i).2 (b j)).2.2 (H1Neg.testLineDeriv φ (b j))

omit [MeasurableSpace E] [BorelSpace E] in
/-- `strainField` depends only on the symmetric part: `|2 e bᵢ - (tr e) bᵢ| ≤ 3 n |e|`. -/
theorem norm_strainField_le (i : ι) (A : E →L[ℝ] E) :
    ‖strainField b i A‖ ≤ 3 * Fintype.card ι * ‖HSHom.sym (HSHom.ofCLM E E A)‖ := by
  set e := HSHom.sym (HSHom.ofCLM E E A)
  have he (p q : ι) : ⟪b q, A (b p)⟫ + ⟪b p, A (b q)⟫ = 2 * ⟪HSHom.eval (b p) e, b q⟫ := by
    simp only [e, HSHom.sym_apply, map_smul, map_add, real_inner_smul_left, inner_add_left,
      HSHom.inner_eval_transpose, HSHom.eval_ofCLM]
    rw [real_inner_comm (b q)]
    ring
  have hle (p q : ι) : |⟪HSHom.eval (b p) e, b q⟫| ≤ ‖e‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one, mul_one]
    simpa [b.norm_eq_one] using HSHom.norm_eval_le (b p) e
  have h1 : ‖∑ j, (⟪b j, A (b i)⟫ + ⟪b i, A (b j)⟫) • b j‖ ≤ Fintype.card ι * (2 * ‖e‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * ‖e‖) fun j _ ↦ ?_).trans
      (le_of_eq (by simp)))
    rw [norm_smul, b.norm_eq_one, mul_one, he i j, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hle i j) zero_le_two
  have h2 : ‖(∑ j, ⟪b j, A (b j)⟫) • b i‖ ≤ Fintype.card ι * ‖e‖ := by
    rw [norm_smul, b.norm_eq_one, mul_one]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖e‖) fun j _ ↦ ?_).trans
      (le_of_eq (by simp)))
    have h3 : ⟪b j, A (b j)⟫ = ⟪HSHom.eval (b j) e, b j⟫ := by linarith [he j j]
    rw [h3]
    exact hle j j
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- `strainField` as a linear map. -/
theorem strainField_eq_linear (i : ι) :
    ∃ L : (E →L[ℝ] E) →L[ℝ] E, ∀ A, L A = strainField b i A := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := strainField b i
      map_add' := fun A B ↦ ?_
      map_smul' := fun c A ↦ ?_ }, fun A ↦ rfl⟩
  · simp only [strainField, add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
    abel
  · simp only [strainField, smul_apply, real_inner_smul_right, RingHom.id_apply, smul_sub,
      Finset.smul_sum, smul_smul, ← mul_add, Finset.mul_sum]

end Equation

/-- `f Δφ` is integrable for `f` locally integrable and `φ` a test function. -/
private theorem integrable_mul_laplacian {f : E → ℝ} (hf : LocallyIntegrableOn f Ω)
    (φ : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * Δ (φ : E → ℝ) x) (volume.restrict Ω) := by
  have hφ : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
  have hd : Differentiable ℝ (fderiv ℝ (φ : E → ℝ)) :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have e (x : E) : f x * Δ (φ : E → ℝ) x = ∑ j, H1Neg.testLineDeriv (H1Neg.testLineDeriv φ
      (stdOrthonormalBasis ℝ E j)) (stdOrthonormalBasis ℝ E j) x • f x := by
    rw [Laplace.laplacian_eq_sum_fderiv2 (stdOrthonormalBasis ℝ E), mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
    change _ = fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdOrthonormalBasis ℝ E j)) x
      (stdOrthonormalBasis ℝ E j)
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  simp only [e]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_testFunction_smul _ hf).integrableOn

/-- The `L²` norm of a function and the `H¹` norm of its class. -/
private theorem eLpNorm_le_of_norm_le (w : WkpSpace volume Ω 2 1 ℝ) :
    eLpNorm (w : E → ℝ) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ‖w‖ ∧
      eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ‖w‖ := by
  constructor
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal w.norm_toLp_le)
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (w.norm_derivLp_le 1 le_rfl))
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_weakFDeriv]
    refine eLpNorm_mono_ae (w.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable ?_
    filter_upwards [WkpSpace.coeFn_derivLp 1 le_rfl w] with x hx
    rw [hx]
    exact FrobeniusMultilinear.norm_ofFrobenius_le _

omit [BorelSpace E] in
/-- If the entries of a matrix field are bounded by `B` in `L²`, then its Frobenius norm is bounded
by `n² B` in `L²`. -/
private theorem eLpNorm_ofCLM_le_of_entry {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ν : Measure E} {A : E → E →L[ℝ] E} (hA : AEStronglyMeasurable A ν) {B : ℝ≥0∞}
    (hB : ∀ i j, eLpNorm (fun x ↦ ⟪b j, A x (b i)⟫) 2 ν ≤ B) :
    eLpNorm (fun x ↦ HSHom.ofCLM E E (A x)) 2 ν ≤
      (Fintype.card ι : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) * B) := by
  have hcomp (i j : ι) : AEStronglyMeasurable (fun x ↦ ⟪b j, A x (b i)⟫) ν :=
    ((innerSL ℝ (b j)) ∘L (ContinuousLinearMap.apply ℝ E (b i))).continuous
      |>.comp_aestronglyMeasurable hA
  have hpt (x : E) : ‖HSHom.ofCLM E E (A x)‖ₑ ≤ ‖∑ i, ∑ j, |⟪b j, A x (b i)⟫|‖ₑ := by
    rw [eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _) two_ne_zero).1 ?_
    rw [HSHom.norm_sq_eq_sum b]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    rw [HSHom.eval_ofCLM]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    conv_lhs => rw [← b.sum_repr (A x (b i))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, b.norm_eq_one, mul_one, b.repr_apply_apply, Real.norm_eq_abs]
  have hm1 : AEStronglyMeasurable (fun x ↦ HSHom.ofCLM E E (A x)) ν :=
    (HSHom.ofCLM E E).continuous.comp_aestronglyMeasurable hA
  have e : (fun x ↦ ∑ i, ∑ j, |⟪b j, A x (b i)⟫|) =
      ∑ i, ∑ j, fun x ↦ |⟪b j, A x (b i)⟫| := by
    funext x
    simp only [Finset.sum_apply]
  refine (eLpNorm_mono_eNorm_ae hm1 (.of_forall hpt)).trans ?_
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum (g := fun _ ↦
    (Fintype.card ι * B : ℝ≥0∞)) fun i _ ↦ ?_).trans (le_of_eq ?_))
  · refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum (g := fun _ ↦ B)
      fun j _ ↦ ?_).trans (le_of_eq ?_))
    · refine le_trans (eLpNorm_mono_ae (hcomp i j).norm (.of_forall fun x ↦ ?_)) (hB i j)
      simp
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The correction `w ∈ H₀¹(Ω)` with `Δw = div (strainField b i Du)`, bounded in `H¹` by the
strain. -/
private theorem exists_correction {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι)
    {Du : E → E →L[ℝ] E} (hDm : AEStronglyMeasurable Du (volume.restrict (Ω : Set E)))
    (hY : eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (volume.restrict Ω) ≠ ⊤)
    {C₁ : ℝ≥0} (hC₁ : ∀ G : Lp E 2 (volume.restrict (Ω : Set E)), ∃ w : H1Zero volume Ω ℝ,
      ‖w‖ ≤ C₁ * ‖G‖ ∧ ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in Ω, (w : WkpSpace volume Ω 2 1 ℝ) x * Δ (φ : E → ℝ) x =
          -∫ x in Ω, fderiv ℝ φ x (G x)) :
    ∃ w : WkpSpace volume Ω 2 1 ℝ,
      eLpNorm (w : E → ℝ) 2 (volume.restrict Ω) ≤ (C₁ * (3 * (Fintype.card ι : ℝ≥0)) : ℝ≥0) *
        eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (volume.restrict Ω) ∧
      eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict Ω) ≤
        (C₁ * (3 * (Fintype.card ι : ℝ≥0)) : ℝ≥0) *
          eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (volume.restrict Ω) ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, w x * Δ (φ : E → ℝ) x =
        -∫ x in Ω, fderiv ℝ φ x (strainField b i (Du x)) := by
  set ν : Measure E := volume.restrict (Ω : Set E)
  set Y := eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 ν
  set n : ℝ≥0 := (Fintype.card ι : ℝ≥0)
  obtain ⟨L, hL⟩ := strainField_eq_linear b i
  have hm : AEStronglyMeasurable (fun x ↦ strainField b i (Du x)) ν := by
    simp only [← hL]
    exact L.continuous.comp_aestronglyMeasurable hDm
  have hle : eLpNorm (fun x ↦ strainField b i (Du x)) 2 ν ≤ (3 * n : ℝ≥0) * Y := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hm (.of_forall fun x ↦ ?_) 2
    have h := ENNReal.ofReal_le_ofReal (norm_strainField_le b i (Du x))
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, ofReal_norm] at h
    refine h.trans (le_of_eq (congrArg (· * _) ?_))
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simp [n]
  have hLp : MemLp (fun x ↦ strainField b i (Du x)) 2 ν := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hY.lt_top)
  obtain ⟨w, hw, hweq⟩ := hC₁ (hLp.toLp _)
  have hbd : ENNReal.ofReal ‖(w : WkpSpace volume Ω 2 1 ℝ)‖ ≤ (C₁ * (3 * n) : ℝ≥0) * Y := by
    refine (ENNReal.ofReal_le_ofReal hw).trans ?_
    rw [ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_coe_nnreal, Lp.norm_toLp,
      ENNReal.ofReal_toReal hLp.eLpNorm_ne_top]
    refine (mul_le_mul_right hle _).trans (le_of_eq ?_)
    push_cast
    ring
  have h2 := eLpNorm_le_of_norm_le (w : WkpSpace volume Ω 2 1 ℝ)
  refine ⟨w, h2.1.trans hbd, h2.2.trans hbd, fun φ ↦ (hweq φ).trans (congrArg Neg.neg ?_)⟩
  refine integral_congr_ae ?_
  filter_upwards [hLp.coeFn_toLp] with x hx
  rw [hx]

/-- Korn's second inequality on a bounded open convex set, for the volume measure. -/
private theorem exists_eLpNorm_fderiv_le_volume (hc : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ (u : E → E) (Du : E → E →L[ℝ] E), HasWeakFDeriv volume Ω u Du →
      eLpNorm (fun x ↦ HSHom.ofCLM E E (Du x)) 2 (volume.restrict Ω) ≤
        C * (eLpNorm u 2 (volume.restrict Ω) +
          eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (volume.restrict Ω)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun u Du _ ↦ ?_⟩
    have h : (fun x ↦ HSHom.ofCLM E E (Du x)) = 0 := funext fun x ↦ by
      have : Du x = 0 := ContinuousLinearMap.ext fun v ↦ Subsingleton.elim _ _
      rw [this, map_zero]
      rfl
    rw [h, eLpNorm_zero]
    exact zero_le
  set b := stdOrthonormalBasis ℝ E
  set ν : Measure E := volume.restrict (Ω : Set E)
  obtain ⟨C₁, hC₁⟩ := exists_weakSolution_divergence (Ω := Ω) hb
  obtain ⟨C₂, hC₂⟩ := exists_lintegral_fderiv_sq_le_of_harmonic hc Ω.isOpen hb b
  set n : ℝ≥0 := (Fintype.card (Fin (finrank ℝ E)) : ℝ≥0)
  -- the constants
  let m : ℝ≥0 := C₁ * (3 * n)
  let k : ℝ≥0 := 1 + 2 * m
  let c : ℝ≥0 := NNReal.sqrt (C₂ * (1 + n * n)) * k + m
  refine ⟨n * (n * (c + 1)), fun u Du hu ↦ ?_⟩
  set X := eLpNorm u 2 ν
  set Y := eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 ν
  have hDm : AEStronglyMeasurable Du ν := hu.1.aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) ν :=
    (HSHom.sym ∘L (HSHom.ofCLM E E : (E →L[ℝ] E) →L[ℝ] HSHom E E)).continuous
      |>.comp_aestronglyMeasurable hDm
  -- it suffices to bound each entry
  suffices hentry : Y ≠ ⊤ → ∀ i j, eLpNorm (fun x ↦ ⟪b j, Du x (b i)⟫) 2 ν ≤ c * (X + Y) by
    by_cases hY : Y = ⊤
    · have h1 : ((n * (n * (c + 1)) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        have hn : 0 < n := by
          simpa [n] using (finrank_pos (R := ℝ) (M := E))
        exact_mod_cast (by positivity : 0 < n * (n * (c + 1))).ne'
      rw [hY, add_top, ENNReal.mul_top h1]
      exact le_top
    refine (eLpNorm_ofCLM_le_of_entry b hDm (hentry hY)).trans ?_
    have h2 : (c : ℝ≥0∞) ≤ c + 1 := le_self_add
    calc
      _ = (n : ℝ≥0∞) * (n * (c * (X + Y))) := by simp [n]
      _ ≤ (n : ℝ≥0∞) * (n * ((c + 1) * (X + Y))) := by gcongr
      _ = _ := by push_cast; ring
  intro hY
  -- the correction
  have hG (i : Fin (finrank ℝ E)) : ∃ w : WkpSpace volume Ω 2 1 ℝ,
      eLpNorm (w : E → ℝ) 2 ν ≤ m * Y ∧ eLpNorm (weakFDeriv volume Ω w) 2 ν ≤ m * Y ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, w x * Δ (φ : E → ℝ) x =
          -∫ x in Ω, fderiv ℝ φ x (strainField b i (Du x)) := by
    refine (exists_correction b i hDm hY hC₁).imp fun w hw ↦ ?_
    have e : ((C₁ * (3 * (Fintype.card (Fin (finrank ℝ E)) : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) = m := rfl
    rwa [e] at hw
  choose w hw0 hw1 hw2 using hG
  -- the harmonic components
  have hui (i : Fin (finrank ℝ E)) : HasWeakFDeriv volume Ω (fun x ↦ ⟪b i, u x⟫)
      (fun x ↦ (innerSL ℝ (b i)).comp (Du x)) := hu.continuousLinearMap_comp (innerSL ℝ (b i))
  have hwi (i : Fin (finrank ℝ E)) : HasWeakFDeriv volume Ω (w i) (weakFDeriv volume Ω (w i)) :=
    (w i).memWkp.hasWeakFDeriv_weakFDeriv le_rfl
  let f : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ ⟪b i, u x⟫ - w i x
  have hfd (i : Fin (finrank ℝ E)) := (hui i).sub (hwi i)
  have hharm (i : Fin (finrank ℝ E)) : Laplace.IsWeaklyHarmonicOn (f i) Ω := by
    refine ⟨((hfd i).2 0).1, fun φ ↦ ?_⟩
    simp only [f, sub_mul]
    rw [integral_sub (integrable_mul_laplacian ((hui i).2 0).1 φ)
      (integrable_mul_laplacian ((hwi i).2 0).1 φ), integral_mul_laplacian_eq_strain b hu i φ,
      hw2 i φ, sub_self]
  let v : Fin (finrank ℝ E) → E → ℝ := fun i ↦ Laplace.harmonicRep (f i)
  have hv (i : Fin (finrank ℝ E)) := (hharm i).smooth_harmonic_harmonicRep_and_ae_eq
  have hvae (i : Fin (finrank ℝ E)) : f i =ᵐ[ν] v i :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).2 (hv i).2.2
  have hvD (i : Fin (finrank ℝ E)) : ∀ᵐ x ∂ν, ∀ a, fderiv ℝ (v i) x a =
      ⟪b i, Du x a⟫ - weakFDeriv volume Ω (w i) x a := by
    have h1 : HasWeakFDeriv volume Ω (v i) (fderiv ℝ (v i)) :=
      hasWeakFDeriv_of_contDiffOn ((hv i).1.of_le (by simp))
    have h2 := h1.ae_eq ((hfd i).congr_ae (hvae i) (ae_eq_refl _))
    filter_upwards [h2] with x hx a
    rw [hx]
    rfl
  have hwDm (i : Fin (finrank ℝ E)) (a : E) :
      AEStronglyMeasurable (fun x ↦ weakFDeriv volume Ω (w i) x a) ν :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_aestronglyMeasurable
      ((w i).memWkp.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hwD (i j : Fin (finrank ℝ E)) :
      eLpNorm (fun x ↦ weakFDeriv volume Ω (w i) x (b j)) 2 ν ≤ m * Y := by
    refine (eLpNorm_mono_ae (hwDm i (b j)) (.of_forall fun x ↦ ?_)).trans (hw1 i)
    simpa [b.norm_eq_one] using (weakFDeriv volume Ω (w i) x).le_opNorm (b j)
  have hkXY : X + m * Y ≤ k * (X + Y) ∧ Y + (m * Y + m * Y) ≤ k * (X + Y) := by
    have e1 : (k : ℝ≥0∞) = 1 + 2 * m := by simp only [k]; push_cast; ring
    rw [e1]
    constructor
    · calc
        _ ≤ (X + m * Y) + (Y + 2 * m * X + m * Y) := le_self_add
        _ = _ := by ring
    · calc
        _ ≤ (Y + (m * Y + m * Y)) + (X + 2 * m * X) := le_self_add
        _ = _ := by ring
  -- the harmonic field and its strain are bounded in `L²`
  have hvm (i : Fin (finrank ℝ E)) : AEStronglyMeasurable (v i) ν :=
    (hv i).1.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet
  have hvL (i : Fin (finrank ℝ E)) : eLpNorm (v i) 2 ν ≤ k * (X + Y) := by
    have h1 : eLpNorm (fun x ↦ ⟪b i, u x⟫) 2 ν ≤ X := by
      refine eLpNorm_mono_ae ((hui i).2 0).1.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      simpa [b.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (b i) (u x)
    rw [← eLpNorm_congr_ae (hvae i)]
    exact (eLpNorm_sub_le one_le_two).trans ((add_le_add h1 (hw0 i)).trans hkXY.1)
  have hsae (i j : Fin (finrank ℝ E)) : strainEntry b v i j =ᵐ[ν]
      (fun x ↦ ⟪HSHom.eval (b i) (HSHom.sym (HSHom.ofCLM E E (Du x))), b j⟫) -
        (2 : ℝ)⁻¹ • ((fun x ↦ weakFDeriv volume Ω (w j) x (b i)) +
          fun x ↦ weakFDeriv volume Ω (w i) x (b j)) := by
    filter_upwards [hvD i, hvD j] with x h1 h2
    simp only [strainEntry, h1, h2, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      HSHom.sym_apply, map_smul, map_add, real_inner_smul_left, inner_add_left,
      HSHom.inner_eval_transpose, HSHom.eval_ofCLM]
    rw [real_inner_comm (b j) (Du x (b i))]
    ring
  have hsL (i j : Fin (finrank ℝ E)) : eLpNorm (strainEntry b v i j) 2 ν ≤ k * (X + Y) := by
    have hme : AEStronglyMeasurable
        (fun x ↦ ⟪HSHom.eval (b i) (HSHom.sym (HSHom.ofCLM E E (Du x))), b j⟫) ν :=
      ((HSHom.eval (b i)).continuous.comp_aestronglyMeasurable hsm).inner
        aestronglyMeasurable_const
    have h1 : eLpNorm (fun x ↦ ⟪HSHom.eval (b i) (HSHom.sym (HSHom.ofCLM E E (Du x))), b j⟫)
        2 ν ≤ Y := by
      refine eLpNorm_mono_ae hme (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans ?_)
      rw [b.norm_eq_one, mul_one]
      simpa [b.norm_eq_one] using HSHom.norm_eval_le (b i) (HSHom.sym (HSHom.ofCLM E E (Du x)))
    have h2 : eLpNorm ((2 : ℝ)⁻¹ • ((fun x ↦ weakFDeriv volume Ω (w j) x (b i)) +
          fun x ↦ weakFDeriv volume Ω (w i) x (b j))) 2 ν ≤ m * Y + m * Y := by
      rw [eLpNorm_const_smul]
      refine (mul_le_of_le_one_left zero_le ?_).trans
        ((eLpNorm_add_le one_le_two).trans (add_le_add (hwD j i) (hwD i j)))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (by norm_num)
    rw [eLpNorm_congr_ae (hsae i j)]
    exact (eLpNorm_sub_le one_le_two).trans ((add_le_add h1 h2).trans hkXY.2)
  -- Korn's inequality for the harmonic field
  have hvDL (i j : Fin (finrank ℝ E)) : eLpNorm (fun x ↦ fderiv ℝ (v j) x (b i)) 2 ν ≤
      NNReal.sqrt (C₂ * (1 + n * n)) * (k * (X + Y)) := by
    have hsM (i j : Fin (finrank ℝ E)) : AEStronglyMeasurable (strainEntry b v i j) ν :=
      (contDiffOn_strainEntry Ω.isOpen (fun i ↦ (hv i).1) i j).continuousOn.aestronglyMeasurable
        Ω.isOpen.measurableSet
    have h := hC₂ v (fun i ↦ (hv i).1) (fun i ↦ (hv i).2.1) i j
    rw [← eLpNorm_two_sq (measurable_fderiv_apply_const ℝ (v j) (b i)).aestronglyMeasurable,
      ← eLpNorm_two_sq (hvm j)] at h
    have e : ∑ p, ∑ q, ∫⁻ x in Ω, ‖strainEntry b v p q x‖ₑ ^ 2 =
        ∑ p, ∑ q, eLpNorm (strainEntry b v p q) 2 ν ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ (eLpNorm_two_sq (hsM p q)).symm
    rw [e] at h
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans ?_)
    have h3 : ∑ p, ∑ q, eLpNorm (strainEntry b v p q) 2 ν ^ 2 ≤ n * (n * (k * (X + Y)) ^ 2) := by
      refine (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
        pow_le_pow_left₀ zero_le (hsL p q) 2).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [n]
    refine (mul_le_mul_right (add_le_add (pow_le_pow_left₀ zero_le (hvL j) 2) h3) _).trans
      (le_of_eq ?_)
    rw [mul_pow (NNReal.sqrt _ : ℝ≥0∞), ← ENNReal.coe_pow, NNReal.sq_sqrt]
    push_cast
    ring
  intro i j
  have h1 : (fun x ↦ ⟪b j, Du x (b i)⟫) =ᵐ[ν]
      (fun x ↦ fderiv ℝ (v j) x (b i)) + fun x ↦ weakFDeriv volume Ω (w j) x (b i) := by
    filter_upwards [hvD j] with x hx
    simp only [Pi.add_apply, hx, sub_add_cancel]
  rw [eLpNorm_congr_ae h1]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add (hvDL i j) (hwD j i)).trans ?_)
  calc
    _ ≤ NNReal.sqrt (C₂ * (1 + n * n)) * (k * (X + Y)) + m * (X + Y) := by
      gcongr
      exact le_add_self
    _ = _ := by simp only [c]; push_cast; ring

variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Weak differentials for a multiple of a measure are weak differentials for the measure. -/
private theorem hasWeakFDeriv_of_smul_measure [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : Measure E} {k : ℝ≥0}
    (hk : k ≠ 0) {u : E → E} {Du : E → E →L[ℝ] E} (h : HasWeakFDeriv (k • ν) Ω u Du) :
    HasWeakFDeriv ν Ω u Du := by
  have hk' : (k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hk
  have hloc {G : Type _} [NormedAddCommGroup G] {g : E → G}
      (hg : LocallyIntegrableOn g Ω (k • ν)) : LocallyIntegrableOn g Ω ν := fun x hx ↦ by
    obtain ⟨s, hs, hi⟩ := hg x hx
    refine ⟨s, hs, ?_⟩
    have h1 : (k • ν).restrict s = (k : ℝ≥0∞) • ν.restrict s := Measure.restrict_smul _ _ _
    rw [IntegrableOn, h1] at hi
    exact (integrable_smul_measure hk' ENNReal.coe_ne_top).1 hi
  refine ⟨hloc h.1, fun v ↦ ⟨hloc (h.2 v).1, hloc (h.2 v).2.1, fun φ ↦ ?_⟩⟩
  have h2 := (h.2 v).2.2 φ
  have h1 : (k • ν).restrict Ω = (k : ℝ≥0∞) • ν.restrict Ω := Measure.restrict_smul _ _ _
  rw [h1, integral_smul_measure, integral_smul_measure, ← smul_neg] at h2
  exact smul_right_injective E (ENNReal.toReal_ne_zero.2 ⟨hk', ENNReal.coe_ne_top⟩) h2

/-- **Korn's second inequality** on a bounded open convex set `Ω`: for a field `u` with weak
differential `Du`, without boundary condition,
`‖Du‖_{L²(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖sym Du‖_{L²(Ω)})` for the Frobenius norms. It is not assumed that
`Du ∈ L²(Ω)`: this follows if `u` and `sym Du` are in `L²(Ω)`. -/
theorem exists_eLpNorm_fderiv_le (hc : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ (u : E → E) (Du : E → E →L[ℝ] E), HasWeakFDeriv μ Ω u Du →
      eLpNorm (fun x ↦ HSHom.ofCLM E E (Du x)) 2 (μ.restrict Ω) ≤
        C * (eLpNorm u 2 (μ.restrict Ω) +
          eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (μ.restrict Ω)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_volume hc hb
  refine ⟨C, fun u Du hu ↦ ?_⟩
  set k := μ.addHaarScalarFactor (volume : Measure E)
  have hk : k ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  have hμ : μ = k • (volume : Measure E) := Measure.isAddLeftInvariant_eq_smul μ volume
  have hu' : HasWeakFDeriv volume Ω u Du := hasWeakFDeriv_of_smul_measure hk (hμ ▸ hu)
  have h := hC u Du hu'
  have hDm : AEStronglyMeasurable Du (volume.restrict (Ω : Set E)) := hu'.1.aestronglyMeasurable
  have m1 : AEStronglyMeasurable (fun x ↦ HSHom.ofCLM E E (Du x))
      (volume.restrict (Ω : Set E)) :=
    (HSHom.ofCLM E E).continuous.comp_aestronglyMeasurable hDm
  have m2 : AEStronglyMeasurable (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x)))
      (volume.restrict (Ω : Set E)) := HSHom.sym.continuous.comp_aestronglyMeasurable m1
  have m3 : AEStronglyMeasurable u (volume.restrict (Ω : Set E)) :=
    (hu'.2 0).1.aestronglyMeasurable
  have h1 : μ.restrict (Ω : Set E) = (k : ℝ≥0∞) • volume.restrict (Ω : Set E) := by
    conv_lhs => rw [hμ]
    exact Measure.restrict_smul _ _ _
  rw [h1, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ m1,
    eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ m2,
    eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ m3]
  simp only [smul_eq_mul]
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_right h _

/-- **Korn's second inequality on finite unions of convex sets**: the inequality holds on `Ω` if `Ω`
is the union of finitely many bounded open convex sets, for example for a polyhedral domain. -/
theorem exists_eLpNorm_fderiv_le_of_iUnion {κ : Type*} [Finite κ] {U : κ → Opens E}
    (hU : (Ω : Set E) = ⋃ i, (U i : Set E)) (hc : ∀ i, Convex ℝ (U i : Set E))
    (hb : ∀ i, Bornology.IsBounded (U i : Set E)) :
    ∃ C : ℝ≥0, ∀ (u : E → E) (Du : E → E →L[ℝ] E), HasWeakFDeriv μ Ω u Du →
      eLpNorm (fun x ↦ HSHom.ofCLM E E (Du x)) 2 (μ.restrict Ω) ≤
        C * (eLpNorm u 2 (μ.restrict Ω) +
          eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (μ.restrict Ω)) := by
  have := Fintype.ofFinite κ
  choose C hC using fun i ↦ exists_eLpNorm_fderiv_le (μ := μ) (hc i) (hb i)
  refine ⟨∑ i, C i, fun u Du hu ↦ ?_⟩
  have hsub (i : κ) : (U i : Set E) ⊆ Ω := hU ▸ subset_iUnion (fun i ↦ (U i : Set E)) i
  set S := eLpNorm u 2 (μ.restrict Ω) +
    eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (μ.restrict Ω)
  have hi (i : κ) : eLpNorm (fun x ↦ HSHom.ofCLM E E (Du x)) 2 (μ.restrict (U i)) ≤ C i * S := by
    refine (hC i u Du (hu.mono (hsub i))).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
    · exact eLpNorm_mono_measure _ (Measure.restrict_mono (hsub i) le_rfl)
    · exact eLpNorm_mono_measure _ (Measure.restrict_mono (hsub i) le_rfl)
  have hm : AEStronglyMeasurable (fun x ↦ HSHom.ofCLM E E (Du x)) (μ.restrict Ω) :=
    (HSHom.ofCLM E E).continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_two_sq hm, hU]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ i, (C i * S) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← eLpNorm_two_sq (hm.mono_measure (Measure.restrict_mono (hsub i) le_rfl))]
      exact pow_le_pow_left₀ zero_le (hi i) 2
    _ ≤ (∑ i, (C i : ℝ≥0∞) * S) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ zero_le
    _ = _ := by rw [← Finset.sum_mul]; push_cast; rfl

end PDEResLib

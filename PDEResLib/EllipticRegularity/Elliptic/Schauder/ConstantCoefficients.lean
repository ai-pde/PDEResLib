import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Basic
import PDEResLib.Toolkit.FunctionSpaces.BD.KornSecond
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Weyl
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Analyticity
import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure
import Mathlib.Analysis.InnerProductSpace.Spectrum
import PDEResLib.EllipticRegularity.Elliptic.Schauder.HessianTrace
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.Toolkit.Calculus.Differentiation.DerivativeInterpolation

/-!
# Constant coefficients: reduction to harmonic functions

A weak solution of `∇·(A₀ ∇w) = 0` with a constant elliptic matrix `A₀` becomes weakly harmonic
after a linear change of variables. Only the symmetric part of `A₀` matters.

## Main results

* `exists_diagonal_basis`: an orthonormal basis which diagonalizes the symmetric part of `A₀`.
* `exists_diagonal_equiv`: the linear change of variables.
* `isWeaklyHarmonicOn_comp`: the solution is weakly harmonic in the new variables.
* `exists_smooth_representative_of_const`: the solution is smooth, with bounds of all derivatives.
* `exists_affine_approx_of_const`, `exists_quadratic_approx_of_const`: the approximation by affine
  functions and by polynomials of degree two.
-/

open MeasureTheory TopologicalSpace Set Distributions Module Metric
open scoped ENNReal ContDiff Laplacian

noncomputable section

namespace EllipticRegularity

open PDEResLib PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Linear algebra -/

/-- The symmetric part of an elliptic matrix `A₀` has an orthonormal basis of eigenvectors, with
eigenvalues between the ellipticity constants. -/
theorem exists_diagonal_basis {lam Lam : ℝ} {A₀ : E →L[ℝ] E}
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (hup : ‖A₀‖ ≤ Lam) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (m : Fin (finrank ℝ E) → ℝ),
      (∀ i, lam ≤ m i ∧ m i ≤ Lam) ∧
      ∀ i j, inner ℝ (A₀ (b j)) (b i) + inner ℝ (A₀ (b i)) (b j) =
        if i = j then 2 * m i else 0 := by
  set T : E →ₗ[ℝ] E := ((A₀ + ContinuousLinearMap.adjoint A₀ : E →L[ℝ] E) : E →ₗ[ℝ] E) with hT
  have hTi : ∀ x y, inner ℝ (T x) y = inner ℝ (A₀ x) y + inner ℝ (A₀ y) x := fun x y ↦ by
    change inner ℝ (A₀ x + ContinuousLinearMap.adjoint A₀ x) y = _
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A₀ y) x]
  have hs : T.IsSymmetric := fun x y ↦ by
    calc inner ℝ (T x) y = inner ℝ (T y) x := by rw [hTi, hTi, add_comm]
      _ = inner ℝ x (T y) := real_inner_comm _ _
  set b := hs.eigenvectorBasis rfl with hb
  have h1 : ∀ i j, inner ℝ (A₀ (b j)) (b i) + inner ℝ (A₀ (b i)) (b j) =
      if i = j then hs.eigenvalues rfl i else 0 := fun i j ↦ by
    rw [← hTi, hb, hs.apply_eigenvectorBasis rfl j]
    simp only [inner_smul_left, RCLike.ofReal_real_eq_id, id, conj_trivial]
    rw [(hs.eigenvectorBasis rfl).inner_eq_ite]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨b, fun i ↦ hs.eigenvalues rfl i / 2, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h2 := h1 i i
    rw [ite_eq_left rfl] at h2
    have h3 := hlow (b i)
    have h4 : inner ℝ (A₀ (b i)) (b i) ≤ Lam :=
      calc inner ℝ (A₀ (b i)) (b i) ≤ ‖A₀ (b i)‖ * ‖b i‖ := real_inner_le_norm _ _
        _ ≤ ‖A₀‖ * ‖b i‖ * ‖b i‖ := by gcongr; exact A₀.le_opNorm _
        _ ≤ Lam := by simpa using hup
    rw [b.norm_eq_one, one_pow, mul_one] at h3
    constructor <;> linarith
  · rw [h1]
    split_ifs <;> ring

/-- The linear isomorphism `b_i ↦ √m_i b_i`, for numbers `m_i ∈ [lam, Lam]`, `lam > 0`. -/
theorem exists_diagonal_equiv {ι : Type*} [Fintype ι] {lam Lam : ℝ} (hlam : 0 < lam)
    (b : OrthonormalBasis ι ℝ E) {m : ι → ℝ} (hm : ∀ i, lam ≤ m i ∧ m i ≤ Lam) :
    ∃ L : E ≃L[ℝ] E, (∀ i, L (b i) = √(m i) • b i) ∧
      ∀ x, √lam * ‖x‖ ≤ ‖L x‖ ∧ ‖L x‖ ≤ √Lam * ‖x‖ := by
  classical
  have hm0 : ∀ i, 0 < √(m i) := fun i ↦ Real.sqrt_pos.2 (hlam.trans_le (hm i).1)
  let w : ι → ℝˣ := fun i ↦ Units.mk0 √(m i) (hm0 i).ne'
  let L₀ : E ≃ₗ[ℝ] E := b.toBasis.equiv (b.toBasis.unitsSMul w) (Equiv.refl ι)
  have hL₀ : ∀ i, L₀ (b i) = √(m i) • b i := fun i ↦ by
    have h := b.toBasis.equiv_apply i (b.toBasis.unitsSMul w) (Equiv.refl ι)
    rw [b.coe_toBasis] at h
    change L₀ (b i) = _ at h
    rw [h, Equiv.refl_apply, Basis.unitsSMul_apply, b.coe_toBasis]
    rfl
  have hL₁ : ∀ x i, inner ℝ (b i) (L₀ x) = √(m i) * inner ℝ (b i) x := fun x i ↦ by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hL₀, inner_sum, inner_smul_right, b.inner_eq_ite]
    simp [b.repr_apply_apply, mul_comm]
  have hsq : ∀ x, ‖L₀ x‖ ^ 2 = ∑ i, m i * inner ℝ (b i) x ^ 2 := fun x ↦ by
    rw [← b.sum_sq_norm_inner_right (L₀ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hL₁, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam.le.trans (hm i).1)]
  have hsq' : ∀ x, ‖x‖ ^ 2 = ∑ i, inner ℝ (b i) x ^ 2 := fun x ↦ by
    rw [← b.sum_sq_norm_inner_right x]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨L₀.toContinuousLinearEquiv, hL₀, fun x ↦ ⟨?_, ?_⟩⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    change _ ≤ ‖L₀ x‖ ^ 2
    rw [mul_pow, Real.sq_sqrt hlam.le, hsq, hsq', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i).1 (sq_nonneg _)
  · rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
    · have h0 : ‖L₀ x‖ ^ 2 = 0 := by rw [hsq, Finset.univ_eq_empty, Finset.sum_empty]
      change ‖L₀ x‖ ≤ _
      rw [pow_eq_zero_iff two_ne_zero |>.1 h0]
      positivity
    have hLam : 0 ≤ Lam := hlam.le.trans ((hm i₀).1.trans (hm i₀).2)
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖L₀ x‖ ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt hLam, hsq, hsq', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i).2 (sq_nonneg _)

/-! ### The change of variables -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The Lebesgue measure under the affine map `x ↦ L x + z`. -/
theorem exists_map_affineEquiv_eq (L : E ≃L[ℝ] E) (z : E) :
    ∃ k : ℝ, 0 < k ∧ MeasurableEmbedding (fun x ↦ L x + z) ∧
      Measure.map (fun x ↦ L x + z) volume = ENNReal.ofReal k • (volume : Measure E) := by
  have hdet : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  have hL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hz : MeasurableEmbedding fun x : E ↦ x + z := measurableEmbedding_addRight z
  refine ⟨|(LinearMap.det (L : E →ₗ[ℝ] E))⁻¹|, by positivity, hz.comp hL, ?_⟩
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hdet
  have h2 : Measure.map (fun x ↦ L x + z) volume =
      Measure.map (fun x : E ↦ x + z) (Measure.map L volume) :=
    (Measure.map_map hz.measurable hL.measurable).symm
  rw [h2]
  change Measure.map _ (Measure.map (L : E →ₗ[ℝ] E) volume) = _
  rw [h1]
  exact (Measure.map_smul _ hz.measurable.aemeasurable).trans (by rw [map_add_right_eq_self])

/-- **The symmetric form.** A weak solution of `∇·(A₀ ∇w) = 0` satisfies
`∑ m_i ∫ ∂_i w ∂_i ψ = 0` in the basis which diagonalizes the symmetric part of `A₀`. -/
theorem IsWeakSolution.sum_integral_eq_zero {Ω : Opens E} {A₀ : E →L[ℝ] E} {w : E → ℝ}
    (hw : IsWeakSolution Ω (fun _ ↦ A₀) 0 0 0 w) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {m : ι → ℝ}
    (hb : ∀ i j, inner ℝ (A₀ (b j)) (b i) + inner ℝ (A₀ (b i)) (b j) =
      if i = j then 2 * m i else 0) (ψ : 𝓓(Ω, ℝ)) :
    ∑ i, m i * ∫ x in Ω, fderiv ℝ ψ x (b i) * weakFDeriv volume Ω w x (b i) = 0 := by
  have hD := hw.1.hasWeakFDeriv_weakFDeriv le_rfl
  set I : ι → ι → ℝ := fun i j ↦ ∫ x in Ω, fderiv ℝ ψ x (b i) * weakFDeriv volume Ω w x (b j)
  have hI : ∀ i j, I i j = I j i := fun i j ↦ hD.integral_apply_mul_fderiv_comm ψ (b j) (b i)
  have hint : ∀ i j, Integrable (fun x ↦ fderiv ℝ ψ x (b i) * weakFDeriv volume Ω w x (b j))
      (volume.restrict Ω) := fun i j ↦
    (integrable_fderiv_testFunction_smul ψ (b i) (hD.2 (b j)).2.1).restrict
  have h0 : ∑ i, ∑ j, inner ℝ (A₀ (b j)) (b i) * I i j = 0 := by
    have h1 := hw.2 ψ
    simp only [weakForm, dataForm, Pi.zero_apply, map_zero, zero_mul, add_zero,
      integral_zero] at h1
    rw [← h1]
    simp only [I, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦
      (hint i j).const_mul (inner ℝ (A₀ (b j)) (b i))).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h2 : weakGrad Ω w x = ∑ j, weakFDeriv volume Ω w x (b j) • b j := by
      conv_lhs => rw [← b.sum_repr (weakGrad Ω w x)]
      simp only [b.repr_apply_apply, real_inner_comm, inner_weakGrad]
    have h3 : ∀ j, fderiv ℝ ψ x (A₀ (b j)) = ∑ i, inner ℝ (A₀ (b j)) (b i) * fderiv ℝ ψ x (b i) :=
      fun j ↦ by
        conv_lhs => rw [← b.sum_repr (A₀ (b j))]
        simp only [b.repr_apply_apply, map_sum, map_smul, smul_eq_mul, real_inner_comm]
    dsimp only
    rw [h2, map_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, h3, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : ∑ i, ∑ j, inner ℝ (A₀ (b i)) (b j) * I i j = 0 := by
    rw [Finset.sum_comm, ← h0]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hI]
  have h2 : ∑ i, 2 * (m i * I i i) = 0 := by
    rw [← add_zero (0 : ℝ)]
    nth_rewrite 1 [← h0]
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    simp only [← add_mul, hb, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [← Finset.mul_sum] at h2
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A function with weak differential `Du` is weakly harmonic if `∑ ∫ ∂_i φ ∂_i u = 0` for every
test function `φ`, in some orthonormal basis. -/
theorem isWeaklyHarmonicOn_of_sum_integral_eq_zero {Ω : Opens E} {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : HasWeakFDeriv volume Ω u Du) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∑ i, ∫ x in Ω, fderiv ℝ φ x (b i) * Du x (b i) = 0) :
    IsWeaklyHarmonicOn u Ω := by
  refine ⟨(hu.2 0).1, fun φ ↦ ?_⟩
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hd : Differentiable ℝ (fderiv ℝ (φ : E → ℝ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h1 : ∀ i, ∫ x in Ω, fderiv ℝ (H1Neg.testLineDeriv φ (b i)) x (b i) * u x =
      -∫ x in Ω, fderiv ℝ φ x (b i) * Du x (b i) := fun i ↦
    (hu.2 (b i)).2.2 (H1Neg.testLineDeriv φ (b i))
  have hint : ∀ i, Integrable (fun x ↦ fderiv ℝ (H1Neg.testLineDeriv φ (b i)) x (b i) * u x)
      (volume.restrict Ω) := fun i ↦
    (integrable_fderiv_testFunction_smul (H1Neg.testLineDeriv φ (b i)) (b i) (hu.2 0).1).restrict
  have h2 : ∀ x, u x * Δ (φ : E → ℝ) x =
      ∑ i, fderiv ℝ (H1Neg.testLineDeriv φ (b i)) x (b i) * u x := fun x ↦ by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ : E → ℝ) b) x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, mul_comm]
    congr 1
    change _ = fderiv ℝ (fun y ↦ fderiv ℝ φ y (b i)) x (b i)
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  simp only [h2]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp only [h1, Finset.sum_neg_distrib, h φ, neg_zero]

/-- **Reduction to harmonic functions.** Let `L b_i = √m_i b_i`, where the basis `b` diagonalizes
the symmetric part of `A₀` with eigenvalues `m_i`. If `w` solves `∇·(A₀ ∇w) = 0` in `Ω`, then
`w(L x + z)` is weakly harmonic in the preimage of `Ω`. -/
theorem isWeaklyHarmonicOn_comp {Ω Ω' : Opens E} {A₀ : E →L[ℝ] E} {w : E → ℝ}
    (hw : IsWeakSolution Ω (fun _ ↦ A₀) 0 0 0 w) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hb : ∀ i j, inner ℝ (A₀ (b j)) (b i) + inner ℝ (A₀ (b i)) (b j) =
      if i = j then 2 * m i else 0) (L : E ≃L[ℝ] E) (hL : ∀ i, L (b i) = √(m i) • b i) (z : E)
    (hΩ : (Ω' : Set E) = (fun x ↦ L x + z) ⁻¹' Ω) :
    IsWeaklyHarmonicOn (fun x ↦ w (L x + z)) Ω' := by
  have hD : HasWeakFDeriv volume Ω' (fun x ↦ w (L x + z))
      fun x ↦ (weakFDeriv volume Ω w (L x + z)).comp (L : E →L[ℝ] E) := by
    have h1 := ((hw.1.hasWeakFDeriv_weakFDeriv le_rfl).comp_add_right
      z).comp_continuousLinearEquiv (μ := volume) L
    have h2 : Opens.comap ⟨L, L.continuous⟩ (Opens.comap ⟨(· + z), continuous_add_const z⟩ Ω) =
        Ω' := Opens.ext hΩ.symm
    rwa [h2] at h1
  obtain ⟨k, hk, hemb, hmap⟩ := exists_map_affineEquiv_eq L z
  refine isWeaklyHarmonicOn_of_sum_integral_eq_zero hD b fun φ ↦ ?_
  have hinv : ∀ x, L.symm (L x + z - z) = x := fun x ↦ by simp
  have hψ1 : ContDiff ℝ ∞ fun y ↦ φ (L.symm (y - z)) :=
    φ.contDiff.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  let e : E ≃ₜ E := (Homeomorph.subRight z).trans L.symm.toHomeomorph
  let ψ : 𝓓(Ω, ℝ) := ⟨fun y ↦ φ (L.symm (y - z)), hψ1, φ.hasCompactSupport.comp_homeomorph e, by
    intro y hy
    have h1 : y ∈ e ⁻¹' tsupport φ := by
      rw [tsupport, e.preimage_closure]
      exact hy
    have h2 : e y ∈ (Ω' : Set E) := φ.tsupport_subset h1
    rw [hΩ] at h2
    simpa [e] using h2⟩
  have hdψ : ∀ x i, fderiv ℝ φ x (b i) = √(m i) * fderiv ℝ ψ (L x + z) (b i) := fun x i ↦ by
    have h1 : (φ : E → ℝ) = fun x ↦ ψ (L x + z) := funext fun x ↦ (congrArg φ (hinv x)).symm
    have h2 : HasFDerivAt (fun x ↦ L x + z) (L : E →L[ℝ] E) x := L.hasFDerivAt.add_const z
    have h3 : HasFDerivAt (ψ : E → ℝ) (fderiv ℝ ψ (L x + z)) (L x + z) :=
      ((ψ.contDiff.differentiable (by simp)) _).hasFDerivAt
    have h4 := (h3.comp x h2).fderiv
    rw [h1]
    change fderiv ℝ ((ψ : E → ℝ) ∘ fun x ↦ L x + z) x (b i) = _
    rw [h4]
    change fderiv ℝ ψ (L x + z) (L (b i)) = _
    rw [hL, map_smul, smul_eq_mul]
  have h1 : ∀ i, ∫ x in Ω', fderiv ℝ φ x (b i) *
      ((weakFDeriv volume Ω w (L x + z)).comp (L : E →L[ℝ] E)) (b i) =
        k * (m i * ∫ y in Ω, fderiv ℝ ψ y (b i) * weakFDeriv volume Ω w y (b i)) := fun i ↦ by
    have h2 := hemb.setIntegral_map (μ := volume)
      (fun y ↦ fderiv ℝ ψ y (b i) * weakFDeriv volume Ω w y (b i)) (Ω : Set E)
    rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hk.le,
      smul_eq_mul] at h2
    rw [mul_left_comm, h2, hΩ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hdψ]
    change _ * weakFDeriv volume Ω w (L x + z) (L (b i)) = _
    rw [hL, map_smul, smul_eq_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt (hm i)]
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [hw.sum_integral_eq_zero b hb ψ, mul_zero]

/-! ### Affine approximation -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `H` is harmonic at `L⁻¹(y − z)`, where `L b_i = √m_i b_i` and the basis `b` diagonalizes the
symmetric part of `A₀`, then `W(y) = H(L⁻¹(y − z))` satisfies `tr(A₀ D²W(y)) = 0`. -/
theorem hessianTrace_comp_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A₀ : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (hb : ∀ i j, inner ℝ (A₀ (b j)) (b i) + inner ℝ (A₀ (b i)) (b j) =
      if i = j then 2 * m i else 0) (L : E ≃L[ℝ] E) (hL : ∀ i, L (b i) = √(m i) • b i) (z : E)
    {H : E → ℝ} {y : E} (hH : ContDiffAt ℝ 2 H (L.symm (y - z)))
    (hlap : Δ H (L.symm (y - z)) = 0) :
    hessianTrace A₀ (fderiv ℝ (fderiv ℝ fun y ↦ H (L.symm (y - z))) y) = 0 := by
  set W : E → ℝ := fun y ↦ H (L.symm (y - z)) with hW
  have hWy : ContDiffAt ℝ 2 W y := hH.comp y
    (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hLb : ∀ i, L.symm (b i) = (√(m i))⁻¹ • b i := fun i ↦ by
    rw [L.symm_apply_eq, map_smul, hL, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (hm i)).ne', one_smul]
  have h1 : iteratedFDeriv ℝ 2 W y = iteratedFDeriv ℝ 2 (H ∘ L.symm) (y - z) :=
    iteratedFDeriv_comp_sub (f := H ∘ L.symm) 2 z y
  have h2 := L.symm.iteratedFDerivWithin_comp_right H uniqueDiffOn_univ (x := y - z)
    (mem_univ _) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
  have h3 : ∀ i, m i * fderiv ℝ (fderiv ℝ W) y (b i) (b i) =
      iteratedFDeriv ℝ 2 H (L.symm (y - z)) ![b i, b i] := fun i ↦ by
    have h4 : fderiv ℝ (fderiv ℝ W) y (b i) (b i) = iteratedFDeriv ℝ 2 W y ![b i, b i] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [h4, h1, h2, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearEquiv.coe_coe, hLb,
      map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (m i), ← mul_inv, Real.mul_self_sqrt (hm i).le,
      mul_inv_cancel₀ (hm i).ne', one_mul]
  rw [hessianTrace_eq_sum_of_diagonal b hb fun v w ↦ (hWy.isSymmSndFDerivAt (by simp)) v w,
    Finset.sum_congr rfl fun i _ ↦ h3 i, ← hlap]
  exact (congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H b) _).symm

/-- **Derivative bounds for weakly harmonic functions.** If `h` is weakly harmonic near the closed
ball `B̄_ρ(0)` and `∫ |h| ≤ M |B_{ρ/2}|`, then the derivatives of its smooth representative on
`B̄_{ρ/4}(0)` are bounded by the powers of `1/ρ` times `M`. -/
theorem norm_iteratedFDeriv_harmonicRep_le {Ω : Opens E} {h : E → ℝ}
    (hh : IsWeaklyHarmonicOn h Ω) (hint : IntegrableOn h Ω) {ρ M : ℝ} (hρ : 0 < ρ)
    (hΩ : closedBall (0 : E) ρ ⊆ Ω)
    (hM : ∫ x in Ω, |h x| ≤ M * volume.real (ball (0 : E) (ρ / 2))) {x : E}
    (hx : x ∈ closedBall (0 : E) (ρ / 4)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (harmonicRep h) x‖ ≤
      (8 * Real.exp 1 * finrank ℝ E / ρ) ^ n * n.factorial * M := by
  obtain ⟨hs, hharm, -⟩ := hh.smooth_harmonic_harmonicRep_and_ae_eq
  set H := harmonicRep h with hH
  have hv : 0 < volume.real (ball (0 : E) (ρ / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' measure_ball_lt_top.ne
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ M * volume.real (ball (0 : E) (ρ / 2)) :=
      (integral_nonneg fun _ ↦ abs_nonneg _).trans hM
    exact nonneg_of_mul_nonneg_left h1 hv
  have hb : ∀ x ∈ closedBall (0 : E) (ρ / 2), |H x| ≤ M := fun x hx ↦ by
    have h1 : closedBall x (ρ / 2) ⊆ Ω := (closedBall_subset_closedBall' (by
      rw [mem_closedBall] at hx
      linarith)).trans hΩ
    have h2 := abs_harmonicRep_mul_volume_le hh (by positivity : 0 < ρ / 2) h1
    have h3 : ∫ y in ball x (ρ / 2), |h y| ≤ ∫ y in Ω, |h y| :=
      setIntegral_mono_set hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun y hy ↦ h1 (ball_subset_closedBall hy))
    have h4 : volume.real (ball x (ρ / 2)) = volume.real (ball (0 : E) (ρ / 2)) := by
      rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
    rw [h4] at h2
    exact le_of_mul_le_mul_right (h2.trans (h3.trans hM)) hv
  have hC2 : ContDiffOn ℝ 2 H Ω := hs.of_le (WithTop.coe_le_coe.2 le_top)
  have h1 : closedBall x (ρ / 4) ⊆ closedBall (0 : E) (ρ / 2) :=
    closedBall_subset_closedBall' (by
      rw [mem_closedBall] at hx
      linarith)
  have h2 := norm_iteratedFDeriv_le_factorial Ω.isOpen hC2 hharm (by positivity : 0 < ρ / 4)
    (h1.trans ((closedBall_subset_closedBall (by linarith)).trans hΩ))
    (fun y hy ↦ hb y (h1 hy)) n
  have h3 : 2 * Real.exp 1 * finrank ℝ E / (ρ / 4) = 8 * Real.exp 1 * finrank ℝ E / ρ := by
    field_simp
    ring
  rwa [h3] at h2

/-- The derivative bounds in the original variables. -/
private theorem scaled_bound_eq {x a A ρ r M T N : ℝ} {n : ℕ} (ha : a ≠ 0) (hA : A ≠ 0)
    (hr : r ≠ 0) (hρ : ρ = r / (2 * A)) :
    (x / ρ) ^ n * M * (N * T) * (1 / a) ^ n = (x * (2 * A) / a) ^ n * M * T * N / r ^ n := by
  have h1 : x * (2 * A) / a = x / ρ * (1 / a) * r := by
    rw [hρ]
    field_simp
  rw [h1, mul_pow, mul_pow, eq_div_iff (pow_ne_zero n hr)]
  ring

/-- **Interior regularity for constant coefficients.** A weak solution of `∇·(A₀ ∇w) = 0` in
`B_r(z)` has a smooth representative `W` near `z`, which solves `tr(A₀ D²W) = 0`, and the
derivatives of `W` of the order `n` are bounded by `C_n r^{-n}` times the `L²` average of `w` over
`B_r(z)`. The constants depend only on `n`, the dimension and the ellipticity constants. -/
theorem exists_smooth_representative_of_const (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ (C : ℕ → ℝ) (θ₀ : ℝ), (∀ n, 0 < C n) ∧ 0 < θ₀ ∧ θ₀ < 1 ∧
      ∀ (A₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : EuclideanSpace ℝ (Fin d)) (r N : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r → 0 ≤ N →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 w →
      eLpNorm w 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal N →
      ∃ W : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ W (ball z (θ₀ * r)) ∧
        (∀ᵐ y, y ∈ ball z (θ₀ * r) → w y = W y) ∧
        (∀ y ∈ ball z (θ₀ * r), hessianTrace A₀ (fderiv ℝ (fderiv ℝ W) y) = 0) ∧
        ∀ n, ∀ y ∈ ball z (θ₀ * r), ‖iteratedFDeriv ℝ n W y‖ ≤ C n * N / r ^ n := by
  set Λ := max lam Lam with hΛ
  have hΛ0 : 0 < Λ := lt_max_of_lt_left hlam
  have ha : 0 < √lam := Real.sqrt_pos.2 hlam
  have hA : 0 < √Λ := Real.sqrt_pos.2 hΛ0
  have haA : √lam ≤ √Λ := Real.sqrt_le_sqrt (le_max_left _ _)
  set n₀ : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin d)) with hn₀
  set t := 4 * √Λ / √lam with ht
  refine ⟨fun n ↦ (8 * Real.exp 1 * n₀ * (2 * √Λ) / √lam) ^ n * n.factorial * t ^ d + 1,
    √lam / (8 * √Λ), fun n ↦ by positivity, by positivity,
    (div_lt_one (by positivity)).2 (by linarith), fun A₀ hlow hup z r N w hr hN hw hwN ↦ ?_⟩
  obtain ⟨b, m, hm, hb⟩ := exists_diagonal_basis hlow (hup.trans (le_max_right lam Lam))
  obtain ⟨L, hL, hLn⟩ := exists_diagonal_equiv hlam b hm
  obtain ⟨k, hk, hemb, hmap⟩ := exists_map_affineEquiv_eq L z
  set Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ L x + z with hΦ
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Φ ⁻¹' ball z r,
    isOpen_ball.preimage (L.continuous.add continuous_const)⟩
  have hmem : ∀ x, x ∈ (U : Set _) ↔ ‖L x‖ < r := fun x ↦ by
    change L x + z ∈ ball z r ↔ _
    rw [mem_ball_iff_norm, add_sub_cancel_right]
  have hharm : IsWeaklyHarmonicOn (fun x ↦ w (L x + z)) U :=
    isWeaklyHarmonicOn_comp hw b (fun i ↦ hlam.le.trans (hm i).1) hb L hL z rfl
  -- the averages before and after the change of variables
  have hvB : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hw2 : MemLp w 2 (volume.restrict (ball z r)) := hw.1.memLp
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hw1 : IntegrableOn w (ball z r) := hw2.integrable one_le_two
  have hI : ∫ y in ball z r, |w y| ≤ N * volume.real (ball z r) := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hr
    have h1 : eLpNorm w 1 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal N :=
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans hwN
    have h2 : eLpNorm w 1 ((euclidean d).avgMeasure z r) =
        (volume (ball z r))⁻¹ * ENNReal.ofReal (∫ y in ball z r, |w y|) := by
      change eLpNorm w 1 ((volume (ball z r))⁻¹ • volume.restrict (ball z r)) = _
      rw [eLpNorm_one_eq_lintegral_eNorm (hw1.aestronglyMeasurable.smul_measure _),
        lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_norm_eq_lintegral_eNorm hw1]
      rfl
    have hv0 := (measure_ball_pos volume z hr).ne'
    have hv1 := (measure_ball_lt_top (μ := volume) (x := z) (r := r)).ne
    rw [h2, ENNReal.inv_mul_le_iff hv0 hv1, mul_comm, ← ENNReal.ofReal_toReal hv1,
      ← ENNReal.ofReal_mul hN] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hIU : ∫ x in U, |w (L x + z)| = k * ∫ y in ball z r, |w y| := by
    have h1 := hemb.setIntegral_map (μ := volume) (fun y ↦ |w y|) (ball z r)
    rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hk.le,
      smul_eq_mul] at h1
    exact h1.symm
  have hvU : volume.real (U : Set (EuclideanSpace ℝ (Fin d))) = k * volume.real (ball z r) := by
    have h1 : Measure.map Φ volume (ball z r) = volume (Φ ⁻¹' ball z r) :=
      hemb.map_apply _ _
    rw [hmap, smul_apply, smul_eq_mul] at h1
    change (volume (Φ ⁻¹' ball z r)).toReal = _
    rw [← h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
    rfl
  have hintU : IntegrableOn (fun x ↦ w (L x + z)) U := by
    have h1 : IntegrableOn w (ball z r) (Measure.map Φ volume) := by
      rw [hmap, IntegrableOn, Measure.restrict_smul]
      exact hw1.smul_measure ENNReal.ofReal_ne_top
    exact (hemb.integrableOn_map_iff).1 h1
  -- the balls in the new variables
  set ρ := r / (2 * √Λ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρU : closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆ U := fun x hx ↦ by
    rw [hmem]
    calc ‖L x‖ ≤ √Λ * ‖x‖ := (hLn x).2
      _ ≤ √Λ * ρ := by gcongr; exact mem_closedBall_zero_iff.1 hx
      _ < r := by
          rw [hρ]
          field_simp
          norm_num
  have hUb : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 (t * (ρ / 2)) := fun x hx ↦ by
    rw [hmem] at hx
    rw [mem_ball_zero_iff]
    have h1 : t * (ρ / 2) = r / √lam := by
      rw [ht, hρ]
      field_simp
      norm_num
    rw [h1, lt_div_iff₀ ha, mul_comm]
    exact (hLn x).1.trans_lt hx
  have hvol : volume.real (U : Set (EuclideanSpace ℝ (Fin d))) ≤
      t ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (ρ / 2)) := by
    refine (measureReal_mono hUb measure_ball_lt_top.ne).trans_eq ?_
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_mul_of_pos volume _ (by positivity),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hM : ∫ x in U, |w (L x + z)| ≤
      N * t ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (ρ / 2)) := by
    rw [hIU]
    calc k * ∫ y in ball z r, |w y| ≤ k * (N * volume.real (ball z r)) := by gcongr
      _ = N * volume.real (U : Set (EuclideanSpace ℝ (Fin d))) := by rw [hvU]; ring
      _ ≤ N * (t ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (ρ / 2))) := by gcongr
      _ = _ := by ring
  obtain ⟨hsm, hlap, hae⟩ := hharm.smooth_harmonic_harmonicRep_and_ae_eq
  have hbd := fun x hx n ↦ norm_iteratedFDeriv_harmonicRep_le hharm hintU hρ0 hρU hM (x := x) hx n
  set H := harmonicRep fun x ↦ w (L x + z) with hH
  -- the inverse change of variables
  have hinv : ∀ y ∈ ball z (√lam / (8 * √Λ) * r), L.symm (y - z) ∈ ball 0 (ρ / 4) := fun y hy ↦ by
    rw [mem_ball_iff_norm] at hy
    rw [mem_ball_zero_iff]
    have h1 := (hLn (L.symm (y - z))).1
    rw [L.apply_symm_apply] at h1
    refine lt_of_mul_lt_mul_left (h1.trans_lt (hy.trans_eq ?_)) ha.le
    rw [hρ]
    field_simp
    norm_num
  have hinvU : ∀ y ∈ ball z (√lam / (8 * √Λ) * r), L.symm (y - z) ∈ (U : Set _) := fun y hy ↦
    hρU ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) (hinv y hy))
  refine ⟨fun y ↦ H (L.symm (y - z)), ?_, ?_, fun y hy ↦ ?_, fun n y hy ↦ ?_⟩
  · exact hsm.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn hinvU
  · have h1 : ∀ᵐ y ∂Measure.map Φ volume, y ∈ ball z (√lam / (8 * √Λ) * r) →
        w y = H (L.symm (y - z)) := by
      rw [hemb.ae_map_iff]
      filter_upwards [hae] with x hx hxz
      have h2 : Φ x - z = L x := add_sub_cancel_right _ _
      have h3 := hinvU _ hxz
      rw [h2, L.symm_apply_apply] at h3 ⊢
      exact hx h3
    rw [hmap] at h1
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hk).ne').1 h1
  · exact hessianTrace_comp_eq_zero b (fun i ↦ hlam.trans_le (hm i).1) hb L hL z
      ((hsm.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (U.isOpen.mem_nhds (hinvU y hy)))
      (hlap _ (hinvU y hy))
  · have h1 : iteratedFDeriv ℝ n (fun y ↦ H (L.symm (y - z))) y =
        iteratedFDeriv ℝ n (H ∘ L.symm) (y - z) :=
      iteratedFDeriv_comp_sub (f := H ∘ L.symm) n z y
    have h2 := L.symm.iteratedFDerivWithin_comp_right H uniqueDiffOn_univ (x := y - z)
      (mem_univ _) n
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
    have h3 : ‖(L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ 1 / √lam :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        have h4 := (hLn (L.symm v)).1
        rw [L.apply_symm_apply] at h4
        rw [one_div_mul_eq_div, le_div_iff₀ ha, mul_comm]
        exact h4
    rw [h1, h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul (hbd _ (ball_subset_closedBall (hinv y hy)) n)
      (pow_le_pow_left₀ (norm_nonneg _) h3 n) (by positivity) (by positivity)).trans ?_
    rw [scaled_bound_eq ha.ne' hA.ne' hr.ne' hρ]
    gcongr
    exact le_add_of_nonneg_right zero_le_one

/-- **Affine approximation for constant coefficients.** A weak solution of `∇·(A₀ ∇w) = 0` in
`B_r(z)` differs near `z` from an affine function by at most `C (|y − z|/r)²` times the
`L²` average of `w` over `B_r(z)`. The constant depends only on the dimension and on the ellipticity
constants. -/
theorem exists_affine_approx_of_const (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ < 1 ∧
      ∀ (A₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : EuclideanSpace ℝ (Fin d)) (r N : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r → 0 ≤ N →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 w →
      eLpNorm w 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal N →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ∀ᵐ y, y ∈ ball z (θ₀ * r) →
        |w y - (c + l (y - z))| ≤ C * N * (‖y - z‖ / r) ^ 2 := by
  obtain ⟨C, θ₀, hC, hθ₀, hθ₀1, h⟩ := exists_smooth_representative_of_const d hlam Lam
  refine ⟨C 2, θ₀, hC 2, hθ₀, hθ₀1, fun A₀ hlow hup z r N w hr hN hw hwN ↦ ?_⟩
  obtain ⟨W, hW, hae, -, hbd⟩ := h A₀ hlow hup z r N w hr hN hw hwN
  refine ⟨W z, fderiv ℝ W z, ?_⟩
  filter_upwards [hae] with y hy hyz
  have hsub : closedBall z ‖y - z‖ ⊆ ball z (θ₀ * r) :=
    closedBall_subset_ball (mem_ball_iff_norm.1 hyz)
  have hd : ∀ x ∈ closedBall z ‖y - z‖, DifferentiableAt ℝ W x := fun x hx ↦
    (hW.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp)
  have hd2 : ∀ x ∈ closedBall z ‖y - z‖, DifferentiableAt ℝ (fderiv ℝ W) x := fun x hx ↦
    (((hW.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).of_le
      (WithTop.coe_le_coe.2 le_top)).fderiv_right (n := 2) (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
  have h1 : ∀ x ∈ closedBall z ‖y - z‖,
      ‖fderiv ℝ W x - fderiv ℝ W z‖ ≤ C 2 * N / r ^ 2 * ‖y - z‖ := fun x hx ↦ by
    refine ((convex_closedBall z ‖y - z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd2
      (C := C 2 * N / r ^ 2) (fun x hx ↦ ?_) (mem_closedBall_self (norm_nonneg _)) hx).trans ?_
    · have h2 : ‖fderiv ℝ (fderiv ℝ W) x‖ = ‖iteratedFDeriv ℝ 2 W x‖ := by
        rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      rw [h2]
      exact hbd 2 x (hsub hx)
    · have := (hC 2).le
      gcongr
      exact mem_closedBall_iff_norm.1 hx
  have h2 := (convex_closedBall z ‖y - z‖).norm_image_sub_le_of_norm_fderiv_le' hd h1
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rw [hy hyz, ← sub_sub, ← Real.norm_eq_abs]
  refine h2.trans_eq ?_
  rw [div_pow]
  ring

/-- **Quadratic approximation for constant coefficients.** A weak solution of `∇·(A₀ ∇w) = 0` in
`B_r(z)` differs near `z` from a polynomial `p` of degree two with `tr(A₀ D²p) = 0` by at most
`C (|y − z|/r)³` times the `L²` average of `w` over `B_r(z)`. -/
theorem exists_quadratic_approx_of_const (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ < 1 ∧
      ∀ (A₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : EuclideanSpace ℝ (Fin d)) (r N : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r → 0 ≤ N →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 w →
      eLpNorm w 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal N →
      ∃ c l B, (∀ v v', B v v' = B v' v) ∧ hessianTrace A₀ B = 0 ∧
        ∀ᵐ y, y ∈ ball z (θ₀ * r) → |w y - quadPoly z c l B y| ≤ C * N * (‖y - z‖ / r) ^ 3 := by
  obtain ⟨C, θ₀, hC, hθ₀, hθ₀1, h⟩ := exists_smooth_representative_of_const d hlam Lam
  refine ⟨C 3, θ₀, hC 3, hθ₀, hθ₀1, fun A₀ hlow hup z r N w hr hN hw hwN ↦ ?_⟩
  obtain ⟨W, hW, hae, htr, hbd⟩ := h A₀ hlow hup z r N w hr hN hw hwN
  have hz : z ∈ ball z (θ₀ * r) := mem_ball_self (by positivity)
  have hW2 : ContDiffOn ℝ 2 W (ball z (θ₀ * r)) := hW.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨W z, fderiv ℝ W z, fderiv ℝ (fderiv ℝ W) z, fun v v' ↦
    ((hW2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by simp)) v v', htr z hz, ?_⟩
  filter_upwards [hae] with y hy hyz
  have hsub : closedBall z ‖y - z‖ ⊆ ball z (θ₀ * r) :=
    closedBall_subset_ball (mem_ball_iff_norm.1 hyz)
  have h1 : ∀ x ∈ closedBall z ‖y - z‖, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) z‖ ≤
      C 3 * N / r ^ 3 * ‖y - z‖ := fun x hx ↦
    norm_fderiv_fderiv_sub_le isOpen_ball (hW.of_le (WithTop.coe_le_coe.2 le_top)) hsub
      (fun x hx ↦ hbd 3 x (hsub hx)) hx
  have h2 := norm_sub_taylor_two_le isOpen_ball hW2 hsub h1 (mem_closedBall_iff_norm.2 le_rfl)
  rw [hy hyz, ← Real.norm_eq_abs]
  refine h2.trans_eq ?_
  rw [div_pow]
  ring

end EllipticRegularity

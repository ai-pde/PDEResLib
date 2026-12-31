import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDerivLp
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# The Dirichlet form and Dirichlet's principle in `H¹(Ω)`

For an open set `Ω` of a finite-dimensional real inner product space `E` and
`H¹(Ω) = W^{1,2}(Ω)` (`WkpSpace volume Ω 2 1 ℝ`):

* `dirichletForm u w = ⟪Du, Dw⟫_{L²} = ∫_Ω Du · Dw` and `dirichletEnergy u = ‖Du‖²_{L²}`, with the
  weak differential `Du = WkpSpace.derivLp 1 le_rfl u`; bilinearity, symmetry, the bound
  `|a(u,w)| ≤ (dim E) ‖u‖ ‖w‖` (`abs_dirichletForm_le`) and continuity;
* `dirichletForm_eq_integral_sum`: `a(u,w) = ∫_Ω Σᵢ Du(bᵢ) Dw(bᵢ)` in any orthonormal basis `b`;
  `dirichletForm_eq_integral_inner_gradient`: `a(u,w) = ∫_Ω ⟪∇v, ∇v'⟫` for `C¹` representatives;
  `dirichletForm_testFunctionToWkpSpace_eq_neg_integral_mul_laplacian`: `a(u,φ) = −∫_Ω u Δφ`
  for a test function `φ ∈ 𝓓(Ω)`.

On `ℝᵈ = EuclideanSpace ℝ (Fin d)` the form is `Σᵢ ⟪∂ᵢu, ∂ᵢw⟫_{L²}` (`dirichletForm_eq_sum`, with
the weak partial derivatives `∂ᵢu = WkpSpace.partialDerivLp i le_rfl u`), and the following are
equivalent for `u ∈ H¹(Ω)`:

* **weak harmonicity**: `∫_Ω Du · Dφ = 0` for every test function `φ ∈ 𝓓(Ω)`
  (`IsWeaklyHarmonic`);
* **Dirichlet's principle**: `∫_Ω |Du|² ≤ ∫_Ω |Dv|²` for every `v ∈ H¹(Ω)` with `u − v ∈ H¹₀(Ω)`
  (`IsDirichletMinimizer`).

The Dirichlet form is continuous in `w` for the `H¹` norm, so weak harmonicity (vanishing on test
functions) extends to `H¹₀(Ω) = closure 𝓓(Ω)`; the expansion `E(u + w) = E(u) + 2a(u,w) + E(w)`
gives the minimising property. Conversely, testing the minimising property with `v = u + s φ` and
letting `s → 0` recovers `a(u, φ) = 0`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped ENNReal InnerProductSpace Distributions Laplacian LineDeriv

namespace Elliptic

/-- If `∀ t : ℝ, 0 ≤ 2 * t * K + t ^ 2 * M`, then `K` vanishes. -/
lemma linear_coeff_eq_zero {K M : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * K + t ^ 2 * M) :
    K = 0 := by
  by_contra hK
  have h1 := h 1; have hm1 := h (-1)
  have hM : 0 < M := by
    by_contra hM_le; push Not at hM_le; exact hK (by nlinarith)
  have h2 := h (-K / M)
  have hsimp : 2 * (-K / M) * K + (-K / M) ^ 2 * M = -(K ^ 2 / M) := by field_simp; ring
  have hpos : 0 < K ^ 2 / M := div_pos (by positivity) hM
  linarith

/-! ### The Dirichlet form on a general space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- The Dirichlet energy `∫_Ω |Du|² = ‖Du‖²_{L²}`. -/
noncomputable def dirichletEnergy (u : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  ‖u.derivLp 1 le_rfl‖ ^ 2

/-- The Dirichlet form `a(u,w) = ⟪Du, Dw⟫_{L²} = ∫_Ω Du · Dw`. -/
noncomputable def dirichletForm (u w : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  ⟪u.derivLp 1 le_rfl, w.derivLp 1 le_rfl⟫_ℝ

/-- The Dirichlet form is the `L²` inner product of the weak differentials. -/
theorem dirichletForm_eq_inner_derivLp (u w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u w = ⟪u.derivLp 1 le_rfl, w.derivLp 1 le_rfl⟫_ℝ :=
  rfl

/-- The Dirichlet energy is the squared `L²` norm of the weak differential. -/
theorem dirichletEnergy_eq_norm_derivLp_sq (u : WkpSpace volume Ω 2 1 ℝ) :
    dirichletEnergy u = ‖u.derivLp 1 le_rfl‖ ^ 2 :=
  rfl

/-- `‖u‖²_{H¹} = ‖u‖²_{L²} + ∫_Ω |Du|²`. -/
theorem norm_sq_eq_toLp_add_dirichletEnergy (u : WkpSpace volume Ω 2 1 ℝ) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + dirichletEnergy u := by
  rw [WkpSpace.norm_sq_eq_sum, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (by rw [← WkpSpace.norm_derivLp_zero u]; rfl) rfl

/-- `dirichletForm` is symmetric in its last two arguments. -/
theorem dirichletForm_comm (u w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u w = dirichletForm w u :=
  real_inner_comm _ _

/-- `dirichletForm u u` equals `dirichletEnergy u`. -/
theorem dirichletForm_self (u : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u u = dirichletEnergy u :=
  real_inner_self_eq_norm_sq _

/-- `dirichletForm` preserves addition in the second argument. -/
theorem dirichletForm_add_right (u v w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u (v + w) = dirichletForm u v + dirichletForm u w := by
  rw [dirichletForm, WkpSpace.derivLp_add, inner_add_right]
  rfl

/-- `dirichletForm u (c • w)` equals `c * dirichletForm u w`. -/
theorem dirichletForm_smul_right (u : WkpSpace volume Ω 2 1 ℝ) (c : ℝ)
    (w : WkpSpace volume Ω 2 1 ℝ) : dirichletForm u (c • w) = c * dirichletForm u w := by
  rw [dirichletForm, WkpSpace.derivLp_smul, real_inner_smul_right]
  rfl

/-- `E(u + w) = E(u) + 2 a(u,w) + E(w)`. -/
theorem dirichletEnergy_add (u w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletEnergy (u + w) = dirichletEnergy u + 2 * dirichletForm u w + dirichletEnergy w := by
  rw [dirichletEnergy, WkpSpace.derivLp_add, norm_add_sq_real]
  rfl

/-- `dirichletEnergy u` is nonnegative. -/
theorem dirichletEnergy_nonneg (u : WkpSpace volume Ω 2 1 ℝ) : 0 ≤ dirichletEnergy u :=
  sq_nonneg _

/-- `|a(u,w)| ≤ (dim E) ‖u‖ ‖w‖` (Cauchy–Schwarz and `‖Du‖_{L²} ≤ ‖u‖_{H¹}`; the form vanishes
when `E = 0`). -/
theorem abs_dirichletForm_le (u w : WkpSpace volume Ω 2 1 ℝ) :
    |dirichletForm u w| ≤ Module.finrank ℝ E * ‖u‖ * ‖w‖ := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h | h
  · have h0 : u.derivLp 1 le_rfl = 0 := by
      have hA : ∀ A : FrobeniusMultilinear E ℝ 1, A = 0 := fun A ↦ norm_le_zero_iff.1 <| by
        simpa [h] using FrobeniusMultilinear.norm_le_sqrt_finrank_pow_mul A
      exact Lp.eq_zero_iff_ae_eq_zero.2 (Eventually.of_forall fun x ↦ hA _)
    simp [dirichletForm, h0, h]
  · calc |dirichletForm u w| ≤ ‖u.derivLp 1 le_rfl‖ * ‖w.derivLp 1 le_rfl‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖w‖ := mul_le_mul (u.norm_derivLp_le 1 le_rfl) (w.norm_derivLp_le 1 le_rfl)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ Module.finrank ℝ E * ‖u‖ * ‖w‖ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h)

/-- The Dirichlet form is continuous in its second argument. -/
theorem continuous_dirichletForm_right (u : WkpSpace volume Ω 2 1 ℝ) :
    Continuous (dirichletForm u) :=
  (innerSL ℝ (u.derivLp 1 le_rfl)).continuous.comp (WkpSpace.continuous_derivLp 1 le_rfl)

/-- **Dirichlet's minimising property**: `∫|Du|² ≤ ∫|Dv|²` for all `v ∈ H¹(Ω)` with
`u − v ∈ H¹₀(Ω)`. -/
def IsDirichletMinimizer (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  ∀ v : WkpSpace volume Ω 2 1 ℝ, u - v ∈ WkpZero volume Ω 2 1 ℝ →
    dirichletEnergy u ≤ dirichletEnergy v

/-- **The Dirichlet form in an orthonormal basis**: `a(u,w) = ∫_Ω Σᵢ Du(bᵢ) Dw(bᵢ)`. -/
theorem dirichletForm_eq_integral_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u w = ∫ x in Ω, ∑ i, weakFDeriv volume Ω u x (b i) *
      weakFDeriv volume Ω w x (b i) := by
  rw [dirichletForm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [WkpSpace.coeFn_derivLp 1 le_rfl u, WkpSpace.coeFn_derivLp 1 le_rfl w]
    with x hu hw
  rw [hu, hw, FrobeniusMultilinear.inner_eq_sum_applyCLM b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [FrobeniusMultilinear.applyCLM_apply, weakFDeriv_apply, Real.inner_apply]

/-- **The Dirichlet form of `C¹` representatives**: if `u = v` and `w = v'` a.e. on `Ω` with `v`,
`v'` of class `C¹` on `Ω`, then `a(u,w) = ∫_Ω ⟪∇v, ∇v'⟫`. -/
theorem dirichletForm_eq_integral_inner_gradient {u w : WkpSpace volume Ω 2 1 ℝ} {v v' : E → ℝ}
    (hv : ContDiffOn ℝ 1 v Ω) (hv' : ContDiffOn ℝ 1 v' Ω)
    (huv : (u : E → ℝ) =ᵐ[volume.restrict Ω] v) (hwv : (w : E → ℝ) =ᵐ[volume.restrict Ω] v') :
    dirichletForm u w = ∫ x in Ω, ⟪gradient v x, gradient v' x⟫_ℝ := by
  rw [dirichletForm_eq_integral_sum (stdOrthonormalBasis ℝ E)]
  refine integral_congr_ae ?_
  filter_upwards [weakFDeriv_congr_ae huv, weakFDeriv_congr_ae hwv, weakFDeriv_ae_eq_fderiv hv,
    weakFDeriv_ae_eq_fderiv hv'] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact Laplace.sum_fderiv_mul_eq_inner_gradient _ v v' x

/-- **The Dirichlet form against a test function**: `a(u,φ) = −∫_Ω u Δφ` for `u ∈ H¹(Ω)` and
`φ ∈ 𝓓(Ω)` (the definition of the weak derivatives, applied to `∂_{bᵢ}φ`). -/
theorem dirichletForm_testFunctionToWkpSpace_eq_neg_integral_mul_laplacian
    (u : WkpSpace volume Ω 2 1 ℝ) (φ : 𝓓(Ω, ℝ)) :
    dirichletForm u (testFunctionToWkpSpace volume Ω 2 1 ℝ φ) =
      -∫ x in Ω, u x * Δ (φ : E → ℝ) x := by
  set b := stdOrthonormalBasis ℝ E
  have hmem : ∀ ψ : 𝓓(Ω, ℝ), MemLp (ψ : E → ℝ) 2 (volume.restrict Ω) := fun ψ ↦
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).restrict _
  have hDu : ∀ i, MemLp (fun x ↦ weakFDeriv volume Ω u x (b i)) 2 (volume.restrict Ω) :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' (u.memWkp.memLp_weakFDeriv le_rfl)
  have hφ2 : ContDiff ℝ 2 (φ : E → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ∀ i x, (∂_{b i} (∂_{b i} φ) : 𝓓(Ω, ℝ)) x =
      fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x (b i) (b i) := fun i x ↦ by
    rw [testFunction_lineDerivOp_apply, show ((∂_{b i} φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      fun y ↦ fderiv ℝ φ y (b i) from funext (testFunction_lineDerivOp_apply φ (b i))]
    exact Laplace.fderiv_apply_const
      ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x) _ _
  -- one direction: `∫_Ω Du(bᵢ) ∂ᵢφ = −∫_Ω u ∂ᵢ∂ᵢφ`
  have hterm : ∀ i, ∫ x in Ω, weakFDeriv volume Ω u x (b i) * (∂_{b i} φ : 𝓓(Ω, ℝ)) x =
      -∫ x in Ω, u x * (∂_{b i} (∂_{b i} φ) : 𝓓(Ω, ℝ)) x := fun i ↦ by
    have h := ((u.memWkp.hasWeakFDeriv_weakFDeriv le_rfl).2 (b i)).2.2 (∂_{b i} φ)
    simp only [smul_eq_mul, ← testFunction_lineDerivOp_apply] at h
    calc ∫ x in Ω, weakFDeriv volume Ω u x (b i) * (∂_{b i} φ : 𝓓(Ω, ℝ)) x
        = ∫ x in Ω, (∂_{b i} φ : 𝓓(Ω, ℝ)) x * weakFDeriv volume Ω u x (b i) := by
          congr 1; ext x; ring
      _ = -∫ x in Ω, (∂_{b i} (∂_{b i} φ) : 𝓓(Ω, ℝ)) x * u x := by rw [h, neg_neg]
      _ = -∫ x in Ω, u x * (∂_{b i} (∂_{b i} φ) : 𝓓(Ω, ℝ)) x := by
          congr 2; ext x; ring
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∑ i, weakFDeriv volume Ω u x (b i) *
      weakFDeriv volume Ω (testFunctionToWkpSpace volume Ω 2 1 ℝ φ) x (b i) =
      ∑ i, weakFDeriv volume Ω u x (b i) * (∂_{b i} φ : 𝓓(Ω, ℝ)) x := by
    filter_upwards [weakFDeriv_congr_ae
        (coeFn_testFunctionToWkpSpace (μ := volume) (p := 2) (k := 1) φ),
      weakFDeriv_ae_eq_fderiv (hφ2.of_le one_le_two).contDiffOn] with x h1 h3
    simp only [h1, h3, testFunction_lineDerivOp_apply]
  rw [dirichletForm_eq_integral_sum b, integral_congr_ae hae, integral_finsetSum]
  swap
  · exact fun i _ ↦ (hDu i).integrable_mul (hmem _)
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum]
  swap
  · exact fun i _ ↦ u.memWkp.memLp.integrable_mul (hmem _)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [h2]
  rw [← Finset.mul_sum, Laplace.laplacian_eq_sum_fderiv2 b]

end General

/-! ### The Dirichlet form in coordinates and Dirichlet's principle on `ℝᵈ` -/

section Euclidean

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The Dirichlet form in coordinates: `a(u,w) = Σᵢ ⟪∂ᵢu, ∂ᵢw⟫_{L²}`. -/
theorem dirichletForm_eq_sum (u w : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm u w = ∑ i, ⟪u.partialDerivLp i le_rfl, w.partialDerivLp i le_rfl⟫_ℝ :=
  WkpSpace.inner_derivLp_one_eq_sum le_rfl u w

/-- The Dirichlet energy in coordinates: `∫_Ω |Du|² = Σᵢ ‖∂ᵢu‖²_{L²}`. -/
theorem dirichletEnergy_eq_sum (u : WkpSpace volume Ω 2 1 ℝ) :
    dirichletEnergy u = ∑ i, ‖u.partialDerivLp i le_rfl‖ ^ 2 :=
  WkpSpace.norm_derivLp_one_sq_eq_sum le_rfl u

/-- **Weak harmonicity**: `∫_Ω Du · Dφ = 0` for every test function `φ ∈ 𝓓(Ω)`. -/
def IsWeaklyHarmonic (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    ∫ x in Ω, ∑ i, u.partialDerivLp i le_rfl x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0

/-- For `w ∈ H¹(Ω)` a.e. equal to a test function `φ`, the weak partial `∂ᵢw` is the classical
partial `∂ᵢφ` a.e. -/
theorem partialDerivLp_ae_eq_of_ae_eq (w : WkpSpace volume Ω 2 1 ℝ) {φ : 𝓓(Ω, ℝ)}
    (hw : ⇑w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) (i : Fin d) :
    (w.partialDerivLp i le_rfl : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have hφ : ContDiffOn ℝ 1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) Ω :=
    (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
  filter_upwards [w.coeFn_partialDerivLp_eq_weakFDeriv i le_rfl, weakFDeriv_congr_ae hw,
    weakFDeriv_ae_eq_fderiv hφ] with x h1 h2 h3
  rw [h1, h2, h3]

/-- For `w ∈ H¹(Ω)` a.e. equal to a test function `φ`, `a(u,w) = ∫_Ω Du · Dφ` (the weak derivative
of `w` is the classical derivative of `φ`). -/
theorem dirichletForm_eq_integral_of_ae_eq (u w : WkpSpace volume Ω 2 1 ℝ) {φ : 𝓓(Ω, ℝ)}
    (hw : ⇑w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) :
    dirichletForm u w =
      ∫ x in Ω, ∑ i, u.partialDerivLp i le_rfl x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have inner_eq : ∀ i : Fin d,
      ⟪u.partialDerivLp i le_rfl, w.partialDerivLp i le_rfl⟫_ℝ =
      ∫ x in Ω, u.partialDerivLp i le_rfl x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro i
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [partialDerivLp_ae_eq_of_ae_eq w hw i] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  rw [dirichletForm_eq_sum]
  simp only [inner_eq]
  rw [integral_finsetSum Finset.univ (f := fun i x ↦
    u.partialDerivLp i le_rfl x * fderiv ℝ φ x (EuclideanSpace.single i 1))]
  intro i _
  exact ((Lp.memLp (u.partialDerivLp i le_rfl)).integrable_mul
    (Lp.memLp (w.partialDerivLp i le_rfl))).congr
    ((ae_eq_refl _).mul (partialDerivLp_ae_eq_of_ae_eq w hw i))

/-- `dirichletForm u (testFunctionToWkpSpace volume Ω 2 1 ℝ φ)` is the integral `∫ x in Ω, ∑ i,
u.partialDerivLp i le_rfl x * fderiv ℝ φ x (EuclideanSpace.single i 1)`. -/
theorem dirichletForm_testFunctionToWkpSpace (u : WkpSpace volume Ω 2 1 ℝ) (φ : 𝓓(Ω, ℝ)) :
    dirichletForm u (testFunctionToWkpSpace volume Ω 2 1 ℝ φ) =
      ∫ x in Ω, ∑ i, u.partialDerivLp i le_rfl x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  dirichletForm_eq_integral_of_ae_eq u _ (coeFn_testFunctionToWkpSpace φ)

/-- Weak harmonicity extends from test functions to all of `H¹₀(Ω)` by density and continuity. -/
theorem IsWeaklyHarmonic.dirichletForm_eq_zero {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeaklyHarmonic u) {w : WkpSpace volume Ω 2 1 ℝ}
    (hw : w ∈ WkpZero volume Ω 2 1 ℝ) : dirichletForm u w = 0 := by
  -- The set {w | a(u,w) = 0} is closed and contains the test functions
  have hclosed : IsClosed {w : WkpSpace volume Ω 2 1 ℝ | dirichletForm u w = 0} :=
    isClosed_eq (continuous_dirichletForm_right u) continuous_const
  have hbase : (LinearMap.range (testFunctionToWkpSpace volume Ω 2 1 ℝ) : Set _) ⊆
      {w | dirichletForm u w = 0} := by
    rintro v ⟨φ, rfl⟩
    exact (dirichletForm_testFunctionToWkpSpace u φ).trans (hu φ)
  -- Since `H¹₀(Ω)` is the closure of the test functions, and our set is closed, it contains it
  have hcl : (WkpZero volume Ω 2 1 ℝ : Set (WkpSpace volume Ω 2 1 ℝ)) =
      closure (LinearMap.range (testFunctionToWkpSpace volume Ω 2 1 ℝ)) := by
    rw [WkpZero_eq_topologicalClosure, Submodule.topologicalClosure_coe]
  exact closure_minimal hbase hclosed (hcl ▸ hw)

/-- **Dirichlet's principle**: weak harmonicity ⇔ minimality of the Dirichlet energy among all
`H¹` functions with the same trace (`u − v ∈ H¹₀(Ω)`). -/
theorem isWeaklyHarmonic_iff_isDirichletMinimizer (u : WkpSpace volume Ω 2 1 ℝ) :
    IsWeaklyHarmonic u ↔ IsDirichletMinimizer u := by
  constructor
  · -- (⇒) Weak harmonicity implies Dirichlet minimality
    intro hu v huv
    -- w := v - u ∈ H¹₀ (negation of u - v)
    have hmem : v - u ∈ WkpZero volume Ω 2 1 ℝ := by
      rw [show v - u = -(u - v) from by abel]
      exact Submodule.neg_mem _ huv
    have hzero := hu.dirichletForm_eq_zero hmem
    have hexp := dirichletEnergy_add u (v - u)
    rw [hzero, mul_zero, add_zero] at hexp
    have hv : u + (v - u) = v := add_sub_cancel u v
    linarith [dirichletEnergy_nonneg (v - u), hv ▸ hexp]
  · -- (⇐) Dirichlet minimality implies weak harmonicity
    intro hmin φ
    -- Let w := φ ∈ H¹₀, and show a(u,w) = 0
    set w := testFunctionToWkpSpace volume Ω 2 1 ℝ φ with hw_def
    have hw_mem := testFunctionToWkpSpace_mem_WkpZero (μ := volume) (p := 2) (k := 1) φ
    -- For every s : ℝ, v := u + s • w satisfies u - v = -(s • w) ∈ H¹₀
    have hmem : ∀ s : ℝ, u - (u + s • w) ∈ WkpZero volume Ω 2 1 ℝ := by
      intro s
      have : u - (u + s • w) = (-s) • w := by simp [neg_smul]
      rw [this]; exact (WkpZero volume Ω 2 1 ℝ).smul_mem _ hw_mem
    -- So E(u) ≤ E(u + s•w) for all s
    have hineq : ∀ s : ℝ, dirichletEnergy u ≤ dirichletEnergy (u + s • w) :=
      fun s ↦ hmin _ (hmem s)
    -- Expand: E(u + s•w) = E(u) + 2s·a(u,w) + s²·E(w)
    have hexp : ∀ s : ℝ,
        dirichletEnergy (u + s • w) =
        dirichletEnergy u + 2 * (s * dirichletForm u w) + s ^ 2 * dirichletEnergy w := by
      intro s
      have hEsmul : dirichletEnergy (s • w) = s ^ 2 * dirichletEnergy w := by
        rw [dirichletEnergy, dirichletEnergy, WkpSpace.derivLp_smul, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
      rw [dirichletEnergy_add, dirichletForm_smul_right, hEsmul]
    -- So ∀ s, 0 ≤ 2s·a + s²·E(w)
    have hquad : ∀ s : ℝ, 0 ≤ 2 * (s * dirichletForm u w) + s ^ 2 * dirichletEnergy w := by
      intro s; linarith [hineq s, hexp s]
    -- Conclude a(u,w) = 0
    set a := dirichletForm u w
    set E := dirichletEnergy w
    have hEnn : 0 ≤ E := dirichletEnergy_nonneg w
    -- If a ≠ 0, take s = -a/(E+1) to get a contradiction
    by_contra ha
    have ha' : a ≠ 0 := by
      intro heq; apply ha
      rw [← dirichletForm_testFunctionToWkpSpace u φ]; exact heq
    have hE1 : (0 : ℝ) < E + 1 := by linarith
    have hkey := hquad (-a / (E + 1))
    have : 2 * ((-a / (E + 1)) * a) + (-a / (E + 1)) ^ 2 * E =
        -(a ^ 2 * (E + 2)) / (E + 1) ^ 2 := by field_simp; ring
    rw [this] at hkey
    have : a ^ 2 * (E + 2) > 0 := by positivity
    have : (E + 1) ^ 2 > 0 := by positivity
    rw [neg_div] at hkey
    linarith [div_pos ‹a ^ 2 * (E + 2) > 0› ‹(E + 1) ^ 2 > 0›]

end Euclidean

end Elliptic

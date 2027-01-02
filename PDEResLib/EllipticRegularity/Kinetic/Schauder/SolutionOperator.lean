import PDEResLib.EllipticRegularity.Kinetic.Schauder.Averages

/-!
# A solution operator for the Kolmogorov equation

For a source `g` with compact support, the function `u(z) = ∫₀^S 2σ E[g(z ∘ ζ_σ)] dσ` satisfies
`L u = g − E[g(z ∘ ζ_S)]`. Here `ζ_σ = (−σ², −σ³/2 P + σ³/√12 Q, σ P)` with two independent Gaussian
vectors `P` and `Q`, which has the law of the fundamental solution after the time `σ²`. For a fixed
value of `(P, Q)`, the path `σ ↦ ζ_σ` is smooth. The proof uses the chain rule along this path and
integration by parts for the Gaussian measure, and no formula for the fundamental solution.

## Main definitions

* `gaussPath`: the path.
* `gaussSol`: the solution operator.

## Main results

* `kolmogorovOp_gaussSol`: the equation.
* `abs_gaussSol_le`: the bound by the values of the source at earlier times.
* `exists_kolmogorovOp_eq`: solvability of `L u = g` for elliptic matrices.
-/

open MeasureTheory ProbabilityTheory Filter Set EllipticRegularity.Parabolic PDEResLib
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The space of the Gaussian variables: for each direction one for the velocity and one for the
position. -/
abbrev GaussSpace (ι : Type*) := EuclideanSpace ℝ (ι ⊕ ι)

variable {ι : Type*} [Fintype ι] (β : ι → EuclideanSpace ℝ (Fin d))

/-- The random vector `∑ i, p_{c i} a_i`. -/
def gaussVec (c : ι → ι ⊕ ι) (a : ι → Phase d) : GaussSpace ι →L[ℝ] Phase d :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) (c i)).smulRight (a i)

/-- The linear map `p ↦ (0, a P + b Q, c P)` with the Gaussian vectors `P = ∑ i, p_i β_i` and
`Q = ∑ i, q_i β_i`. -/
def gaussMap (a b c : ℝ) : GaussSpace ι →L[ℝ] Phase d :=
  a • gaussVec .inl (fun i ↦ (0, β i, 0)) + b • gaussVec .inr (fun i ↦ (0, β i, 0)) +
    c • gaussVec .inl (fun i ↦ (0, 0, β i))

/-- The **random displacement** `(0, −σ³/2 P + σ³/√12 Q, σ P)` after the time `σ²`. -/
def pathMap (σ : ℝ) : GaussSpace ι →L[ℝ] Phase d :=
  gaussMap β (-(σ ^ 3 / 2)) (σ ^ 3 * (√3 / 6)) σ

/-- The derivative of the random displacement in `σ`. -/
def speedMap (σ : ℝ) : GaussSpace ι →L[ℝ] Phase d :=
  gaussMap β (-(3 * σ ^ 2 / 2)) (3 * σ ^ 2 * (√3 / 6)) 1

/-- The **random path** backwards in time. -/
def gaussPath (q : ℝ × GaussSpace ι) : Phase d := (-q.1 ^ 2, 0, 0) + pathMap β q.1 q.2

/-- The derivative of the random displacement. -/
theorem hasDerivAt_pathMap (σ : ℝ) : HasDerivAt (pathMap β) (speedMap β σ) σ := by
  have h3 : HasDerivAt (fun σ : ℝ ↦ σ ^ 3) (3 * σ ^ 2) σ := by simpa using hasDerivAt_pow 3 σ
  exact (((h3.div_const 2).neg.smul_const _).add ((h3.mul_const _).smul_const _)).add
    ((hasDerivAt_id' σ).smul_const (gaussVec .inl fun i ↦ (0, 0, β i)))

/-- The random displacement is continuous. -/
theorem continuous_pathMap : Continuous (pathMap β) :=
  continuous_iff_continuousAt.2 fun σ ↦ (hasDerivAt_pathMap β σ).continuousAt

/-- The speed is continuous. -/
theorem continuous_speedMap : Continuous (speedMap β) := by
  unfold speedMap gaussMap; fun_prop

/-- The random path is continuous. -/
theorem continuous_gaussPath : Continuous (gaussPath β) :=
  ((continuous_fst.pow 2).neg.prodMk continuous_const).add
    (((continuous_pathMap β).comp continuous_fst).clm_apply continuous_snd)

/-- The values of the linear maps at the unit vectors. -/
theorem gaussMap_single [DecidableEq ι] (a b c : ℝ) (i : ι) :
    gaussMap β a b c (EuclideanSpace.single (.inl i) 1) = (0, a • β i, c • β i) ∧
      gaussMap β a b c (EuclideanSpace.single (.inr i) 1) = (0, b • β i, 0) := by
  simp [gaussMap, gaussVec]

/-- The points on the random path which starts at `z`. -/
theorem kmul_gaussPath (z : Phase d) (σ : ℝ) (p : GaussSpace ι) :
    kmul z (gaussPath β (σ, p)) = kmul z (-σ ^ 2, 0, 0) + pathMap β σ p := by
  have h : (pathMap β σ p).1 = 0 := by simp [pathMap, gaussMap, gaussVec, Prod.fst_sum]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [gaussPath, kmul, h]
  abel

/-- The time of the random path. -/
theorem gaussPath_fst (q : ℝ × GaussSpace ι) : (gaussPath β q).1 = -q.1 ^ 2 := by
  simp [gaussPath, pathMap, gaussMap, gaussVec, Prod.fst_sum]

/-- **The quadratic form of the random displacement**: the sum over the Gaussian variables is the
second derivative along the differential of the right translation. -/
theorem sum_pathMap_speedMap {B : Phase d →L[ℝ] Phase d →L[ℝ] ℝ}
    (hB : ∀ a b, B a b = B b a) (σ : ℝ) :
    ∑ j, B (pathMap β σ (EuclideanSpace.basisFun _ ℝ j))
        (speedMap β σ (EuclideanSpace.basisFun _ ℝ j)) =
      σ * ∑ i, B (0, -σ ^ 2 • β i, β i) (0, -σ ^ 2 • β i, β i) := by
  classical
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hX : ∀ a c : ℝ, ((0, a • β i, c • β i) : Phase d) = a • (0, β i, 0) + c • (0, 0, β i) :=
    fun a c ↦ by simp
  have hY : ∀ a : ℝ, ((0, a • β i, 0) : Phase d) = a • (0, β i, 0) := fun a ↦ by simp
  have hN : ((0, -σ ^ 2 • β i, β i) : Phase d) = -σ ^ 2 • (0, β i, 0) + (0, 0, β i) := by simp
  simp only [EuclideanSpace.basisFun_apply, pathMap, speedMap, (gaussMap_single β _ _ _ i).1,
    (gaussMap_single β _ _ _ i).2, hX, hY, hN, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hB (0, 0, β i) (0, β i, 0)]
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (σ ^ 5 / 12 * B (0, β i, 0) (0, β i, 0)) * h

/-- The derivative along the random path which starts at `z`. -/
def pathDeriv (g : Phase d → ℝ) (z : Phase d) (q : ℝ × GaussSpace ι) : ℝ :=
  fderiv ℝ g (kmul z (gaussPath β q)) (-(2 * q.1) • (1, z.2.2, 0) + speedMap β q.1 q.2)

variable {g : Phase d → ℝ} {S : ℝ}

/-- The derivative along the random path. -/
theorem hasDerivAt_comp_gaussPath (hg : Differentiable ℝ g) (z : Phase d) (σ : ℝ)
    (p : GaussSpace ι) :
    HasDerivAt (fun σ ↦ g (kmul z (gaussPath β (σ, p)))) (pathDeriv β g z (σ, p)) σ := by
  have h2 : HasDerivAt (fun σ : ℝ ↦ -σ ^ 2) (-(2 * σ)) σ := by
    simpa using (hasDerivAt_pow 2 σ).fun_neg
  have h3 : HasDerivAt (fun σ : ℝ ↦ kmul z (-σ ^ 2, 0, 0)) (-(2 * σ) • (1, z.2.2, 0)) σ := by
    have h : ∀ r : ℝ, kmul z (r, 0, 0) = z + r • (1, z.2.2, 0) := fun r ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [kmul]
    simp only [h]
    exact (h2.smul_const _).const_add z
  have h4 := h3.add ((hasDerivAt_pathMap β σ).clm_apply (hasDerivAt_const σ p))
  have h5 : (fun σ ↦ kmul z (gaussPath β (σ, p))) =
      fun σ ↦ kmul z (-σ ^ 2, 0, 0) + pathMap β σ p := funext fun σ ↦ kmul_gaussPath β z σ p
  rw [map_zero, add_zero] at h4
  exact HasFDerivAt.comp_hasDerivAt σ (hg _).hasFDerivAt (h5 ▸ h4)

/-- The measure on the times `0 ≤ σ ≤ S` and the Gaussian variables. -/
def pathMeasure (ι : Type*) [Fintype ι] (S : ℝ) : Measure (ℝ × GaussSpace ι) :=
  (volume.restrict (Icc 0 S)).prod (stdGaussian (GaussSpace ι))

/-- The measure is finite. -/
instance : IsFiniteMeasure (pathMeasure ι S) := by unfold pathMeasure; infer_instance

/-- The derivative along the random path is continuous. -/
theorem continuous_pathDeriv (hg : ContDiff ℝ 1 g) (z : Phase d) :
    Continuous (pathDeriv β g z) := by
  have hk : Continuous fun q : ℝ × GaussSpace ι ↦ kmul z (gaussPath β q) :=
    contDiff_kmul.continuous.comp (continuous_const.prodMk (continuous_gaussPath β))
  have h1 : Continuous fun σ : ℝ ↦ -(2 * σ) • ((1, z.2.2, 0) : Phase d) := by fun_prop
  exact ((hg.continuous_fderiv one_ne_zero).comp hk).clm_apply ((h1.comp continuous_fst).add
    (((continuous_speedMap β).comp continuous_fst).clm_apply continuous_snd))

/-- The derivative along the random path is integrable. -/
theorem integrable_pathDeriv (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (S : ℝ)
    (z : Phase d) : Integrable (pathDeriv β g z) (pathMeasure ι S) := by
  have h1 : Continuous fun σ : ℝ ↦ -(2 * σ) • ((1, z.2.2, 0) : Phase d) := by fun_prop
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport hg hgc
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 S) h1.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 S)
    (continuous_speedMap β).continuousOn
  have hp : Integrable (fun q : ℝ × GaussSpace ι ↦ C * (K + M * ‖q.2‖)) (pathMeasure ι S) :=
    (((integrable_const _).add ((IsGaussian.integrable_fun_id
      (μ := stdGaussian (GaussSpace ι))).norm.const_mul M)).const_mul C).comp_snd _
  refine hp.mono' (continuous_pathDeriv β hg z).aestronglyMeasurable ?_
  have hs : ∀ᵐ q ∂pathMeasure ι S, q.1 ∈ Icc 0 S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hs] with q hq
  exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (hC _) ((norm_add_le _ _).trans
    (add_le_add (hK _ hq) (ContinuousLinearMap.le_of_opNorm_le _ (hM _ hq) _)))

/-- Almost every time in the measure on the paths is between `0` and `S`. -/
theorem ae_mem_pathMeasure : ∀ᵐ q ∂pathMeasure ι S, q.1 ∈ Icc 0 S :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

/-- A continuous function with compact support on the random path is integrable. -/
theorem integrable_comp_kmul_gaussPath (hg : Continuous g) (hgc : HasCompactSupport g)
    (z : Phase d) (σ : ℝ) :
    Integrable (fun p ↦ g (kmul z (gaussPath β (σ, p)))) (stdGaussian (GaussSpace ι)) := by
  have hm : Continuous fun p ↦ gaussPath β (σ, p) :=
    (continuous_gaussPath β).comp (by fun_prop)
  simpa using integrable_rightAverage (k := 1) (K := 1) hm.aestronglyMeasurable
    aestronglyMeasurable_const (by simp) hg hgc z

/-- The function `∂ₜ g + v·∇ₓ g − 1/2 ∑ i, (∂_{β_i})² g` on the random path, with the derivatives of
`z ↦ g (z ∘ ζ)`. -/
def pathOp (g : Phase d → ℝ) (z : Phase d) (q : ℝ × GaussSpace ι) : ℝ :=
  fderiv ℝ g (kmul z (gaussPath β q)) (1, z.2.2, 0) - 1 / 2 *
    ∑ i, fderiv ℝ (fderiv ℝ g) (kmul z (gaussPath β q)) (0, -q.1 ^ 2 • β i, β i)
      (0, -q.1 ^ 2 • β i, β i)

/-- **Integration by parts on the random path**: the mean of the derivative along the path is
`−2σ` times the mean of the operator. -/
theorem integral_pathOp (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (z : Phase d) (σ : ℝ) :
    ∫ p, 2 * σ * pathOp β g z (σ, p) ∂stdGaussian (GaussSpace ι) =
      -∫ p, pathDeriv β g z (σ, p) ∂stdGaussian (GaussSpace ι) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hDc := hgc.fderiv (𝕜 := ℝ)
  have i1 : ∀ a, Integrable (fun p ↦ fderiv ℝ g (kmul z (gaussPath β (σ, p))) a)
      (stdGaussian (GaussSpace ι)) := fun a ↦ integrable_comp_kmul_gaussPath β
    (g := fun w ↦ fderiv ℝ g w a) (hD.continuous.clm_apply continuous_const)
    (hgc.fderiv_apply (𝕜 := ℝ) a) z σ
  have i2 : ∀ a b, Integrable (fun p ↦ fderiv ℝ (fderiv ℝ g) (kmul z (gaussPath β (σ, p))) a b)
      (stdGaussian (GaussSpace ι)) := fun a b ↦ integrable_comp_kmul_gaussPath β
    (g := fun w ↦ fderiv ℝ (fderiv ℝ g) w a b)
    (((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
    ((hDc.fderiv (𝕜 := ℝ)).mono fun w hw h ↦ hw (by simp [h])) z σ
  have h1 := integral_fderiv_affine_stdGaussian hg hgc (kmul z (-σ ^ 2, 0, 0)) (pathMap β σ)
    (speedMap β σ) (EuclideanSpace.basisFun _ ℝ)
  simp only [← kmul_gaussPath] at h1
  have h2 : ∀ p, ∑ j, fderiv ℝ (fderiv ℝ g) (kmul z (gaussPath β (σ, p)))
      (pathMap β σ (EuclideanSpace.basisFun _ ℝ j)) (speedMap β σ (EuclideanSpace.basisFun _ ℝ j)) =
      _ := fun p ↦ sum_pathMap_speedMap β
    (fun a b ↦ hg.contDiffAt.isSymmSndFDerivAt (by simp) a b) σ
  rw [← integral_finsetSum _ fun _ _ ↦ i2 _ _] at h1
  simp only [h2] at h1
  have i3 := integrable_fderiv_affine_stdGaussian hg1 hgc (kmul z (-σ ^ 2, 0, 0)) (pathMap β σ)
    (speedMap β σ)
  simp only [← kmul_gaussPath] at i3
  simp only [pathOp, pathDeriv, map_add, map_smul, smul_eq_mul]
  rw [integral_add ((i1 _).const_mul _) i3, h1, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (i1 _) ((integrable_finsetSum _ fun _ _ ↦ i2 _ _).const_mul _),
    integral_const_mul]
  ring

/-- The **solution operator** `u(z) = ∫_0^S 2σ E g(z ∘ ζ_σ) dσ`. -/
def gaussSol (S : ℝ) (g : Phase d → ℝ) : Phase d → ℝ :=
  rightAverage (pathMeasure ι S) (gaussPath β) (fun q ↦ 2 * q.1) g

/-- The random path is measurable. -/
theorem aestronglyMeasurable_gaussPath :
    AEStronglyMeasurable (gaussPath β) (pathMeasure ι S) :=
  (continuous_gaussPath β).aestronglyMeasurable

/-- The weight is measurable. -/
theorem aestronglyMeasurable_weight :
    AEStronglyMeasurable (fun q : ℝ × GaussSpace ι ↦ 2 * q.1) (pathMeasure ι S) :=
  (by fun_prop : Continuous _).aestronglyMeasurable

/-- The weight is bounded. -/
theorem ae_abs_weight_le : ∀ᵐ q ∂pathMeasure ι S, |2 * q.1| ≤ 2 * S := by
  filter_upwards [ae_mem_pathMeasure] with q hq
  rw [abs_of_nonneg (by linarith [hq.1])]
  linarith [hq.2]

/-- The times of the paths are bounded. -/
private theorem ae_abs_gaussPath_fst_le : ∀ᵐ q ∂pathMeasure ι S, |(gaussPath β q).1| ≤ S ^ 2 := by
  filter_upwards [ae_mem_pathMeasure] with q hq
  rw [gaussPath_fst, abs_neg, abs_sq]
  exact pow_le_pow_left₀ hq.1 hq.2 2

/-- The solution operator gives smooth functions. -/
theorem contDiff_gaussSol (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (gaussSol β S g) :=
  contDiff_rightAverage (aestronglyMeasurable_gaussPath β) aestronglyMeasurable_weight
    ae_abs_weight_le (ae_abs_gaussPath_fst_le β) hg hgc

/-- The operator `pathOp` in terms of the differentials of the right translations. -/
private theorem two_mul_pathOp_eq (z : Phase d) (q : ℝ × GaussSpace ι) :
    2 * q.1 * pathOp β g z q =
      (2 * q.1) • fderiv ℝ g (kmul z (gaussPath β q)) (1, z.2.2, 0) - 1 / 2 *
        ∑ i, (2 * q.1) • fderiv ℝ (fderiv ℝ g) (kmul z (gaussPath β q))
          (rightDiff (gaussPath β q) (0, 0, β i)) (rightDiff (gaussPath β q) (0, 0, β i)) := by
  simp only [pathOp, rightDiff_apply, gaussPath_fst, zero_add, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The operator applied to the solution operator is the integral of `pathOp`. -/
private theorem kolmogorovOp_gaussSol_eq
    (hβ : ∀ B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      (∀ a b, B a b = B b a) → ∑ i, B (β i) (β i) = 2 * hessianTrace A B)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (z : Phase d) :
    Integrable (fun q ↦ 2 * q.1 * pathOp β g z q) (pathMeasure ι S) ∧
      kolmogorovOp A (gaussSol β S g) z = ∫ q, 2 * q.1 * pathOp β g z q ∂pathMeasure ι S := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hζ := aestronglyMeasurable_gaussPath (S := S) β
  have hk := aestronglyMeasurable_weight (ι := ι) (S := S)
  have hK := ae_abs_weight_le (ι := ι) (S := S)
  have hT := ae_abs_gaussPath_fst_le (S := S) β
  have i1 := integrable_rightAverage hζ hk hK (g := fun w ↦ fderiv ℝ g w (1, z.2.2, 0))
    ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hgc.fderiv_apply (𝕜 := ℝ) _) z
  have i2 := (integrable_finsetSum Finset.univ fun i _ ↦ integrable_fderiv_fderiv_rightAverage hζ
    hk hK hT (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgc z (0, 0, β i) (0, 0, β i)).const_mul
      (1 / 2)
  have hu : ContDiff ℝ 2 (gaussSol β S g) :=
    (contDiff_gaussSol β hg hgc).of_le (WithTop.coe_le_coe.2 le_top)
  have h := hβ (vFDeriv (vFDeriv (gaussSol β S g)) z) fun a b ↦ by
    rw [vFDeriv_vFDeriv_apply hu.contDiffAt, vFDeriv_vFDeriv_apply hu.contDiffAt]
    exact hu.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  simp only [vFDeriv_vFDeriv_apply hu.contDiffAt] at h
  simp only [two_mul_pathOp_eq]
  refine ⟨i1.sub i2, ?_⟩
  have h0 : ∀ w, fderiv ℝ g w (0, 0, 0) = 0 := fun w ↦ map_zero _
  rw [integral_sub i1 i2, integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_fderiv_fderiv_rightAverage hζ hk hK hT (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgc z
      (0, 0, β i) (0, 0, β i), kolmogorovOp, flowDeriv_eq_fderiv (hu.differentiable two_ne_zero z)]
  simp only [← fderiv_fderiv_rightAverage_apply hζ hk hK hT hg hgc]
  rw [gaussSol] at h ⊢
  rw [fderiv_rightAverage_apply hζ hk hK hT hg1 hgc, h]
  simp [rightAverage, h0]

/-- **The solution operator solves the equation** up to the mean of `g` at the time `t − S²`. -/
theorem kolmogorovOp_gaussSol
    (hβ : ∀ B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      (∀ a b, B a b = B b a) → ∑ i, B (β i) (β i) = 2 * hessianTrace A B)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hS : 0 ≤ S) (z : Phase d) :
    kolmogorovOp A (gaussSol β S g) z =
      g z - ∫ p, g (kmul z (gaussPath β (S, p))) ∂stdGaussian (GaussSpace ι) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hi := integrable_pathDeriv β hg1 hgc S z
  obtain ⟨h2, h1⟩ := kolmogorovOp_gaussSol_eq (S := S) β hβ hg hgc z
  have h3 : ∀ p : GaussSpace ι, ∫ σ in Icc 0 S, pathDeriv β g z (σ, p) =
      g (kmul z (gaussPath β (S, p))) - g z := fun p ↦ by
    have h0 : kmul z (gaussPath β (0, p)) = z := by
      rw [kmul_gaussPath]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [kmul, pathMap, gaussMap]
    have hc : Continuous fun σ ↦ pathDeriv β g z (σ, p) :=
      (continuous_pathDeriv β hg1 z).comp (by fun_prop)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hasDerivAt_comp_gaussPath β
        (hg1.differentiable one_ne_zero) z σ p) (hc.intervalIntegrable _ _), h0]
  rw [h1, pathMeasure, integral_prod _ h2]
  simp only [integral_pathOp β (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgc]
  rw [integral_neg, ← integral_prod _ hi, integral_prod_symm _ hi]
  simp only [h3]
  rw [integral_sub (integrable_comp_kmul_gaussPath β hg1.continuous hgc z S)
    (integrable_const _), integral_const, probReal_univ, one_smul, neg_sub]

/-- The times of the points on the random path. -/
theorem kmul_gaussPath_fst (z : Phase d) (q : ℝ × GaussSpace ι) :
    (kmul z (gaussPath β q)).1 = z.1 - q.1 ^ 2 := by
  simp only [kmul, gaussPath_fst]
  ring

/-- **The bound of the solution operator**, which only uses the values at earlier times. -/
theorem abs_gaussSol_le (hS : 0 ≤ S) {M : ℝ} {z : Phase d} (hM : ∀ y, y.1 ≤ z.1 → |g y| ≤ M) :
    |gaussSol β S g z| ≤ S ^ 2 * M := by
  have hw : Integrable (fun q : ℝ × GaussSpace ι ↦ 2 * q.1 * M) (pathMeasure ι S) :=
    ((integrable_const (2 * S)).mono' aestronglyMeasurable_weight ae_abs_weight_le).mul_const M
  have h : ∫ q, 2 * q.1 * M ∂pathMeasure ι S = S ^ 2 * M := by
    rw [integral_mul_const, pathMeasure, integral_fun_fst (fun σ : ℝ ↦ 2 * σ), probReal_univ,
      one_smul, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hS, integral_id]
    ring
  rw [← h, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (G := ℝ) hw ?_
  filter_upwards [ae_mem_pathMeasure] with q hq
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two hq.1)]
  refine mul_le_mul_of_nonneg_left (hM _ ?_) (mul_nonneg zero_le_two hq.1)
  rw [kmul_gaussPath_fst]
  exact sub_le_self _ (sq_nonneg _)

/-- The solution operator solves the equation exactly before the time `t₀ + S²` if `g` vanishes
before the time `t₀`. -/
theorem kolmogorovOp_gaussSol_of_eq_zero
    (hβ : ∀ B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      (∀ a b, B a b = B b a) → ∑ i, B (β i) (β i) = 2 * hessianTrace A B)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hS : 0 ≤ S) {t₀ : ℝ}
    (h0 : ∀ z, z.1 < t₀ → g z = 0) {z : Phase d} (hz : z.1 < t₀ + S ^ 2) :
    kolmogorovOp A (gaussSol β S g) z = g z := by
  rw [kolmogorovOp_gaussSol _ hβ hg hgc hS, sub_eq_self]
  refine integral_eq_zero_of_ae (.of_forall fun p ↦ h0 _ ?_)
  rw [kmul_gaussPath_fst]
  exact sub_lt_iff_lt_add.2 hz

/-- The directions `√(2 mᵢ) bᵢ` of the random path for a matrix with the eigenvalues `mᵢ` of its
symmetric part. -/
theorem sum_apply_sqrt_eq_hessianTrace {b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))}
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) [DecidableEq ι]
    (hb : ∀ i j, inner ℝ (A (b j)) (b i) + inner ℝ (A (b i)) (b j) = if i = j then 2 * m i else 0)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hB : ∀ a b, B a b = B b a) :
    ∑ i, B (√(2 * m i) • b i) (√(2 * m i) • b i) = 2 * hessianTrace A B := by
  rw [hessianTrace_eq_sum_of_diagonal b hb hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
  rw [Real.mul_self_sqrt (by linarith [hm i])]

/-- **Solvability of the Kolmogorov equation**: if `g` is smooth with compact support and vanishes
before the time `t₀`, then there is a smooth function `u` with `L u = g` before the time
`t₀ + S²`, which is bounded by `S²` times the bound of `g` at earlier times. -/
theorem exists_kolmogorovOp_eq {lam Lam : ℝ} (hlam : 0 ≤ lam)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) (hup : ‖A‖ ≤ Lam) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hS : 0 ≤ S) {t₀ : ℝ} (h0 : ∀ z, z.1 < t₀ → g z = 0) :
    ∃ u : Phase d → ℝ, ContDiff ℝ ∞ u ∧
      (∀ z, z.1 < t₀ + S ^ 2 → kolmogorovOp A u z = g z) ∧
      ∀ z M, (∀ y, y.1 ≤ z.1 → |g y| ≤ M) → |u z| ≤ S ^ 2 * M := by
  obtain ⟨b, m, hm, hb⟩ := exists_diagonal_basis hlow hup
  exact ⟨_, contDiff_gaussSol _ hg hgc, fun z ↦ kolmogorovOp_gaussSol_of_eq_zero _
    (sum_apply_sqrt_eq_hessianTrace (fun i ↦ hlam.trans (hm i).1) hb) hg hgc hS h0,
    fun z M ↦ abs_gaussSol_le _ hS⟩

end EllipticRegularity.Kinetic

import PDEResLib.EllipticRegularity.Kinetic.Schauder.SolutionOperator

/-!
# The Kolmogorov equation with a source in divergence form

The solution operator of the Kolmogorov equation is an average over random paths with Gaussian
noise. A derivative of the source in the velocity is removed by integration by parts with respect to
the noise, which costs an integrable weight. Hence `L u = ∇ᵥ·G + g` has a solution whose norm in
`L²` is bounded by the norms of `G` and `g`, without derivatives of `G`.

## Main results

* `gaussSol_fderiv`: integration by parts on the random path.
* `eLpNorm_gaussSol_le`, `eLpNorm_gaussSol_fderiv_le`: the bounds in `L²`.
* `vDiv_eq_sum_inner`: the divergence in the velocity in an orthonormal basis.
* `exists_kolmogorovOp_eq_vDiv`: solvability with a source in divergence form.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Filter ProbabilityTheory PDEResLib EllipticRegularity.Parabolic
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

section Path

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → EuclideanSpace ℝ (Fin d)) {S : ℝ}
  {g : Phase d → ℝ}

/-- The Gaussian variable `P_i + √3 Q_i`, which moves the random path in the direction `β_i` of the
velocity only. -/
def velocityNoise (i : ι) : GaussSpace ι :=
  EuclideanSpace.single (.inl i) 1 + √3 • EuclideanSpace.single (.inr i) 1

/-- The random displacement in the direction `P_i + √3 Q_i`. -/
theorem pathMap_velocityNoise (σ : ℝ) (i : ι) :
    pathMap β σ (velocityNoise i) = σ • (0, 0, β i) := by
  have h : √3 * (σ ^ 3 * (√3 / 6)) = σ ^ 3 / 2 := by
    linear_combination (σ ^ 3 / 6) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [velocityNoise, map_add, map_smul, pathMap, (gaussMap_single β _ _ _ i).1,
    (gaussMap_single β _ _ _ i).2]
  simp [smul_smul, h]

/-- **Integration by parts on the random path**: the solution operator applied to a derivative in
the velocity is an average without derivatives. -/
theorem gaussSol_fderiv (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i : ι) :
    gaussSol β S (fun z ↦ fderiv ℝ g z (0, 0, β i)) =
      rightAverage (pathMeasure ι S) (gaussPath β) (fun q ↦ 2 * ⟪q.2, velocityNoise i⟫) g := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  ext z
  have i1 := integrable_rightAverage (aestronglyMeasurable_gaussPath (S := S) β)
    (aestronglyMeasurable_weight (ι := ι)) ae_abs_weight_le
    ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hgc.fderiv_apply (𝕜 := ℝ) (0, 0, β i)) z
  have i2 : Integrable (fun q : ℝ × GaussSpace ι ↦ 2 * ⟪q.2, velocityNoise i⟫ *
      g (kmul z (gaussPath β q))) (pathMeasure ι S) := by
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg1.continuous
    refine ((((IsGaussian.integrable_fun_id (μ := stdGaussian (GaussSpace ι))).inner_const (𝕜 := ℝ)
      (velocityNoise i)).const_mul 2).comp_snd _).mul_bdd (c := C) ?_ (.of_forall fun q ↦ hC _)
    exact (hg1.continuous.comp (contDiff_kmul.continuous.comp
      (continuous_const.prodMk (continuous_gaussPath β)))).aestronglyMeasurable
  rw [gaussSol, rightAverage, rightAverage]
  simp only [smul_eq_mul] at i1 ⊢
  rw [pathMeasure, integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  have h := integral_inner_mul_comp_affine hg1 hgc (kmul z (-σ ^ 2, 0, 0)) (pathMap β σ)
    (velocityNoise i)
  simp only [← kmul_gaussPath, pathMap_velocityNoise, map_smul, smul_eq_mul] at h
  simp only [mul_assoc, integral_const_mul] at h ⊢
  rw [h]

omit [DecidableEq ι] in
/-- The `L²` bound of the solution operator. -/
theorem eLpNorm_gaussSol_le (hg : Continuous g) :
    eLpNorm (gaussSol β S g) 2 volume ≤
      (∫⁻ q, ‖2 * q.1‖ₑ ∂pathMeasure ι S) * eLpNorm g 2 volume :=
  eLpNorm_rightAverage_le (aestronglyMeasurable_gaussPath β) aestronglyMeasurable_weight hg
    one_le_two

/-- The `L²` bound of the solution operator applied to a derivative in the velocity. -/
theorem eLpNorm_gaussSol_fderiv_le (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i : ι) :
    eLpNorm (gaussSol β S fun z ↦ fderiv ℝ g z (0, 0, β i)) 2 volume ≤
      (∫⁻ q, ‖2 * ⟪q.2, velocityNoise i⟫‖ₑ ∂pathMeasure ι S) * eLpNorm g 2 volume := by
  rw [gaussSol_fderiv β hg hgc i]
  exact eLpNorm_rightAverage_le (aestronglyMeasurable_gaussPath β)
    (by fun_prop : Continuous _).aestronglyMeasurable hg.continuous one_le_two

end Path

/-- The divergence in the velocity in an orthonormal basis. -/
theorem vDiv_eq_sum_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) (G : Phase d → EuclideanSpace ℝ (Fin d))
    (z : Phase d) : vDiv G z = ∑ i, ⟪b i, fderiv ℝ G z (0, 0, b i)⟫ := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (fderiv ℝ G z).toLinearMap ∘ₗ LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inr ℝ _ _
  refine Eq.trans ?_ ((T.trace_eq_sum_inner (EuclideanSpace.basisFun _ ℝ)).symm.trans
    (T.trace_eq_sum_inner b))
  simp [vDiv, T, EuclideanSpace.inner_single_left]

/-- The divergence in the velocity in an orthonormal basis, with the vectors `s_i b_i` and
`s_i⁻¹ b_i`. -/
theorem vDiv_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) {G : Phase d → EuclideanSpace ℝ (Fin d)}
    (hG : Differentiable ℝ G) (z : Phase d) :
    vDiv G z = ∑ i, fderiv ℝ (fun z ↦ ⟪(s i)⁻¹ • b i, G z⟫) z (0, 0, s i • b i) := by
  refine (vDiv_eq_sum_inner b G z).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h2 : ((0, 0, s i • b i) : Phase d) = s i • (0, 0, b i) := by simp
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hG z), h2, map_smul, real_inner_smul_left,
    real_inner_smul_right, inv_mul_cancel_left₀ (hs i)]
  simp

section Path

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → EuclideanSpace ℝ (Fin d)) {S : ℝ}

/-- The `L²` bound of the solution operator for a sum of derivatives in the velocity. -/
theorem eLpNorm_gaussSol_sum_fderiv_add_le {h : ι → Phase d → ℝ} {g : Phase d → ℝ}
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hhc : ∀ i, HasCompactSupport (h i)) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) {M : ENNReal} (hM : ∀ i, eLpNorm (h i) 2 volume ≤ M) :
    eLpNorm (gaussSol β S fun z ↦ ∑ i, fderiv ℝ (h i) z (0, 0, β i) + g z) 2 volume ≤
      (∑ i, ∫⁻ q, ‖2 * ⟪q.2, velocityNoise i⟫‖ₑ ∂pathMeasure ι S) * M +
        (∫⁻ q, ‖2 * q.1‖ₑ ∂pathMeasure ι S) * eLpNorm g 2 volume := by
  have hc (i) : ContDiff ℝ ∞ fun z ↦ fderiv ℝ (h i) z (0, 0, β i) :=
    ((hh i).fderiv_right (by simp)).clm_apply contDiff_const
  have hcc (i) : HasCompactSupport fun z ↦ fderiv ℝ (h i) z (0, 0, β i) :=
    (hhc i).fderiv_apply (𝕜 := ℝ) _
  have hi {g : Phase d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (z : Phase d) :=
    integrable_rightAverage (aestronglyMeasurable_gaussPath (S := S) β)
      (aestronglyMeasurable_weight (ι := ι)) ae_abs_weight_le hg.continuous hgc z
  have e : (gaussSol β S fun z ↦ ∑ i, fderiv ℝ (h i) z (0, 0, β i) + g z) =
      ∑ i, gaussSol β S (fun z ↦ fderiv ℝ (h i) z (0, 0, β i)) + gaussSol β S g := by
    ext z
    simp only [gaussSol, rightAverage, Pi.add_apply, Finset.sum_apply, smul_add, Finset.smul_sum]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hi (hc i) (hcc i) z) (hi hg hgc z),
      integral_finsetSum _ fun i _ ↦ hi (hc i) (hcc i) z]
  rw [e, Finset.sum_mul]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (eLpNorm_gaussSol_le β hg.continuous))
  exact (eLpNorm_gaussSol_fderiv_le β (hh i) (hhc i) i).trans (by gcongr; exact hM i)

end Path

/-- **Solvability with a source in divergence form**: if `G` and `g` are smooth with compact support
and vanish before the time `−1`, then there is a smooth function `u` with `L u = ∇ᵥ·G + g` before
the time `1`, whose norm in `L²` is bounded by the norms of `G` and `g`. -/
theorem exists_kolmogorovOp_eq_vDiv (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (G : Phase d → EuclideanSpace ℝ (Fin d)) (g : Phase d → ℝ), ContDiff ℝ ∞ G →
      HasCompactSupport G → ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ z, z.1 < -1 → G z = 0) → (∀ z, z.1 < -1 → g z = 0) →
      ∃ u : Phase d → ℝ, ContDiff ℝ ∞ u ∧
        (∀ z, z.1 < 1 → kolmogorovOp A u z = vDiv G z + g z) ∧
        eLpNorm u 2 volume ≤ C * (eLpNorm G 2 volume + eLpNorm g 2 volume) := by
  let ι := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  set K : ENNReal := ∫⁻ q, ‖2 * q.1‖ₑ ∂pathMeasure ι 2 with hK
  set K' : ENNReal := ∑ i : ι, ∫⁻ q, ‖2 * ⟪q.2, velocityNoise i⟫‖ₑ ∂pathMeasure ι 2 with hK'
  have hKt : K ≠ ⊤ := (((integrable_const (2 * 2 : ℝ)).mono' aestronglyMeasurable_weight
    ae_abs_weight_le).2).ne
  have hKt' : K' ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ ↦ ((((IsGaussian.integrable_fun_id
    (μ := stdGaussian (GaussSpace ι))).inner_const (𝕜 := ℝ) (velocityNoise i)).const_mul
      2).comp_snd _).2.ne
  refine ⟨K + K' * ENNReal.ofReal (√(2 * lam))⁻¹, by finiteness,
    fun A hlow hup G g hG hGc hg hgc hG0 hg0 ↦ ?_⟩
  obtain ⟨b, m, hm, hb⟩ := exists_diagonal_basis hlow hup
  have hm0 (i) : 0 < √(2 * m i) := Real.sqrt_pos.2 (by linarith [(hm i).1])
  have hh (i) : ContDiff ℝ ∞ fun z ↦ ⟪(√(2 * m i))⁻¹ • b i, G z⟫ := contDiff_const.inner ℝ hG
  have hhc (i) : HasCompactSupport fun z ↦ ⟪(√(2 * m i))⁻¹ • b i, G z⟫ :=
    hGc.comp_left (g := fun v ↦ ⟪(√(2 * m i))⁻¹ • b i, v⟫) (inner_zero_right _)
  have hn (i) : eLpNorm (fun z ↦ ⟪(√(2 * m i))⁻¹ • b i, G z⟫) 2 volume ≤
      ENNReal.ofReal (√(2 * lam))⁻¹ * eLpNorm G 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hh i).continuous.aestronglyMeasurable
      (.of_forall fun z ↦ (norm_inner_le_norm _ _).trans ?_) _
    rw [norm_smul, b.norm_eq_one, mul_one, norm_inv, Real.norm_of_nonneg (hm0 i).le]
    gcongr
    exact (hm i).1
  have e : (fun z ↦ vDiv G z + g z) = fun z ↦ ∑ i, fderiv ℝ
      (fun z ↦ ⟪(√(2 * m i))⁻¹ • b i, G z⟫) z (0, 0, √(2 * m i) • b i) + g z :=
    funext fun z ↦ by rw [vDiv_eq_sum b (fun i ↦ (hm0 i).ne') (hG.differentiable (by simp))]
  have h0 {z : Phase d} (h : G =ᶠ[𝓝 z] 0) : vDiv G z = 0 := by simp [vDiv, h.fderiv_eq]
  have hv : HasCompactSupport (vDiv G) := .intro hGc.isCompact fun z hz ↦
    h0 (notMem_tsupport_iff_eventuallyEq.1 hz)
  have hv0 (z : Phase d) (hz : z.1 < -1) : vDiv G z = 0 :=
    h0 (eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hz) hG0)
  have hs := (contDiff_vDiv hG).add hg
  refine ⟨gaussSol (fun i ↦ √(2 * m i) • b i) 2 fun z ↦ vDiv G z + g z,
    contDiff_gaussSol _ hs (hv.add hgc), fun z hz ↦ kolmogorovOp_gaussSol_of_eq_zero _
      (sum_apply_sqrt_eq_hessianTrace (fun i ↦ hlam.le.trans (hm i).1) hb) hs (hv.add hgc)
        zero_le_two (t₀ := -1) (fun z hz ↦ by rw [hv0 z hz, hg0 z hz, add_zero])
          (hz.trans (by norm_num)), ?_⟩
  rw [e]
  refine (eLpNorm_gaussSol_sum_fderiv_add_le _ hh hhc hg hgc hn).trans ?_
  rw [← mul_assoc, mul_add]
  exact add_le_add (by gcongr; exact le_add_self) (by gcongr; exact le_self_add) |>.trans_eq rfl

end EllipticRegularity.Kinetic

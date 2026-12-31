import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Plane
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Gradient interpolation in `L²`

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ` and `Ω ⊆ E` open (no boundedness or regularity). For `u ∈ W^{2,2}(Ω) ∩ W₀^{1,2}(Ω)`,
integration by parts gives `∫_Ω |Du|² = -∫_Ω u Δu`, hence

  `∫_Ω |Du|² ≤ ‖u‖_{L²(Ω)} ‖Δu‖_{L²(Ω)} ≤ n ‖u‖_{L²(Ω)} ‖D²u‖_{L²(Ω)}`,

and on `H²₀(Ω) = W₀^{2,2}(Ω)` the Laplacian–Hessian identity gives the constant `1` with the
Frobenius norm of `D²u`. Here `Δu = ∑ᵢ D²u(bᵢ, bᵢ)` for an orthonormal basis `b` of `E`.

## Main results

* `PDEResLib.MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg`: integration by parts on
  `W₀^{1,p}(Ω)` against a vector field `F ∈ L^q(Ω; E)` with weak divergence `g ∈ L^q(Ω)`:
  `∫_Ω Du(F) = -∫_Ω u g` (`1/p + 1/q = 1`, any open `Ω`).
* `PDEResLib.MemWkp.setIntegral_fderiv_apply_gradient_eq_neg`: the weak divergence of the weak
  gradient of `u ∈ W^{2,p}(Ω)` is `Δu`.
* `PDEResLib.MemWkp.setIntegral_norm_weakFDeriv_sq_eq_neg`: `∫_Ω |Du|² = -∫_Ω u Δu` on
  `W^{2,2}(Ω) ∩ W₀^{1,2}(Ω)`.
* `PDEResLib.MemWkp.setIntegral_norm_weakFDeriv_sq_le`,
  `PDEResLib.MemWkp.setIntegral_norm_weakFDeriv_sq_le_finrank_mul`: the interpolation inequality
  with `‖Δu‖_{L²}`, resp. `n ‖D²u‖_{L²}` (operator norm).
* `PDEResLib.MemWkpZero.setIntegral_norm_weakFDeriv_sq_le`: on `H²₀(Ω)`, with constant `1` and the
  Frobenius norm of `D²u`.
* `PDEResLib.integral_norm_fderiv_sq_le`: the classical form for `φ ∈ C³_c(E)`.
* Helpers: `PDEResLib.abs_sum_apply_le` (`|∑ᵢ A(bᵢ, bᵢ)| ≤ n ‖A‖`),
  `PDEResLib.neg_integral_mul_le_sqrt_mul_sqrt` (Cauchy–Schwarz).

## Implementation notes

The zero-boundary integration by parts needs only the density of test functions in `W₀^{1,p}(Ω)`
(the definition of `MemWkpZero`) and Hölder's inequality; no boundary regularity is used. The weak
gradient is the Riesz representative `(toDual ℝ E).symm (Du x)`; its weak divergence is computed
from the weak derivatives `∂_{bᵢ}(Du(bᵢ)) = D²u(bᵢ, bᵢ)`.
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace Distributions
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Laplacian
open L2Convergence (toReal_eLpNorm_two_eq_sqrt_integral_norm_sq)

noncomputable section

namespace PDEResLib

/-! ### Integration by parts on `W₀^{1,p}(Ω)` against a vector field with weak divergence -/

section ZeroBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [μ.IsAddHaarMeasure] in
/-- **Integration by parts on `W₀^{1,p}(Ω)`**, any open `Ω` (no boundary regularity): if
`u ∈ W₀^{1,p}(Ω)` and the vector field `F ∈ L^q(Ω; E)`, `1/p + 1/q = 1`, has weak divergence
`g ∈ L^q(Ω)` in the sense `∫_Ω Dφ(F) = -∫_Ω φ g` for every test function `φ`, then
`∫_Ω Du(F) = -∫_Ω u g`. -/
theorem MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg [IsFiniteMeasureOnCompacts μ]
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    {u : E → ℝ} (hu : MemWkpZero μ Ω p 1 u) {F : E → E} (hF : MemLp F q (μ.restrict Ω))
    {g : E → ℝ} (hg : MemLp g q (μ.restrict Ω))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (F x) ∂μ = -∫ x in Ω, φ x * g x ∂μ) :
    ∫ x in Ω, weakFDeriv μ Ω u x (F x) ∂μ = -∫ x in Ω, u x * g x ∂μ := by
  obtain ⟨hW, φ, hφ⟩ := hu
  have hu0 : MemLp u p (μ.restrict Ω) := hW.memLp
  have hDu : MemLp (weakFDeriv μ Ω u) p (μ.restrict Ω) := hW.memLp_weakFDeriv le_rfl
  have hφ0 : ∀ n, MemLp (φ n) p (μ.restrict Ω) := fun n ↦
    ((φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport).restrict _
  have hφ1 : ∀ n, MemLp (fderiv ℝ (φ n)) p (μ.restrict Ω) := fun n ↦
    (((φ n).contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((φ n).hasCompactSupport.fderiv ℝ)).restrict _
  have ht0 : Tendsto (fun n ↦ eLpNorm (⇑(φ n) - u) p (μ.restrict Ω)) atTop (𝓝 0) := by
    refine (hφ 0 (Nat.zero_le _)).congr fun n ↦
      eLpNorm_congr_norm_ae
        ((aestronglyMeasurable_iteratedFDeriv_testFunction (φ n) 0 _).sub
          (hW.memLp_weakIteratedFDeriv (Nat.zero_le 1)).aestronglyMeasurable)
        ((hφ0 n).aestronglyMeasurable.sub hu0.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
    have : iteratedFDeriv ℝ 0 (φ n) x - weakIteratedFDeriv μ Ω 0 u x =
        (continuousMultilinearCurryFin0 ℝ E ℝ).symm (φ n x - u x) := by
      rw [weakIteratedFDeriv_zero_apply, map_sub]
      congr 1
    rw [Pi.sub_apply, this, LinearIsometryEquiv.norm_map, Pi.sub_apply]
  have ht1 : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (φ n) - weakFDeriv μ Ω u) p (μ.restrict Ω))
      atTop (𝓝 0) := by
    refine (hφ 1 le_rfl).congr fun n ↦
      eLpNorm_congr_norm_ae
        ((aestronglyMeasurable_iteratedFDeriv_testFunction (φ n) 1 _).sub
          (hW.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable)
        ((hφ1 n).aestronglyMeasurable.sub hDu.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
    have : iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ Ω 1 u x =
        (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ (φ n) x - weakFDeriv μ Ω u x) := by
      rw [weakIteratedFDeriv_one_eq, map_sub]
      congr 1
      ext m; simp [iteratedFDeriv_one_apply]
    rw [Pi.sub_apply, this, LinearIsometryEquiv.norm_map, Pi.sub_apply]
  set B₁ : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  set B₂ := ContinuousLinearMap.mul ℝ ℝ
  have h1 := tendsto_integral_bilin_of_tendsto_eLpNorm (p := p) (q := q) B₁ hφ1 hDu
    (fun _ ↦ hF) hF ht1 (by simp)
  have h2 := tendsto_integral_bilin_of_tendsto_eLpNorm (p := p) (q := q) B₂ hφ0 hu0
    (fun _ ↦ hg) hg ht0 (by simp)
  simp only [B₁, B₂, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.mul_apply'] at h1 h2
  exact tendsto_nhds_unique h1 (h2.neg.congr fun n ↦ (hdiv (φ n)).symm)

end ZeroBoundary

/-! ### The `L²` interpolation inequality -/

section L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The trace of a bilinear form in an orthonormal basis is bounded by `n` times its norm:
`|∑ᵢ A(bᵢ, bᵢ)| ≤ card ι ‖A‖`. -/
theorem abs_sum_apply_le (b : OrthonormalBasis ι ℝ E) (A : E [×2]→L[ℝ] ℝ) :
    |∑ i, A ![b i, b i]| ≤ Fintype.card ι * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |A ![b i, b i]| ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [← Real.norm_eq_abs]
        refine (A.le_opNorm _).trans (le_of_eq ?_)
        simp [Fin.prod_univ_two, b.orthonormal.1 i]
    _ = Fintype.card ι * ‖A‖ := by simp [Finset.card_univ]

omit [μ.IsAddHaarMeasure] in
/-- The weak divergence of the weak gradient is the weak Laplacian: for `u ∈ W^{2,p}(Ω)`, the
field `∇u` (the Riesz representative of `Du`) satisfies
`∫_Ω Dφ(∇u) = -∫_Ω φ ∑ᵢ D²u(bᵢ, bᵢ)` for every test function `φ`. -/
theorem MemWkp.setIntegral_fderiv_apply_gradient_eq_neg {p : ℝ≥0∞} {u : E → ℝ}
    (hu : MemWkp μ Ω p 2 u) (b : OrthonormalBasis ι ℝ E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, fderiv ℝ φ x ((InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)) ∂μ =
      -∫ x in Ω, φ x * ∑ i, weakIteratedFDeriv μ Ω 2 u x ![b i, b i] ∂μ := by
  have hD := hu.hasWeakFTaylorSeriesUpTo
  have hline : ∀ i, HasWeakLineDeriv μ Ω (fun x ↦ weakFDeriv μ Ω u x (b i)) (b i)
      (fun x ↦ weakIteratedFDeriv μ Ω 2 u x ![b i, b i]) := fun i ↦ by
    have h := hD.hasWeakLineDeriv_apply (j := 1) (by norm_num) (b i) ![b i]
    have e : (fun x ↦ weakFDeriv μ Ω u x (b i)) =
        fun x ↦ weakIteratedFDeriv μ Ω 1 u x ![b i] := by
      funext x
      rw [weakFDeriv_apply]
      congr 1
      ext k; fin_cases k; rfl
    rw [e]
    exact h
  have hpt : ∀ x, fderiv ℝ φ x ((InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)) =
      ∑ i, fderiv ℝ φ x (b i) • weakFDeriv μ Ω u x (b i) := fun x ↦ by
    conv_lhs => rw [← b.sum_repr' ((InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x))]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, mul_comm]
  have hint : ∀ i, Integrable (fun x ↦ φ x * weakIteratedFDeriv μ Ω 2 u x ![b i, b i])
      (μ.restrict Ω) := fun i ↦ by
    have := (integrable_testFunction_smul φ (hline i).2.1).integrableOn (s := Ω)
    simp only [smul_eq_mul] at this
    exact this
  simp_rw [hpt, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦
      (integrable_fderiv_testFunction_smul φ (b i) (hline i).1).integrableOn,
    integral_finsetSum _ fun i _ ↦ hint i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [smul_eq_mul] using (hline i).2.2 φ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- **Cauchy–Schwarz in `L²`**: `-∫ f g ≤ (∫ f²)^{1/2} (∫ g²)^{1/2}` for real `f, g ∈ L²`. -/
theorem neg_integral_mul_le_sqrt_mul_sqrt {ν : Measure E} {f g : E → ℝ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) :
    -∫ x, f x * g x ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  have h := (integrable_bilin_of_memLp (p := 2) (q := 2) (ContinuousLinearMap.mul ℝ ℝ) hf hg).2
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul, one_mul,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hg, Real.norm_eq_abs, sq_abs] at h
  exact (neg_le_abs _).trans h

omit [μ.IsAddHaarMeasure] in
/-- **The identity `∫_Ω |Du|² = -∫_Ω u Δu`** on `W^{2,2}(Ω) ∩ W₀^{1,2}(Ω)`, any open `Ω`, with
`Δu = ∑ᵢ D²u(bᵢ, bᵢ)` for an orthonormal basis `b`. -/
theorem MemWkp.setIntegral_norm_weakFDeriv_sq_eq_neg [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : MemWkp μ Ω 2 2 u)
    (hu0 : MemWkpZero μ Ω 2 1 u) (b : OrthonormalBasis ι ℝ E) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ 2 ∂μ =
      -∫ x in Ω, u x * ∑ i, weakIteratedFDeriv μ Ω 2 u x ![b i, b i] ∂μ := by
  set G : E → E := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)
  have hDu : MemLp (weakFDeriv μ Ω u) 2 (μ.restrict Ω) := hu.memLp_weakFDeriv (by norm_num)
  have hG : MemLp G 2 (μ.restrict Ω) :=
    hDu.of_le ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hDu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [G])
  have hD2 : MemLp (weakIteratedFDeriv μ Ω 2 u) 2 (μ.restrict Ω) :=
    hu.memLp_weakIteratedFDeriv le_rfl
  have hΔ : MemLp (fun x ↦ ∑ i, weakIteratedFDeriv μ Ω 2 u x ![b i, b i]) 2 (μ.restrict Ω) :=
    memLp_finsetSum _ fun i _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).comp_memLp' hD2
  have key := hu0.setIntegral_weakFDeriv_apply_eq_neg (p := 2) (q := 2) hG hΔ
    (fun φ ↦ hu.setIntegral_fderiv_apply_gradient_eq_neg b φ)
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [G]
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map]

/-- **Gradient interpolation in `L²`** on `W^{2,2}(Ω) ∩ W₀^{1,2}(Ω)`, any open `Ω`:
`∫_Ω |Du|² ≤ ‖u‖_{L²(Ω)} ‖Δu‖_{L²(Ω)}`, `Δu = ∑ᵢ D²u(bᵢ, bᵢ)` for an orthonormal basis `b`. -/
theorem MemWkp.setIntegral_norm_weakFDeriv_sq_le {u : E → ℝ} (hu : MemWkp μ Ω 2 2 u)
    (hu0 : MemWkpZero μ Ω 2 1 u) (b : OrthonormalBasis ι ℝ E) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ 2 ∂μ ≤ √(∫ x in Ω, u x ^ 2 ∂μ) *
      √(∫ x in Ω, (∑ i, weakIteratedFDeriv μ Ω 2 u x ![b i, b i]) ^ 2 ∂μ) := by
  have hD2 : MemLp (weakIteratedFDeriv μ Ω 2 u) 2 (μ.restrict Ω) :=
    hu.memLp_weakIteratedFDeriv le_rfl
  have hΔ : MemLp (fun x ↦ ∑ i, weakIteratedFDeriv μ Ω 2 u x ![b i, b i]) 2 (μ.restrict Ω) :=
    memLp_finsetSum _ fun i _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).comp_memLp' hD2
  rw [hu.setIntegral_norm_weakFDeriv_sq_eq_neg hu0 b]
  exact neg_integral_mul_le_sqrt_mul_sqrt hu.memLp hΔ

/-- **Gradient interpolation in `L²`** on `W^{2,2}(Ω) ∩ W₀^{1,2}(Ω)`, operator-norm form:
`∫_Ω |Du|² ≤ n ‖u‖_{L²(Ω)} ‖D²u‖_{L²(Ω)}`, `n = dim E`, with `D²u` measured pointwise in the
operator norm (which is at most the Frobenius norm). -/
theorem MemWkp.setIntegral_norm_weakFDeriv_sq_le_finrank_mul {u : E → ℝ}
    (hu : MemWkp μ Ω 2 2 u) (hu0 : MemWkpZero μ Ω 2 1 u) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ 2 ∂μ ≤ finrank ℝ E * √(∫ x in Ω, u x ^ 2 ∂μ) *
      √(∫ x in Ω, ‖weakIteratedFDeriv μ Ω 2 u x‖ ^ 2 ∂μ) := by
  set b := stdOrthonormalBasis ℝ E
  have hD2 : MemLp (weakIteratedFDeriv μ Ω 2 u) 2 (μ.restrict Ω) :=
    hu.memLp_weakIteratedFDeriv le_rfl
  have hint : Integrable (fun x ↦ ‖weakIteratedFDeriv μ Ω 2 u x‖ ^ 2) (μ.restrict Ω) :=
    hD2.integrable_norm_pow two_ne_zero
  refine (hu.setIntegral_norm_weakFDeriv_sq_le hu0 b).trans ?_
  rw [mul_assoc, mul_comm (finrank ℝ E : ℝ), mul_assoc]
  gcongr
  calc √(∫ x in Ω, (∑ i, weakIteratedFDeriv μ Ω 2 u x ![b i, b i]) ^ 2 ∂μ)
      ≤ √(∫ x in Ω, (finrank ℝ E : ℝ) ^ 2 * ‖weakIteratedFDeriv μ Ω 2 u x‖ ^ 2 ∂μ) := by
        refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (Eventually.of_forall fun x ↦
          sq_nonneg _) (hint.const_mul _) (Eventually.of_forall fun x ↦ ?_))
        have h := abs_sum_apply_le b (weakIteratedFDeriv μ Ω 2 u x)
        rw [Fintype.card_fin] at h
        dsimp only
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = √(∫ x in Ω, ‖weakIteratedFDeriv μ Ω 2 u x‖ ^ 2 ∂μ) * finrank ℝ E := by
        rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          mul_comm]

/-- **Gradient interpolation on `H²₀(Ω) = W₀^{2,2}(Ω)`**, any open `Ω`, with constant `1`:
`∫_Ω |Du|² ≤ ‖u‖_{L²(Ω)} ‖D²u‖_{L²(Ω)}`, with `D²u` measured pointwise in the Frobenius norm,
`‖D²u x‖²_F = frobeniusInner 2 (D²u x) (D²u x)` (by the Laplacian–Hessian identity). -/
theorem MemWkpZero.setIntegral_norm_weakFDeriv_sq_le {u : E → ℝ} (hu : MemWkpZero μ Ω 2 2 u) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ 2 ∂μ ≤ √(∫ x in Ω, u x ^ 2 ∂μ) *
      √(∫ x in Ω, frobeniusInner 2 (weakIteratedFDeriv μ Ω 2 u x)
        (weakIteratedFDeriv μ Ω 2 u x) ∂μ) := by
  rw [← hu.setIntegral_sum_sq_eq_frobeniusInner (stdOrthonormalBasis ℝ E)]
  exact hu.memWkp.setIntegral_norm_weakFDeriv_sq_le (hu.of_le (by norm_num)) _

/-- **Gradient interpolation in `L²` for `C³_c` functions**:
`∫ |Dφ|² ≤ ‖φ‖_{L²} ‖D²φ‖_{L²}`, with `D²φ` measured pointwise in the Frobenius norm. -/
theorem integral_norm_fderiv_sq_le {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ ≤ √(∫ x, φ x ^ 2 ∂μ) *
      √(∫ x, frobeniusInner 2 (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ x) ∂μ) := by
  set b := stdOrthonormalBasis ℝ E
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set ψ : E → E → ℝ := fun v y ↦ fderiv ℝ φ y v
  have hψ : ∀ v, ContDiff ℝ 1 (ψ v) := fun v ↦
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hψc : ∀ v, HasCompactSupport (ψ v) := fun v ↦ hφc.fderiv_apply ℝ v
  set D2 := fderiv ℝ (fderiv ℝ φ)
  have hΔ : ∀ x, Δ φ x = ∑ i, D2 x (b i) (b i) := fun x ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
    simp [iteratedFDeriv_two_apply, D2]
  have hΔc : Continuous (Δ φ) := by
    rw [funext hΔ]
    exact continuous_finsetSum _ fun i _ ↦
      (((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const
  have hΔs : HasCompactSupport (Δ φ) := by
    refine ((hφc.fderiv ℝ).fderiv ℝ).mono fun x hx h ↦ hx ?_
    rw [hΔ x]
    simp [D2, h]
  -- `∫ |Dφ|² = -∫ φ Δφ`
  have hid : ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ = -∫ x, φ x * Δ φ x ∂μ := by
    have hint1 : ∀ i, Integrable (fun x ↦ ψ (b i) x * ψ (b i) x) μ := fun i ↦
      ((hψ _).continuous.mul (hψ _).continuous).integrable_of_hasCompactSupport (hψc _).mul_left
    have hint2 : ∀ i, Integrable (fun x ↦ φ x * D2 x (b i) (b i)) μ := fun i ↦
      (hφ1.continuous.mul ((((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).clm_apply
          continuous_const)).integrable_of_hasCompactSupport hφc.mul_right
    simp_rw [norm_sq_eq_sum_sq_apply b, hΔ, Finset.mul_sum, sq]
    rw [integral_finsetSum _ fun i _ ↦ hint1 i, integral_finsetSum _ fun i _ ↦ hint2 i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := integral_mul_fderiv_eq_neg_of_hasCompactSupport (μ := μ) (hψ (b i)) hφ1 hφc (b i)
    have e1 : ∀ x, ψ (b i) x * fderiv ℝ φ x (b i) = ψ (b i) x * ψ (b i) x := fun x ↦ rfl
    have e2 : ∀ x, fderiv ℝ (ψ (b i)) x (b i) * φ x = φ x * D2 x (b i) (b i) := fun x ↦ by
      rw [fderiv_fderiv_apply_eq hφ2, mul_comm]
    simp only [e1, e2] at h
    exact h
  have hmφ : MemLp φ 2 μ := hφ1.continuous.memLp_of_hasCompactSupport hφc
  have hmΔ : MemLp (Δ φ) 2 μ := hΔc.memLp_of_hasCompactSupport hΔs
  rw [hid, ← integral_laplacian_sq_eq hφ hφc]
  exact neg_integral_mul_le_sqrt_mul_sqrt hmφ hmΔ

end L2

end PDEResLib

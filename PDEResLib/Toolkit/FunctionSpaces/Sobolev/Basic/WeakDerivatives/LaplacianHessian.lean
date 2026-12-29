import Mathlib.Analysis.InnerProductSpace.Laplacian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# The Laplacian–Hessian identity

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ` and
`Ω ⊆ E` open (no boundedness or regularity). Two integrations by parts give, for `φ ∈ C³_c(E)`,
`∫ D²φ(v, v) D²φ(w, w) = ∫ D²φ(v, w)²` for all `v, w ∈ E`, hence

  `∫ (Δφ)² = ∫ ‖D²φ‖²_F`,

where `‖A‖²_F = frobeniusInner 2 A A` is the squared Frobenius norm of the Hessian. Both sides
are continuous in `W^{2,2}`, so the identities extend to `f ∈ W₀^{2,2}(Ω) = H²₀(Ω)` with the weak
Hessian `D²f = weakIteratedFDeriv μ Ω 2 f` and `Δf = ∑ᵢ D²f(bᵢ, bᵢ)` for an orthonormal basis `b`.

## Main results

* `PDEResLib.integrable_bilin_of_memLp`, `PDEResLib.tendsto_integral_bilin_of_tendsto_eLpNorm`:
  Hölder's inequality for a continuous bilinear pairing `Lᵖ × L^q → ℝ` and its continuity.
* `PDEResLib.integral_mul_fderiv_eq_neg_of_hasCompactSupport`: integration by parts along a vector
  for `C¹` functions, one of them compactly supported.
* `PDEResLib.integral_mul_laplacian_eq_integral_laplacian_mul`: Green's second identity
  `∫ w Δφ = ∫ (Δw) φ` for `w ∈ C²(E)`, `φ ∈ C²_c(E)`.
* `PDEResLib.integral_fderiv_fderiv_mul_eq` and `PDEResLib.integral_laplacian_sq_eq`: the classical
  identities for `φ ∈ C³_c(E)` (with Mathlib's Laplacian `Δ`).
* `PDEResLib.frobeniusInner_two_self_eq_sum`: `‖A‖²_F = ∑ᵢⱼ A(bᵢ, bⱼ)²`.
* `PDEResLib.MemWkpZero.setIntegral_weakIteratedFDeriv_two_mul_eq` and
  `PDEResLib.MemWkpZero.setIntegral_sum_sq_eq_frobeniusInner`: the identities on `W₀^{2,2}(Ω)`.

## Implementation notes

* The classical identity for one pair `(v, w)` uses Mathlib's one-dimensional integration by parts
  twice and the symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`), applied to `φ`
  and to `∂_w φ`; no coordinates are used.
* The weak identity holds for every pair `(v, w)`, so the summed form holds in every orthonormal
  basis; it is the limit of the identities for the approximating test functions, since products
  of `L²`-convergent sequences converge in `L¹` (`tendsto_integral_bilin_of_tendsto_eLpNorm`).
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Laplacian

noncomputable section

namespace PDEResLib

/-! ### Continuity of integrals of products under `Lᵖ` convergence -/

section Holder

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Hölder's inequality for a bilinear pairing**: for `a ∈ Lᵖ`, `c ∈ L^q`, `1/p + 1/q = 1`,
the pairing `B (a x) (c x)` is integrable with `|∫ B a c| ≤ ‖B‖ ‖a‖_p ‖c‖_q`. -/
theorem integrable_bilin_of_memLp {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (B : V →L[ℝ] W →L[ℝ] ℝ) {a : α → V} {c : α → W} (ha : MemLp a p ν) (hc : MemLp c q ν) :
    Integrable (fun x ↦ B (a x) (c x)) ν ∧
      |∫ x, B (a x) (c x) ∂ν| ≤ ‖B‖ * (eLpNorm a p ν).toReal * (eLpNorm c q ν).toReal := by
  have hm : AEStronglyMeasurable (fun x ↦ B (a x) (c x)) ν :=
    B.aestronglyMeasurable_comp₂ ha.aestronglyMeasurable hc.aestronglyMeasurable
  have h1 : eLpNorm (fun x ↦ B (a x) (c x)) 1 ν ≤ ‖B‖₊ * eLpNorm a p ν * eLpNorm c q ν := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := 1)
      (fun v w ↦ B v w) ‖B‖₊ (by fun_prop) ha.aestronglyMeasurable hc.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ B.le_opNorm₂ (a x) (c x))
    simpa [mul_assoc] using this
  have hfin : eLpNorm (fun x ↦ B (a x) (c x)) 1 ν < ⊤ :=
    h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ha.eLpNorm_lt_top)
      hc.eLpNorm_lt_top)
  have hint : Integrable (fun x ↦ B (a x) (c x)) ν :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hfin)
  refine ⟨hint, ?_⟩
  calc |∫ x, B (a x) (c x) ∂ν| ≤ ∫ x, ‖B (a x) (c x)‖ ∂ν := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x ↦ B (a x) (c x)) 1 ν).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hm, integral_norm_eq_lintegral_eNorm hm]
    _ ≤ (‖B‖₊ * eLpNorm a p ν * eLpNorm c q ν).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ha.eLpNorm_ne_top)
          hc.eLpNorm_ne_top) h1
    _ = ‖B‖ * (eLpNorm a p ν).toReal * (eLpNorm c q ν).toReal := by
        simp [ENNReal.toReal_mul]

/-- **Continuity of a bilinear pairing `Lᵖ × L^q → ℝ`**: if `aₙ → a` in `Lᵖ` and `cₙ → c` in
`L^q`, `1/p + 1/q = 1`, then `∫ B aₙ cₙ → ∫ B a c`. -/
theorem tendsto_integral_bilin_of_tendsto_eLpNorm {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (B : V →L[ℝ] W →L[ℝ] ℝ) {a : ℕ → α → V} {a₀ : α → V} {c : ℕ → α → W} {c₀ : α → W}
    (ha : ∀ n, MemLp (a n) p ν) (ha₀ : MemLp a₀ p ν) (hc : ∀ n, MemLp (c n) q ν)
    (hc₀ : MemLp c₀ q ν) (hta : Tendsto (fun n ↦ eLpNorm (a n - a₀) p ν) atTop (𝓝 0))
    (htc : Tendsto (fun n ↦ eLpNorm (c n - c₀) q ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, B (a n x) (c n x) ∂ν) atTop (𝓝 (∫ x, B (a₀ x) (c₀ x) ∂ν)) := by
  have hta' : Tendsto (fun n ↦ (eLpNorm (a n - a₀) p ν).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hta
    rwa [ENNReal.toReal_zero] at this
  have htc' : Tendsto (fun n ↦ (eLpNorm (c n - c₀) q ν).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htc
    rwa [ENNReal.toReal_zero] at this
  -- the splitting `B aₙ cₙ - B a c = B (aₙ - a) cₙ + B a (cₙ - c)`
  have hsplit : ∀ n, ∫ x, B (a n x) (c n x) ∂ν - ∫ x, B (a₀ x) (c₀ x) ∂ν =
      ∫ x, B ((a n - a₀) x) (c n x) ∂ν + ∫ x, B (a₀ x) ((c n - c₀) x) ∂ν := fun n ↦ by
    rw [← integral_add (integrable_bilin_of_memLp B ((ha n).sub ha₀) (hc n)).1
      (integrable_bilin_of_memLp B ha₀ ((hc n).sub hc₀)).1,
      ← integral_sub (integrable_bilin_of_memLp B (ha n) (hc n)).1
        (integrable_bilin_of_memLp B ha₀ hc₀).1]
    congr 1; ext x; simp only [Pi.sub_apply, map_sub, sub_apply]; abel
  -- the bound on `‖cₙ‖_q`
  have hcb : ∀ n, (eLpNorm (c n) q ν).toReal ≤
      (eLpNorm (c n - c₀) q ν).toReal + (eLpNorm c₀ q ν).toReal := fun n ↦ by
    rw [← ENNReal.toReal_add ((hc n).sub hc₀).eLpNorm_ne_top hc₀.eLpNorm_ne_top]
    refine ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨((hc n).sub hc₀).eLpNorm_ne_top, hc₀.eLpNorm_ne_top⟩) ?_
    simpa using eLpNorm_add_le (f := c n - c₀) (g := c₀) (μ := ν)
      (ENNReal.HolderConjugate.one_le q p)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (g := fun n ↦ ‖B‖ * (eLpNorm (a n - a₀) p ν).toReal *
      ((eLpNorm (c n - c₀) q ν).toReal + (eLpNorm c₀ q ν).toReal) +
      ‖B‖ * (eLpNorm a₀ p ν).toReal * (eLpNorm (c n - c₀) q ν).toReal) ?_
  · rw [hsplit, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (integrable_bilin_of_memLp B ha₀
      ((hc n).sub hc₀)).2)
    refine (integrable_bilin_of_memLp B ((ha n).sub ha₀) (hc n)).2.trans ?_
    gcongr
    exact hcb n
  · have h := ((tendsto_const_nhds (x := ‖B‖)).mul hta').mul
      (htc'.add (tendsto_const_nhds (x := (eLpNorm c₀ q ν).toReal)))
    have h' := (tendsto_const_nhds (x := ‖B‖ * (eLpNorm a₀ p ν).toReal)).mul htc'
    simpa using h.add h'

end Holder

/-! ### The classical identity -/

section Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integration by parts along a vector `v` for `C¹` functions, one of them compactly
supported: `∫ f ∂_v g = -∫ (∂_v f) g`. -/
theorem integral_mul_fderiv_eq_neg_of_hasCompactSupport [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : E) :
    ∫ x, f x * fderiv ℝ g x v ∂μ = -∫ x, fderiv ℝ f x v * g x ∂μ := by
  have hDf : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDg : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDf.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    ((hf.continuous.mul hDg).integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v).mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hg.differentiable one_ne_zero x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- `∂_v (∂_w φ) = D²φ (v, w)` for `φ ∈ C²`. -/
theorem fderiv_fderiv_apply_eq [NormedSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v = fderiv ℝ (fderiv ℝ φ) x v w := by
  rw [fderiv_clm_apply ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero x) (differentiableAt_const _)]
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The Laplacian–Hessian identity for one pair of directions**: for `φ ∈ C³_c(E)` and
`v, w ∈ E`, `∫ D²φ(v, v) D²φ(w, w) = ∫ D²φ(v, w)²` (two integrations by parts). -/
theorem integral_fderiv_fderiv_mul_eq [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφc : HasCompactSupport φ) (v w : E) :
    ∫ x, fderiv ℝ (fderiv ℝ φ) x v v * fderiv ℝ (fderiv ℝ φ) x w w ∂μ =
      ∫ x, (fderiv ℝ (fderiv ℝ φ) x v w) ^ 2 ∂μ := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  set ψ : E → E → ℝ := fun u y ↦ fderiv ℝ φ y u
  have hψ : ∀ u, ContDiff ℝ 2 (ψ u) := fun u ↦
    (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hψ1 : ∀ u, ContDiff ℝ 1 (ψ u) := fun u ↦ (hψ u).of_le (by norm_num)
  have hψc : ∀ u, HasCompactSupport (ψ u) := fun u ↦ hφc.fderiv_apply ℝ u
  have hD2 : ∀ y u u', fderiv ℝ (ψ u') y u = fderiv ℝ (fderiv ℝ φ) y u u' := fun y u u' ↦
    fderiv_fderiv_apply_eq hφ2 y u u'
  have hsym : ∀ y u u', fderiv ℝ (fderiv ℝ φ) y u u' = fderiv ℝ (fderiv ℝ φ) y u' u :=
    fun y ↦ (hφ2.contDiffAt.isSymmSndFDerivAt (by simp))
  have hsymψ : ∀ u y a b, fderiv ℝ (fderiv ℝ (ψ u)) y a b = fderiv ℝ (fderiv ℝ (ψ u)) y b a :=
    fun u y ↦ ((hψ u).contDiffAt.isSymmSndFDerivAt (by simp))
  set C : E → ℝ := fun y ↦ fderiv ℝ (ψ w) y w
  set H : E → ℝ := fun y ↦ fderiv ℝ (ψ w) y v
  have hC : ContDiff ℝ 1 C := ((hψ w).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const
  have hH : ContDiff ℝ 1 H := ((hψ w).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const
  have hHc : HasCompactSupport H := (hψc w).fderiv_apply ℝ v
  have hCH : ∀ y, fderiv ℝ C y v = fderiv ℝ H y w := fun y ↦ by
    simp only [C, H]
    rw [fderiv_fderiv_apply_eq (hψ w), fderiv_fderiv_apply_eq (hψ w), hsymψ]
  calc ∫ x, fderiv ℝ (fderiv ℝ φ) x v v * fderiv ℝ (fderiv ℝ φ) x w w ∂μ
      = ∫ x, C x * fderiv ℝ (ψ v) x v ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [C, hD2]; ring
    _ = -∫ x, fderiv ℝ C x v * ψ v x ∂μ :=
        integral_mul_fderiv_eq_neg_of_hasCompactSupport hC (hψ1 v) (hψc v) v
    _ = -∫ x, ψ v x * fderiv ℝ H x w ∂μ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [hCH]; ring
    _ = ∫ x, fderiv ℝ (ψ v) x w * H x ∂μ := by
        rw [integral_mul_fderiv_eq_neg_of_hasCompactSupport (hψ1 v) hH hHc w, neg_neg]
    _ = ∫ x, (fderiv ℝ (fderiv ℝ φ) x v w) ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [H, hD2]
        rw [hsym x w v]; ring

/-- **Green's second identity on `E`** for `w ∈ C²(E)` and `φ ∈ C²_c(E)`: `∫ w Δφ = ∫ (Δw) φ`
(two integrations by parts along each vector of an orthonormal basis). -/
theorem integral_mul_laplacian_eq_integral_laplacian_mul {w φ : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, w x * Δ φ x ∂μ = ∫ x, Δ w x * φ x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hΔ : ∀ f : E → ℝ, ContDiff ℝ 2 f → ∀ x,
      Δ f x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) := fun f hf x ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, fderiv_fderiv_apply_eq hf]
    rfl
  have hD1 : ∀ f : E → ℝ, ContDiff ℝ 2 f → ∀ v, ContDiff ℝ 1 fun y ↦ fderiv ℝ f y v :=
    fun f hf v ↦ (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hc : ∀ f : E → ℝ, ContDiff ℝ 2 f → ∀ i,
      Continuous fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) := fun f hf i ↦
    ((hD1 f hf (b i)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hterm : ∀ i, ∫ x, w x * fderiv ℝ (fun y ↦ fderiv ℝ φ y (b i)) x (b i) ∂μ =
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i) * φ x ∂μ := fun i ↦ by
    rw [integral_mul_fderiv_eq_neg_of_hasCompactSupport (hw.of_le one_le_two) (hD1 φ hφ (b i))
        (hφc.fderiv_apply ℝ (b i)) (b i),
      integral_mul_fderiv_eq_neg_of_hasCompactSupport (hD1 w hw (b i)) (hφ.of_le one_le_two) hφc
        (b i), neg_neg]
  simp_rw [hΔ φ hφ, hΔ w hw, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ hterm i
  · exact fun i _ ↦ ((hc w hw i).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  · exact fun i _ ↦ (hw.continuous.mul (hc φ hφ i)).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply ℝ (b i)).fderiv_apply ℝ (b i)).mul_left

omit [MeasurableSpace E] [BorelSpace E] in
/-- The squared Frobenius norm of a bilinear form in an orthonormal basis `b`:
`frobeniusInner 2 A A = ∑ᵢ ∑ⱼ A(bᵢ, bⱼ)²`. -/
theorem frobeniusInner_two_self_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E [×2]→L[ℝ] ℝ) : frobeniusInner 2 A A = ∑ i, ∑ j, (A ![b i, b j]) ^ 2 := by
  rw [frobeniusInner_eq_frobeniusInnerWith A A b, frobeniusInnerWith,
    ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  congr 2
  ext k
  fin_cases k <;> simp

/-- **The Laplacian–Hessian identity** for `φ ∈ C³_c(E)`: `∫ (Δφ)² = ∫ ‖D²φ‖²_F`, where
`‖D²φ x‖²_F = frobeniusInner 2 (D²φ x) (D²φ x)` is the squared Frobenius norm of the Hessian. -/
theorem integral_laplacian_sq_eq {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :
    ∫ x, (Δ φ x) ^ 2 ∂μ =
      ∫ x, frobeniusInner 2 (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ x) ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  set D2 := fderiv ℝ (fderiv ℝ φ)
  have hD2 : Continuous D2 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hD2c : HasCompactSupport D2 := (hφc.fderiv ℝ).fderiv ℝ
  have hc : ∀ u u', Continuous fun x ↦ D2 x u u' := fun u u' ↦
    (hD2.clm_apply continuous_const).clm_apply continuous_const
  have hcc : ∀ u u', HasCompactSupport fun x ↦ D2 x u u' := fun u u' ↦
    hD2c.mono fun x hx h ↦ hx (by simp [h])
  have hint : ∀ u u' w w', Integrable (fun x ↦ D2 x u u' * D2 x w w') μ := fun u u' w w' ↦
    ((hc u u').mul (hc w w')).integrable_of_hasCompactSupport (hcc u u').mul_right
  have hΔ : ∀ x, Δ φ x = ∑ i, D2 x (b i) (b i) := fun x ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
    simp [iteratedFDeriv_two_apply, D2]
  have hF : ∀ x, frobeniusInner 2 (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ x) =
      ∑ i, ∑ j, D2 x (b i) (b j) * D2 x (b i) (b j) := fun x ↦ by
    rw [frobeniusInner_two_self_eq_sum b]
    simp [iteratedFDeriv_two_apply, D2, sq]
  simp_rw [hΔ, hF, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _ _ _,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _ _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint _ _ _ _,
    integral_finsetSum _ fun j _ ↦ hint _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_fderiv_fderiv_mul_eq hφ hφc]
  simp only [sq, D2]

end Classical

/-! ### The identity on `W₀^{2,2}(Ω)` -/

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [InnerProductSpace ℝ E] in
/-- Convergence in `Lᵖ` of multilinear-map-valued functions implies convergence in `Lᵖ` of their
values at fixed vectors. -/
theorem tendsto_eLpNorm_apply_sub [NormedSpace ℝ E]
    {α : Type*} {m₀ : MeasurableSpace α} {ν : Measure α}
    {p : ℝ≥0∞} {j : ℕ} {D : ℕ → α → E [×j]→L[ℝ] ℝ} {D₀ : α → E [×j]→L[ℝ] ℝ}
    (m : Fin j → E)
    (h : Tendsto (fun n ↦ eLpNorm (fun x ↦ D n x - D₀ x) p ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ D n x m) - fun x ↦ D₀ x m) p ν)
      atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (∏ i, ‖m i‖)) h
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  -- a function with finite `Lᵖ` seminorm is a.e. strongly measurable
  filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with n hn
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) ℝ m).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_eLpNorm_lt_top hn)) (ae_of_all _ fun x ↦ ?_) p
  simpa [← map_sub, mul_comm] using (D n x - D₀ x).le_opNorm m

/-- **The Laplacian–Hessian identity on `W₀^{2,2}(Ω)`, one pair of directions**: for
`f ∈ W₀^{2,2}(Ω)`, any open `Ω`, and `v, w ∈ E`,
`∫_Ω D²f(v, v) D²f(w, w) = ∫_Ω D²f(v, w)²`, `D²f = weakIteratedFDeriv μ Ω 2 f`. -/
theorem MemWkpZero.setIntegral_weakIteratedFDeriv_two_mul_eq {f : E → ℝ}
    (hf : MemWkpZero μ Ω 2 2 f) (v w : E) :
    ∫ x in Ω, weakIteratedFDeriv μ Ω 2 f x ![v, v] * weakIteratedFDeriv μ Ω 2 f x ![w, w] ∂μ =
      ∫ x in Ω, (weakIteratedFDeriv μ Ω 2 f x ![v, w]) ^ 2 ∂μ := by
  obtain ⟨hW, φ, hφ⟩ := hf
  set D := weakIteratedFDeriv μ Ω 2 f
  have hD : MemLp D 2 (μ.restrict Ω) := hW.memLp_weakIteratedFDeriv le_rfl
  have hDm : ∀ m : Fin 2 → E, MemLp (fun x ↦ D x m) 2 (μ.restrict Ω) := fun m ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ m).comp_memLp' hD
  have hφm : ∀ n (m : Fin 2 → E), MemLp (fun x ↦ iteratedFDeriv ℝ 2 (φ n) x m) 2
      (μ.restrict Ω) := fun n m ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ m).comp_memLp'
      ((memLp_iteratedFDeriv_testFunction (μ := μ) (φ n) 2).restrict (Ω : Set E))
  have hlim : ∀ m : Fin 2 → E, Tendsto (fun n ↦ eLpNorm ((fun x ↦ iteratedFDeriv ℝ 2 (φ n) x m)
      - fun x ↦ D x m) 2 (μ.restrict Ω)) atTop (𝓝 0) := fun m ↦
    tendsto_eLpNorm_apply_sub m (hφ 2 le_rfl)
  set B := ContinuousLinearMap.mul ℝ ℝ
  have h1 := tendsto_integral_bilin_of_tendsto_eLpNorm (p := 2) (q := 2) B (hφm · ![v, v])
    (hDm ![v, v]) (hφm · ![w, w]) (hDm ![w, w]) (hlim ![v, v]) (hlim ![w, w])
  have h2 := tendsto_integral_bilin_of_tendsto_eLpNorm (p := 2) (q := 2) B (hφm · ![v, w])
    (hDm ![v, w]) (hφm · ![v, w]) (hDm ![v, w]) (hlim ![v, w]) (hlim ![v, w])
  simp only [B, ContinuousLinearMap.mul_apply'] at h1 h2
  simp only [sq]
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  -- the classical identity for the test functions
  have hc' : ContDiff ℝ ((3 : ℕ∞) : WithTop ℕ∞) (φ n) :=
    (φ n).contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : ContDiff ℝ 3 (φ n) := hc'
  have hz : ∀ (m : Fin 2 → E) x, x ∉ (Ω : Set E) → iteratedFDeriv ℝ 2 (φ n) x m = 0 :=
    fun m x hx ↦ by rw [iteratedFDeriv_testFunction_eq_zero (φ n) 2 hx]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hz _ x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hz _ x hx]]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_fderiv_fderiv_mul_eq hc (φ n).hasCompactSupport v w]
  simp only [sq]

/-- **The Laplacian–Hessian identity on `W₀^{2,2}(Ω)`**: for `f ∈ W₀^{2,2}(Ω)`, any open `Ω`,
and any orthonormal basis `b` of `E`, `∫_Ω (Δf)² = ∫_Ω ‖D²f‖²_F`, where
`Δf = ∑ᵢ D²f(bᵢ, bᵢ)` (independent of `b`) and `‖D²f x‖²_F = frobeniusInner 2 (D²f x) (D²f x)`. -/
theorem MemWkpZero.setIntegral_sum_sq_eq_frobeniusInner {f : E → ℝ}
    (hf : MemWkpZero μ Ω 2 2 f) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∫ x in Ω, (∑ i, weakIteratedFDeriv μ Ω 2 f x ![b i, b i]) ^ 2 ∂μ =
      ∫ x in Ω, frobeniusInner 2 (weakIteratedFDeriv μ Ω 2 f x)
        (weakIteratedFDeriv μ Ω 2 f x) ∂μ := by
  set D := weakIteratedFDeriv μ Ω 2 f
  have hD : MemLp D 2 (μ.restrict Ω) := hf.memWkp.memLp_weakIteratedFDeriv le_rfl
  have hDm : ∀ m : Fin 2 → E, MemLp (fun x ↦ D x m) 2 (μ.restrict Ω) := fun m ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ m).comp_memLp' hD
  have hint : ∀ m m' : Fin 2 → E, Integrable (fun x ↦ D x m * D x m') (μ.restrict Ω) :=
    fun m m' ↦ (integrable_bilin_of_memLp (p := 2) (q := 2) (ContinuousLinearMap.mul ℝ ℝ)
      (hDm m) (hDm m')).1
  simp_rw [frobeniusInner_two_self_eq_sum b, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint _ _, integral_finsetSum _ fun j _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hf.setIntegral_weakIteratedFDeriv_two_mul_eq]
  simp only [sq, D]

end Weak

end PDEResLib

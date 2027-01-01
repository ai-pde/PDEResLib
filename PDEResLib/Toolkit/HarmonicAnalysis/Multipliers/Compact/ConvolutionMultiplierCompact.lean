import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInequality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Compact.GaussianKernelOperator
import PDEResLib.Toolkit.MeasureTheory.Kernels.SquareIntegrableKernel

/-!
# Compactness of `g ↦ a · (K ∗ g)` on `L²(ℝⁿ)`

For `K ∈ L¹(ℝⁿ)` and `a ∈ L^∞(ℝⁿ)` the operator

  `(Tg)(x) = a(x) ∫ K(x − y) g(y) dy`

is bounded on `L²(ℝⁿ)` (`ConvolutionMultiplierCompact.Top`, with `‖T‖ ≤ ‖a‖_∞ ‖K‖₁` by Young's
inequality `‖K ∗ g‖₂ ≤ ‖K‖₁ ‖g‖₂`). If moreover `a(x) → 0` as `|x| → ∞`, then `T` is compact
(`ConvolutionMultiplierCompact.isCompactOperator_Top`).

The proof: `T` is the operator-norm limit of the operators `g ↦ (1_{B(0,r)} a)(K' ∗ g)` with `K'`
continuous with compact support and `‖K − K'‖₁ → 0` (`norm_Top_sub_le`). Each of these has the
square-integrable kernel `1_{B(0,r)}(x) a(x) K'(x − y)` and is therefore compact
(`isCompactOperator_Top_of_memLp_two`), and the compact operators are closed in operator norm.
-/

open MeasureTheory Filter Topology
open scoped Convolution ENNReal

namespace ConvolutionMultiplierCompact

variable {n : ℕ}

local notation "G" => EuclideanSpace ℝ (Fin n)

/-! ### The convolution `K ∗ g` on `L²` -/

/-- The convolution `(K ∗ g)(x) = ∫ K(t) g(x − t) dt = ∫ K(x − y) g(y) dy`. -/
noncomputable abbrev conv (K g : G → ℝ) : G → ℝ :=
  K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

/-- The convolution as an integral. -/
theorem conv_apply (K g : G → ℝ) (x : G) : conv K g x = ∫ y, K (x - y) * g y := by
  rw [conv, convolution_eq_swap]
  simp

/-- The convolution of measurable functions is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_conv {K g : G → ℝ} (hK : AEStronglyMeasurable K volume)
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (conv K g) volume :=
  (hK.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg).integral_prod_right'

/-- **Young's inequality** `‖K ∗ g‖₂ ≤ ‖K‖₁ ‖g‖₂`. -/
theorem eLpNorm_conv_le {K g : G → ℝ} (hK : AEStronglyMeasurable K volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (conv K g) 2 volume ≤ eLpNorm K 1 volume * eLpNorm g 2 volume :=
  YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv volume hK hg (p := 2) (r := 1) (q := 2)
    one_le_two le_rfl (by rw [inv_one, add_comm])

/-- The convolution of an `L¹` kernel with an `L²` function is in `L²`. -/
theorem memLp_conv {K g : G → ℝ} (hK : Integrable K volume) (hg : MemLp g 2 volume) :
    MemLp (conv K g) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_conv_le hK.1 hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top hg.eLpNorm_lt_top)

/-- The convolution integral converges a.e. for `K ∈ L¹`, `g ∈ L²`. -/
theorem ae_convolutionExistsAt_conv {K g : G → ℝ} (hK : Integrable K volume)
    (hg : MemLp g 2 volume) :
    ∀ᵐ x ∂(volume : Measure G),
        ConvolutionExistsAt K g x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  refine YoungConvolution.ae_convolutionExistsAt volume hK.1 hg.aestronglyMeasurable (p := 2)
    (r := 1) (q := 2)
    one_le_two le_rfl two_pos (by norm_num) ?_ ?_
  · have := (memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable] at this
    simpa using this.ne
  · have := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at this
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp this |>.ne

/-- The convolution does not depend on the representative of the second factor. -/
theorem conv_congr_right {K g g' : G → ℝ} (h : g =ᵐ[volume] g') : conv K g = conv K g' :=
  convolution_congr _ (Filter.EventuallyEq.rfl) h

/-- The convolution is additive in the second factor. -/
theorem conv_add {K g g' : G → ℝ} (hK : Integrable K volume) (hg : MemLp g 2 volume)
    (hg' : MemLp g' 2 volume) : conv K (g + g') =ᵐ[volume] conv K g + conv K g' := by
  filter_upwards [ae_convolutionExistsAt_conv hK hg, ae_convolutionExistsAt_conv hK hg'] with x h1
    h2
  exact h1.distrib_add h2

/-- A constant factor of the second factor comes out of the convolution. -/
theorem conv_smul (K g : G → ℝ) (c : ℝ) : conv K (c • g) = c • conv K g :=
  convolution_smul

/-- The convolution is compatible with differences of kernels. -/
theorem conv_sub_left {K K' g : G → ℝ} (hK : Integrable K volume) (hK' : Integrable K' volume)
    (hg : MemLp g 2 volume) : conv (K - K') g =ᵐ[volume] conv K g - conv K' g := by
  filter_upwards [ae_convolutionExistsAt_conv hK hg, ae_convolutionExistsAt_conv hK' hg] with x h1
    h2
  have h1' : Integrable (fun t ↦ K t * g (x - t)) volume := h1
  have h2' : Integrable (fun t ↦ K' t * g (x - t)) volume := h2
  simp only [conv, convolution_def, Pi.sub_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub h1' h2']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [sub_mul]

/-! ### The multiplier operator `g ↦ a · (K ∗ g)` -/

/-- `(Tg)(x) = a(x) (K ∗ g)(x)`. -/
noncomputable def Tfun (a K g : G → ℝ) (x : G) : ℝ := a x * conv K g x

/-- The operator `Tfun` is a convolution followed by multiplication by `a`. -/
theorem Tfun_eq (a K g : G → ℝ) (x : G) : Tfun a K g x = a x * ∫ y, K (x - y) * g y := by
  rw [Tfun, conv_apply]

/-- The `L²` bound for a convolution followed by multiplication by a bounded function. -/
theorem eLpNorm_Tfun_le {a K g : G → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable (Tfun a K g) volume)
    (haM : ∀ x, |a x| ≤ M) (hK : AEStronglyMeasurable K volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (Tfun a K g) 2 volume ≤
        ENNReal.ofReal M * (eLpNorm K 1 volume * eLpNorm g 2 volume) := by
  have h1 : eLpNorm (Tfun a K g) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (conv K g) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (g := conv K g)
      (Filter.Eventually.of_forall fun x ↦ ?_) 2
    rw [Tfun, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (haM x) (abs_nonneg _)
  refine h1.trans ?_
  exact mul_le_mul_right (eLpNorm_conv_le hK hg) _

/-- The function `Tfun a K g` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_Tfun {a K g : G → ℝ} (ha : AEStronglyMeasurable a)
    (hK : AEStronglyMeasurable K volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (Tfun a K g) volume :=
  ha.mul (aestronglyMeasurable_conv hK hg)

/-- The operator `Tfun` maps `L²` to `L²`. -/
theorem memLp_Tfun {a K g : G → ℝ} {M : ℝ} (ha : AEStronglyMeasurable a) (haM : ∀ x, |a x| ≤ M)
    (hK : Integrable K volume) (hg : MemLp g 2 volume) : MemLp (Tfun a K g) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| (eLpNorm_Tfun_le
    (aestronglyMeasurable_Tfun ha hK.1 hg.aestronglyMeasurable) haM hK.1
    hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top hg.eLpNorm_lt_top))

section Operator

variable {a K : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (ha : Measurable a) (haM : ∀ x, |a x| ≤ M)
  (hK : Integrable K volume)

/-- The linear map `g ↦ a (K ∗ g)` on `L²`. -/
noncomputable def TopLin : Lp ℝ 2 (volume : Measure G) →ₗ[ℝ] Lp ℝ 2 (volume : Measure G) where
  toFun g := (memLp_Tfun ha.aestronglyMeasurable haM hK (Lp.memLp g)).toLp
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have h1 : conv K ((g₁ + g₂ : Lp ℝ 2 (volume : Measure G)) : G → ℝ) =
        conv K ((g₁ : G → ℝ) + (g₂ : G → ℝ)) := conv_congr_right (Lp.coeFn_add g₁ g₂)
    filter_upwards [conv_add hK (Lp.memLp g₁) (Lp.memLp g₂)] with x hx
    simp only [Tfun, Pi.add_apply, h1, hx]
    ring
  map_smul' c g := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have h1 : conv K ((c • g : Lp ℝ 2 (volume : Measure G)) : G → ℝ) =
        conv K (c • (g : G → ℝ)) := conv_congr_right (Lp.coeFn_smul c g)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Tfun, Pi.smul_apply, smul_eq_mul, h1, conv_smul, RingHom.id_apply]
    ring

/-- The linear map `TopLin` is bounded on `L²` by `M ‖K‖₁`. -/
theorem norm_TopLin_le (g : Lp ℝ 2 (volume : Measure G)) :
    ‖(TopLin ha haM hK g : Lp ℝ 2 (volume : Measure G))‖ ≤
    M * (eLpNorm K 1 volume).toReal * ‖g‖ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (haM 0)
  change ‖MemLp.toLp (Tfun a K g) (memLp_Tfun ha.aestronglyMeasurable haM hK (Lp.memLp g))‖ ≤
    M * (eLpNorm K 1 volume).toReal * ‖g‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have hg := Lp.aestronglyMeasurable g
  have h := eLpNorm_Tfun_le
    (aestronglyMeasurable_Tfun ha.aestronglyMeasurable hK.1 hg) haM hK.1 hg
  have hne : ENNReal.ofReal M * (eLpNorm K 1 volume * eLpNorm (g : G → ℝ) 2 volume) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
      (Lp.memLp g).eLpNorm_ne_top)
  have h2 := ENNReal.toReal_mono hne h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at h2
  linarith [h2]

/-- **The operator `T : L² → L²`, `Tg = a (K ∗ g)`**, for `a ∈ L^∞` and `K ∈ L¹`. -/
noncomputable def Top : Lp ℝ 2 (volume : Measure G) →L[ℝ] Lp ℝ 2 (volume : Measure G) :=
  (TopLin ha haM hK).mkContinuous (M * (eLpNorm K 1 volume).toReal) (norm_TopLin_le ha haM hK)

/-- The bounded operator `Top` takes `g` to the class of `Tfun a K g`. -/
theorem Top_apply (g : Lp ℝ 2 (volume : Measure G)) :
    Top ha haM hK g = (memLp_Tfun ha.aestronglyMeasurable haM hK (Lp.memLp g)).toLp := rfl

/-- The operator `Top` is represented by `Tfun`. -/
theorem coeFn_Top (g : Lp ℝ 2 (volume : Measure G)) :
    (Top ha haM hK g : G → ℝ) =ᵐ[volume] Tfun a K g :=
  MemLp.coeFn_toLp (memLp_Tfun ha.aestronglyMeasurable haM hK (Lp.memLp g))

/-- `‖T‖ ≤ ‖a‖_∞ ‖K‖₁`. -/
theorem norm_Top_le :
    ‖(Top ha haM hK : Lp ℝ 2 (volume : Measure G) →L[ℝ] Lp ℝ 2 (volume : Measure G))‖ ≤
      M * (eLpNorm K 1 volume).toReal := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (haM 0)
  exact LinearMap.mkContinuous_norm_le (TopLin ha haM hK) (by positivity) (norm_TopLin_le ha haM hK)

end Operator

/-! ### Comparing two such operators -/

section Approximation

variable {a a' K K' : EuclideanSpace ℝ (Fin n) → ℝ} {M M' : ℝ}

/-- The difference of two such operators splits into the difference of the multipliers and that of
the kernels. -/
theorem coeFn_Top_sub (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) (hK : Integrable K volume)
    (ha' : Measurable a') (haM' : ∀ x, |a' x| ≤ M') (hK' : Integrable K' volume)
    (g : Lp ℝ 2 (volume : Measure G)) :
    ((Top ha haM hK - Top ha' haM' hK') g : G → ℝ) =ᵐ[volume]
      fun x ↦ (a x - a' x) * conv K g x + a' x * conv (K - K') g x := by
  rw [_root_.sub_apply]
  filter_upwards [Lp.coeFn_sub (Top ha haM hK g) (Top ha' haM' hK' g), coeFn_Top ha haM hK g,
    coeFn_Top ha' haM' hK' g, conv_sub_left hK hK' (Lp.memLp g)] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  simp only [Tfun]
  ring

/-- `‖(T_{a,K} − T_{a',K'}) g‖₂ ≤ (‖a − a'‖_∞ ‖K‖₁ + ‖a'‖_∞ ‖K − K'‖₁) ‖g‖₂`. -/
theorem norm_Top_sub_apply_le (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) (hK : Integrable K volume)
    (ha' : Measurable a') (haM' : ∀ x, |a' x| ≤ M') (hK' : Integrable K' volume) {ε : ℝ}
    (hε : ∀ x, |a x - a' x| ≤ ε) (g : Lp ℝ 2 (volume : Measure G)) :
    ‖(Top ha haM hK - Top ha' haM' hK') g‖ ≤
      (ε * (eLpNorm K 1 volume).toReal + M' * (eLpNorm (K - K') 1 volume).toReal) * ‖g‖ := by
  have h : (Top ha haM hK - Top ha' haM' hK') g =
      Top (ha.sub ha') hε hK g + Top ha' haM' (hK.sub hK') g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_Top_sub ha haM hK ha' haM' hK' g, coeFn_Top (ha.sub ha') hε hK g,
      coeFn_Top ha' haM' (hK.sub hK') g, Lp.coeFn_add (Top (ha.sub ha') hε hK g)
        (Top ha' haM' (hK.sub hK') g)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    rfl
  rw [h, add_mul]
  exact norm_add_le_of_le (norm_TopLin_le (ha.sub ha') hε hK g)
    (norm_TopLin_le ha' haM' (hK.sub hK') g)

/-- **Operator-norm comparison**: `‖T_{a,K} − T_{a',K'}‖ ≤ ‖a − a'‖_∞ ‖K‖₁ + ‖a'‖_∞ ‖K − K'‖₁`. -/
theorem norm_Top_sub_le (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) (hK : Integrable K volume)
    (ha' : Measurable a') (haM' : ∀ x, |a' x| ≤ M') (hK' : Integrable K' volume) {ε : ℝ}
    (hε : ∀ x, |a x - a' x| ≤ ε) :
    ‖Top ha haM hK - Top ha' haM' hK'‖ ≤
      ε * (eLpNorm K 1 volume).toReal + M' * (eLpNorm (K - K') 1 volume).toReal := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (haM' 0)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_Top_sub_apply_le ha haM hK ha' haM' hK' hε)

end Approximation

/-! ### The multiplication operator `g ↦ a g` -/

section Multiplier

variable {a : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}

/-- Multiplication by a function bounded by `M` has norm at most `M` on `L²`. -/
theorem eLpNorm_mul_le (ha : AEStronglyMeasurable a) (haM : ∀ x, |a x| ≤ M) {g : G → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x ↦ a x * g x) 2 volume ≤
      ENNReal.ofReal M * eLpNorm g 2 volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ha.mul hg)
    (g := g) (Filter.Eventually.of_forall fun x ↦ ?_) _
  rw [Pi.mul_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (haM x) (abs_nonneg _)

/-- Multiplication by a bounded function maps `L²` to `L²`. -/
theorem memLp_mul (ha : AEStronglyMeasurable a) (haM : ∀ x, |a x| ≤ M) {g : G → ℝ}
    (hg : MemLp g 2 volume) :
    MemLp (fun x ↦ a x * g x) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_mul_le ha haM hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- The multiplication operator `g ↦ a g` on `L²`. -/
noncomputable def MulOp (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) :
    Lp ℝ 2 (volume : Measure G) →L[ℝ] Lp ℝ 2 (volume : Measure G) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
    MemLp.toLp (fun x ↦ a x * g x) (memLp_mul ha.aestronglyMeasurable haM (Lp.memLp g))
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        simp only [hx, Pi.add_apply]
        ring
      map_smul' := fun c g ↦ by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    M (fun g ↦ by
      have hM : 0 ≤ M := (abs_nonneg _).trans (haM 0)
      change ‖MemLp.toLp (fun x ↦ a x * g x) (memLp_mul ha.aestronglyMeasurable haM (Lp.memLp g))‖ ≤
        M * ‖g‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top)
        (eLpNorm_mul_le ha.aestronglyMeasurable haM (Lp.aestronglyMeasurable g))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at h)

/-- The multiplication operator is represented by the product `a g`. -/
theorem coeFn_MulOp (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) (g : Lp ℝ 2 (volume : Measure G)) :
    (MulOp ha haM g : G → ℝ) =ᵐ[volume] fun x ↦ a x * g x :=
  MemLp.coeFn_toLp (memLp_mul ha.aestronglyMeasurable haM (Lp.memLp g))

/-- `T_{a χ, K} = M_a ∘ T_{χ, K}`. -/
theorem Top_mul_eq_comp (ha : Measurable a) (haM : ∀ x, |a x| ≤ M)
    {χ K : EuclideanSpace ℝ (Fin n) → ℝ} {Mχ : ℝ} (hχ : Measurable χ)
    (hχM : ∀ x, |χ x| ≤ Mχ) (hK : Integrable K volume) (haχ : Measurable fun x ↦ a x * χ x)
    {N : ℝ} (haχN : ∀ x, |a x * χ x| ≤ N) :
    Top haχ haχN hK = (MulOp ha haM).comp (Top hχ hχM hK) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_Top haχ haχN hK g, coeFn_MulOp ha haM (Top hχ hχM hK g),
    coeFn_Top hχ hχM hK g] with x h0 h1 h2
  rw [h0, h1, h2]
  simp only [Tfun]
  ring

end Multiplier

/-! ### Compactness for continuous compactly supported `χ`, `K'` -/

section Compactness

variable {χ K' : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `|(K' ∗ g)(y)| ≤ ‖K'‖₂ ‖g‖₂`. -/
theorem abs_conv_le (hK' : MemLp K' 2 volume) {g : G → ℝ} (hg : MemLp g 2 volume) (y : G) :
    |conv K' g y| ≤ (eLpNorm K' 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  rw [conv_apply, ← Real.norm_eq_abs]
  have hKy : MemLp (fun t ↦ K' (y - t)) 2 volume :=
    hK'.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)
  have h := GaussianKernel.norm_integral_mul_le (p := 2) (q := 2) hKy hg
  have e : eLpNorm (fun t ↦ K' (y - t)) 2 volume = eLpNorm K' 2 volume :=
    eLpNorm_comp_measurePreserving hK'.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume y)
  rwa [e] at h

/-- `|(K' ∗ g)(y) − (K' ∗ g)(y')| ≤ ‖K'(y−·) − K'(y'−·)‖₂ ‖g‖₂`. -/
theorem abs_conv_sub_le (hK' : MemLp K' 2 volume) {g : G → ℝ} (hg : MemLp g 2 volume) (y y' : G) :
    |conv K' g y - conv K' g y'| ≤
      (eLpNorm (fun t ↦ K' (y - t) - K' (y' - t)) 2 volume).toReal *
      (eLpNorm g 2 volume).toReal := by
  rw [conv_apply, conv_apply]
  have hKy : MemLp (fun t ↦ K' (y - t)) 2 volume :=
    hK'.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)
  have hKy' : MemLp (fun t ↦ K' (y' - t)) 2 volume :=
    hK'.comp_measurePreserving (Measure.measurePreserving_sub_left volume y')
  have hi1 : Integrable (fun t ↦ K' (y - t) * g t) volume := hKy.integrable_mul hg
  have hi2 : Integrable (fun t ↦ K' (y' - t) * g t) volume := hKy'.integrable_mul hg
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  have h := GaussianKernel.norm_integral_mul_le (p := 2) (q := 2) (hKy.sub hKy') hg
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply]
  ring

/-- The uniform modulus: for `y, y'` in a ball of radius `R` and `dist y y' < δ`,
`‖K'(y−·) − K'(y'−·)‖₂ ≤ ε · vol(B(0, R+ρ))^{1/2}`, where `K'` is uniformly continuous with
modulus `δ ↦ ε` and support in `B(0, ρ)`. -/
theorem eLpNorm_sub_translate_le (hK'c : Continuous K') {ρ : ℝ}
    (hρ : tsupport K' ⊆ Metric.closedBall 0 ρ) {R ε δ : ℝ}
    (hδ : ∀ ⦃u v : EuclideanSpace ℝ (Fin n)⦄, dist u v < δ → dist (K' u) (K' v) < ε)
    {y y' : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ R) (hy' : ‖y'‖ ≤ R) (hyy' : dist y y' < δ) :
    eLpNorm (fun t ↦ K' (y - t) - K' (y' - t)) 2 volume ≤
      ENNReal.ofReal ε * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + ρ)) ^
        (1 / 2 : ℝ) := by
  have hεpos : 0 ≤ ε := by
    have := hδ (show dist y y < δ by rw [dist_self]; exact (dist_nonneg.trans_lt hyy'))
    exact (dist_nonneg.trans_lt this).le
  have hbound : ∀ t, ‖K' (y - t) - K' (y' - t)‖ ≤
      ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + ρ)).indicator (fun _ ↦ ε) t‖ := by
    intro t
    by_cases ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + ρ)
    · rw [Set.indicator_of_mem ht]
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg hεpos, ← Real.dist_eq]
      have : dist (y - t) (y' - t) < δ := by rw [dist_sub_right]; exact hyy'
      exact (hδ this).le
    · have hz : ∀ z : G, ‖z‖ ≤ R → K' (z - t) = 0 := fun z hz ↦ by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ht ?_
        have h1 := mem_closedBall_zero_iff.mp (hρ hmem)
        have h2 := norm_sub_le z (z - t)
        rw [sub_sub_cancel] at h2
        exact mem_closedBall_zero_iff.mpr (by linarith)
      rw [hz y hy, hz y' hy', sub_zero, norm_zero]
      exact norm_nonneg _
  have hm : AEStronglyMeasurable (fun t ↦ K' (y - t) - K' (y' - t)) volume :=
    ((hK'c.comp (continuous_const.sub continuous_id)).sub
      (hK'c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  refine (eLpNorm_mono hm hbound).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_const Metric.isClosed_closedBall.measurableSet.nullMeasurableSet two_ne_zero
    ENNReal.ofNat_ne_top, Real.eNorm_of_nonneg hεpos, ENNReal.toReal_ofNat]

end Compactness

/-! ### Extension by zero from the closed ball to `L²` -/

section Extension

open Classical in
/-- Extension by zero of a bounded continuous function on `closedBall 0 R`. -/
noncomputable def extB (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R then u ⟨x, h⟩ else 0

/-- The extension by zero of a bounded continuous function on a ball is measurable. -/
theorem measurable_extB (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ) :
    Measurable (extB R u) := by
  classical
  exact Measurable.dite u.continuous.measurable measurable_const
    Metric.isClosed_closedBall.measurableSet

/-- The extension by zero agrees with `u` on the ball. -/
theorem extB_of_mem (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    extB R u x = u ⟨x, hx⟩ := by
  unfold extB; rw [dite_eq_left hx]

/-- The extension by zero vanishes outside the ball. -/
theorem extB_of_notMem (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    extB R u x = 0 := by
  unfold extB; rw [dite_eq_right hx]

/-- The extensions of `u` and `v` differ by at most `dist u v` on the ball and agree outside. -/
theorem norm_extB_sub_le (R : ℝ)
    (u v : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖extB R u x - extB R v x‖ ≤
      ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ dist u v) x‖ := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [extB_of_mem R u hx, extB_of_mem R v hx, Set.indicator_of_mem hx, ← dist_eq_norm,
      Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  · rw [extB_of_notMem R u hx, extB_of_notMem R v hx, Set.indicator_of_notMem hx, sub_zero,
      norm_zero]

/-- The extension of `u` is bounded by `‖u‖` on the ball and vanishes outside. -/
theorem norm_extB_le (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖extB R u x‖ ≤ ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (fun _ ↦ ‖u‖) x‖ := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [extB_of_mem R u hx, Set.indicator_of_mem hx, norm_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm u _
  · rw [extB_of_notMem R u hx, Set.indicator_of_notMem hx, norm_zero]

/-- The `L²` norm of a constant on a ball. -/
theorem eLpNorm_indicator_ball_const (R c : ℝ) :
    eLpNorm ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ c)) 2 volume =
      ‖c‖ₑ * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_indicator_const Metric.isClosed_closedBall.measurableSet.nullMeasurableSet two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]

/-- The extension by zero is in `L²`. -/
theorem memLp_extB (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ) :
    MemLp (extB R u) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (lt_of_le_of_lt (eLpNorm_mono (measurable_extB R u).aestronglyMeasurable
    (norm_extB_le R u)) ?_)
  rw [eLpNorm_indicator_ball_const]
  exact ENNReal.mul_lt_top eNorm_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (isCompact_closedBall _ _).measure_lt_top.ne)

/-- The extension-by-zero map `(closedBall 0 R →ᵇ ℝ) → L²(ℝⁿ)`. -/
noncomputable def PhiB (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ) :
    Lp ℝ 2 (volume : Measure G) :=
  MemLp.toLp (extB R u) (memLp_extB R u)

/-- The map `PhiB` into `L²` is represented by the extension by zero. -/
theorem coeFn_PhiB (R : ℝ)
    (u : BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ℝ) :
    (PhiB R u : G → ℝ) =ᵐ[volume] extB R u :=
  MemLp.coeFn_toLp _

/-- The volume factor `vol(B(0,R))^{1/2}`. -/
noncomputable def volFactor (n : ℕ) (R : ℝ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ^ (1 / 2 : ℝ)).toReal

/-- The volume factor is nonnegative. -/
theorem volFactor_nonneg (R : ℝ) : 0 ≤ volFactor n R := ENNReal.toReal_nonneg

/-- `PhiB` is Lipschitz: `‖Φu − Φv‖₂ ≤ vol(B)^{1/2} ‖u − v‖_∞`. -/
theorem lipschitzWith_PhiB (R : ℝ) :
    LipschitzWith (Real.toNNReal (volFactor n R)) (PhiB (n := n) R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Lp.dist_def, eLpNorm_congr_ae ((coeFn_PhiB R u).sub (coeFn_PhiB R v))]
  have h := eLpNorm_mono (μ := volume) (p := 2) (f := extB R u - extB R v)
    (g := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ dist u v))
    ((measurable_extB R u).aestronglyMeasurable.sub (measurable_extB R v).aestronglyMeasurable)
    (fun x ↦ norm_extB_sub_le R u v x)
  rw [eLpNorm_indicator_ball_const] at h
  have hfin : ‖dist u v‖ₑ * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    ^ (1 / 2 : ℝ)
      ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (isCompact_closedBall _ _).measure_lt_top.ne)
  have h2 := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg dist_nonneg] at h2
  rw [Real.coe_toNNReal _ (volFactor_nonneg R)]
  simp only [volFactor]
  linarith [h2]

end Extension

/-! ### Compactness for square-integrable `a` and `K` -/

section SquareIntegrable

/-- The operator `g ↦ a (K ∗ g)` is compact on `L²` if `a` is bounded, `K` is integrable and both
are square-integrable: its kernel `a(x) K(x − y)` is square-integrable. -/
theorem isCompactOperator_Top_of_memLp_two {a K : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) (hK : Integrable K volume)
    (ha2 : MemLp a 2 volume) (hK2 : MemLp K 2 volume) : IsCompactOperator (Top ha haM hK) := by
  have hk : MemLp (fun z : G × G ↦ a z.1 * K (z.1 - z.2)) 2 (volume.prod volume) :=
    (ha2.mul_prod ENNReal.ofNat_ne_top hK2).comp_measurePreserving
      (MeasurePreserving.skew_product (g := fun x y ↦ x - y) (.id volume) (by fun_prop)
        (.of_forall fun x ↦ (Measure.measurePreserving_sub_left volume x).map_eq))
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  convert PDEResLib.isCompactOperator_squareIntegrableKernelOperator hk using 2
  ext1 g
  refine Lp.ext ?_
  filter_upwards [coeFn_Top ha haM hK g, PDEResLib.coe_squareIntegrableKernelOperator hk g]
    with x h1 h2
  rw [h1, h2, Tfun_eq, PDEResLib.kernelIntegral, ← integral_const_mul]
  simp only [mul_assoc]

variable {χ K' : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Compactness of `g ↦ χ (K' ∗ g)`** for continuous compactly supported `χ`, `K'`. -/
theorem isCompactOperator_Top_of_continuous (hχc : Continuous χ) (hχs : HasCompactSupport χ)
    {Mχ : ℝ} (hχM : ∀ x, |χ x| ≤ Mχ) (hK'c : Continuous K') (hK's : HasCompactSupport K') :
    IsCompactOperator (Top hχc.measurable hχM (hK'c.integrable_of_hasCompactSupport hK's)) :=
  isCompactOperator_Top_of_memLp_two _ _ _ (hχc.memLp_of_hasCompactSupport hχs)
    (hK'c.memLp_of_hasCompactSupport hK's)

end SquareIntegrable

/-! ### The main theorem -/

section Main

variable {a K : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}

/-- `a(x) → 0` as `|x| → ∞`: for every `ε > 0` there is `r` with `|a x| < ε` for `‖x‖ > r`. -/
theorem exists_radius_of_tendsto_cocompact (ha0 : Tendsto a (cocompact G) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ r : ℝ, ∀ x : G, r < ‖x‖ → |a x| < ε := by
  have hmem : a ⁻¹' Metric.ball 0 ε ∈ cocompact G := ha0 (Metric.ball_mem_nhds 0 hε)
  obtain ⟨t, htc, hts⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨r, hr⟩ := htc.isBounded.subset_closedBall (0 : G)
  refine ⟨r, fun x hx ↦ ?_⟩
  have hxt : x ∉ t := fun hxt ↦ by
    have := hr hxt
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have := hts hxt
  simpa [Real.dist_eq] using this

/-- The smooth cutoff `χ_m`, equal to `1` on `B(0, m+1)` and supported in `B(0, m+2)`. -/
noncomputable def bumpR (n m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨m + 1, m + 2, by positivity, by linarith⟩

/-- **Compactness of `T : g ↦ a (K ∗ g)` on `L²(ℝⁿ)`** for `K ∈ L¹`, `a ∈ L^∞` with `a(x) → 0`
as `|x| → ∞`. -/
theorem isCompactOperator_Top (ha : Measurable a) (haM : ∀ x, |a x| ≤ M) (hK : Integrable K volume)
    (ha0 : Tendsto a (cocompact G) (𝓝 0)) : IsCompactOperator (Top ha haM hK) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (haM 0)
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  set N := (eLpNorm K 1 volume).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hδ : 0 < ε / (N + M + 1) := by positivity
  obtain ⟨r, hr⟩ := exists_radius_of_tendsto_cocompact ha0 hδ
  obtain ⟨K', hKs, hKδ, hKc, hKi⟩ := hK.exists_hasCompactSupport_integral_sub_le hδ
  have hB : MeasurableSet (Metric.closedBall (0 : G) r) := Metric.isClosed_closedBall.measurableSet
  have hbM (x : G) : |(Metric.closedBall (0 : G) r).indicator a x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self a x).trans (haM x)
  have hdiff (x : G) : |a x - (Metric.closedBall (0 : G) r).indicator a x| ≤ ε / (N + M + 1) := by
    by_cases hx : x ∈ Metric.closedBall (0 : G) r
    · rw [Set.indicator_of_mem hx, sub_self, abs_zero]
      exact hδ.le
    · rw [Set.indicator_of_notMem hx, sub_zero]
      exact (hr x (by simpa using hx)).le
  have hb2 : MemLp ((Metric.closedBall (0 : G) r).indicator a) 2 volume :=
    have := isFiniteMeasure_restrict.2 (measure_closedBall_lt_top (μ := volume) (x := (0 : G))
      (r := r)).ne
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 <|
      MemLp.of_bound ha.aestronglyMeasurable M (.of_forall haM)
  refine ⟨Top (ha.indicator hB) hbM hKi, isCompactOperator_Top_of_memLp_two _ _ _ hb2
    (hKc.memLp_of_hasCompactSupport hKs), ?_⟩
  rw [dist_eq_norm]
  have hsub := (hK.sub hKi).aestronglyMeasurable
  have hKδ' : (eLpNorm (K - K') 1 volume).toReal ≤ ε / (N + M + 1) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hsub, ← integral_norm_eq_lintegral_eNorm hsub]
    exact hKδ
  calc _ ≤ ε / (N + M + 1) * N + M * (eLpNorm (K - K') 1 volume).toReal :=
        norm_Top_sub_le ha haM hK _ hbM hKi hdiff
    _ ≤ ε / (N + M + 1) * N + M * (ε / (N + M + 1)) := by gcongr
    _ < ε / (N + M + 1) * (N + M + 1) := by linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

end Main

end ConvolutionMultiplierCompact

import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

/-!
# The `L²` inner product through `H⁻¹` on the whole space

On the whole space `E` (finite-dimensional, with a Haar measure) the `L²` inner product of two
functions, resp. fields, is recovered from inner products of `H⁻¹`.

## Main results

* `PDEResLib.exists_schwartz_sub_laplacian_eq`: `z - Δz = g` has a solution `z ∈ 𝓢(E; ℝ)` for
  every `g ∈ 𝓢(E; ℝ)`.
* `PDEResLib.H1Neg.inner_eq_add_sum_lineDeriv`:
  `⟪f, g⟫_{L²} = ⟪f, g⟫_{H⁻¹} + Σᵢ ⟪∂ᵢ f, ∂ᵢ g⟫_{H⁻¹}` for `f, g ∈ L²(E)`.
* `PDEResLib.H1Neg.inner_lineDeriv_comm`: `⟪∂_a f, ∂_c g⟫_{H⁻¹} = ⟪∂_c f, ∂_a g⟫_{H⁻¹}`.
* `PDEResLib.H1Neg.inner_eq_divergence_add_curl`: for `u, w ∈ L²(E; E)`,
  `⟪u, w⟫_{L²} = Σᵢ ⟪uᵢ, wᵢ⟫_{H⁻¹} + ⟪div u, div w⟫_{H⁻¹}
    + ½ Σᵢⱼ ⟪curlᵢⱼ u, curlᵢⱼ w⟫_{H⁻¹}`.

## Implementation notes

On the Fourier side the last identity is the Lagrange identity
`|ξ|² û · ŵ = (ξ · û) (ξ · ŵ) + ½ Σᵢⱼ (ξᵢ ûⱼ - ξⱼ ûᵢ) (ξᵢ ŵⱼ - ξⱼ ŵᵢ)` divided by `1 + |ξ|²`. The
proof uses the Fourier transform only to solve `z - Δz = g` in the Schwartz space: for such `g` the
Riesz representative of `∂_a g` in `H¹` is `∂_a z`, and Schwartz functions are dense in `L²`.
-/

open MeasureTheory TopologicalSpace Filter Real
open scoped ENNReal RealInnerProductSpace SchwartzMap LineDeriv Laplacian FourierTransform
  Distributions

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The equation `z - Δz = g` in the Schwartz space -/

/-- `z - Δz = g` is solvable in `𝓢(E; ℂ)`: `𝓕z = (1 + 4π²|ξ|²)⁻¹ 𝓕g`. -/
theorem exists_schwartz_sub_laplacian_eq_complex (g : 𝓢(E, ℂ)) : ∃ z : 𝓢(E, ℂ), z - Δ z = g := by
  set m : E → ℝ := fun ξ ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-1 : ℝ)
  have hm : m.HasTemperateGrowth := by
    have h1 : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := by fun_prop
    exact h1.comp ((2 * π) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 g)), ?_⟩
  set z : 𝓢(E, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 g))
  have hz : 𝓕 z = SchwartzMap.smulLeftCLM ℂ m (𝓕 g) := FourierTransform.fourier_fourierInv_eq _
  have key : 𝓕 (z - Δ z) = 𝓕 g := by
    ext ξ
    have h := FourierSchwartz.fourier_neg_laplacian_add_const_apply 1 z ξ
    have e : -Δ z + ((1 : ℝ) : ℂ) • z = z - Δ z := by
      rw [Complex.ofReal_one, one_smul]; abel
    rw [e] at h
    rw [h, hz, SchwartzMap.smulLeftCLM_apply_apply hm, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    have hpos : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have hmξ : m ξ = (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by
      simp only [m, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.rpow_neg_one]
      congr 2
      ring
    rw [hmξ, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
  have := congrArg (𝓕⁻ : 𝓢(E, ℂ) → 𝓢(E, ℂ)) key
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-- **Solvability of `z - Δz = g` in the Schwartz space**, for real-valued functions. -/
theorem exists_schwartz_sub_laplacian_eq (g : 𝓢(E, ℝ)) : ∃ z : 𝓢(E, ℝ), z - Δ z = g := by
  obtain ⟨z, hz⟩ := exists_schwartz_sub_laplacian_eq_complex (g.postcompCLM Complex.ofRealCLM)
  have hd : ∀ (a : E) (y : 𝓢(E, ℂ)),
      ∂_{a} (y.postcompCLM Complex.reCLM) = (∂_{a} y).postcompCLM Complex.reCLM := by
    intro a y
    ext x
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h := Complex.reCLM.hasFDerivAt.comp x (y.hasFDerivAt x)
    have e : (⇑(y.postcompCLM Complex.reCLM) : E → ℝ) = Complex.reCLM ∘ y := rfl
    rw [e, h.fderiv, (y.hasFDerivAt x).fderiv]
    rfl
  refine ⟨z.postcompCLM Complex.reCLM, ?_⟩
  have hΔ : Δ (z.postcompCLM Complex.reCLM) = (Δ z).postcompCLM Complex.reCLM := by
    rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E),
      SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), map_sum]
    simp only [hd]
  rw [hΔ, ← map_sub, hz]
  ext x
  simp

/-! ### Schwartz functions in `L²` and `H¹` of the whole space -/

section Schwartz

variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- A Schwartz function is in `L²(E)`, `E` as an open set. -/
theorem memLp_schwartz_top [μ.HasTemperateGrowth] [NormedSpace ℝ E]
    (z : 𝓢(E, ℝ)) : MemLp z 2 (μ.restrict (⊤ : Opens E)) := by
  rw [restrict_top_eq]
  exact z.memLp 2 two_ne_zero μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A Schwartz function has its classical differential as weak differential. -/
theorem hasWeakFDeriv_schwartz [NormedSpace ℝ E] [FiniteDimensional ℝ E] (z : 𝓢(E, ℝ)) :
    HasWeakFDeriv μ (⊤ : Opens E) z (fderiv ℝ z) :=
  hasWeakFDeriv_of_contDiffOn (z.smooth 1).contDiffOn

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A Schwartz function is in `H¹₀(E) = H¹(E)`. -/
theorem memWkpZero_schwartz [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (z : 𝓢(E, ℝ)) : MemWkpZero μ (⊤ : Opens E) 2 1 z := by
  refine MemWkp.memWkpZero_top (memWkp_one_iff.2 ⟨memLp_schwartz_top z, fderiv ℝ z,
    hasWeakFDeriv_schwartz z, ?_⟩) one_le_two ENNReal.ofNat_ne_top
  rw [restrict_top_eq]
  exact (SchwartzMap.fderivCLM ℝ E ℝ z).memLp 2 two_ne_zero μ

variable (μ) in
/-- The class of a Schwartz function in `L²(E)`. -/
def schwartzToL2 (z : 𝓢(E, ℝ)) : Lp ℝ 2 (μ.restrict (⊤ : Opens E)) :=
  (memLp_schwartz_top z).toLp z

variable (μ) in
/-- The class of a Schwartz function in `H¹₀(E)`. -/
def schwartzToH1 (z : 𝓢(E, ℝ)) : H1Zero μ (⊤ : Opens E) ℝ :=
  ⟨WkpSpace.ofMemWkp (memWkpZero_schwartz z).memWkp,
    (memWkpZero_schwartz z).congr_ae (WkpSpace.coeFn_ofMemWkp _).symm⟩

/-- The class of a Schwartz function in `L²` is a.e. the function. -/
theorem coeFn_schwartzToL2 (z : 𝓢(E, ℝ)) :
    schwartzToL2 μ z =ᵐ[μ.restrict (⊤ : Opens E)] z :=
  MemLp.coeFn_toLp _

/-- The class of a Schwartz function in `H¹₀` is a.e. the function. -/
theorem coeFn_schwartzToH1 (z : 𝓢(E, ℝ)) :
    (schwartzToH1 μ z : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) =ᵐ[μ.restrict (⊤ : Opens E)] z :=
  WkpSpace.coeFn_ofMemWkp (memWkpZero_schwartz z).memWkp

/-- The weak differential of the class of a Schwartz function is the classical one. -/
theorem weakFDeriv_schwartzToH1_ae_eq (z : 𝓢(E, ℝ)) (a : E) :
    (fun x ↦ weakFDeriv μ (⊤ : Opens E) (schwartzToH1 μ z : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x a)
      =ᵐ[μ.restrict (⊤ : Opens E)] (∂_{a} z : 𝓢(E, ℝ)) := by
  filter_upwards [weakFDeriv_congr_ae (coeFn_schwartzToH1 (μ := μ) z),
    (hasWeakFDeriv_schwartz (μ := μ) z).weakFDeriv_ae_eq] with x h1 h2
  rw [h1, h2, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Schwartz functions are dense in `L²(E)`. -/
theorem denseRange_schwartzToL2 : DenseRange (schwartzToL2 (E := E) μ) := by
  have h1 : (μ.restrict (⊤ : Opens E)).HasTemperateGrowth := by
    rw [restrict_top_eq]; infer_instance
  have h2 : IsFiniteMeasureOnCompacts (μ.restrict (⊤ : Opens E)) := by
    rw [restrict_top_eq]; infer_instance
  have h := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ)
    (μ := μ.restrict (⊤ : Opens E)) (p := 2) ENNReal.ofNat_ne_top
  convert h using 1
  exact funext fun z ↦ Lp.ext ((coeFn_schwartzToL2 z).trans (z.coeFn_toLp two_ne_zero _).symm)

/-- **Integration by parts** of a Schwartz function against `v ∈ H¹₀(E)`:
`∫ s ∂_a v = -∫ ∂_a s v`. -/
theorem integral_schwartz_mul_weakFDeriv (s : 𝓢(E, ℝ)) (a : E)
    (v : H1Zero μ (⊤ : Opens E) ℝ) :
    ∫ x in (⊤ : Opens E), s x *
        weakFDeriv μ (⊤ : Opens E) (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x a ∂μ =
      -∫ x in (⊤ : Opens E), (∂_{a} s : 𝓢(E, ℝ)) x * (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x ∂μ := by
  have hF : MemLp (fun x ↦ s x • a) 2 (μ.restrict (⊤ : Opens E)) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight a).comp_memLp' (memLp_schwartz_top s)
  have h := MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg (p := 2) (q := 2)
    (mem_WkpZero_iff.1 v.property) hF (memLp_schwartz_top (μ := μ) (∂_{a} s)) fun φ ↦ ?_
  · simpa only [map_smul, smul_eq_mul, mul_comm ((∂_{a} s : 𝓢(E, ℝ)) _)] using h
  · rw [restrict_top_eq]
    have hp := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := μ) s
      (φ.hasCompactSupport.toSchwartzMap φ.contDiff) a
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hp
    simp only [map_smul, smul_eq_mul, mul_comm (φ _), SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact hp

end Schwartz

namespace H1Neg

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The Riesz representative in `H¹(E)` of `s - Δs`, `s ∈ 𝓢(E)`, is `s`:
`⟪s, v⟫_{H¹} = ∫ (s - Δs) v`. -/
theorem inner_schwartzToH1 (s : 𝓢(E, ℝ)) (v : H1Zero μ (⊤ : Opens E) ℝ) :
    ⟪schwartzToH1 μ s, v⟫ = ∫ x in (⊤ : Opens E), (s - Δ s) x *
      (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  set V : WkpSpace μ (⊤ : Opens E) 2 1 ℝ := v.val
  set Z : WkpSpace μ (⊤ : Opens E) 2 1 ℝ := (schwartzToH1 μ s).val
  have hV : MemLp V 2 (μ.restrict (⊤ : Opens E)) := V.memWkp.memLp
  have hint (r : 𝓢(E, ℝ)) : Integrable (fun x ↦ r x * V x) (μ.restrict (⊤ : Opens E)) :=
    (memLp_schwartz_top r).integrable_mul hV
  have h0 : ⟪Z.toLp, V.toLp⟫ = ∫ x in (⊤ : Opens E), s x * V x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToH1 (μ := μ) s] with x hx
    change ⟪Z x, V x⟫ = _
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have h1 (i) : ⟪(FrobeniusMultilinear.applyCLM fun _ : Fin 1 ↦ b i).compLp (Z.derivLp 1 le_rfl),
      (FrobeniusMultilinear.applyCLM fun _ : Fin 1 ↦ b i).compLp (V.derivLp 1 le_rfl)⟫ =
        -∫ x in (⊤ : Opens E), (∂_{b i} (∂_{b i} s : 𝓢(E, ℝ)) : 𝓢(E, ℝ)) x * V x ∂μ := by
    rw [← integral_schwartz_mul_weakFDeriv, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weakFDeriv_schwartzToH1_ae_eq (μ := μ) s (b i),
      (FrobeniusMultilinear.applyCLM (F := ℝ) fun _ : Fin 1 ↦ b i).coeFn_compLp
        (Z.derivLp 1 le_rfl),
      (FrobeniusMultilinear.applyCLM (F := ℝ) fun _ : Fin 1 ↦ b i).coeFn_compLp
        (V.derivLp 1 le_rfl),
      WkpSpace.coeFn_derivLp 1 le_rfl Z, WkpSpace.coeFn_derivLp 1 le_rfl V] with x h1 h2 h3 h4 h5
    rw [h2, h3, h4, h5, FrobeniusMultilinear.applyCLM_apply, FrobeniusMultilinear.applyCLM_apply,
      ← h1, weakFDeriv_apply, weakFDeriv_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have key : ⟪schwartzToH1 μ s, v⟫ = ⟪Z.toLp, V.toLp⟫ +
      ∑ i, ⟪(FrobeniusMultilinear.applyCLM fun _ : Fin 1 ↦ b i).compLp (Z.derivLp 1 le_rfl),
        (FrobeniusMultilinear.applyCLM fun _ : Fin 1 ↦ b i).compLp (V.derivLp 1 le_rfl)⟫ := by
    rw [← FrobeniusMultilinear.inner_lp_eq_sum_applyCLM, ← WkpSpace.inner_derivLp_zero]
    change ⟪Z, V⟫ = _
    rw [WkpSpace.inner_eq_inner_toPiLp, PiLp.inner_apply, Fin.sum_univ_two]
    rfl
  rw [key, h0]
  simp_rw [h1]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint _, ← sub_eq_add_neg,
    ← integral_sub (hint s) (integrable_finsetSum _ fun i _ ↦ hint _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [sub_apply, SchwartzMap.laplacian_eq_sum b, sum_apply, sub_mul,
    Finset.sum_mul]

/-- The Riesz representative of `s - Δs ∈ H⁻¹(E)` is `s`, for `s ∈ 𝓢(E)`. -/
theorem riesz_schwartzToH1 (s : 𝓢(E, ℝ)) :
    HkZero.riesz μ (⊤ : Opens E) 1 ℝ (schwartzToH1 μ s) =
      HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (schwartzToL2 μ (s - Δ s)) := by
  ext v
  rw [HkZero.riesz_apply, inner_schwartzToH1, HkNeg.ofLp_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_schwartzToL2 (μ := μ) (s - Δ s)] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The distributional derivative of a Schwartz function is its classical derivative. -/
theorem lineDeriv_schwartzToL2 (a : E) (g : 𝓢(E, ℝ)) :
    lineDeriv μ (⊤ : Opens E) ℝ a (schwartzToL2 μ g) =
      HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (schwartzToL2 μ (∂_{a} g)) := by
  ext v
  rw [lineDeriv_apply, HkNeg.ofLp_apply_eq_integral, neg_eq_iff_eq_neg]
  refine Eq.trans ?_ ((integral_schwartz_mul_weakFDeriv g a v).trans (congrArg _ ?_))
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToL2 (μ := μ) g] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToL2 (μ := μ) (∂_{a} g)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- Second derivatives of a Schwartz function commute. -/
theorem _root_.SchwartzMap.lineDerivOp_comm_real [NormedSpace ℝ E] (a c : E) (s : 𝓢(E, ℝ)) :
    ∂_{a} (∂_{c} s : 𝓢(E, ℝ)) = ∂_{c} (∂_{a} s : 𝓢(E, ℝ)) := by
  have h (a c : E) (x : E) :
      (∂_{a} (∂_{c} s : 𝓢(E, ℝ)) : 𝓢(E, ℝ)) x = fderiv ℝ (fderiv ℝ s) x a c := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have e : (⇑(∂_{c} s : 𝓢(E, ℝ)) : E → ℝ) = fun y ↦ fderiv ℝ s y c :=
      funext fun y ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv c s y
    have hd : DifferentiableAt ℝ (fderiv ℝ s) x :=
      ((s.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
    rw [e, fderiv_clm_apply hd (differentiableAt_const c)]
    simp
  ext x
  rw [h, h]
  exact ((s.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq a c

/-- The Riesz representative of `∂_a (s - Δs)` is `∂_a s`, for `s ∈ 𝓢(E)`. -/
theorem riesz_schwartzToH1_lineDeriv (a : E) (s : 𝓢(E, ℝ)) :
    HkZero.riesz μ (⊤ : Opens E) 1 ℝ (schwartzToH1 μ (∂_{a} s)) =
      lineDeriv μ (⊤ : Opens E) ℝ a (schwartzToL2 μ (s - Δ s)) := by
  have h : (∂_{a} s : 𝓢(E, ℝ)) - Δ (∂_{a} s : 𝓢(E, ℝ)) = ∂_{a} (s - Δ s) := by
    rw [sub_eq_add_neg s, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg, ← sub_eq_add_neg,
      SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E),
      SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), LineDeriv.lineDerivOp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_comm_real (stdOrthonormalBasis ℝ E i) a s,
      SchwartzMap.lineDerivOp_comm_real (stdOrthonormalBasis ℝ E i) a]
  rw [riesz_schwartzToH1, h, lineDeriv_schwartzToL2]

/-- The inner product of `H⁻¹(E)` against `∂_c (s - Δs)`, `s ∈ 𝓢(E)`:
`⟪∂_a f, ∂_c (s - Δs)⟫ = -∫ f ∂_a ∂_c s`. -/
theorem inner_lineDeriv_schwartzToL2 (a c : E) (f : Lp ℝ 2 (μ.restrict (⊤ : Opens E)))
    (s : 𝓢(E, ℝ)) :
    ⟪lineDeriv μ (⊤ : Opens E) ℝ a f,
        lineDeriv μ (⊤ : Opens E) ℝ c (schwartzToL2 μ (s - Δ s))⟫ =
      -∫ x in (⊤ : Opens E), f x * (∂_{a} (∂_{c} s : 𝓢(E, ℝ)) : 𝓢(E, ℝ)) x ∂μ := by
  rw [← riesz_schwartzToH1_lineDeriv, HkNeg.inner_riesz, lineDeriv_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [weakFDeriv_schwartzToH1_ae_eq (μ := μ) (∂_{c} s) a] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Derivatives commute in `H⁻¹`**: `⟪∂_a f, ∂_c g⟫_{H⁻¹} = ⟪∂_c f, ∂_a g⟫_{H⁻¹}` for
`f, g ∈ L²(E)`. -/
theorem inner_lineDeriv_comm (a c : E) (f g : Lp ℝ 2 (μ.restrict (⊤ : Opens E))) :
    ⟪lineDeriv μ (⊤ : Opens E) ℝ a f, lineDeriv μ (⊤ : Opens E) ℝ c g⟫ =
      ⟪lineDeriv μ (⊤ : Opens E) ℝ c f, lineDeriv μ (⊤ : Opens E) ℝ a g⟫ := by
  refine congrFun (denseRange_schwartzToL2.equalizer
    (continuous_const.inner (lineDeriv μ (⊤ : Opens E) ℝ c).continuous)
    (continuous_const.inner (lineDeriv μ (⊤ : Opens E) ℝ a).continuous) (funext fun r ↦ ?_)) g
  obtain ⟨s, rfl⟩ := exists_schwartz_sub_laplacian_eq r
  simp only [Function.comp_apply]
  rw [inner_lineDeriv_schwartzToL2, inner_lineDeriv_schwartzToL2,
    SchwartzMap.lineDerivOp_comm_real]

/-- **The `L²` inner product through `H⁻¹`**, for functions on the whole space:
`⟪f, g⟫_{L²} = ⟪f, g⟫_{H⁻¹} + Σᵢ ⟪∂ᵢ f, ∂ᵢ g⟫_{H⁻¹}`. -/
theorem inner_eq_add_sum_lineDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f g : Lp ℝ 2 (μ.restrict (⊤ : Opens E))) :
    ⟪f, g⟫ = ⟪HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ f, HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ g⟫ +
      ∑ i, ⟪lineDeriv μ (⊤ : Opens E) ℝ (b i) f, lineDeriv μ (⊤ : Opens E) ℝ (b i) g⟫ := by
  refine congrFun (denseRange_schwartzToL2.equalizer (g := fun g ↦ ⟪f, g⟫)
    (h := fun g ↦ ⟪HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ f, HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ g⟫ +
      ∑ i, ⟪lineDeriv μ (⊤ : Opens E) ℝ (b i) f, lineDeriv μ (⊤ : Opens E) ℝ (b i) g⟫)
    (continuous_const.inner continuous_id)
    ((continuous_const.inner (HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ).continuous).add
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.inner (lineDeriv μ (⊤ : Opens E) ℝ (b i)).continuous))
    (funext fun r ↦ ?_)) g
  obtain ⟨s, rfl⟩ := exists_schwartz_sub_laplacian_eq r
  have hf (r : 𝓢(E, ℝ)) : Integrable (fun x ↦ f x * r x) (μ.restrict (⊤ : Opens E)) :=
    (Lp.memLp f).integrable_mul (memLp_schwartz_top r)
  simp only [Function.comp_apply]
  simp_rw [inner_lineDeriv_schwartzToL2]
  rw [← riesz_schwartzToH1, HkNeg.inner_riesz, HkNeg.ofLp_apply_eq_integral, L2.inner_def,
    Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hf _, ← sub_eq_add_neg]
  have e : ∫ x in (⊤ : Opens E), ⟪f x, (schwartzToH1 μ s : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x⟫ ∂μ =
      ∫ x in (⊤ : Opens E), f x * s x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToH1 (μ := μ) s] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e, ← integral_sub (hf s) (integrable_finsetSum _ fun i _ ↦ hf _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_schwartzToL2 (μ := μ) (s - Δ s)] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm, sub_apply,
    SchwartzMap.laplacian_eq_sum b, sum_apply, mul_sub, Finset.mul_sum]

/-- **The `L²` inner product of fields through divergence and curl**, on the whole space:
`⟪u, w⟫_{L²} = Σᵢ ⟪uᵢ, wᵢ⟫_{H⁻¹} + ⟪div u, div w⟫_{H⁻¹} + ½ Σᵢⱼ ⟪curlᵢⱼ u, curlᵢⱼ w⟫_{H⁻¹}`. -/
theorem inner_eq_divergence_add_curl {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u w : Lp E 2 (μ.restrict (⊤ : Opens E))) :
    ⟪u, w⟫ = ∑ i, ⟪HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpInner _ (b i) u),
        HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpInner _ (b i) w)⟫ +
      ⟪divergence μ (⊤ : Opens E) u, divergence μ (⊤ : Opens E) w⟫ +
      (1 / 2) * ∑ i, ∑ j,
        ⟪curl μ (⊤ : Opens E) (b i) (b j) u,
          curl μ (⊤ : Opens E) (b i) (b j) w⟫ := by
  -- `A i j k l = ⟪∂ᵢ uⱼ, ∂ₖ wₗ⟫`
  let A (i j k l) : ℝ := ⟪lineDeriv μ (⊤ : Opens E) ℝ (b i) (lpInner _ (b j) u),
    lineDeriv μ (⊤ : Opens E) ℝ (b k) (lpInner _ (b l) w)⟫
  have hA (i j k l) : A i j k l = A k j i l := inner_lineDeriv_comm _ _ _ _
  have h1 : ⟪u, w⟫ = ∑ i, ⟪HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpInner _ (b i) u),
      HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpInner _ (b i) w)⟫ + ∑ j, ∑ i, A i j i j := by
    rw [inner_eq_sum_lpInner b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ inner_eq_add_sum_lineDeriv b _ _
  have h2 : ⟪divergence μ (⊤ : Opens E) u, divergence μ (⊤ : Opens E) w⟫ =
      ∑ i, ∑ j, A i i j j := by
    rw [divergence_eq_sum b, divergence_eq_sum b, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have h3 (i j) : ⟪curl μ (⊤ : Opens E) (b i) (b j) u, curl μ (⊤ : Opens E) (b i) (b j) w⟫ =
      A i j i j - A i j j i - A j i i j + A j i j i := by
    rw [curl_eq_sub, curl_eq_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [A]
    ring
  have h4 : ∑ i, ∑ j, A i j j i = ∑ i, ∑ j, A i i j j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hA j i i j
  have h5 : ∑ i, ∑ j, A j i i j = ∑ i, ∑ j, A i i j j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hA j i i j
  have h6 : ∑ i, ∑ j, A i j i j = ∑ j, ∑ i, A i j i j := Finset.sum_comm
  rw [h1, h2]
  simp_rw [h3]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h4, h5, h6]
  ring

end H1Neg

end PDEResLib

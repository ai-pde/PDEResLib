import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.Examples
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrals `∫ e^{2πi x·ξ} c(x, ξ) dξ` with rapid decay in `ξ`

Let `c(x, ξ)` be smooth, let all its derivatives decay faster than every power of `⟨ξ⟩`, and let
them grow at most like a fixed power of `⟨x⟩`. Then `x ↦ ∫ e^{2πi x·ξ} c(x, ξ) dξ` is smooth, and
all its derivatives decay faster than every power of `⟨x⟩`. Both a pseudodifferential operator and
its transpose, applied to Schwartz functions, have this form.

## Main definitions

* `HasRapidDecaySnd M c`: the bounds on `c` just described, uniformly for a family of functions.
* `phaseIntegral c x = ∫ e^{2πi x·ξ} c(x, ξ) dξ`.

## Main results

* `HasRapidDecaySnd.hasSymbolBounds_phaseIntegral`: the integral is smooth, and its derivatives are
  bounded by the same power of `⟨x⟩`.
* `HasRapidDecaySnd.exists_pow_mul_iteratedFDeriv_phaseIntegral_le`: rapid decay of the integral and
  of its derivatives, with uniform constants.

## Implementation notes

The decay in `x` comes from the identity
`⟨x⟩² ∫ e^{2πi x·ξ} c dξ = ∫ e^{2πi x·ξ} (c − (2πi)⁻¹ x·∂_ξ c) dξ`. Each use replaces `c` by a
function of the same kind whose growth in `x` is lower by one power (`phaseStep`).
-/

open MeasureTheory Filter
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

noncomputable section

namespace PDEResLib

/-! ### Derivatives of the phase -/

/-- The character `t ↦ e^{2πit}` is smooth. -/
theorem contDiff_fourierChar : ContDiff ℝ ∞ fun t : ℝ ↦ (𝐞 t : ℂ) := by
  simp only [Real.fourierChar_apply]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp

/-- The norms of the derivatives of `t ↦ e^{2πit}` do not depend on `t`. -/
theorem norm_iteratedFDeriv_fourierChar (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ ↦ (𝐞 t : ℂ)) t‖
      = ‖iteratedFDeriv ℝ n (fun t : ℝ ↦ (𝐞 t : ℂ)) 0‖ := by
  have h1 : (fun s : ℝ ↦ (𝐞 (t + s) : ℂ)) = fun s ↦ (𝐞 t : ℂ) • (𝐞 s : ℂ) := by
    ext s
    simp [AddChar.map_add_eq_mul]
  have h2 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun t : ℝ ↦ (𝐞 t : ℂ)) n t 0
  rw [h1, iteratedFDeriv_const_smul_apply' (contDiff_fourierChar.contDiffAt.of_le
    (by exact_mod_cast le_top)), add_zero] at h2
  rw [← h2, norm_smul, Circle.norm_coe, one_mul]

/-- The derivative of `x ↦ e^{2πi θ(x)}`. -/
theorem hasFDerivAt_fourierChar_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → ℝ} {θ' : X →L[ℝ] ℝ} {x : X} (h : HasFDerivAt θ θ' x) :
    HasFDerivAt (fun x ↦ (𝐞 (θ x) : ℂ))
      ((2 * π * Complex.I * (𝐞 (θ x) : ℂ)) • Complex.ofRealCLM.comp θ') x := by
  refine ((Real.hasDerivAt_fourierChar (θ x)).hasFDerivAt.comp x h).congr_fderiv ?_
  ext u
  simp [mul_comm]

/-- **Integration by parts against a phase**: `∫ e^{2πiθ} ∂ᵥg = −∫ 2πi (∂ᵥθ) e^{2πiθ} g`. -/
theorem integral_fourierChar_smul_fderiv {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {θ : X → ℝ} {g : X → G} {v : X}
    (hθ : Differentiable ℝ θ) (hg : Differentiable ℝ g)
    (h1 : Integrable (fun x ↦ (𝐞 (θ x) : ℂ) • g x) μ)
    (h2 : Integrable (fun x ↦ (𝐞 (θ x) : ℂ) • fderiv ℝ g x v) μ)
    (h3 : Integrable (fun x ↦ (2 * π * Complex.I * fderiv ℝ θ x v : ℂ) • (𝐞 (θ x) : ℂ) • g x) μ) :
    ∫ x, (𝐞 (θ x) : ℂ) • fderiv ℝ g x v ∂μ
      = -∫ x, (2 * π * Complex.I * fderiv ℝ θ x v : ℂ) • (𝐞 (θ x) : ℂ) • g x ∂μ := by
  have hd (x : X) := hasFDerivAt_fourierChar_comp (hθ x).hasFDerivAt
  have h4 (x : X) : fderiv ℝ (fun x ↦ (𝐞 (θ x) : ℂ)) x v • g x
      = (2 * π * Complex.I * fderiv ℝ θ x v : ℂ) • (𝐞 (θ x) : ℂ) • g x := by
    rw [(hd x).fderiv, smul_smul]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring_nf
  simp only [← h4] at h3 ⊢
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℂ) h3 h2 h1
    (fun x _ ↦ (hd x).differentiableAt) fun x _ ↦ hg x

variable {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The derivatives of order at most `n` of `x ↦ e^{2πi x·ξ}` are bounded by powers of `⟨ξ⟩`. -/
theorem exists_norm_iteratedFDeriv_fourierChar_inner_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k ≤ n, ∀ (ξ x : E) (v : Fin k → E),
      ‖iteratedFDeriv ℝ k (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) x v‖
        ≤ C * ∏ i, (‖bracket ξ‖₊ • normSeminorm ℝ E) (v i) := by
  let D (k : ℕ) := ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ (𝐞 t : ℂ)) 0‖
  have hD (k : ℕ) : 0 ≤ D k := norm_nonneg _
  refine ⟨∑ k ∈ Finset.range (n + 1), D k, Finset.sum_nonneg fun k _ ↦ hD k,
    fun k hk ξ x v ↦ ?_⟩
  have h1 : (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) = (fun t : ℝ ↦ (𝐞 t : ℂ)) ∘ innerSL ℝ ξ :=
    funext fun x ↦ by simp [real_inner_comm x ξ]
  have h2 (u : E) : ‖innerSL ℝ ξ u‖ ≤ (‖bracket ξ‖₊ • normSeminorm ℝ E) u :=
    (norm_inner_le_norm ξ u).trans (mul_le_mul_of_nonneg_right
      ((norm_le_bracket ξ).trans (le_abs_self _)) (norm_nonneg _))
  have h3 : D k ≤ ∑ k ∈ Finset.range (n + 1), D k :=
    Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_range.2 (by omega))
  rw [h1, (innerSL ℝ ξ).iteratedFDeriv_comp_right contDiff_fourierChar x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k (fun t : ℝ ↦ (𝐞 t : ℂ)) _)
    fun i ↦ innerSL ℝ ξ (v i)).trans ?_
  rw [norm_iteratedFDeriv_fourierChar]
  gcongr with i
  exact h2 (v i)

/-- Negative powers of the bracket below minus the dimension are integrable. -/
theorem integrable_bracket_rpow [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ}
    (hr : r < -Module.finrank ℝ E) : Integrable fun ξ : E ↦ bracket ξ ^ r := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := -r) (by linarith)
  simpa only [bracket_rpow_eq, neg_neg] using h

/-! ### The class of functions and the integral -/

/-- **A phase costs only powers of `⟨ξ⟩`**: if the functions `⟨ξ i⟩^r N i` have symbol bounds
uniform in `i`, for every `r`, then so do the functions `e^{2πi Lx·ξ i} N i(x)`, when the linear map
`L` is bounded by the seminorms. -/
theorem HasSymbolBounds.fourierChar_inner_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X → ℝ} {p : X → Seminorm ℝ X} {ξ : ι → E} {N : ι → X → G} (hw : ∀ x, 0 ≤ w x)
    (L : X →L[ℝ] E) (hL : ∀ x v, ‖L v‖ ≤ p x v)
    (hN : ∀ r : ℕ, HasSymbolBounds w p fun i x ↦ bracket (ξ i) ^ r • N i x) :
    HasSymbolBounds w p fun i x ↦ (𝐞 ⟪L x, ξ i⟫ : ℂ) • N i x := by
  have hs1 (i : ι) : ContDiff ℝ ∞ fun y : E ↦ (𝐞 ⟪y, ξ i⟫ : ℂ) :=
    contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const)
  have hs2 (i : ι) : ContDiff ℝ ∞ (N i) := by simpa using (hN 0).contDiff i
  refine ⟨fun i ↦ ((hs1 i).comp L.contDiff).smul (hs2 i), fun n ↦ ?_⟩
  obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_fourierChar_inner_le (E := E) n
  obtain ⟨C, hC1, hC⟩ := (hN n).exists_bound hw n
  let B : ℂ →L[ℝ] G →L[ℝ] G := ContinuousLinearMap.lsmul ℝ ℂ
  refine ⟨‖B‖ * (2 * n) ^ n * A * C, fun i x v ↦ ?_⟩
  have hξ := bracket_pos (ξ i)
  have hwx := hw x
  have hp (u : X) : (‖bracket (ξ i)‖₊ • p x) u = bracket (ξ i) * p x u :=
    congrArg (· * p x u) (Real.norm_of_nonneg hξ.le)
  -- The second factor gains the powers of `⟨ξ⟩` that the first factor loses.
  refine (norm_iteratedFDeriv_bilinear_apply_le B ((hs1 i).comp L.contDiff) (hs2 i) (x := x)
    (p := ‖bracket (ξ i)‖₊ • p x) (n := n) (C := A) (D := (bracket (ξ i) ^ n)⁻¹ * (C * w x)) hA0
    (by positivity) (fun k hk v ↦ ?_) (fun k hk v ↦ ?_) v).trans_eq ?_
  · rw [L.iteratedFDeriv_comp_right (hs1 i) x (by exact_mod_cast le_top)]
    refine (hA k hk (ξ i) _ _).trans ?_
    gcongr with j
    exact mul_le_mul_of_nonneg_left (hL x (v j)) (norm_nonneg _)
  · have h := hC k hk i x v
    rw [iteratedFDeriv_const_smul_apply' ((hs2 i).contDiffAt.of_le (by exact_mod_cast le_top)),
      smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    rw [mul_assoc, le_inv_mul_iff₀ (by positivity)]
    refine h.trans ?_
    gcongr with j
    rw [hp]
    exact le_mul_of_one_le_left (apply_nonneg _ _) (one_le_bracket (ξ i))
  · simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp

/-- The functions `c i (x, ξ)` and all their derivatives decay faster than every power of `⟨ξ⟩` and
are bounded by `C ⟨x⟩^M`, with `M` independent of the order and constants independent of `i`. -/
def HasRapidDecaySnd (M : ℝ) (c : ι → E × E → G) : Prop :=
  ∀ N : ℕ, HasSymbolBounds (fun z : E × E ↦ bracket z.1 ^ M * bracket z.2 ^ (-(N : ℝ)))
    (fun _ ↦ normSeminorm ℝ (E × E)) c

omit [InnerProductSpace ℝ E] in
/-- The weights in `HasRapidDecaySnd` are nonnegative. -/
theorem rapidWeight_nonneg (M N : ℝ) (z : E × E) : 0 ≤ bracket z.1 ^ M * bracket z.2 ^ N :=
  mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)

/-- The integral `∫ e^{2πi x·ξ} c(x, ξ) dξ`. -/
def phaseIntegral [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (c : E × E → G)
    (x : E) : G :=
  ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) • c (x, ξ)

/-- The function `⟨x⟩⁻² (c − (2πi)⁻¹ x·∂_ξ c)`. It has the same integral against `e^{2πi x·ξ}` as
`c`, and it grows more slowly in `x`. -/
def phaseStep (c : E × E → G) (z : E × E) : G :=
  bracket z.1 ^ (-2 : ℝ) • (c z - (2 * π * Complex.I)⁻¹ • fderiv ℝ c z (0, z.1))

namespace HasRapidDecaySnd

variable {M : ℝ} {c : ι → E × E → G}

/-- The functions of the family are smooth. -/
theorem contDiff (hc : HasRapidDecaySnd M c) (i : ι) : ContDiff ℝ ∞ (c i) :=
  (hc 0).contDiff i

/-- Comparison of the growth in `x`. -/
theorem mono {M' : ℝ} (hc : HasRapidDecaySnd M c) (h : M ≤ M') : HasRapidDecaySnd M' c :=
  fun N ↦ (hc N).mono_weight (rapidWeight_nonneg M _) (A := 1) fun z ↦ by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (bracket_rpow_mono h) (bracket_rpow_nonneg _ _)

/-- `phaseStep` lowers the growth in `x` by one. -/
protected theorem phaseStep (hc : HasRapidDecaySnd M c) :
    HasRapidDecaySnd (M - 1) fun i ↦ phaseStep (c i) := by
  intro N
  have h0 := rapidWeight_nonneg (E := E) M (-(N : ℝ))
  have hb (z : E × E) := one_le_bracket z.1
  have h3 := (hc N).fderiv_clm_apply h0 hb (.inr ℝ E E) (.fst ℝ E E) (by simp [Prod.norm_def])
    (fun z ↦ norm_le_bracket z.1) fun _ v ↦ norm_fst_le v
  let A : G →L[ℝ] G := ((2 * π * Complex.I : ℂ)⁻¹ • ContinuousLinearMap.id ℂ G).restrictScalars ℝ
  have h4 (z : E × E) := mul_nonneg (h0 z) (bracket_pos z.1).le
  have h5 := ((hc N).mono_weight h0 (A := 1) fun z ↦ by
    rw [one_mul]
    exact le_mul_of_one_le_right (h0 z) (hb z)).sub (h3.clm_comp A h4) h4
  have h6 := hasSymbolBounds_bracket_rpow_clm (ι := ι) (-2) (.fst ℝ E E)
  refine (h6.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h5 (fun z ↦ bracket_rpow_nonneg _ _)
    h4).mono_weight (fun z ↦ mul_nonneg (bracket_rpow_nonneg _ _) (h4 z)) (A := 1) fun z ↦ ?_
  rw [show M - 1 = -2 + (M + 1) by ring, Real.rpow_add (bracket_pos _),
    Real.rpow_add_one (bracket_pos _).ne']
  exact le_of_eq (by simp only [ContinuousLinearMap.coe_fst']; ring)

/-- The integrand is smooth in `x`. -/
private theorem contDiff_phase_smul (hc : HasRapidDecaySnd M c) (i : ι) (ξ : E) :
    ContDiff ℝ ∞ fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ) :=
  (contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const)).smul
    ((hc.contDiff i).comp (contDiff_id.prodMk contDiff_const))

/-- The functions `x ↦ ⟨ξ⟩ᴺ e^{2πi⟪x, ξ⟫} cᵢ(x, ξ)` have the symbol bounds of weight `⟨x⟩ᴹ`
uniformly in `i` and `ξ`. -/
theorem hasSymbolBounds_bracket_smul_phase (hc : HasRapidDecaySnd M c) (N : ℕ) :
    HasSymbolBounds (fun x : E ↦ bracket x ^ M) (fun _ ↦ normSeminorm ℝ E)
      fun (q : ι × E) x ↦ bracket q.2 ^ (N : ℝ) • (𝐞 ⟪x, q.2⟫ : ℂ) • c q.1 (x, q.2) := by
  simp only [smul_comm (bracket _ ^ (N : ℝ))]
  refine HasSymbolBounds.fourierChar_inner_smul (fun x ↦ bracket_rpow_nonneg x M) (.id ℝ E)
    (fun _ _ ↦ le_rfl) fun r ↦ ?_
  simp only [smul_smul]
  refine (hc (r + N)).smul_prodMk (fun x ↦ bracket_rpow_nonneg x M)
    (fun ξ ↦ bracket_rpow_nonneg ξ _) (c := fun ξ : E ↦ bracket ξ ^ r * bracket ξ ^ (N : ℝ))
    fun ξ ↦ le_of_eq ?_
  have h0 := bracket_pos ξ
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_add h0,
    ← Real.rpow_add h0]
  simp

/-- Bounds for the `x`-derivatives of the integrand `e^{2πi x·ξ} c(x, ξ)`. -/
theorem exists_norm_iteratedFDeriv_phase_smul_le (hc : HasRapidDecaySnd M c) (n N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x ξ, ‖iteratedFDeriv ℝ n (fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ)) x‖
      ≤ C * bracket x ^ M * bracket ξ ^ (-(N : ℝ)) := by
  obtain ⟨C, hC1, hC⟩ := (hc.hasSymbolBounds_bracket_smul_phase N).exists_bound
    (fun x ↦ bracket_rpow_nonneg x M) n
  refine ⟨C, by positivity, fun i x ξ ↦ ?_⟩
  have hx := bracket_rpow_pos x M
  have hξ := bracket_rpow_pos ξ N
  have h := ContinuousMultilinearMap.opNorm_le_bound (by positivity) (hC n le_rfl (i, ξ) x)
  rw [iteratedFDeriv_const_smul_apply' ((hc.contDiff_phase_smul i ξ).contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg hξ.le] at h
  rwa [Real.rpow_neg (bracket_pos ξ).le, ← div_eq_mul_inv, le_div_iff₀' hξ]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The integrand `e^{2πi x·ξ} c(x, ξ)` is integrable in `ξ`. -/
theorem integrable_phase_smul (hc : HasRapidDecaySnd M c) (i : ι) (x : E) :
    Integrable fun ξ ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ) := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_norm_iteratedFDeriv_phase_smul_le 0 (Module.finrank ℝ E + 1)
  refine ((integrable_bracket_rpow (E := E) (r := -((Module.finrank ℝ E + 1 : ℕ) : ℝ))
    (by push_cast; linarith)).const_mul (C * bracket x ^ M)).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun ξ ↦ by simpa using hC i x ξ)
  exact (contDiff_fourierChar.continuous.comp (continuous_const.inner continuous_id)).smul
    ((hc.contDiff i).continuous.comp (Continuous.prodMk_right x))

/-- The integrals `∫ e^{2πi⟪x, ξ⟫} cᵢ(x, ξ) dξ` have the symbol bounds of weight `⟨x⟩ᴹ` uniformly in
`i`. -/
theorem hasSymbolBounds_phaseIntegral [CompleteSpace G] (hc : HasRapidDecaySnd M c) :
    HasSymbolBounds (fun x : E ↦ bracket x ^ M) (fun _ ↦ normSeminorm ℝ E)
      fun i ↦ phaseIntegral (c i) := by
  let N := Module.finrank ℝ E + 1
  have h := (hc.hasSymbolBounds_bracket_smul_phase N).integral (fun x ↦ bracket_rpow_nonneg x M)
    (continuous_bracket_rpow M) (r := fun _ ↦ 1) continuous_const (by simp)
    (integrable_bracket_rpow (r := -(N : ℝ)) (by simp [N])) fun i n x ↦
      ((continuous_iteratedFDeriv_prodMk (((contDiff_bracket_rpow (N : ℝ)).comp contDiff_snd).smul
        ((contDiff_fourierChar.comp (contDiff_fst.inner ℝ contDiff_snd)).smul
          (hc.contDiff i))) n).comp (Continuous.prodMk_right x)).aestronglyMeasurable
  simp only [smul_smul, ← Real.rpow_add (bracket_pos _), neg_add_cancel, Real.rpow_zero,
    one_smul] at h
  exact h

/-- The function `x ↦ ∫ e^{2πi x·ξ} c(x, ξ) dξ` is smooth. -/
theorem contDiff_phaseIntegral [CompleteSpace G] (hc : HasRapidDecaySnd M c) (i : ι) :
    ContDiff ℝ ∞ (phaseIntegral (c i)) :=
  hc.hasSymbolBounds_phaseIntegral.contDiff i

/-- `phaseStep` does not change the integral. -/
theorem phaseIntegral_phaseStep (hc : HasRapidDecaySnd M c) (i : ι) :
    phaseIntegral (PDEResLib.phaseStep (c i)) = phaseIntegral (c i) := by
  ext x
  let e : E → ℂ := fun ξ ↦ (𝐞 ⟪x, ξ⟫ : ℂ)
  let g : E → G := fun ξ ↦ c i (x, ξ)
  have hg (ξ : E) : HasFDerivAt g ((fderiv ℝ (c i) (x, ξ)).comp (.inr ℝ E E)) ξ :=
    ((hc.contDiff i).differentiable (by simp) _).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right x ξ)
  have hI : Integrable fun ξ ↦ e ξ • g ξ := hc.integrable_phase_smul i x
  have hD : Integrable fun ξ ↦ e ξ • fderiv ℝ g ξ x := by
    have h1 : HasRapidDecaySnd M fun i z ↦ fderiv ℝ (c i) z (0, x) := fun N ↦
      ((hc N).fderiv_apply (rapidWeight_nonneg M _) (fun _ ↦ (0, x)) (r := fun _ ↦ ‖x‖)
        fun _ _ ↦ by simp [Prod.norm_def]).mono_weight (A := ‖x‖)
        (fun z ↦ mul_nonneg (rapidWeight_nonneg M _ z) (norm_nonneg x)) fun z ↦ (mul_comm _ _).le
    refine (h1.integrable_phase_smul i x).congr (.of_forall fun ξ ↦ ?_)
    simp [e, (hg ξ).fderiv]
  have hθ (ξ : E) : fderiv ℝ (fun ξ : E ↦ ⟪x, ξ⟫) ξ x = ‖x‖ ^ 2 := by
    rw [show (fun ξ : E ↦ ⟪x, ξ⟫) = innerSL ℝ x from rfl, ContinuousLinearMap.fderiv]
    exact real_inner_self_eq_norm_sq x
  have hibp := integral_fourierChar_smul_fderiv (μ := volume) (θ := fun ξ : E ↦ ⟪x, ξ⟫) (g := g)
    (v := x) (innerSL ℝ x).differentiable (fun ξ ↦ (hg ξ).differentiableAt) hI hD (by
      simp only [hθ]
      exact hI.smul _)
  simp only [hθ, integral_smul] at hibp
  have h3 (ξ : E) : (𝐞 ⟪x, ξ⟫ : ℂ) • PDEResLib.phaseStep (c i) (x, ξ)
      = bracket x ^ (-2 : ℝ) • (e ξ • g ξ - (2 * π * Complex.I)⁻¹ • e ξ • fderiv ℝ g ξ x) := by
    rw [(hg ξ).fderiv]
    simp only [PDEResLib.phaseStep, e, g, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
    rw [smul_comm, smul_sub, smul_comm (2 * π * Complex.I)⁻¹]
  have h4 : (2 * π * Complex.I)⁻¹ * (2 * π * Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ))
      = ((‖x‖ ^ 2 : ℝ) : ℂ) := inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero _
  have hD' : Integrable fun ξ ↦ (2 * π * Complex.I)⁻¹ • e ξ • fderiv ℝ g ξ x := hD.smul _
  unfold phaseIntegral
  simp only [h3]
  rw [integral_smul, integral_sub hI hD', integral_smul, hibp, smul_neg, smul_smul, sub_neg_eq_add]
  have h5 (u : G) : u + ‖x‖ ^ 2 • u = bracket x ^ (2 : ℝ) • u := by
    rw [Real.rpow_two, bracket_sq, add_smul, one_smul]
  rw [h4, Complex.coe_smul, h5, smul_smul, ← Real.rpow_add (bracket_pos x)]
  simp [e, g]

/-- **Rapid decay of the integral.** All derivatives of `x ↦ ∫ e^{2πi x·ξ} c(x, ξ) dξ` decay faster
than every power of `‖x‖`, with constants that do not depend on the index of the family. -/
theorem exists_pow_mul_iteratedFDeriv_phaseIntegral_le [CompleteSpace G]
    (hc : HasRapidDecaySnd M c) (k n : ℕ) :
    ∃ C : ℝ, ∀ i x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (phaseIntegral (c i)) x‖ ≤ C := by
  have h (K : ℕ) : HasRapidDecaySnd (M - K) (fun i ↦ PDEResLib.phaseStep^[K] (c i)) ∧
      ∀ i, phaseIntegral (PDEResLib.phaseStep^[K] (c i)) = phaseIntegral (c i) := by
    induction K with
    | zero => simpa using hc
    | succ K ih =>
      simp only [Function.iterate_succ_apply', Nat.cast_succ, ← sub_sub]
      exact ⟨ih.1.phaseStep, fun i ↦ (ih.1.phaseIntegral_phaseStep i).trans (ih.2 i)⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (k + M)
  obtain ⟨C, hC1, hC⟩ := (h K).1.hasSymbolBounds_phaseIntegral.exists_bound
    (fun x ↦ bracket_rpow_nonneg x _) n
  simp only [(h K).2] at hC
  refine ⟨C, fun i x ↦ ?_⟩
  have hx := bracket_pos x
  have hC0 : 0 ≤ C := by positivity
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (phaseIntegral (c i)) x‖
      ≤ bracket x ^ k * (C * bracket x ^ (M - K)) := by
        gcongr
        exacts [norm_le_bracket x,
          ContinuousMultilinearMap.opNorm_le_bound (by positivity) (hC n le_rfl i x)]
    _ = C * bracket x ^ (k + (M - K)) := by rw [Real.rpow_add hx, Real.rpow_natCast]; ring
    _ ≤ C := mul_le_of_le_one_right hC0
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x) (by linarith))

end HasRapidDecaySnd

end PDEResLib

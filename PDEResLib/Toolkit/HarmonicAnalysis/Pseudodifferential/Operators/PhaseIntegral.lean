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

* `HasRapidDecaySnd.contDiff_phaseIntegral`: the integral is smooth.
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
  -- The derivative `x·∂_ξ c`.
  have h1 := (hc N).fderiv_comp_clm h0 (ContinuousLinearMap.inr ℝ E E) (s := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) fun _ u ↦ by simp [Prod.norm_def]
  have h2 : HasSymbolBounds (fun z : E × E ↦ bracket z.1) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (_ : ι) z ↦ ContinuousLinearMap.fst ℝ E E z :=
    hasSymbolBounds_clm (fun _ ↦ ContinuousLinearMap.fst ℝ E E) zero_le_one
      (fun z ↦ (bracket_pos _).le) (fun _ z ↦ by simpa using norm_le_bracket z.1) fun _ z v ↦ by
        rw [one_mul]
        exact (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) (hb z))
  have h3 := h1.bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] G)) h2
    (fun z ↦ by simpa using h0 z) fun z ↦ (bracket_pos _).le
  let A : G →L[ℝ] G := ((2 * π * Complex.I : ℂ)⁻¹ • ContinuousLinearMap.id ℂ G).restrictScalars ℝ
  have h4 (z : E × E) : 0 ≤ bracket z.1 ^ M * bracket z.2 ^ (-(N : ℝ)) * 1 * bracket z.1 :=
    mul_nonneg (by simpa using h0 z) (bracket_pos _).le
  have h5 := ((hc N).mono_weight h0 (A := 1) fun z ↦ by
    rw [one_mul, mul_one]
    exact le_mul_of_one_le_right (h0 z) (hb z)).sub (h3.clm_comp A h4) h4
  have h6 : HasSymbolBounds (fun z : E × E ↦ bracket z.1 ^ (-2 : ℝ))
      (fun _ ↦ normSeminorm ℝ (E × E)) fun (_ : ι) z ↦ bracket z.1 ^ (-2 : ℝ) :=
    ((hasSymbolBounds_bracket_rpow (E := E) (-2)).reindex fun _ : ι ↦ ()).comp_clm
      (fun ξ ↦ bracket_rpow_nonneg _ _) (fun _ ↦ ContinuousLinearMap.fst ℝ E E) (A := 1)
      (by simp) zero_le_one fun _ z v ↦ by
        rw [bracketSeminorm_apply, one_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hb z))).trans
          (norm_fst_le v)
  refine (h6.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h5 (fun z ↦ bracket_rpow_nonneg _ _)
    h4).mono_weight (fun z ↦ mul_nonneg (bracket_rpow_nonneg _ _) (h4 z)) (A := 1) fun z ↦ ?_
  have h7 : bracket z.1 ^ (M - 1) = bracket z.1 ^ (-2 : ℝ) * (bracket z.1 ^ M * bracket z.1) := by
    rw [← Real.rpow_add_one (bracket_pos _).ne', ← Real.rpow_add (bracket_pos _)]
    ring_nf
  rw [h7]
  exact le_of_eq (by ring)

/-- Bounds for the `x`-derivatives of the integrand `e^{2πi x·ξ} c(x, ξ)`. -/
theorem exists_norm_iteratedFDeriv_phase_smul_le (hc : HasRapidDecaySnd M c) (n N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x ξ, ‖iteratedFDeriv ℝ n (fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ)) x‖
      ≤ C * bracket x ^ M * bracket ξ ^ (-(N : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_fourierChar_inner_le (E := E) n
  obtain ⟨B, hB1, hB⟩ := (hc (N + n)).exists_bound (rapidWeight_nonneg M _) n
  let L : ℂ →L[ℝ] G →L[ℝ] G := ContinuousLinearMap.lsmul ℝ ℂ
  refine ⟨‖L‖ * (2 * n) ^ n * A * B, by positivity, fun i x ξ ↦ ?_⟩
  have hx := bracket_rpow_nonneg x M
  have hξ := bracket_rpow_nonneg ξ (-(N : ℝ))
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hp (u : E) : (‖bracket ξ‖₊ • normSeminorm ℝ E) u = bracket ξ * ‖u‖ := by
    change ‖bracket ξ‖ * ‖u‖ = _
    rw [Real.norm_of_nonneg (bracket_pos ξ).le]
  have hsm : ContDiff ℝ ∞ fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ) :=
    contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const)
  have hw := rapidWeight_nonneg M (-((N + n : ℕ) : ℝ)) (x, ξ)
  refine (norm_iteratedFDeriv_bilinear_apply_le L (f := fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ))
    (g := fun x ↦ c i (x, ξ)) hsm ((hc.contDiff i).comp (contDiff_id.prodMk contDiff_const))
    (p := ‖bracket ξ‖₊ • normSeminorm ℝ E) (D := B * (bracket x ^ M * bracket ξ
      ^ (-((N + n : ℕ) : ℝ)))) hA0 (by positivity) (fun k hk ↦ hA k hk ξ x) (fun k hk v ↦ ?_)
    v).trans_eq ?_
  · rw [iteratedFDeriv_prodMk_left (hc.contDiff i)]
    refine (hB k hk i (x, ξ) _).trans ?_
    gcongr with j
    rw [hp]
    have := one_le_bracket ξ
    calc normSeminorm ℝ (E × E) (ContinuousLinearMap.inl ℝ E E (v j)) = ‖v j‖ := by simp
      _ ≤ bracket ξ * ‖v j‖ := le_mul_of_one_le_left (norm_nonneg _) this
  · have h1 : bracket ξ ^ (-(N : ℝ)) = bracket ξ ^ (-((N + n : ℕ) : ℝ)) * bracket ξ ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (bracket_pos ξ)]
      simp
    simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    ring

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

/-- Domination of the `x`-derivatives of the integrand, locally uniformly in `x`. -/
private theorem exists_dominated (hc : HasRapidDecaySnd M c) (i : ι) (n : ℕ) (x₀ : E) :
    ∃ s ∈ 𝓝 x₀, ∃ b : E → ℝ, Integrable b ∧ ∀ ξ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ)) x‖ ≤ b ξ := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_norm_iteratedFDeriv_phase_smul_le n (Module.finrank ℝ E + 1)
  refine ⟨{x | C * bracket x ^ M < C * bracket x₀ ^ M + 1},
    (isOpen_lt (continuous_const.mul (continuous_bracket_rpow M)) continuous_const).mem_nhds
      (by simp), _, (integrable_bracket_rpow (E := E) (r := -((Module.finrank ℝ E + 1 : ℕ) : ℝ))
    (by push_cast; linarith)).const_mul (C * bracket x₀ ^ M + 1), fun ξ x hx ↦
      (hC i x ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (bracket_rpow_nonneg _ _)

/-- The `x`-derivatives of the integrand are measurable in `ξ`. -/
private theorem aestronglyMeasurable_iteratedFDeriv (hc : HasRapidDecaySnd M c) (i : ι) (n : ℕ)
    (x : E) : AEStronglyMeasurable
      (fun ξ ↦ iteratedFDeriv ℝ n (fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ)) x) volume := by
  have h : ContDiff ℝ ∞ fun z : E × E ↦ (𝐞 ⟪z.1, z.2⟫ : ℂ) • c i z :=
    (contDiff_fourierChar.comp (contDiff_fst.inner ℝ contDiff_snd)).smul (hc.contDiff i)
  exact ((continuous_iteratedFDeriv_prodMk h n).comp
    (Continuous.prodMk_right x)).aestronglyMeasurable

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The integrand is smooth in `x`. -/
private theorem contDiff_phase_smul (hc : HasRapidDecaySnd M c) (i : ι) (ξ : E) :
    ContDiff ℝ ∞ fun x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ) :=
  (contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const)).smul
    ((hc.contDiff i).comp (contDiff_id.prodMk contDiff_const))

/-- The function `x ↦ ∫ e^{2πi x·ξ} c(x, ξ) dξ` is smooth. -/
theorem contDiff_phaseIntegral [CompleteSpace G] (hc : HasRapidDecaySnd M c) (i : ι) :
    ContDiff ℝ ∞ (phaseIntegral (c i)) :=
  contDiff_integral_of_dominated (hc.contDiff_phase_smul i)
    (hc.aestronglyMeasurable_iteratedFDeriv i) (hc.exists_dominated i)

/-- The derivatives of the integral grow at most like `⟨x⟩^M`. -/
private theorem exists_norm_iteratedFDeriv_phaseIntegral_le [CompleteSpace G]
    (hc : HasRapidDecaySnd M c) (n : ℕ) :
    ∃ C : ℝ, ∀ i x, ‖iteratedFDeriv ℝ n (phaseIntegral (c i)) x‖ ≤ C * bracket x ^ M := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_norm_iteratedFDeriv_phase_smul_le n (Module.finrank ℝ E + 1)
  have hint := integrable_bracket_rpow (E := E) (r := -((Module.finrank ℝ E + 1 : ℕ) : ℝ))
    (by push_cast; linarith)
  refine ⟨C * ∫ ξ : E, bracket ξ ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)), fun i x ↦ ?_⟩
  have h := iteratedFDeriv_integral_of_dominated (hc.contDiff_phase_smul i)
    (hc.aestronglyMeasurable_iteratedFDeriv i) (hc.exists_dominated i) n x
  change ‖iteratedFDeriv ℝ n (fun x ↦ ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) • c i (x, ξ)) x‖ ≤ _
  rw [h]
  refine (norm_integral_le_of_norm_le (hint.const_mul (C * bracket x ^ M))
    (.of_forall fun ξ ↦ hC i x ξ)).trans_eq ?_
  rw [integral_const_mul]
  ring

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
      simp only [Function.iterate_succ_apply']
      refine ⟨?_, fun i ↦ (ih.1.phaseIntegral_phaseStep i).trans (ih.2 i)⟩
      have := ih.1.phaseStep
      push_cast
      rwa [← sub_sub]
  obtain ⟨h1, h2⟩ := h (k + ⌈|M|⌉₊)
  obtain ⟨C, hC⟩ := h1.exists_norm_iteratedFDeriv_phaseIntegral_le n
  refine ⟨max C 0, fun i x ↦ ?_⟩
  have h3 := hC i x
  rw [h2] at h3
  have hx := bracket_pos x
  have h4 : bracket x ^ (M - (k + ⌈|M|⌉₊ : ℕ)) ≤ (bracket x ^ k)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le]
    refine bracket_rpow_mono ?_
    push_cast
    linarith [le_abs_self M, Nat.le_ceil |M|]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (phaseIntegral (c i)) x‖
      ≤ bracket x ^ k * (max C 0 * (bracket x ^ k)⁻¹) := by
        gcongr
        · exact norm_le_bracket x
        · refine h3.trans (mul_le_mul (le_max_left _ _) h4 (bracket_rpow_nonneg _ _)
            (le_max_right _ _))
    _ = max C 0 := by field_simp

end HasRapidDecaySnd

end PDEResLib

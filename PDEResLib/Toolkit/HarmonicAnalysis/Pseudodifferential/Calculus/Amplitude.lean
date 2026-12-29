import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.PhaseIntegral

/-!
# Amplitudes and the regularizing operator for the phase `e^{−2πi y·η}`

The symbols of adjoints and of products of pseudodifferential operators are given by integrals
`∬ e^{−2πi y·η} B(y, η) dy dη` in which `B` and its derivatives grow like a power of `⟨(y, η)⟩`.
Such integrals do not converge absolutely. They are defined by integration by parts: the operator

`L B = ⟨q⟩⁻² B + (2πi)⁻¹ (η·∂_y + y·∂_η)(⟨q⟩⁻² B)`,  `q = (y, η)`,

does not change the integral, and it lowers the growth of `B` by one power.

## Main definitions

* `pairBracket q = (1 + ‖y‖² + ‖η‖²)^{1/2}` for `q = (y, η)`.
* `IsAmplitude M B`: the functions `B i` and all their derivatives are bounded by `C ⟨q⟩^M`.
* `oscStep B`: the function `L B`.

## Main results

* `IsAmplitude.oscStep`: `L` maps growth `M` to growth `M − 1`.
* `HasSymbolBounds.oscStep_prodMk`: the same with parameters.
* `IsAmplitude.integral_oscStep`: `∫ e^{−2πi y·η} L B = ∫ e^{−2πi y·η} B` if `B` is integrable.
-/

open MeasureTheory
open scoped ContDiff Real RealInnerProductSpace FourierTransform

noncomputable section

namespace PDEResLib

/-! ### The bracket of a pair -/

section Bracket

variable {E : Type*} [NormedAddCommGroup E]

/-- The bracket `⟨(y, η)⟩ = (1 + ‖y‖² + ‖η‖²)^{1/2}` of a pair of vectors. -/
def pairBracket (q : E × E) : ℝ :=
  bracket (WithLp.toLp 2 q)

/-- `1 ≤ ⟨q⟩`. -/
theorem one_le_pairBracket (q : E × E) : 1 ≤ pairBracket q :=
  one_le_bracket _

/-- `0 < ⟨q⟩`. -/
theorem pairBracket_pos (q : E × E) : 0 < pairBracket q :=
  bracket_pos _

/-- Powers of `⟨q⟩` are nonnegative. -/
theorem pairBracket_rpow_nonneg (q : E × E) (r : ℝ) : 0 ≤ pairBracket q ^ r :=
  bracket_rpow_nonneg _ _

/-- `⟨q⟩² = 1 + ‖y‖² + ‖η‖²`. -/
theorem pairBracket_sq (q : E × E) : pairBracket q ^ 2 = 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [pairBracket, bracket_sq, WithLp.prod_norm_sq_eq_of_L2, add_assoc]
  rfl

/-- `‖q‖ ≤ ⟨q⟩`, for the maximum norm. -/
theorem norm_le_pairBracket (q : E × E) : ‖q‖ ≤ pairBracket q := by
  refine abs_le_of_sq_le_sq' ?_ (pairBracket_pos q).le |>.2
  rw [pairBracket_sq, Prod.norm_def]
  rcases max_choice ‖q.1‖ ‖q.2‖ with h | h <;> rw [h] <;>
    nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]

/-- `⟨η⟩ ≤ ⟨(y, η)⟩`. -/
theorem bracket_snd_le_pairBracket (q : E × E) : bracket q.2 ≤ pairBracket q := by
  refine abs_le_of_sq_le_sq' ?_ (pairBracket_pos q).le |>.2
  rw [pairBracket_sq, bracket_sq]
  linarith [sq_nonneg ‖q.1‖]

/-- `⟨y⟩ ≤ ⟨(y, η)⟩`. -/
theorem bracket_fst_le_pairBracket (q : E × E) : bracket q.1 ≤ pairBracket q := by
  refine abs_le_of_sq_le_sq' ?_ (pairBracket_pos q).le |>.2
  rw [pairBracket_sq, bracket_sq]
  linarith [sq_nonneg ‖q.2‖]

/-- `⟨(y, η)⟩ ≤ ⟨y⟩ ⟨η⟩`. -/
theorem pairBracket_le_mul (q : E × E) : pairBracket q ≤ bracket q.1 * bracket q.2 := by
  refine abs_le_of_sq_le_sq' ?_ (mul_pos (bracket_pos _) (bracket_pos _)).le |>.2
  rw [pairBracket_sq, mul_pow, bracket_sq, bracket_sq]
  nlinarith [mul_nonneg (sq_nonneg ‖q.1‖) (sq_nonneg ‖q.2‖)]

/-- Powers of `⟨q⟩` are continuous. -/
theorem continuous_pairBracket_rpow (r : ℝ) : Continuous fun q : E × E ↦ pairBracket q ^ r :=
  (continuous_bracket_rpow r).comp (WithLp.prod_continuous_toLp 2 E E)

end Bracket

variable {ι P E H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The Lebesgue measure on `E × E` is a Haar measure. -/
theorem isAddHaarMeasure_volume_prod [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure (E × E)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

/-- Powers of `⟨q⟩` below minus the dimension of `E × E` are integrable. -/
theorem integrable_pairBracket_rpow [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : r < -Module.finrank ℝ (E × E)) :
    Integrable fun q : E × E ↦ pairBracket q ^ r := by
  have := isAddHaarMeasure_volume_prod (E := E)
  have h := (integrable_one_add_norm (E := E × E) (μ := volume) (r := -r) (by linarith)).const_mul
    ((2 : ℝ) ^ (-r))
  refine h.mono' (continuous_pairBracket_rpow r).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have h1 : 1 + ‖q‖ ≤ 2 * pairBracket q := by
    linarith [norm_le_pairBracket q, one_le_pairBracket q]
  have h2 : r ≤ 0 := by
    have : (0 : ℝ) ≤ Module.finrank ℝ (E × E) := by positivity
    linarith
  rw [Real.norm_of_nonneg (pairBracket_rpow_nonneg q r), neg_neg]
  have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 h2
  rw [Real.mul_rpow zero_le_two (pairBracket_pos q).le] at h3
  calc pairBracket q ^ r = 2 ^ (-r) * (2 ^ r * pairBracket q ^ r) := by
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two]
        simp
    _ ≤ 2 ^ (-r) * (1 + ‖q‖) ^ r := by gcongr

/-! ### Amplitudes -/

/-- The functions `B i` are smooth, and all their derivatives are bounded by `C ⟨q⟩^M`, where `C`
depends on the order of the derivative but not on `i`. -/
abbrev IsAmplitude (M : ℝ) (B : ι → E × E → H) : Prop :=
  HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ M) (fun _ ↦ normSeminorm ℝ (E × E)) B

/-- `⟨q⟩^r` is an amplitude of growth `r`. -/
theorem hasSymbolBounds_pairBracket_rpow (r : ℝ) :
    HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ r) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (_ : ι) q ↦ pairBracket q ^ r := by
  let L : E × E →L[ℝ] WithLp 2 (E × E) := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  refine ((hasSymbolBounds_bracket_rpow (E := WithLp 2 (E × E)) r).reindex
    fun _ : ι ↦ ()).comp_clm (fun ξ ↦ bracket_rpow_nonneg _ _) (fun _ ↦ L) (A := 1)
    (fun _ q ↦ by rw [one_mul]; rfl) (norm_nonneg L) fun _ q v ↦ ?_
  rw [bracketSeminorm_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_bracket _))).trans
    (L.le_opNorm v)

/-- The phase `e^{−2πi y·η}` for `q = (y, η)`. -/
def oscPhase (q : E × E) : ℂ :=
  (𝐞 (-⟪q.1, q.2⟫) : ℂ)

/-- The phase has absolute value `1`. -/
theorem norm_oscPhase (q : E × E) : ‖oscPhase q‖ = 1 :=
  Circle.norm_coe _

/-- The phase is continuous. -/
theorem continuous_oscPhase : Continuous (oscPhase : E × E → ℂ) :=
  contDiff_fourierChar.continuous.comp (continuous_fst.inner continuous_snd).neg

/-- The function `⟨q⟩⁻² B + (2πi)⁻¹ (η·∂_y + y·∂_η)(⟨q⟩⁻² B)`. -/
def oscStep (B : E × E → H) (q : E × E) : H :=
  pairBracket q ^ (-2 : ℝ) • B q + (2 * π * Complex.I)⁻¹ •
    fderiv ℝ (fun q ↦ pairBracket q ^ (-2 : ℝ) • B q) q (q.2, q.1)

/-- **Decay gained by `oscStep`, with parameters.** Let `A(p, q)` have weight `w(p) ⟨q⟩^M`, with
respect to seminorms that are comparable to the norm in the directions of `q`. Then `oscStep` in the
variable `q` lowers the exponent `M` by one. -/
theorem HasSymbolBounds.oscStep_prodMk {w : P → ℝ} {r : P × (E × E) → Seminorm ℝ (P × (E × E))}
    {A : ι → P × (E × E) → H} {M : ℝ} (hw : ∀ p, 0 ≤ w p)
    (hr1 : ∀ z u, r z (0, u) ≤ ‖u‖) (hr2 : ∀ z v, ‖v.2‖ ≤ r z v)
    (hA : HasSymbolBounds (fun z ↦ w z.1 * pairBracket z.2 ^ M) r A) :
    HasSymbolBounds (fun z ↦ w z.1 * pairBracket z.2 ^ (M - 1)) r
      fun i z ↦ oscStep (fun q ↦ A i (z.1, q)) z.2 := by
  have h0 (z : P × (E × E)) : 0 ≤ w z.1 * pairBracket z.2 ^ M :=
    mul_nonneg (hw _) (pairBracket_rpow_nonneg _ _)
  have h0' (z : P × (E × E)) : 0 ≤ pairBracket z.2 ^ (-2 : ℝ) := pairBracket_rpow_nonneg _ _
  have h1 : HasSymbolBounds (fun z : P × (E × E) ↦ pairBracket z.2 ^ (-2 : ℝ)) r
      fun (_ : ι) z ↦ pairBracket z.2 ^ (-2 : ℝ) :=
    (hasSymbolBounds_pairBracket_rpow (-2)).comp_clm (fun q ↦ pairBracket_rpow_nonneg _ _)
      (fun _ ↦ ContinuousLinearMap.snd ℝ P (E × E)) (A := 1) (by simp) zero_le_one
      fun _ z v ↦ by simpa using hr2 z v
  have hC := h1.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hA h0' h0
  simp only [ContinuousLinearMap.lsmul_apply] at hC
  have hC0 (z : P × (E × E)) : 0 ≤ pairBracket z.2 ^ (-2 : ℝ) * (w z.1 * pairBracket z.2 ^ M) :=
    mul_nonneg (h0' z) (h0 z)
  -- The derivative in the direction `(η, y)`.
  have h2 := hC.fderiv_comp_clm hC0 (ContinuousLinearMap.inr ℝ P (E × E)) (s := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) fun z u ↦ by simpa using hr1 z u
  let J : P × (E × E) →L[ℝ] E × E :=
    (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E).comp
      (ContinuousLinearMap.snd ℝ P (E × E))
  have hJn (v : P × (E × E)) : ‖J v‖ = ‖v.2‖ := by
    change ‖(v.2.2, v.2.1)‖ = _
    rw [Prod.norm_def, Prod.norm_def, max_comm]
  have h3 : HasSymbolBounds (fun z : P × (E × E) ↦ pairBracket z.2) r fun (_ : ι) z ↦ J z :=
    hasSymbolBounds_clm (fun _ ↦ J) zero_le_one (fun z ↦ (pairBracket_pos _).le)
      (fun _ z ↦ by simpa only [hJn, one_mul] using norm_le_pairBracket z.2) fun _ z v ↦ by
        rw [hJn, one_mul]
        exact (hr2 z v).trans (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_pairBracket _))
  have h4 := h2.bilinear (ContinuousLinearMap.id ℝ (E × E →L[ℝ] H)) h3
    (fun z ↦ by simpa using hC0 z) fun z ↦ (pairBracket_pos _).le
  let c : H →L[ℝ] H := ((2 * π * Complex.I : ℂ)⁻¹ • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  have h5 (z : P × (E × E)) : 0 ≤ pairBracket z.2 ^ (-2 : ℝ) * (w z.1 * pairBracket z.2 ^ M) * 1
      * pairBracket z.2 := mul_nonneg (by simpa using hC0 z) (pairBracket_pos _).le
  have h6 := (hC.mono_weight hC0 (A := 1) fun z ↦ by
    rw [one_mul, mul_one]
    exact le_mul_of_one_le_right (hC0 z) (one_le_pairBracket _)).add (h4.clm_comp c h5)
  have h7 : (fun z : P × (E × E) ↦ w z.1 * pairBracket z.2 ^ (M - 1)) = fun z ↦
      pairBracket z.2 ^ (-2 : ℝ) * (w z.1 * pairBracket z.2 ^ M) * 1 * pairBracket z.2 := by
    ext z
    have h8 : pairBracket z.2 ^ (M - 1)
        = pairBracket z.2 ^ (-2 : ℝ) * (pairBracket z.2 ^ M * pairBracket z.2) := by
      rw [← Real.rpow_add_one (pairBracket_pos _).ne', ← Real.rpow_add (pairBracket_pos _)]
      ring_nf
    rw [h8]
    ring
  rw [h7]
  convert h6 using 3 with i z
  have h9 : HasFDerivAt (fun q ↦ pairBracket q ^ (-2 : ℝ) • A i (z.1, q))
      ((fderiv ℝ (fun z : P × (E × E) ↦ pairBracket z.2 ^ (-2 : ℝ) • A i z) z).comp
        (ContinuousLinearMap.inr ℝ P (E × E))) z.2 :=
    ((hC.contDiff i).differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2)
  rw [oscStep, h9.fderiv]
  rfl

namespace IsAmplitude

variable {M : ℝ} {B : ι → E × E → H}

/-- `oscStep` lowers the growth of an amplitude by one power. -/
protected theorem oscStep (hB : IsAmplitude M B) : IsAmplitude (M - 1) fun i ↦ oscStep (B i) := by
  have h1 : HasSymbolBounds (fun z : E × (E × E) ↦ (1 : ℝ) * pairBracket z.2 ^ M)
      (fun _ ↦ normSeminorm ℝ (E × (E × E))) fun i z ↦ B i z.2 :=
    hB.comp_clm (fun q ↦ pairBracket_rpow_nonneg _ _)
      (fun _ ↦ ContinuousLinearMap.snd ℝ E (E × E)) (A := 1) (by simp) zero_le_one
      fun _ z v ↦ by simpa using norm_snd_le v
  have h2 := h1.oscStep_prodMk (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun z u ↦ by simp [Prod.norm_def]) fun z v ↦ norm_snd_le v
  exact h2.comp_clm (fun z ↦ mul_nonneg zero_le_one (pairBracket_rpow_nonneg _ _))
    (fun _ ↦ ContinuousLinearMap.inr ℝ E (E × E)) (A := 1) (by simp) zero_le_one
    fun _ z v ↦ by simp [Prod.norm_def]

/-- Comparison of the growth of amplitudes. -/
theorem mono {M' : ℝ} (hB : IsAmplitude M B) (h : M ≤ M') : IsAmplitude M' B :=
  hB.mono_weight (fun q ↦ pairBracket_rpow_nonneg _ _) (A := 1) fun q ↦ by
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pairBracket q) h

/-- Bilinear expressions in amplitudes; the growth exponents add. -/
theorem bilinear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M' : ℝ} {g : ι → E × E → G} (L : G →L[ℝ] H →L[ℝ] F)
    (hg : HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ M') (fun _ ↦ normSeminorm ℝ (E × E)) g)
    (hB : IsAmplitude M B) : IsAmplitude (M' + M) fun i q ↦ L (g i q) (B i q) := by
  have h := HasSymbolBounds.bilinear L hg hB (fun q ↦ pairBracket_rpow_nonneg _ _)
    fun q ↦ pairBracket_rpow_nonneg _ _
  simpa only [← Real.rpow_add (pairBracket_pos _)] using h

/-- Multiplication by a linear function raises the growth by one power. -/
theorem clm_smul (hB : IsAmplitude M B) (ℓ : E × E →L[ℝ] ℝ) :
    IsAmplitude (1 + M) fun i q ↦ ℓ q • B i q := by
  refine bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (g := fun _ q ↦ ℓ q) ?_ hB
  simp only [Real.rpow_one]
  refine hasSymbolBounds_clm (fun _ ↦ ℓ) (norm_nonneg ℓ) (fun q ↦ (pairBracket_pos q).le)
    (fun _ q ↦ (ℓ.le_opNorm q).trans (by gcongr; exact norm_le_pairBracket q)) fun _ q v ↦ ?_
  refine (ℓ.le_opNorm v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg v) (one_le_pairBracket q))
    (norm_nonneg ℓ)

/-- Directional derivatives of amplitudes. -/
protected theorem fderiv_apply (hB : IsAmplitude M B) (v : E × E) :
    IsAmplitude M fun i q ↦ fderiv ℝ (B i) q v :=
  (HasSymbolBounds.fderiv_apply hB (fun _ ↦ pairBracket_rpow_nonneg _ _) (fun _ ↦ v)
    (r := fun _ ↦ ‖v‖) fun _ _ ↦ le_rfl).mono_weight
    (fun _ ↦ mul_nonneg (pairBracket_rpow_nonneg _ _) (norm_nonneg v)) (A := ‖v‖)
    fun _ ↦ (mul_comm _ _).le

/-- `⟨q⟩⁻² B` for an amplitude `B`. -/
theorem pairBracket_smul (hB : IsAmplitude M B) :
    IsAmplitude (-2 + M) fun i q ↦ pairBracket q ^ (-2 : ℝ) • B i q :=
  bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hasSymbolBounds_pairBracket_rpow (-2)) hB

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An amplitude that decays faster than `⟨q⟩^{−dim}` is integrable against the phase. -/
theorem integrable_oscPhase_smul (hB : IsAmplitude M B) (hM : M < -Module.finrank ℝ (E × E))
    (i : ι) : Integrable fun q ↦ oscPhase q • B i q := by
  obtain ⟨C, hC⟩ := hB.norm_le
  refine ((integrable_pairBracket_rpow hM).const_mul C).mono'
    (continuous_oscPhase.smul (hB.contDiff i).continuous).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [norm_smul, norm_oscPhase, one_mul]
  exact hC i q

/-- Integration by parts in one direction `v`, for a linear function `ℓ` which vanishes on `v` and
is minus the derivative of `−y·η` in the direction `v`. -/
private theorem integral_clm_smul_fderiv (hB : IsAmplitude M B)
    (hM : M + 2 < -Module.finrank ℝ (E × E)) (i : ι) (ℓ : E × E →L[ℝ] ℝ) (v : E × E)
    (hv : ℓ v = 0) (hℓ : ∀ q, fderiv ℝ (fun q : E × E ↦ -⟪q.1, q.2⟫) q v = -ℓ q) :
    ∫ q, oscPhase q • ℓ q • fderiv ℝ (B i) q v
      = (2 * π * Complex.I) • ∫ q, oscPhase q • ℓ q ^ 2 • B i q := by
  have := isAddHaarMeasure_volume_prod (E := E)
  have h1 := hB.clm_smul ℓ
  have h2 := h1.clm_smul ℓ
  have h3 : ∀ q, fderiv ℝ (fun q ↦ ℓ q • B i q) q v = ℓ q • fderiv ℝ (B i) q v := fun q ↦ by
    rw [fderiv_fun_smul ℓ.differentiableAt ((hB.contDiff i).differentiable (by simp) q)]
    simp [hv]
  have h4 := integral_fourierChar_smul_fderiv (μ := volume) (θ := fun q : E × E ↦ -⟪q.1, q.2⟫)
    (g := fun q ↦ ℓ q • B i q) (v := v) (differentiable_fst.inner ℝ differentiable_snd).neg
    ((h1.contDiff i).differentiable (by simp)) (h1.integrable_oscPhase_smul (by linarith) i)
    ((h1.fderiv_apply v).integrable_oscPhase_smul (by linarith) i) (by
      refine ((h2.integrable_oscPhase_smul (by linarith) i).smul (-(2 * π * Complex.I))).congr
        (.of_forall fun q ↦ ?_)
      simp only [hℓ, Pi.smul_apply, oscPhase]
      rw [smul_comm _ (𝐞 _ : ℂ), smul_comm _ (𝐞 _ : ℂ)]
      congr 1
      rw [← Complex.coe_smul (ℓ q), smul_smul]
      push_cast
      ring_nf)
  simp only [h3, hℓ] at h4
  change ∫ q, (𝐞 (-⟪q.1, q.2⟫) : ℂ) • ℓ q • fderiv ℝ (B i) q v = _
  rw [h4, ← integral_neg, ← integral_smul]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [oscPhase]
  rw [smul_comm _ (𝐞 _ : ℂ), smul_comm _ (𝐞 _ : ℂ), ← smul_neg]
  congr 1
  rw [← Complex.coe_smul (ℓ q), ← Complex.coe_smul (ℓ q ^ 2), smul_smul, smul_smul, ← neg_smul]
  push_cast
  ring_nf

/-- **`oscStep` does not change the integral** against the phase, if `B` decays faster than
`⟨q⟩^{−dim}`. -/
theorem integral_oscStep (hB : IsAmplitude M B) (hM : M < -Module.finrank ℝ (E × E)) (i : ι) :
    ∫ q, oscPhase q • PDEResLib.oscStep (B i) q = ∫ q, oscPhase q • B i q := by
  let b := stdOrthonormalBasis ℝ E
  let C : E × E → H := fun q ↦ pairBracket q ^ (-2 : ℝ) • B i q
  have hC : IsAmplitude (-2 + M) fun i q ↦ pairBracket q ^ (-2 : ℝ) • B i q := hB.pairBracket_smul
  let ℓ₁ (j) : E × E →L[ℝ] ℝ := (innerSL ℝ (b j)).comp (ContinuousLinearMap.fst ℝ E E)
  let ℓ₂ (j) : E × E →L[ℝ] ℝ := (innerSL ℝ (b j)).comp (ContinuousLinearMap.snd ℝ E E)
  have hθ (q v : E × E) : fderiv ℝ (fun q : E × E ↦ -⟪q.1, q.2⟫) q v
      = -(⟪q.1, v.2⟫ + ⟪v.1, q.2⟫) := by
    rw [fderiv_fun_neg, neg_apply, fderiv_inner_apply ℝ differentiableAt_fst differentiableAt_snd,
      fderiv_fst, fderiv_snd]
    rfl
  have h1 (j) : ∫ q, oscPhase q • ℓ₂ j q • fderiv ℝ C q (b j, 0)
      = (2 * π * Complex.I) • ∫ q, oscPhase q • ℓ₂ j q ^ 2 • C q :=
    hC.integral_clm_smul_fderiv (by linarith) i (ℓ₂ j) (b j, 0) (by simp [ℓ₂])
      fun q ↦ (hθ q _).trans (by simp [ℓ₂])
  have h2 (j) : ∫ q, oscPhase q • ℓ₁ j q • fderiv ℝ C q (0, b j)
      = (2 * π * Complex.I) • ∫ q, oscPhase q • ℓ₁ j q ^ 2 • C q :=
    hC.integral_clm_smul_fderiv (by linarith) i (ℓ₁ j) (0, b j) (by simp [ℓ₁])
      fun q ↦ (hθ q _).trans (by simp [ℓ₁, real_inner_comm])
  have i1 (j) : Integrable fun q ↦ oscPhase q • ℓ₂ j q • fderiv ℝ C q (b j, 0) :=
    ((hC.fderiv_apply (b j, 0)).clm_smul (ℓ₂ j)).integrable_oscPhase_smul (by linarith) i
  have i2 (j) : Integrable fun q ↦ oscPhase q • ℓ₁ j q • fderiv ℝ C q (0, b j) :=
    ((hC.fderiv_apply (0, b j)).clm_smul (ℓ₁ j)).integrable_oscPhase_smul (by linarith) i
  have i3 (ℓ : E × E →L[ℝ] ℝ) : Integrable fun q ↦ oscPhase q • ℓ q ^ 2 • C q := by
    refine (((hC.clm_smul ℓ).clm_smul ℓ).integrable_oscPhase_smul (by linarith) i).congr
      (.of_forall fun q ↦ ?_)
    simp only [C, smul_smul, pow_two, mul_assoc]
  have i4 : Integrable fun q ↦ oscPhase q • C q := hC.integrable_oscPhase_smul (by linarith) i
  have h3 (q : E × E) : fderiv ℝ C q (q.2, q.1) = ∑ j, (ℓ₂ j q • fderiv ℝ C q (b j, 0)
      + ℓ₁ j q • fderiv ℝ C q (0, b j)) := by
    have h4 : (q.2, q.1) = ∑ j, (ℓ₂ j q • (b j, (0 : E)) + ℓ₁ j q • ((0 : E), b j)) := by
      ext
      · simp [Prod.fst_sum, ℓ₂, b.sum_repr' q.2]
      · simp [Prod.snd_sum, ℓ₁, b.sum_repr' q.1]
    conv_lhs => rw [h4, map_sum]
    simp only [map_add, map_smul]
  have h5 : ∫ q, oscPhase q • fderiv ℝ C q (q.2, q.1)
      = (2 * π * Complex.I) • ∫ q, oscPhase q • (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) • C q := by
    have h6 (q : E × E) : (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) • C q
        = ∑ j, (ℓ₂ j q ^ 2 • C q + ℓ₁ j q ^ 2 • C q) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, add_comm]
      simp only [ℓ₁, ℓ₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← b.sum_sq_inner_right]
    simp only [h3, h6, Finset.smul_sum, smul_add]
    have i7 (j) : Integrable fun q ↦ oscPhase q • ℓ₂ j q • fderiv ℝ C q (b j, 0)
        + oscPhase q • ℓ₁ j q • fderiv ℝ C q (0, b j) := (i1 j).add (i2 j)
    have i8 (j) : Integrable fun q ↦ oscPhase q • ℓ₂ j q ^ 2 • C q
        + oscPhase q • ℓ₁ j q ^ 2 • C q := (i3 (ℓ₂ j)).add (i3 (ℓ₁ j))
    rw [integral_finsetSum _ fun j _ ↦ i7 j, integral_finsetSum _ fun j _ ↦ i8 j,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add (i1 j) (i2 j), integral_add (i3 _) (i3 _), h1, h2, smul_add]
  have i5 : Integrable fun q ↦ oscPhase q • fderiv ℝ C q (q.2, q.1) := by
    simp only [h3, Finset.smul_sum, smul_add]
    exact integrable_finsetSum _ fun j _ ↦ (i1 j).add (i2 j)
  have i6 : Integrable fun q ↦ oscPhase q • (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) • C q := by
    refine ((hB.integrable_oscPhase_smul hM i).sub i4).congr (.of_forall fun q ↦ ?_)
    simp only [Pi.sub_apply, ← smul_sub]
    congr 1
    have h7 : B i q = pairBracket q ^ 2 • C q := by
      simp only [C, smul_smul]
      rw [← Real.rpow_two, ← Real.rpow_add (pairBracket_pos q)]
      simp
    rw [h7, pairBracket_sq]
    module
  calc ∫ q, oscPhase q • PDEResLib.oscStep (B i) q
      = ∫ q, (oscPhase q • C q
          + (2 * π * Complex.I)⁻¹ • oscPhase q • fderiv ℝ C q (q.2, q.1)) := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        simp only [PDEResLib.oscStep, smul_add, C]
        rw [smul_comm (oscPhase q) (2 * π * Complex.I)⁻¹]
    _ = (∫ q, oscPhase q • C q) + ∫ q, oscPhase q • (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) • C q := by
        have i9 : Integrable fun q ↦ (2 * π * Complex.I)⁻¹ • oscPhase q
            • fderiv ℝ C q (q.2, q.1) := i5.smul _
        rw [integral_add i4 i9, integral_smul, h5, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
    _ = ∫ q, oscPhase q • B i q := by
        rw [← integral_add i4 i6]
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        have h7 : B i q = pairBracket q ^ 2 • C q := by
          simp only [C, smul_smul]
          rw [← Real.rpow_two, ← Real.rpow_add (pairBracket_pos q)]
          simp
        simp only [h7, pairBracket_sq, ← smul_add]
        congr 1
        module

end IsAmplitude

end PDEResLib

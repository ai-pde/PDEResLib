import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier

/-!
# The adjoint kernel of a convolution operator

For a kernel `K : V → ℂ` on a finite-dimensional real inner product space `V`, the convolution
operator `f ↦ K ⋆ f` (`ConvolutionL2.conv K f x = ∫ K(x − y) f(y) dy`) has formal `L²`-adjoint
`g ↦ K̃ ⋆ g`, where `K̃(z) = conj K(−z)` is the **adjoint kernel** (`CZKernel.adjKernel`).

* `norm_adjKernel`, `continuous_adjKernel`, `differentiable_adjKernel`, `norm_fderiv_adjKernel`:
  `K̃` inherits size, continuity and differentiability (with `‖DK̃(z)‖ = ‖DK(−z)‖`) from `K`, so all
  Calderón–Zygmund kernel hypotheses transfer to the adjoint kernel.
* `adjKernel_fourierInv`: if `K = 𝓕⁻ m` then `K̃ = 𝓕⁻ (conj m)`; the multiplier of the adjoint
  operator is the conjugate multiplier.
* `integral_conv_mul_conj`: the **pairing identity** `∫ (K ⋆ f) conj g = ∫ f conj (K̃ ⋆ g)` for a
  bounded continuous kernel and integrable `f, g` (Fubini).
* `eLpNorm_fourierInv_mul_fourier_le_zero_dim`: the degenerate zero-dimensional case of the
  multiplier estimate `‖𝓕⁻(m 𝓕 f)‖_p ≤ ‖m‖_∞ ‖f‖_p`: on `EuclideanSpace ℝ (Fin 0)` (a single point
  of measure one) `𝓕⁻(m 𝓕 f) = m(0) f`.
-/

open MeasureTheory ConvolutionL2
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable section
namespace CZKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The adjoint kernel `K̃(z) = conj (K (−z))`. -/
def adjKernel (K : V → ℂ) : V → ℂ := fun z ↦ (starRingEnd ℂ) (K (-z))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The adjoint kernel at `z` has the norm of the kernel at `-z`. -/
theorem norm_adjKernel (K : V → ℂ) (z : V) : ‖adjKernel K z‖ = ‖K (-z)‖ := by
  simp [adjKernel]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The adjoint of a continuous kernel is continuous. -/
theorem continuous_adjKernel {K : V → ℂ} (hK : Continuous K) : Continuous (adjKernel K) :=
  Complex.continuous_conj.comp (hK.comp continuous_neg)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- If `K` is differentiable, then `adjKernel K` is differentiable. -/
theorem differentiable_adjKernel [NormedSpace ℝ V] {K : V → ℂ} (hK : Differentiable ℝ K) :
    Differentiable ℝ (adjKernel K) :=
  Complex.conjCLE.differentiable.comp (hK.comp differentiable_id.neg)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- `D K̃ (z) = conj ∘ D K (−z) ∘ (−id)`. -/
theorem hasFDerivAt_adjKernel [NormedSpace ℝ V] {K : V → ℂ} (hK : Differentiable ℝ K) (z : V) :
    HasFDerivAt (adjKernel K)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ K (-z) ∘L (-ContinuousLinearMap.id ℝ V))) z := by
  have h1 : HasFDerivAt (fun z : V ↦ -z) (-ContinuousLinearMap.id ℝ V) z := (hasFDerivAt_id z).neg
  have h2 := (hK (-z)).hasFDerivAt.comp z h1
  exact Complex.conjCLE.hasFDerivAt.comp z h2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- If `K` is differentiable, then the norm of `fderiv ℝ (adjKernel K) z` equals the norm of
`fderiv ℝ K (-z)`. -/
theorem norm_fderiv_adjKernel [NormedSpace ℝ V] {K : V → ℂ} (hK : Differentiable ℝ K) (z : V) :
    ‖fderiv ℝ (adjKernel K) z‖ = ‖fderiv ℝ K (-z)‖ := by
  rw [(hasFDerivAt_adjKernel hK z).fderiv]
  have h : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ K (-z) ∘L (-ContinuousLinearMap.id ℝ V))) =
      ((Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ) : ℂ →L[ℝ] ℂ) ∘L
      (fderiv ℝ K (-z) ∘L (-ContinuousLinearMap.id ℝ V)) :=
    rfl
  rw [h, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp, ContinuousLinearMap.comp_neg,
    norm_neg, ContinuousLinearMap.comp_id]

/-- `conj (𝐞 (−a)) = 𝐞 a`. -/
theorem conj_fourierChar_neg (a : ℝ) :
    (starRingEnd ℂ) ((Real.fourierChar (-a) : Circle) : ℂ) = (Real.fourierChar a : Circle) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- `K̃ = 𝓕⁻(conj m)` when `K = 𝓕⁻ m` (any `m`; the junk values agree too). -/
theorem adjKernel_fourierInv (m : V → ℂ) :
    adjKernel (𝓕⁻ m) = 𝓕⁻ (fun w ↦ (starRingEnd ℂ) (m w)) := by
  funext z
  simp only [adjKernel]
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
  congr 1
  funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, inner_neg_right,
    conj_fourierChar_neg]

/-- The integrand of the pairing identity. -/
theorem integrable_pairing_integrand {K f g : V → ℂ} {M : ℝ} (hKc : Measurable K)
    (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hg : Integrable g) :
    Integrable (Function.uncurry fun x y ↦ K (x - y) * f y * (starRingEnd ℂ) (g x))
      (volume.prod volume) := by
  have hgc : Integrable (fun x ↦ (starRingEnd ℂ) (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have h1 : Integrable (fun z : V × V ↦ (starRingEnd ℂ) (g z.1) * f z.2) (volume.prod volume) :=
    hgc.mul_prod hf
  have hKm : AEStronglyMeasurable (fun z : V × V ↦ K (z.1 - z.2)) (volume.prod volume) :=
    (hKc.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have h2 := h1.bdd_mul hKm (Filter.Eventually.of_forall fun z ↦ hK (z.1 - z.2))
  refine h2.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Function.uncurry]
  ring

/-- `conj (K̃ ⋆ g)(y) = ∫ K(x − y) conj g(x) dx`. -/
theorem conj_conv_adjKernel (K g : V → ℂ) (y : V) :
    (starRingEnd ℂ) (conv (adjKernel K) g y) = ∫ x, K (x - y) * (starRingEnd ℂ) (g x) := by
  unfold conv adjKernel
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_conj, neg_sub]

/-- **Pairing identity**: `∫ (K ∗ f) conj g = ∫ f conj (K̃ ∗ g)` for bounded continuous `K`,
integrable `f, g`. -/
theorem integral_conv_mul_conj {K f g : V → ℂ} {M : ℝ} (hKc : Measurable K) (hK : ∀ x, ‖K x‖ ≤ M)
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x, conv K f x * (starRingEnd ℂ) (g x) =
      ∫ y, f y * (starRingEnd ℂ) (conv (adjKernel K) g y) := by
  have hL : ∀ x, conv K f x * (starRingEnd ℂ) (g x) =
      ∫ y, K (x - y) * f y * (starRingEnd ℂ) (g x) := fun x ↦ by
    unfold conv; rw [integral_mul_const]
  have hR : ∀ y, f y * (starRingEnd ℂ) (conv (adjKernel K) g y) =
      ∫ x, K (x - y) * f y * (starRingEnd ℂ) (g x) := fun y ↦ by
    rw [conj_conv_adjKernel, ← integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [hL, hR]
  exact integral_integral_swap (integrable_pairing_integrand hKc hK hf hg)

/-! ### The zero-dimensional case -/

/-- The zero-dimensional space has volume `1`. -/
theorem volume_univ_zero_dim : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
  have h := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet (μ := volume))
  rw [Set.preimage_univ, volume_pi, Measure.pi_univ] at h
  simp at h
  exact h.symm

/-- The zero-dimensional space has volume `1`, as a real number. -/
theorem measureReal_univ_zero_dim :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
  rw [measureReal_def, volume_univ_zero_dim, ENNReal.toReal_one]

/-- The inner product vanishes in dimension zero. -/
theorem inner_zero_dim (v w : EuclideanSpace ℝ (Fin 0)) : ⟪v, w⟫ = 0 := by
  rw [Subsingleton.elim v 0, inner_zero_left]

/-- On the one-point space every integral is the value at the point. -/
theorem integral_zero_dim (F : EuclideanSpace ℝ (Fin 0) → ℂ) (x : EuclideanSpace ℝ (Fin 0)) :
    ∫ v, F v = F x := by
  rw [integral_unique, measureReal_univ_zero_dim, one_smul]
  exact congrArg F (Subsingleton.elim _ _)

/-- In dimension zero the Fourier transform is the identity. -/
theorem fourier_zero_dim (f : EuclideanSpace ℝ (Fin 0) → ℂ) (w x : EuclideanSpace ℝ (Fin 0)) :
    𝓕 f w = f x := by
  rw [Real.fourier_eq, integral_zero_dim _ x, inner_zero_dim, neg_zero, AddChar.map_zero_eq_one,
    one_smul]

/-- In dimension zero the inverse Fourier transform is the identity. -/
theorem fourierInv_zero_dim (f : EuclideanSpace ℝ (Fin 0) → ℂ) (w x : EuclideanSpace ℝ (Fin 0)) :
    𝓕⁻ f w = f x := by
  rw [Real.fourierInv_eq, integral_zero_dim _ x, inner_zero_dim, AddChar.map_zero_eq_one, one_smul]

/-- The zero-dimensional case: on `EuclideanSpace ℝ (Fin 0)` (one point, `volume univ = 1`) the
multiplier `𝓕⁻(m · 𝓕 f)` is `m 0 * f`, so `‖𝓕⁻(m 𝓕 f)‖_p ≤ C₀ ‖f‖_p` when `|m| ≤ C₀`. -/
theorem eLpNorm_fourierInv_mul_fourier_le_zero_dim {m : EuclideanSpace ℝ (Fin 0) → ℂ} {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (f : EuclideanSpace ℝ (Fin 0) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 f w)) p volume ≤ ENNReal.ofReal C₀ * eLpNorm f p volume := by
  have h : 𝓕⁻ (fun w ↦ m w * 𝓕 f w) = (m 0) • f := by
    funext x
    rw [fourierInv_zero_dim _ x 0, fourier_zero_dim f 0 x, Pi.smul_apply, smul_eq_mul]
  rw [h, eLpNorm_const_smul, ← ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hC₀ 0)) le_rfl

end CZKernel
end

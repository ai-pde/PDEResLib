import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Representative

/-!
# Commutator estimates for the Bessel potential `J^s` in `H^s`

Let `B : F₁ →L[ℂ] F₂ →L[ℂ] F₃` be a continuous `ℂ`-bilinear map of complex Hilbert spaces and
`J^s = BesselPotentialSpace.bessel` the Bessel potential (symbol `⟨ξ⟩ˢ`, `⟨ξ⟩ = bracket ξ`) on
`H^s = H^{s,2}(E; Fᵢ)` (`PDEResLib.BesselPotentialSpace`, built on Mathlib's `MemSobolev`). With
`G₁ = 𝓕f`, `G₂ = 𝓕g` (Mathlib's convention `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`), the commutator
`[J^s, B(f, ·)] g = J^s B(f, g) − B(f, J^s g)` has Fourier transform

  `besselCommConv B s G₁ G₂ (ξ) = ∫ (⟨ξ⟩ˢ − ⟨ξ − η⟩ˢ) B(G₁(η), G₂(ξ − η)) dη`

(the convolution `G₁ ⋆[B] G₂` of `Sobolev/Bessel/Products/Basic.lean` with the weight
`⟨ξ⟩ˢ − ⟨ξ − η⟩ˢ`). By `abs_rpow_bracket_sub_le`,
`|⟨ξ⟩ˢ − ⟨ξ − η⟩ˢ| ≤ s 2ˢ (⟨η⟩ˢ + ⟨η⟩ ⟨ξ − η⟩^{s−1})` for `s ≥ 1`: the commutator costs one
derivative less than the product, which closes `H^s` energy estimates for quasilinear symmetric
hyperbolic systems (Kato–Ponce). This is the continuous counterpart of
`Sobolev/Torus/Commutator.lean`; the scalar commutator is the case
`B = ContinuousLinearMap.mul ℂ ℂ`, `‖B‖ ≤ 1`.

## Main definitions

* `PDEResLib.besselCommConv B s G₁ G₂`: the Fourier side of the commutator, for arbitrary
  functions `G₁ : E → F₁`, `G₂ : E → F₂`.
* `BesselPotentialSpace.besselCommutator B hs u v : H⁰(E; F₃) = L²` for `s > 1 + d/2`
  (`d = dim E`), `u ∈ H^s(E; F₁)`, `v ∈ H^{s−1}(E; F₂)`: the commutator `[J^s, B(u, ·)] v`.

## Main results

* `PDEResLib.eLpNorm_besselCommConv_le` (Fourier side, `s ≥ 1`):
  `‖besselCommConv B s G₁ G₂‖_{L²} ≤ s 2ˢ ‖B‖ (‖G₁‖_{L²(⟨ξ⟩^{2s})} ‖G₂‖_{L¹} +
  ‖⟨ξ⟩ G₁‖_{L¹} ‖G₂‖_{L²(⟨ξ⟩^{2(s−1)})})`.
* `BesselPotentialSpace.norm_besselCommutator_le` (**the commutator estimate**):
  `‖[J^s, B(u, ·)] v‖_{L²} ≤ 2^{s+1} s ‖B‖ C_{E,s−1} ‖u‖_{H^s} ‖v‖_{H^{s−1}}` with the Sobolev
  embedding constant `C_{E,s−1} = (sobolevEmbeddingConst E (s − 1)).toReal`.
* `PDEResLib.besselCommConv_eq_sub`, `BesselPotentialSpace.besselCommConv_fourierRep_ae_eq` and
  `BesselPotentialSpace.besselCommutator_eq`: for `v ∈ H^s` the commutator is
  `J^s B(u, v) − B(u, J^s v)`, on the Fourier side and as elements of `H⁰`.
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The commutator on the Fourier side -/

section Kernel

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
  (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {s : ℝ}

/-- The **commutator on the Fourier side**: for `G₁ = 𝓕f`, `G₂ = 𝓕g`, the Fourier transform of
`[J^s, B(f, ·)] g = J^s B(f, g) − B(f, J^s g)`,
`ξ ↦ ∫ (⟨ξ⟩ˢ − ⟨ξ − η⟩ˢ) B(G₁(η), G₂(ξ − η)) dη`. -/
def besselCommConv (s : ℝ) (G₁ : E → F₁) (G₂ : E → F₂) (ξ : E) : F₃ :=
  ∫ η, ((bracket ξ ^ s - bracket (ξ - η) ^ s : ℝ) : ℂ) • B (G₁ η) (G₂ (ξ - η))

/-- `besselCommConv` depends only on the a.e. classes of `G₁` and `G₂`. -/
theorem besselCommConv_congr {G₁ G₁' : E → F₁} {G₂ G₂' : E → F₂} (h₁ : G₁ =ᵐ[volume] G₁')
    (h₂ : G₂ =ᵐ[volume] G₂') : besselCommConv B s G₁ G₂ = besselCommConv B s G₁' G₂' := by
  funext ξ
  refine integral_congr_ae ?_
  filter_upwards [h₁, (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ).ae_eq_comp h₂]
    with η e₁ e₂
  simp only [Function.comp_apply] at e₂
  rw [e₁, e₂]

/-- If `G₁` is strongly measurable and `G₂` is strongly measurable, then `besselCommConv B s G₁
G₂` is strongly measurable. -/
theorem stronglyMeasurable_besselCommConv (s : ℝ) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : StronglyMeasurable G₁) (hG₂ : StronglyMeasurable G₂) :
    StronglyMeasurable (besselCommConv B s G₁ G₂) := by
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : E × E ↦ ((bracket p.1 ^ s - bracket (p.1 - p.2) ^ s : ℝ) : ℂ) •
      B (G₁ p.2) (G₂ (p.1 - p.2))) ?_
  refine StronglyMeasurable.smul ?_ ?_
  · exact (Complex.continuous_ofReal.comp (((continuous_bracket_rpow s).comp continuous_fst).sub
      ((continuous_bracket_rpow s).comp (continuous_fst.sub continuous_snd)))).stronglyMeasurable
  · have hpair : StronglyMeasurable (fun p : E × E ↦ (G₁ p.2, G₂ (p.1 - p.2))) :=
      (hG₁.comp_measurable measurable_snd).prodMk (hG₂.comp_measurable measurable_sub)
    simpa using B.continuous₂.comp_stronglyMeasurable hpair

/-- Assume `G₁` is almost everywhere strongly measurable with respect to `volume` and `G₂` is
almost everywhere strongly measurable with respect to `volume`. Then `besselCommConv B s G₁ G₂` is
almost everywhere strongly measurable with respect to `volume`. -/
theorem aestronglyMeasurable_besselCommConv (s : ℝ) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : AEStronglyMeasurable G₁ volume) (hG₂ : AEStronglyMeasurable G₂ volume) :
    AEStronglyMeasurable (besselCommConv B s G₁ G₂) volume := by
  rw [besselCommConv_congr B hG₁.ae_eq_mk hG₂.ae_eq_mk]
  exact (stronglyMeasurable_besselCommConv B s hG₁.stronglyMeasurable_mk
    hG₂.stronglyMeasurable_mk).aestronglyMeasurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The weight bound `|⟨ξ⟩ˢ − ⟨ξ − η⟩ˢ| ≤ s 2ˢ (⟨η⟩ˢ + ⟨η⟩ ⟨ξ − η⟩^{s−1})`, in `ℝ≥0∞`. -/
private theorem ofReal_abs_rpow_bracket_sub_le (hs : 1 ≤ s) (ξ η : E) :
    ENNReal.ofReal |bracket ξ ^ s - bracket (ξ - η) ^ s| ≤ ENNReal.ofReal (s * 2 ^ s) *
      (ENNReal.ofReal (bracket η ^ s) + ENNReal.ofReal (bracket η) *
        ENNReal.ofReal (bracket (ξ - η) ^ (s - 1))) := by
  have h := abs_rpow_bracket_sub_le ξ (ξ - η) hs
  have hη := bracket_pos η
  have hd := bracket_pos (ξ - η)
  rw [← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
  rw [sub_sub_cancel, Real.rpow_sub_one hη.ne']
  field

/-- `‖besselCommConv B s G₁ G₂ (ξ)‖ ≤ ‖B‖ ∫ |⟨ξ⟩ˢ − ⟨ξ − η⟩ˢ| ‖G₁(η)‖ ‖G₂(ξ − η)‖ dη`. -/
theorem enorm_besselCommConv_le_lintegral (s : ℝ) (G₁ : E → F₁) (G₂ : E → F₂) (ξ : E) :
    ‖besselCommConv B s G₁ G₂ ξ‖ₑ ≤ ‖B‖ₑ *
      ∫⁻ η, ENNReal.ofReal |bracket ξ ^ s - bracket (ξ - η) ^ s| *
        (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ) := by
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun η ↦ ?_)
  rw [eNorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, mul_left_comm,
    ← mul_assoc ‖B‖ₑ]
  gcongr
  exact B.le_opENorm₂ _ _

/-- The pointwise form of the commutator estimate for a.e.-strongly measurable functions. -/
private theorem enorm_besselCommConv_le_of_aestronglyMeasurable (hs : 1 ≤ s) {G₁ : E → F₁}
    {G₂ : E → F₂} (hG₁ : AEStronglyMeasurable G₁ volume) (hG₂ : AEStronglyMeasurable G₂ volume)
    (ξ : E) :
    ‖besselCommConv B s G₁ G₂ ξ‖ₑ ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
      ((∫⁻ η, ‖G₂ η‖ₑ * (ENNReal.ofReal (bracket (ξ - η) ^ s) * ‖G₁ (ξ - η)‖ₑ)) +
        ∫⁻ η, ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ *
          (ENNReal.ofReal (bracket (ξ - η) ^ (s - 1)) * ‖G₂ (ξ - η)‖ₑ)) := by
  refine (enorm_besselCommConv_le_lintegral B s G₁ G₂ ξ).trans ?_
  rw [mul_comm (ENNReal.ofReal _) ‖B‖ₑ, mul_assoc]
  exact mul_le_mul_right (lintegral_mul_mul_sub_le_of_le_add_mul
    (b := fun η ↦ ENNReal.ofReal (bracket η))
    (c := fun η ↦ ENNReal.ofReal (bracket η ^ (s - 1))) ENNReal.ofReal_ne_top
    (measurable_ofReal_bracket s).aemeasurable hG₁.eNorm hG₂.eNorm
    (ofReal_abs_rpow_bracket_sub_le hs ξ)) _

/-- **Pointwise form of the commutator estimate**, `s ≥ 1`:
`‖besselCommConv B s G₁ G₂ (ξ)‖ ≤ s 2ˢ ‖B‖ (∫ ‖G₂(η)‖ ⟨ξ − η⟩ˢ ‖G₁(ξ − η)‖ dη +
∫ ⟨η⟩ ‖G₁(η)‖ ⟨ξ − η⟩^{s−1} ‖G₂(ξ − η)‖ dη)`. -/
theorem enorm_besselCommConv_le (hs : 1 ≤ s) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : StronglyMeasurable G₁) (hG₂ : StronglyMeasurable G₂) (ξ : E) :
    ‖besselCommConv B s G₁ G₂ ξ‖ₑ ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
      ((∫⁻ η, ‖G₂ η‖ₑ * (ENNReal.ofReal (bracket (ξ - η) ^ s) * ‖G₁ (ξ - η)‖ₑ)) +
        ∫⁻ η, ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ *
          (ENNReal.ofReal (bracket (ξ - η) ^ (s - 1)) * ‖G₂ (ξ - η)‖ₑ)) :=
  enorm_besselCommConv_le_of_aestronglyMeasurable B hs hG₁.aestronglyMeasurable
    hG₂.aestronglyMeasurable ξ

/-- The commutator kernel in the form `∫ (⟨ξ⟩ˢ − ⟨η⟩ˢ) B(G₁(ξ − η), G₂(η)) dη`. -/
theorem besselCommConv_eq_integral_sub (s : ℝ) (G₁ : E → F₁) (G₂ : E → F₂) (ξ : E) :
    besselCommConv B s G₁ G₂ ξ =
      ∫ η, ((bracket ξ ^ s - bracket η ^ s : ℝ) : ℂ) • B (G₁ (ξ - η)) (G₂ η) := by
  rw [besselCommConv, ← integral_sub_left_eq_self _ volume ξ]
  simp only [sub_sub_cancel]

/-- **The commutator estimate on the Fourier side**, `s ≥ 1`:
`‖besselCommConv B s G₁ G₂‖_{L²} ≤ s 2ˢ ‖B‖ (‖G₁‖_{L²(⟨ξ⟩^{2s})} ‖G₂‖_{L¹} +
‖⟨ξ⟩ G₁‖_{L¹} ‖G₂‖_{L²(⟨ξ⟩^{2(s−1)})})`. -/
theorem eLpNorm_besselCommConv_le (hs : 1 ≤ s) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : AEStronglyMeasurable G₁ volume) (hG₂ : AEStronglyMeasurable G₂ volume) :
    eLpNorm (besselCommConv B s G₁ G₂) 2 volume ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
      (eLpNorm G₁ 2 (hsMeasure E s) * (∫⁻ η, ‖G₂ η‖ₑ) +
        (∫⁻ η, ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ) * eLpNorm G₂ 2 (hsMeasure E (s - 1))) := by
  have hw (t : ℝ) := (measurable_ofReal_bracket (E := E) t).aemeasurable (μ := volume)
  rw [eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul s hG₁,
    eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul (s - 1) hG₂, mul_comm _ (∫⁻ η, ‖G₂ η‖ₑ)]
  exact eLpNorm_two_le_of_enorm_le_lintegral_add_lintegral
    (aestronglyMeasurable_besselCommConv B s hG₁ hG₂) hG₂.eNorm ((hw s).mul hG₁.eNorm)
    ((ENNReal.measurable_ofReal.comp continuous_bracket.measurable).aemeasurable.mul hG₁.eNorm)
    ((hw (s - 1)).mul hG₂.eNorm)
    (ae_of_all _ (enorm_besselCommConv_le_of_aestronglyMeasurable B hs hG₁ hG₂))

/-- For `v ∈ H^s`, **the commutator is `J^s B(f, g) − B(f, J^s g)`** on the Fourier side, at every
point where both convolutions exist. -/
theorem besselCommConv_eq_sub {G₁ : E → F₁} {G₂ : E → F₂} {ξ : E}
    (h₁ : ConvolutionExistsAt G₁ G₂ ξ B volume)
    (h₂ : ConvolutionExistsAt G₁ (fun η ↦ ((bracket η ^ s : ℝ) : ℂ) • G₂ η) ξ B volume) :
    besselCommConv B s G₁ G₂ ξ = ((bracket ξ ^ s : ℝ) : ℂ) • (G₁ ⋆[B] G₂) ξ -
      (G₁ ⋆[B] fun η ↦ ((bracket η ^ s : ℝ) : ℂ) • G₂ η) ξ := by
  rw [convolution_def, convolution_def, ← integral_smul, ← integral_sub ?_ h₂.integrable]
  · refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    simp only [map_smul, Complex.ofReal_sub, sub_smul]
  · exact h₁.integrable.smul _

end Kernel

namespace BesselPotentialSpace

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [InnerProductSpace ℂ F₃] [CompleteSpace F₃]
  (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {s : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- If `(Module.finrank ℝ E : ℝ) < 2 * (s - 1)`, then `1` is bounded above by `s`. -/
theorem one_le_of_finrank_lt_sub_one [NormedSpace ℝ E]
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1)) : 1 ≤ s := by linarith

/-- `∫ ⟨ξ⟩ ‖𝓕u(ξ)‖ dξ ≤ C_{E,s−1} ‖u‖_{H^s}` (via `J¹u ∈ H^{s−1}`); no condition on `s` is needed
in `ℝ≥0∞`. -/
theorem lintegral_bracket_mul_enorm_fourierRep_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (u : BesselPotentialSpace E F s 2) :
    ∫⁻ ξ, ENNReal.ofReal (bracket ξ) * ‖fourierRep u ξ‖ₑ ≤
      sobolevEmbeddingConst E (s - 1) * ‖u‖ₑ := by
  rw [← (besselₗᵢ F 1 (s := s)).eNorm_map u, besselₗᵢ_apply]
  refine (lintegral_congr_ae ?_).trans_le (lintegral_enorm_fourierRep_le (bessel F 1 u))
  filter_upwards [fourierRep_bessel 1 u] with ξ hξ
  rw [hξ, eNorm_smul, Real.rpow_one, ← ofReal_norm (bracket ξ : ℂ),
    Complex.norm_of_nonneg (bracket_pos ξ).le]

omit [CompleteSpace F₃] in
/-- For `v ∈ H^s`, **the commutator is `J^s B(u, v) − B(u, J^s v)`** on the Fourier side:
`besselCommConv B s 𝓕u 𝓕v = ⟨ξ⟩ˢ (𝓕u ⋆[B] 𝓕v) − 𝓕u ⋆[B] 𝓕(J^s v)` a.e., for `s > d/2`. -/
theorem besselCommConv_fourierRep_ae_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F₁ s 2) (v : BesselPotentialSpace E F₂ s 2) :
    besselCommConv B s (fourierRep u : E → F₁) (fourierRep v : E → F₂) =ᵐ[volume] fun ξ ↦
      ((bracket ξ ^ s : ℝ) : ℂ) • ((fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)) ξ -
        ((fourierRep u : E → F₁) ⋆[B] (fourierRep (bessel F₂ s v) : E → F₂)) ξ := by
  have hu := integrable_fourierRep hs u
  have hv : MemLp (fourierRep v : E → F₂) 2 volume :=
    (Lp.memLp (fourierRep v)).mono_measure (volume_le_hsMeasure (nonneg_of_finrank_lt hs))
  have hJv : MemLp (fun η ↦ ((bracket η ^ s : ℝ) : ℂ) • fourierRep v η) 2 volume :=
    ((Lp.memLp (fourierRep (bessel F₂ s v))).mono_measure
      (volume_le_hsMeasure (sub_self s).ge)).ae_eq (fourierRep_bessel s v)
  have hc : (fourierRep u : E → F₁) ⋆[B] (fourierRep (bessel F₂ s v) : E → F₂) =
      (fourierRep u : E → F₁) ⋆[B] fun η ↦ ((bracket η ^ s : ℝ) : ℂ) • fourierRep v η :=
    convolution_congr B (ae_eq_refl _) (fourierRep_bessel s v)
  filter_upwards [ae_convolutionExistsAt_of_memLp B hu hv,
    ae_convolutionExistsAt_of_memLp B hu hJv] with ξ h₁ h₂
  simpa [hc] using besselCommConv_eq_sub B h₁ h₂

omit [CompleteSpace F₃] in
/-- `𝓕` of the commutator lies in `L²`. -/
theorem memLp_besselCommConv (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1))
    (u : BesselPotentialSpace E F₁ s 2) (v : BesselPotentialSpace E F₂ (s - 1) 2) :
    MemLp (besselCommConv B s (fourierRep u : E → F₁) (fourierRep v : E → F₂)) 2
      (hsMeasure E 0) := by
  rw [hsMeasure_zero]
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_besselCommConv_le B (one_le_of_finrank_lt_sub_one hs)
      (aestronglyMeasurable_fourierRep u) (aestronglyMeasurable_fourierRep v)).trans_lt ?_)
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) ?_,
      ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top _)⟩)
  · exact (lintegral_enorm_fourierRep_le v).trans_lt (ENNReal.mul_lt_top
      (sobolevEmbeddingConst_lt_top hs) eNorm_lt_top)
  · exact (lintegral_bracket_mul_enorm_fourierRep_le u).trans_lt (ENNReal.mul_lt_top
      (sobolevEmbeddingConst_lt_top hs) eNorm_lt_top)

/-- The **commutator** `[J^s, B(u, ·)] v = J^s B(u, v) − B(u, J^s v) ∈ H⁰(E; F₃) = L²` for
`u ∈ H^s(E; F₁)`, `v ∈ H^{s−1}(E; F₂)`, `s > 1 + d/2`: the element with Fourier transform
`besselCommConv B s 𝓕u 𝓕v` (`fourierRep_besselCommutator`); for `v ∈ H^s` it is
`J^s B(u, v) − B(u, J^s v)` (`besselCommutator_eq`). -/
def besselCommutator (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1))
    (u : BesselPotentialSpace E F₁ s 2) (v : BesselPotentialSpace E F₂ (s - 1) 2) :
    BesselPotentialSpace E F₃ 0 2 :=
  (fourierRepₗᵢ E F₃ 0).symm ((memLp_besselCommConv B hs u v).toLp _)

variable (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1))

/-- `(fourierRep (besselCommutator B hs u v) : E → F₃)` agrees with `besselCommConv B s
(fourierRep u : E → F₁) (fourierRep v : E → F₂)` almost everywhere with respect to `volume`. -/
theorem fourierRep_besselCommutator (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ (s - 1) 2) :
    (fourierRep (besselCommutator B hs u v) : E → F₃) =ᵐ[volume]
      besselCommConv B s (fourierRep u : E → F₁) (fourierRep v : E → F₂) :=
  coeFn_fourierRep_fourierRepₗᵢ_symm_toLp _

/-- **The commutator estimate** (Kato–Ponce type), `s > 1 + d/2`:
`‖[J^s, B(u, ·)] v‖_{L²} ≤ 2^{s+1} s ‖B‖ C_{E,s−1} ‖u‖_{H^s} ‖v‖_{H^{s−1}}`. -/
theorem norm_besselCommutator_le (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ (s - 1) 2) :
    ‖besselCommutator B hs u v‖ ≤
      2 ^ (s + 1) * s * ‖B‖ * (sobolevEmbeddingConst E (s - 1)).toReal * ‖u‖ * ‖v‖ := by
  have s1 := one_le_of_finrank_lt_sub_one hs
  have hC := (sobolevEmbeddingConst_lt_top hs).ne
  have key : eLpNorm (besselCommConv B s (fourierRep u : E → F₁) (fourierRep v : E → F₂)) 2
      (hsMeasure E 0) ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
        (‖u‖ₑ * (sobolevEmbeddingConst E (s - 1) * ‖v‖ₑ) +
          sobolevEmbeddingConst E (s - 1) * ‖u‖ₑ * ‖v‖ₑ) := by
    rw [hsMeasure_zero]
    refine (eLpNorm_besselCommConv_le B s1 (aestronglyMeasurable_fourierRep u)
      (aestronglyMeasurable_fourierRep v)).trans ?_
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← fourierRepₗᵢ_apply, ← fourierRepₗᵢ_apply,
      LinearIsometryEquiv.eNorm_map, LinearIsometryEquiv.eNorm_map]
    gcongr
    · exact lintegral_enorm_fourierRep_le v
    · exact lintegral_bracket_mul_enorm_fourierRep_le u
  change ‖(fourierRepₗᵢ E F₃ 0).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  refine (ENNReal.toReal_mono (by finiteness) key).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, toReal_eNorm,
    ENNReal.toReal_ofReal (show 0 ≤ s * 2 ^ s by positivity)]
  rw [Real.rpow_add_one two_ne_zero]
  ring

/-- **The commutator identity** in `H⁰ = L²`: for `u, v ∈ H^s`, `s > 1 + d/2`,
`[J^s, B(u, ·)] v = J^s B(u, v) − B(u, J^s v)`, with the product `bilinMulCLM` on `H^s` and the
multiplication `bilinMulL2` by `u` on `L²`. -/
theorem besselCommutator_eq (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    besselCommutator B hs u (inclusion F₂ (by linarith) v) =
      inclusion F₃ (sub_self s).ge (bessel F₃ s (bilinMulCLM B (finrank_lt_of_sub_one hs) u v)) -
        bilinMulL2 B (integrable_fourierRep (finrank_lt_of_sub_one hs) u)
          (inclusion F₂ (sub_self s).ge (bessel F₂ s v)) := by
  set hs' := finrank_lt_of_sub_one hs
  refine eq_of_fourierRep_ae_eq ?_
  have hc₁ : besselCommConv B s (fourierRep u : E → F₁)
      (fourierRep (inclusion F₂ (by linarith : s - 1 ≤ s) v) : E → F₂) =
        besselCommConv B s (fourierRep u : E → F₁) (fourierRep v : E → F₂) :=
    besselCommConv_congr B (ae_eq_refl _) (fourierRep_inclusion _ v)
  have hc₂ : (fourierRep u : E → F₁) ⋆[B]
      (fourierRep (inclusion F₂ (sub_self s).ge (bessel F₂ s v)) : E → F₂) =
        (fourierRep u : E → F₁) ⋆[B] (fourierRep (bessel F₂ s v) : E → F₂) :=
    convolution_congr B (ae_eq_refl _) (fourierRep_inclusion _ _)
  filter_upwards [fourierRep_besselCommutator B hs u (inclusion F₂ (by linarith) v),
    fourierRep_sub (inclusion F₃ (sub_self s).ge (bessel F₃ s (bilinMulCLM B hs' u v)))
      (bilinMulL2 B (integrable_fourierRep hs' u) (inclusion F₂ (sub_self s).ge (bessel F₂ s v))),
    fourierRep_inclusion (sub_self s).ge (bessel F₃ s (bilinMulCLM B hs' u v)),
    fourierRep_bessel s (bilinMulCLM B hs' u v), fourierRep_bilinMulCLM B hs' u v,
    fourierRep_bilinMulL2 B (integrable_fourierRep hs' u)
      (inclusion F₂ (sub_self s).ge (bessel F₂ s v)),
    besselCommConv_fourierRep_ae_eq B hs' u v] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, hc₁, h₇, h₂, h₃, h₄, h₅, h₆, hc₂]

end BesselPotentialSpace

end PDEResLib

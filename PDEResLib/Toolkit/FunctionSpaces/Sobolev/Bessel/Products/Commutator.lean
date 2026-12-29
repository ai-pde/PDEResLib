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
    have h := B.continuous₂.comp_stronglyMeasurable hpair
    simpa only [Function.comp_def, Function.uncurry] using h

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
      (ENNReal.ofReal (bracket η ^ s) + ENNReal.ofReal (bracket η ^ (1 : ℝ)) *
        ENNReal.ofReal (bracket (ξ - η) ^ (s - 1))) := by
  have h := abs_rpow_bracket_sub_le ξ (ξ - η) hs
  rw [sub_sub_cancel] at h
  have hne : bracket η ≠ 0 := (bracket_pos η).ne'
  have e : bracket η * bracket η ^ (s - 1) = bracket η ^ s := by
    rw [Real.rpow_sub_one hne, mul_div_cancel₀ _ hne]
  rw [← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
    ← ENNReal.ofReal_add (bracket_rpow_nonneg _ _)
      (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity))]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  rw [Real.rpow_one, ← e]
  ring

/-- **Pointwise form of the commutator estimate**, `s ≥ 1`:
`‖besselCommConv B s G₁ G₂ (ξ)‖ ≤ s 2ˢ ‖B‖ (∫ ‖G₂(η)‖ ⟨ξ − η⟩ˢ ‖G₁(ξ − η)‖ dη +
∫ ⟨η⟩ ‖G₁(η)‖ ⟨ξ − η⟩^{s−1} ‖G₂(ξ − η)‖ dη)`. -/
theorem enorm_besselCommConv_le (hs : 1 ≤ s) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : StronglyMeasurable G₁) (hG₂ : StronglyMeasurable G₂) (ξ : E) :
    ‖besselCommConv B s G₁ G₂ ξ‖ₑ ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
      ((∫⁻ η, ‖G₂ η‖ₑ * (ENNReal.ofReal (bracket (ξ - η) ^ s) * ‖G₁ (ξ - η)‖ₑ)) +
        ∫⁻ η, ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ *
          (ENNReal.ofReal (bracket (ξ - η) ^ (s - 1)) * ‖G₂ (ξ - η)‖ₑ)) := by
  set w : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ s) * ‖G₁ η‖ₑ
  calc ‖besselCommConv B s G₁ G₂ ξ‖ₑ
      ≤ ∫⁻ η, ‖((bracket ξ ^ s - bracket (ξ - η) ^ s : ℝ) : ℂ) • B (G₁ η) (G₂ (ξ - η))‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ η, ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
          (w η * ‖G₂ (ξ - η)‖ₑ + ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ *
            (ENNReal.ofReal (bracket (ξ - η) ^ (s - 1)) * ‖G₂ (ξ - η)‖ₑ)) := by
        refine lintegral_mono fun η ↦ ?_
        rw [eNorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        calc ENNReal.ofReal |bracket ξ ^ s - bracket (ξ - η) ^ s| * ‖B (G₁ η) (G₂ (ξ - η))‖ₑ
            ≤ ENNReal.ofReal (s * 2 ^ s) * (ENNReal.ofReal (bracket η ^ s) +
                ENNReal.ofReal (bracket η ^ (1 : ℝ)) *
                  ENNReal.ofReal (bracket (ξ - η) ^ (s - 1))) *
                (‖B‖ₑ * (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ)) :=
              mul_le_mul' (ofReal_abs_rpow_bracket_sub_le hs ξ η)
                ((B.le_opENorm₂ _ _).trans_eq (mul_assoc _ _ _))
          _ = _ := by simp only [w, Real.rpow_one]; ring
    _ = ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ * ((∫⁻ η, w η * ‖G₂ (ξ - η)‖ₑ) +
          ∫⁻ η, ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ *
            (ENNReal.ofReal (bracket (ξ - η) ^ (s - 1)) * ‖G₂ (ξ - η)‖ₑ)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)]
        congr 1
        exact lintegral_add_left (((measurable_ofReal_bracket s).mul hG₁.eNorm).mul
          (hG₂.eNorm.comp (measurable_const.sub measurable_id))) _
    _ = _ := by rw [lintegral_mul_sub_comm w (fun η ↦ ‖G₂ η‖ₑ) ξ]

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
  have i₁ : ∫⁻ η, ENNReal.ofReal (bracket η) * ‖G₁ η‖ₑ =
      ∫⁻ η, ENNReal.ofReal (bracket η) * ‖hG₁.mk G₁ η‖ₑ :=
    lintegral_congr_ae (hG₁.ae_eq_mk.mono fun η h ↦ by simp only [h])
  have i₂ : ∫⁻ η, ‖G₂ η‖ₑ = ∫⁻ η, ‖hG₂.mk G₂ η‖ₑ :=
    lintegral_congr_ae (hG₂.ae_eq_mk.mono fun η h ↦ by simp only [h])
  rw [besselCommConv_congr B hG₁.ae_eq_mk hG₂.ae_eq_mk, i₁, i₂,
    eLpNorm_congr_ae ((hsMeasure_absolutelyContinuous s).ae_le hG₁.ae_eq_mk),
    eLpNorm_congr_ae ((hsMeasure_absolutelyContinuous (s - 1)).ae_le hG₂.ae_eq_mk)]
  set g₁ := hG₁.mk G₁
  set g₂ := hG₂.mk G₂
  have s₁ : StronglyMeasurable g₁ := hG₁.stronglyMeasurable_mk
  have s₂ : StronglyMeasurable g₂ := hG₂.stronglyMeasurable_mk
  rw [eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul s s₁.aestronglyMeasurable,
    eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul (s - 1) s₂.aestronglyMeasurable]
  set w₁ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ s) * ‖g₁ η‖ₑ
  set v₁ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η) * ‖g₁ η‖ₑ
  set w₂ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ (s - 1)) * ‖g₂ η‖ₑ
  have m₁ : Measurable w₁ := (measurable_ofReal_bracket s).mul s₁.eNorm
  have n₁ : Measurable v₁ :=
    (ENNReal.measurable_ofReal.comp continuous_bracket.measurable).mul s₁.eNorm
  have m₂ : Measurable w₂ := (measurable_ofReal_bracket (s - 1)).mul s₂.eNorm
  calc eLpNorm (besselCommConv B s g₁ g₂) 2 volume
      ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ * eLpNorm (fun ξ ↦ (∫⁻ η, ‖g₂ η‖ₑ * w₁ (ξ - η)) +
          ∫⁻ η, v₁ η * w₂ (ξ - η)) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
          (aestronglyMeasurable_besselCommConv B s s₁.aestronglyMeasurable s₂.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            simpa only [eNorm_eq_self] using enorm_besselCommConv_le B hs s₁ s₂ ξ)
    _ ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
          (eLpNorm (fun ξ ↦ ∫⁻ η, ‖g₂ η‖ₑ * w₁ (ξ - η)) 2 volume +
            eLpNorm (fun ξ ↦ ∫⁻ η, v₁ η * w₂ (ξ - η)) 2 volume) := by
        gcongr
        exact eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ * ((∫⁻ η, ‖g₂ η‖ₑ) * eLpNorm w₁ 2 volume +
          (∫⁻ η, v₁ η) * eLpNorm w₂ 2 volume) := by
        gcongr
        · exact eLpNorm_two_lintegral_mul_sub_le s₂.eNorm.aemeasurable m₁.aemeasurable
        · exact eLpNorm_two_lintegral_mul_sub_le n₁.aemeasurable m₂.aemeasurable
    _ = _ := by ring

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
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1)) : 1 ≤ s := by
  have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  linarith

/-- `∫ ⟨ξ⟩ ‖𝓕u(ξ)‖ dξ ≤ C_{E,s−1} ‖u‖_{H^s}` (via `J¹u ∈ H^{s−1}`); no condition on `s` is needed
in `ℝ≥0∞`. -/
theorem lintegral_bracket_mul_enorm_fourierRep_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (u : BesselPotentialSpace E F s 2) :
    ∫⁻ ξ, ENNReal.ofReal (bracket ξ) * ‖fourierRep u ξ‖ₑ ≤
      sobolevEmbeddingConst E (s - 1) * ‖u‖ₑ := by
  have h := lintegral_enorm_fourierRep_le (bessel F 1 u)
  rw [← (besselₗᵢ F 1 (s := s)).eNorm_map u, besselₗᵢ_apply]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [fourierRep_bessel 1 u] with ξ hξ
  have e : ‖((bracket ξ ^ (1 : ℝ) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (bracket ξ) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (bracket_rpow_nonneg ξ 1),
      Real.rpow_one]
  rw [hξ, eNorm_smul, e]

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
  rw [hc]
  exact besselCommConv_eq_sub B h₁ h₂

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
  set C := sobolevEmbeddingConst E (s - 1)
  have hC : C ≠ ⊤ := (sobolevEmbeddingConst_lt_top hs).ne
  have key : eLpNorm (besselCommConv B s (fourierRep u : E → F₁) (fourierRep v : E → F₂)) 2
      (hsMeasure E 0) ≤ ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ *
        (‖u‖ₑ * (C * ‖v‖ₑ) + C * ‖u‖ₑ * ‖v‖ₑ) := by
    rw [hsMeasure_zero]
    refine (eLpNorm_besselCommConv_le B s1 (aestronglyMeasurable_fourierRep u)
      (aestronglyMeasurable_fourierRep v)).trans ?_
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← fourierRepₗᵢ_apply, ← fourierRepₗᵢ_apply,
      LinearIsometryEquiv.eNorm_map, LinearIsometryEquiv.eNorm_map]
    gcongr
    · exact lintegral_enorm_fourierRep_le v
    · exact lintegral_bracket_mul_enorm_fourierRep_le u
  have e : ENNReal.ofReal (s * 2 ^ s) * ‖B‖ₑ * (‖u‖ₑ * (C * ‖v‖ₑ) + C * ‖u‖ₑ * ‖v‖ₑ) =
      ENNReal.ofReal (2 ^ (s + 1) * s * ‖B‖ * C.toReal * ‖u‖ * ‖v‖) := by
    rw [← ENNReal.ofReal_toReal hC]
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_add_one two_ne_zero]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  rw [e] at key
  change ‖(fourierRepₗᵢ E F₃ 0).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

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

import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Function

/-!
# Spectral support of products

The Fourier support of a product lies in the sum of the supports. We prove it in the form used by
paraproduct calculus: for Schwartz symbols `τ, σ₁, σ₂` with `τ(ξ + η) σ₁(ξ) σ₂(η) = 0` for all
`ξ, η`, and bounded functions `a, b`,

  `𝓕⁻τ ⋆ ((𝓕⁻σ₁ ⋆ a) · (𝓕⁻σ₂ ⋆ b)) = 0`   (`conv_mul_conv_eq_zero`).

Proof: by Fubini the left side at `x` is `∫∫ a(z) b(w) Φ(z, w) dz dw` with
`Φ(z, w) = ∫ K_τ(x − y) K₁(y − z) K₂(y − w) dy`; expanding `K₁, K₂` as Fourier integrals and
integrating in `y` first gives
`Φ(z, w) = ∫∫ τ(ξ + η) σ₁(ξ) σ₂(η) e^{2πi(⟨x − z, ξ⟩ + ⟨x − w, η⟩)} dξ dη = 0`.

The dyadic consequences (with the supports `|ξ| < 2^{k−2}` of `S_{k−3}`,
`2^{k−1} < |η| < 2^{k+1}` of `Δ_k` (`k ≥ 1`), and `|ζ| < 2^{k+3}` of `Δ̃_k`):

* `blockFn_lowPart_mul_blockFn` — `Δ_j(S_{k−3}a · Δ_k b) = 0` unless `|j − k| ≤ 2`;
* `blockFn_blockFn_mul_nearPart` — `Δ_j(Δ_k a · Δ̃_k b) = 0` for `j ≥ k + 5`.
-/

open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace Besov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Auxiliary Fubini and Fourier computations -/

/-- An a.e. bound for an `L^∞` function. -/
theorem exists_ae_norm_le_of_memLp_top {a : V → ℂ} (ha : MemLp a ⊤ volume) :
    ∃ C, ∀ᵐ z ∂(volume : Measure V), ‖a z‖ ≤ C := by
  refine ⟨(eLpNorm a ⊤ volume).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := volume)] with z hz
  rw [eLpNorm_exponent_top ha.aestronglyMeasurable]
  rw [← ofReal_norm] at hz
  exact (ENNReal.ofReal_le_iff_le_toReal (by rw [← eLpNorm_exponent_top ha.aestronglyMeasurable]; exact ha.eLpNorm_ne_top)).1 hz

/-- The convolution in the symmetric form `(K ⋆ a)(y) = ∫ K(y − z) a(z) dz`. -/
theorem conv_apply_eq (K a : V → ℂ) (y : V) :
    (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] a) y = ∫ z, K (y - z) * a z := by
  rw [convolution_eq_swap]; rfl

/-- A Schwartz kernel convolved with an `L^∞` function is in `L^∞`. -/
theorem memLp_top_schwartz_conv (K : 𝓢(V, ℂ)) {a : V → ℂ} (ha : MemLp a ⊤ volume) :
    MemLp ((K : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] a) ⊤ volume := by
  obtain ⟨C, hC⟩ := exists_ae_norm_le_of_memLp_top ha
  have hfun : ((K : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] a) =
      fun y => ∫ z, K (y - z) * a z := funext (conv_apply_eq _ _)
  rw [hfun]
  refine memLp_top_of_bound ?_ ((∫ v, ‖K v‖) * C) (Eventually.of_forall fun y => ?_)
  · exact AEStronglyMeasurable.integral_prod_right'
      (f := fun p : V × V => K (p.1 - p.2) * a p.2)
      ((K.continuous.comp continuous_sub).aestronglyMeasurable.mul ha.aestronglyMeasurable.comp_snd)
  · calc ‖∫ z, K (y - z) * a z‖ ≤ ∫ z, ‖K (y - z)‖ * C := by
          refine norm_integral_le_of_norm_le ((K.integrable.norm.comp_sub_left y).mul_const C) ?_
          filter_upwards [hC] with z hz
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = (∫ v, ‖K v‖) * C := by
          rw [integral_mul_const, integral_sub_left_eq_self (fun v => ‖K v‖)]

/-- Continuity of `r ↦ e^{2πir}` as a complex-valued function. -/
theorem continuous_coe_fourierChar : Continuous fun r : ℝ => (𝐞 r : ℂ) := by
  simp_rw [Real.fourierChar_apply]
  fun_prop

/-- An integrable function times a translated Schwartz function is integrable. -/
theorem integrable_mul_schwartz_sub {G : V → ℂ} (hG : Integrable G volume) (K : 𝓢(V, ℂ))
    (c : V) : Integrable (fun y => G y * K (y - c)) volume :=
  hG.mul_bdd (K.continuous.comp (continuous_sub_right c)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_le_seminorm ℝ K _)

/-- Fubini for a kernel against an `L^∞` function:
`∫ H(y) ∫ L(y − z) a(z) dz dy = ∫ a(z) ∫ H(y) L(y − z) dy dz`. -/
theorem integral_mul_conv_swap {H : V → ℂ} (hH : Integrable H volume) (L : 𝓢(V, ℂ))
    {a : V → ℂ} (ha : MemLp a ⊤ volume) :
    ∫ y, H y * ∫ z, L (y - z) * a z = ∫ z, a z * ∫ y, H y * L (y - z) := by
  obtain ⟨C, hC⟩ := exists_ae_norm_le_of_memLp_top ha
  have h1 : Integrable (fun p : V × V => H p.1 * L (p.1 - p.2)) (volume.prod volume) := by
    have := (hH.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      (L.integrable.comp_neg (μ := volume))).swap
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp [neg_sub]
  have hint : Integrable (fun p : V × V => H p.1 * (L (p.1 - p.2) * a p.2))
      (volume.prod volume) := by
    refine (h1.mul_bdd ha.aestronglyMeasurable.comp_snd (Measure.quasiMeasurePreserving_snd.ae hC)).congr
      (Eventually.of_forall fun p => ?_)
    simp only
    ring
  calc ∫ y, H y * ∫ z, L (y - z) * a z = ∫ y, ∫ z, H y * (L (y - z) * a z) := by
        congr 1; ext y; rw [integral_const_mul]
    _ = ∫ z, ∫ y, H y * (L (y - z) * a z) := integral_integral_swap hint
    _ = ∫ z, a z * ∫ y, H y * L (y - z) := by
        congr 1; ext z; rw [← integral_const_mul]; congr 1; ext y; ring

/-- Expanding a translated inverse Fourier transform and integrating it against `G`. -/
theorem integral_mul_fourierInv_sub {G : V → ℂ} (hG : Integrable G volume) (σ : 𝓢(V, ℂ))
    (c : V) :
    ∫ y, G y * (𝓕⁻ σ : 𝓢(V, ℂ)) (y - c) =
      ∫ ξ, σ ξ * ((𝐞 (-inner ℝ ξ c) : ℂ) * ∫ y, (𝐞 (inner ℝ ξ y) : ℂ) * G y) := by
  have hexp : ∀ y, (𝓕⁻ σ : 𝓢(V, ℂ)) (y - c) = ∫ ξ, (𝐞 (inner ℝ ξ (y - c)) : ℂ) * σ ξ := by
    intro y
    rw [fourierInv_coe, Real.fourierInv_eq]
    simp [Circle.smul_def]
  have hint : Integrable (fun p : V × V => G p.1 * ((𝐞 (inner ℝ p.2 (p.1 - c)) : ℂ) * σ p.2))
      (volume.prod volume) := by
    refine (hG.mul_prod σ.integrable).mono ?_ (Eventually.of_forall fun p => ?_)
    · refine hG.1.comp_fst.mul (Continuous.aestronglyMeasurable ?_)
      exact (continuous_coe_fourierChar.comp (by fun_prop)).mul
        (σ.continuous.comp continuous_snd)
    · simp [Circle.norm_coe]
  calc ∫ y, G y * (𝓕⁻ σ : 𝓢(V, ℂ)) (y - c)
        = ∫ y, ∫ ξ, G y * ((𝐞 (inner ℝ ξ (y - c)) : ℂ) * σ ξ) := by
        exact congrArg (fun f : V → ℂ => ∫ y, f y)
          (funext fun y => by rw [hexp, integral_const_mul])
    _ = ∫ ξ, ∫ y, G y * ((𝐞 (inner ℝ ξ (y - c)) : ℂ) * σ ξ) := integral_integral_swap hint
    _ = _ := by
        apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
        rw [← integral_const_mul, ← integral_const_mul]
        apply integral_congr_ae (ae_of_all _ fun y => ?_)
        rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
        ring

/-- `∫ e^{2πi⟨ζ, y⟩} (𝓕⁻τ)(x − y) dy = e^{2πi⟨ζ, x⟩} τ(ζ)`. -/
theorem integral_fourierChar_mul_fourierInv (τ : 𝓢(V, ℂ)) (x ζ : V) :
    ∫ y, (𝐞 (inner ℝ ζ y) : ℂ) * (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) = (𝐞 (inner ℝ ζ x) : ℂ) * τ ζ := by
  have h1 : τ ζ = ∫ u, (𝐞 (-inner ℝ u ζ) : ℂ) * (𝓕⁻ τ : 𝓢(V, ℂ)) u := by
    have hτ : (𝓕 (𝓕⁻ τ : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = τ := FourierTransform.fourier_fourierInv_eq τ
    conv_lhs => rw [← hτ]
    rw [fourier_coe, Real.fourier_eq]
    simp [Circle.smul_def]
  set F : V → ℂ := fun u => (𝐞 (inner ℝ ζ x) : ℂ) * ((𝐞 (-inner ℝ u ζ) : ℂ) *
    (𝓕⁻ τ : 𝓢(V, ℂ)) u)
  calc ∫ y, (𝐞 (inner ℝ ζ y) : ℂ) * (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) = ∫ y, F (x - y) := by
        apply integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [F, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 4
        rw [inner_sub_left, real_inner_comm x ζ, real_inner_comm y ζ]
        ring
    _ = ∫ u, F u := integral_sub_left_eq_self F volume x
    _ = _ := by rw [integral_const_mul, ← h1]

/-- The kernel identity `∫ K_τ(x − y) K₁(y − z) K₂(y − w) dy = 0`. -/
theorem integral_kernel_triple_eq_zero (τ σ₁ σ₂ : 𝓢(V, ℂ))
    (h : ∀ ξ η, τ (ξ + η) * σ₁ ξ * σ₂ η = 0) (x z w : V) :
    ∫ y, (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z) *
      (𝓕⁻ σ₂ : 𝓢(V, ℂ)) (y - w) = 0 := by
  have hK : Integrable (fun y => (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y)) volume :=
    (𝓕⁻ τ).integrable.comp_sub_left x
  have hG := integrable_mul_schwartz_sub hK (𝓕⁻ σ₂) w
  calc _ = ∫ y, ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * (𝓕⁻ σ₂ : 𝓢(V, ℂ)) (y - w)) *
        (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z) := by
          exact integral_congr_ae (ae_of_all _ fun y => by ring)
    _ = _ := integral_mul_fourierInv_sub hG σ₁ z
    _ = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : σ₁ ξ = 0
      · simp [hξ]
      have hG' : Integrable (fun y => (𝐞 (inner ℝ ξ y) : ℂ) * (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y))
          volume :=
        hK.bdd_mul (c := 1) (continuous_coe_fourierChar.comp
          (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun y => by simp [Circle.norm_coe])
      have hin : ∫ y, (𝐞 (inner ℝ ξ y) : ℂ) * ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) *
          (𝓕⁻ σ₂ : 𝓢(V, ℂ)) (y - w)) = 0 := by
        calc _ = ∫ y, ((𝐞 (inner ℝ ξ y) : ℂ) * (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y)) *
              (𝓕⁻ σ₂ : 𝓢(V, ℂ)) (y - w) := by congr 1; ext y; ring
          _ = _ := integral_mul_fourierInv_sub hG' σ₂ w
          _ = 0 := by
            refine integral_eq_zero_of_ae (Eventually.of_forall fun η => ?_)
            have h3 : ∫ y, (𝐞 (inner ℝ η y) : ℂ) * ((𝐞 (inner ℝ ξ y) : ℂ) *
                (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y)) =
                (𝐞 (inner ℝ (ξ + η) x) : ℂ) * τ (ξ + η) := by
              rw [← integral_fourierChar_mul_fourierInv τ x (ξ + η)]
              congr 1; ext y
              rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left,
                add_comm]
            have h4 : τ (ξ + η) * σ₂ η = 0 := by
              have := h ξ η
              rw [mul_right_comm, mul_eq_zero] at this
              exact this.resolve_right hξ
            simp only [Pi.zero_apply, h3]
            linear_combination ((𝐞 (-inner ℝ η w) : ℂ) * (𝐞 (inner ℝ (ξ + η) x) : ℂ)) * h4
      simp only [Pi.zero_apply, hin, mul_zero]

/-- **Spectral support of a product.** -/
theorem conv_mul_conv_eq_zero (τ σ₁ σ₂ : 𝓢(V, ℂ)) {a b : V → ℂ} (ha : MemLp a ⊤ volume)
    (hb : MemLp b ⊤ volume) (h : ∀ ξ η, τ (ξ + η) * σ₁ ξ * σ₂ η = 0) :
    ((𝓕⁻ τ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun y => ((((𝓕⁻ σ₁ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] a) y) *
        ((((𝓕⁻ σ₂ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b) y)) = 0 := by
  ext x
  have hF₂ := memLp_top_schwartz_conv (𝓕⁻ σ₂) hb
  set F₂ := ((𝓕⁻ σ₂ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b with hF₂def
  have hK : Integrable (fun y => (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y)) volume :=
    (𝓕⁻ τ).integrable.comp_sub_left x
  have hH : Integrable (fun y => (𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * F₂ y) volume :=
    hK.mul_of_top_left hF₂
  rw [Pi.zero_apply, conv_apply_eq]
  calc _ = ∫ y, ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * F₂ y) *
        ∫ z, (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z) * a z := by
        congr 1; ext y; rw [conv_apply_eq]; ring
    _ = ∫ z, a z * ∫ y, ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * F₂ y) * (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z) :=
        integral_mul_conv_swap hH _ ha
    _ = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      have hH' := integrable_mul_schwartz_sub hK (𝓕⁻ σ₁) z
      have : ∫ y, ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * F₂ y) * (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z) = 0 := by
        calc _ = ∫ y, ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z)) *
              ∫ w, (𝓕⁻ σ₂ : 𝓢(V, ℂ)) (y - w) * b w := by
              congr 1; ext y; rw [hF₂def, conv_apply_eq]; ring
          _ = ∫ w, b w * ∫ y, ((𝓕⁻ τ : 𝓢(V, ℂ)) (x - y) * (𝓕⁻ σ₁ : 𝓢(V, ℂ)) (y - z)) *
              (𝓕⁻ σ₂ : 𝓢(V, ℂ)) (y - w) := integral_mul_conv_swap hH' _ hb
          _ = 0 := by
            simp only [integral_kernel_triple_eq_zero τ σ₁ σ₂ h x z, mul_zero, integral_zero]
      simp only [Pi.zero_apply, this, mul_zero]

namespace Cutoff

variable (χ : Cutoff V)

/-- A block of an `L^∞` function is in `L^∞`. -/
theorem memLp_top_blockFn (i : ℕ) {a : V → ℂ} (ha : MemLp a ⊤ volume) :
    MemLp (χ.blockFn i a) ⊤ volume :=
  memLp_top_schwartz_conv (𝓕⁻ (χ.blockSchwartz i)) ha

/-- `Δ_j` commutes with finite sums of `L^∞` functions. -/
theorem blockFn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) ⊤ volume) (j : ℕ) :
    χ.blockFn j (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, χ.blockFn j (f i) := by
  ext x
  simp only [blockFn, Finset.sum_apply, conv_apply_eq, Finset.mul_sum]
  exact integral_finsetSum s fun i hi =>
    ((𝓕⁻ (χ.blockSchwartz j)).integrable.comp_sub_left x).mul_of_top_left (hf i hi)

/-- `Δ_j(Δ_i a · Δ_k b) = 0` when the frequencies of blocks `i` and `k` cannot add up to a
frequency of block `j`. -/
theorem blockFn_blockFn_mul_blockFn_eq_zero {i j k : ℕ}
    (hcond : ∀ ξ η : V, χ.block i ξ ≠ 0 → χ.block k η ≠ 0 → χ.block j (ξ + η) = 0)
    {a b : V → ℂ} (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume) :
    χ.blockFn j (fun y => χ.blockFn i a y * χ.blockFn k b y) = 0 := by
  refine conv_mul_conv_eq_zero (χ.blockSchwartz j) (χ.blockSchwartz i) (χ.blockSchwartz k)
    ha hb fun ξ η => ?_
  simp only [blockSchwartz_apply]
  by_cases h1 : χ.block i ξ = 0
  · simp [h1]
  by_cases h2 : χ.block k η = 0
  · simp [h2]
  simp [hcond ξ η h1 h2]

/-- `Δ_j(S_{k−3}a · Δ_k b) = 0` unless `|j − k| ≤ 2`. -/
theorem blockFn_lowPart_mul_blockFn {j k : ℕ} (hjk : j + 3 ≤ k ∨ k + 3 ≤ j) {a b : V → ℂ}
    (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume) :
    χ.blockFn j (fun y => χ.lowPart k a y * χ.blockFn k b y) = 0 := by
  have hsum : (fun y => χ.lowPart k a y * χ.blockFn k b y) =
      fun y => ∑ i ∈ Finset.range (k - 2), χ.blockFn i a y * χ.blockFn k b y := by
    ext y
    simp [lowPart, Finset.sum_apply, Finset.sum_mul]
  rw [hsum, χ.blockFn_finset_sum (f := fun i y => χ.blockFn i a y * χ.blockFn k b y) _
    (fun i _ => (χ.memLp_top_blockFn i ha).fun_mul (χ.memLp_top_blockFn k hb)) j]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  refine χ.blockFn_blockFn_mul_blockFn_eq_zero (fun ξ η hξ hη => ?_) ha hb
  have h1 := χ.norm_lt_of_block_ne_zero hξ
  have h2 := χ.norm_lt_of_block_ne_zero hη
  have h3 := χ.lt_norm_of_block_ne_zero (by omega) hη
  simp only [show m + 3 - 1 = m + 2 by omega] at h3
  have hi' : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ one_le_two (by omega)
  have e2 : (2 : ℝ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
  have e4 : (2 : ℝ) ^ (m + 3 + 1) = 8 * 2 ^ (m + 1) := by ring
  rcases hjk with hjk | hjk
  · apply χ.block_eq_zero_of_le
    have hj : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ one_le_two (by omega)
    have := norm_sub_le (ξ + η) ξ
    rw [add_sub_cancel_left] at this
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    apply χ.block_succ_eq_zero_of_le
    have hn : (2 : ℝ) ^ (m + 5) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
    have e5 : (2 : ℝ) ^ (m + 5) = 16 * 2 ^ (m + 1) := by ring
    have := norm_add_le ξ η
    linarith

/-- `Δ_j(Δ_k a · Δ̃_k b) = 0` for `j ≥ k + 5`. -/
theorem blockFn_blockFn_mul_nearPart {j k : ℕ} (hjk : k + 5 ≤ j) {a b : V → ℂ}
    (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume) :
    χ.blockFn j (fun y => χ.blockFn k a y * χ.nearPart k b y) = 0 := by
  have hsum : (fun y => χ.blockFn k a y * χ.nearPart k b y) =
      fun y => ∑ i ∈ Finset.Icc (k - 2) (k + 2), χ.blockFn k a y * χ.blockFn i b y := by
    ext y
    simp [nearPart, Finset.sum_apply, Finset.mul_sum]
  rw [hsum, χ.blockFn_finset_sum (f := fun i y => χ.blockFn k a y * χ.blockFn i b y) _
    (fun i _ => (χ.memLp_top_blockFn k ha).fun_mul (χ.memLp_top_blockFn i hb)) j]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  refine χ.blockFn_blockFn_mul_blockFn_eq_zero (fun ξ η hξ hη => ?_) ha hb
  have h1 := χ.norm_lt_of_block_ne_zero hξ
  have h2 := χ.norm_lt_of_block_ne_zero hη
  have hi' : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (k + 3) := pow_le_pow_right₀ one_le_two (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  apply χ.block_succ_eq_zero_of_le
  have hn : (2 : ℝ) ^ (k + 4) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
  have e3 : (2 : ℝ) ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
  have e4 : (2 : ℝ) ^ (k + 4) = 8 * 2 ^ (k + 1) := by ring
  have := norm_add_le ξ η
  have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  linarith

end Cutoff

end Besov

end

import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Embeddings
import PDEResLib.Toolkit.MeasureTheory.Convolution.AssocLp
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Littlewood–Paley blocks of functions

The Besov theory in `Toolkit/Besov` acts on tempered distributions. Products need functions, so
this file works with the blocks as convolutions of functions,

  `Δ_j h = K_j ⋆ h` (`blockFn`),   `S_N h = L_N ⋆ h` (`lowFn`),

with the Schwartz kernels `K_j = 𝓕⁻ θ_j`, `L_N = 𝓕⁻ χ(2^{−N} ·)`, and proves the estimates of
paraproduct calculus for them. `ofFun p hf` is an `L^p` function as a tempered distribution, and
`blockOp_ofFun` identifies the two pictures, so Besov norms of functions are computed from
`blockFn`.

## Main definitions

* `ofFun p hf`; `kernel j`, `lowKernel N`; `blockFn j h`, `lowFn N h`;
* `lowPart k h = ∑_{i ≤ k − 3} Δ_i h` (`S_{k−3} h`, zero for `k ≤ 2`) and
  `nearPart k h = ∑_{|i − k| ≤ 2} Δ_i h`, the pieces of Bony's decomposition
  `fg = ∑_k S_{k−3}f Δ_k g + ∑_k Δ_k f S_{k−3}g + ∑_k Δ_k f Δ̃_k g`.

## Main statements

* `memLp_blockFn`, `eLpNorm_blockFn_le`, `eLpNorm_lowFn_le` — Young's inequality in every `L^r`;
* `blockOp_ofFun`, `distLpNorm_blockOp_ofFun` — agreement with `blockOp`;
* `sum_range_blockFn` — `∑_{j ≤ N} Δ_j h = S_N h`; `blockFn_sum_window` — `Δ_j = Δ_j Δ̃_j`;
* `tendsto_lowFn` — `S_N h → h` in `L^p`, `p < ∞`;

Commutators with Lipschitz functions and derivative bounds are in `Paraproduct/Moments.lean`.
-/

open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace Besov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An `L^p` function as a tempered distribution. -/
def ofFun (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : V → ℂ} (hf : MemLp f p volume) : 𝓢'(V, ℂ) :=
  ((hf.toLp f : Lp ℂ p (volume : Measure V)) : 𝓢'(V, ℂ))

namespace Cutoff

variable (χ : Cutoff V)

/-- The kernel `K_j = 𝓕⁻ θ_j` of the block `Δ_j`. -/
def kernel (j : ℕ) : V → ℂ := ((𝓕⁻ (χ.blockSchwartz j) : 𝓢(V, ℂ)) : V → ℂ)

/-- The kernel `L_N = 𝓕⁻ χ(2^{−N} ·)` of `S_N`. -/
def lowKernel (N : ℕ) : V → ℂ := ((𝓕⁻ (χ.lowSchwartz N) : 𝓢(V, ℂ)) : V → ℂ)

/-- The block `Δ_j h = K_j ⋆ h` of a function. -/
def blockFn (j : ℕ) (h : V → ℂ) : V → ℂ :=
  χ.kernel j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h

/-- The low-frequency part `S_N h = L_N ⋆ h` of a function. -/
def lowFn (N : ℕ) (h : V → ℂ) : V → ℂ :=
  χ.lowKernel N ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h

/-- `S_{k−3} h = ∑_{i ≤ k − 3} Δ_i h` (zero for `k ≤ 2`). -/
def lowPart (k : ℕ) (h : V → ℂ) : V → ℂ := ∑ i ∈ Finset.range (k - 2), χ.blockFn i h

/-- `Δ̃_k h = ∑_{|i − k| ≤ 2} Δ_i h`. -/
def nearPart (k : ℕ) (h : V → ℂ) : V → ℂ := ∑ i ∈ Finset.Icc (k - 2) (k + 2), χ.blockFn i h

variable {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)]

/-! ### Convolution of a Schwartz kernel with an `L^r` function -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Hölder-conjugate exponent of `r ≥ 1`. -/
theorem exists_inv_add_inv_eq_one (r : ℝ≥0∞) [Fact (1 ≤ r)] : ∃ r' : ℝ≥0∞, r⁻¹ + r'⁻¹ = 1 :=
  ⟨(1 - r⁻¹)⁻¹, by rw [inv_inv]; exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)⟩

/-- The convolution integral of a Schwartz kernel and an `L^r` function converges everywhere. -/
theorem convolutionExistsAt_schwartz (K : 𝓢(V, ℂ)) {h : V → ℂ} (hh : MemLp h r volume)
    (x : V) : ConvolutionExistsAt (K : V → ℂ) h x (ContinuousLinearMap.mul ℂ ℂ) volume := by
  obtain ⟨r', hr'⟩ := exists_inv_add_inv_eq_one r
  exact (YoungConvolution.convolutionExistsAt_mulC_iff volume _ _ x).mpr
    (YoungConvolution.convolutionExistsAt_bilin_of_conjugate volume _ hr' (K.memLp r'
      (by rintro rfl; simp at hr') volume)
      hh x)

/-- Linearity of the convolution in a finite sum of Schwartz kernels, pointwise. -/
theorem sum_convolution_schwartz {ι : Type*} (s : Finset ι) (K : ι → 𝓢(V, ℂ)) {h : V → ℂ}
    (hh : MemLp h r volume) (x : V) :
    ∑ i ∈ s, ((K i : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x =
      (((∑ i ∈ s, K i : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x := by
  simp only [convolution_def]
  rw [← integral_finsetSum s fun i _ => convolutionExistsAt_schwartz (K i) hh x]
  congr 1
  ext t
  simp

/-- `‖K ⋆ h‖_r ≤ ‖K‖_1 ‖h‖_r` (Young). -/
theorem eLpNorm_convolution_schwartz_le (K : 𝓢(V, ℂ)) {h : V → ℂ} (hh : MemLp h r volume) :
    eLpNorm ((K : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) r volume ≤
      eLpNorm (K : V → ℂ) 1 volume * eLpNorm h r volume := by
  rw [mul_comm]
  exact YoungConvolution.eLpNorm_convolution_mulC_le_one_left volume
    K.continuous.aestronglyMeasurable hh.aestronglyMeasurable Fact.out

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `(K : V → ℂ)
⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h` belongs to $L^{r}$ with respect to `volume`. -/
theorem memLp_convolution_schwartz (K : 𝓢(V, ℂ)) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp ((K : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) r volume :=
  YoungConvolution.memLp_convolution_mulC volume le_rfl Fact.out (by rw [inv_one, add_comm])
    (K.memLp 1 one_ne_zero volume) hh

/-- The `L¹` norm of the low-frequency kernel does not depend on `N`. -/
theorem eLpNorm_lowKernel (N : ℕ) : eLpNorm (χ.lowKernel N) 1 volume = χ.lowConst 1 := by
  rw [lowKernel, fourierInv_lowSchwartz, FourierSchwartz.eLpNorm_scaledKernel]
  simp [lowConst]

omit [MeasurableSpace V] [BorelSpace V] in
/-- `χ.lowSchwartz N` expands as the sum `∑ j ∈ Finset.range (N + 1), χ.blockSchwartz j`. -/
theorem lowSchwartz_eq_sum (N : ℕ) :
    χ.lowSchwartz N = ∑ j ∈ Finset.range (N + 1), χ.blockSchwartz j := by
  ext ξ
  simp only [lowSchwartz_apply, sum_apply, blockSchwartz_apply]
  rw [← Complex.ofReal_sum, sum_range_block]

/-! ### Approximate identity -/

/-- `∫ L_N = χ(0) = 1`. -/
theorem integral_lowKernel (N : ℕ) : ∫ t, χ.lowKernel N t = 1 := by
  have h := FourierSchwartz.fourier_fourierInv_apply (χ.lowSchwartz N) 0
  rw [Real.fourier_eq] at h
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
  rw [lowKernel, h, lowSchwartz_apply, χ.low_eq_one (by simp), Complex.ofReal_one]

/-- `t ↦ ‖h(· − t) − h‖_p` is measurable. -/
theorem measurable_eLpNorm_translate_sub (hp : p ≠ ⊤) {h : V → ℂ}
    (hh : AEStronglyMeasurable h volume) :
    Measurable fun t : V => eLpNorm (fun x => h (x - t) - h x) p volume := by
  set g := hh.mk h
  have hg : StronglyMeasurable g := hh.stronglyMeasurable_mk
  have heq : (fun t : V => eLpNorm (fun x => h (x - t) - h x) p volume) =
      fun t => eLpNorm (fun x => g (x - t) - g x) p volume := by
    funext t
    refine eLpNorm_congr_ae ?_
    have h1 : (fun x => h (x - t)) =ᵐ[volume] fun x => g (x - t) :=
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp hh.ae_eq_mk
    filter_upwards [h1, hh.ae_eq_mk] with x hx1 hx2
    rw [hx1, hx2]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [heq]
  have hmeas (t : V) : AEStronglyMeasurable (fun x => g (x - t) - g x) volume :=
    ((hg.comp_measurable (measurable_id.sub_const t)).sub hg).aestronglyMeasurable
  simp_rw [fun t => eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas t)]
  refine Measurable.pow_const ?_ _
  refine Measurable.lintegral_prod_right' (f := fun z : V × V => ‖g (z.2 - z.1) - g z.2‖ₑ ^
    p.toReal) ?_
  exact (((hg.measurable.comp (measurable_snd.sub measurable_fst)).sub
    (hg.measurable.comp measurable_snd)).enorm).pow_const _

/-- Change of variables `t = R⁻¹ y` in a lower integral. -/
theorem lintegral_comp_smul_mul {φ : V → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    ∫⁻ t, ENNReal.ofReal (R ^ Module.finrank ℝ V) * φ (R • t) = ∫⁻ y, φ y := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := lintegral_map_equiv φ (Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv
    (μ := (volume : Measure V))
  rw [show ⇑(Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv = (R • · : V → V) from rfl,
    Measure.map_addHaar_smul volume hR.ne', lintegral_smul_measure] at h
  rw [← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hR _).le,
    abs_of_pos (inv_pos.mpr (pow_pos hR _)), mul_inv_cancel₀ (pow_pos hR _).ne',
    ENNReal.ofReal_one, one_mul]

/-- **Minkowski bound for `S_N h − h`**: `‖L_N ⋆ h − h‖_p ≤ ∫ |L_0(y)| ‖h(· − 2^{−N} y) − h‖_p`. -/
theorem eLpNorm_lowFn_sub_le {h : V → ℂ} (hh : MemLp h p volume) (N : ℕ) :
    eLpNorm (χ.lowFn N h - h) p volume ≤
      ∫⁻ y, ‖(𝓕⁻ (χ.lowSchwartz 0) : 𝓢(V, ℂ)) y‖ₑ *
        eLpNorm (fun x => h (x - ((2 : ℝ) ^ N)⁻¹ • y) - h x) p volume := by
  set L : 𝓢(V, ℂ) := 𝓕⁻ (χ.lowSchwartz N) with hL
  set F : V × V → ℂ := fun z => L z.2 * (h (z.1 - z.2) - h z.1) with hF
  have hrepr : χ.lowFn N h - h = fun x => ∫ t, F (x, t) := by
    funext x
    have hint := convolutionExistsAt_schwartz L hh x
    simp only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] at hint
    simp only [Pi.sub_apply, lowFn, convolution_def, ContinuousLinearMap.mul_apply', hF, mul_sub]
    rw [integral_sub hint (L.integrable.mul_const _), integral_mul_const]
    rw [show (∫ t, L t) = 1 from χ.integral_lowKernel N, one_mul]
    rfl
  have hf1 : AEStronglyMeasurable (fun z : V × V => h z.1) (volume.prod volume) :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hf2 : AEStronglyMeasurable (fun z : V × V => h (z.1 - z.2)) (volume.prod volume) :=
    hf1.comp_measurePreserving (measurePreserving_sub_prod volume volume)
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (L.continuous.comp continuous_snd).aestronglyMeasurable.mul (hf2.sub hf1)
  have hmink := MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hFm
    (Fact.out : (1 : ℝ≥0∞) ≤ p)
  rw [hrepr]
  refine hmink.trans (le_of_eq ?_)
  have hsec : ∀ t, eLpNorm (fun x => F (x, t)) p volume =
      ‖L t‖ₑ * eLpNorm (fun x => h (x - t) - h x) p volume := by
    intro t
    rw [show (fun x => F (x, t)) = L t • fun x => h (x - t) - h x by
      funext x; simp [hF]]
    exact eLpNorm_const_smul _ _ _ _
  simp_rw [hsec]
  rw [← lintegral_comp_smul_mul (φ := fun y => ‖(𝓕⁻ (χ.lowSchwartz 0) : 𝓢(V, ℂ)) y‖ₑ *
    eLpNorm (fun x => h (x - ((2 : ℝ) ^ N)⁻¹ • y) - h x) p volume)
    (pow_pos (two_pos : (0 : ℝ) < 2) N)]
  congr 1
  funext t
  rw [hL, fourierInv_lowSchwartz, FourierSchwartz.scaledKernel_apply, enorm_mul,
    inv_smul_smul₀ (pow_pos (two_pos : (0 : ℝ) < 2) N).ne', ← mul_assoc]
  congr 2
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `χ.blockFn j h` belongs to $L^{r}$
with respect to `volume`. -/
theorem memLp_blockFn (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp (χ.blockFn j h) r volume :=
  memLp_convolution_schwartz _ hh

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `χ.lowFn N h` belongs to $L^{r}$ with
respect to `volume`. -/
theorem memLp_lowFn (N : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp (χ.lowFn N h) r volume :=
  memLp_convolution_schwartz _ hh

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then the $L^{r}$ seminorm of `χ.blockFn j
h` for `volume` is bounded above by `χ.blockConst * eLpNorm h r volume`. -/
theorem eLpNorm_blockFn_le (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    eLpNorm (χ.blockFn j h) r volume ≤ χ.blockConst * eLpNorm h r volume :=
  (eLpNorm_convolution_schwartz_le _ hh).trans
    (mul_le_mul_left (χ.eLpNorm_fourierInv_blockSchwartz_le j) _)

/-- `S_N` is bounded on `L^r`, uniformly in `N`. -/
theorem eLpNorm_lowFn_le (N : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    eLpNorm (χ.lowFn N h) r volume ≤ χ.lowConst 1 * eLpNorm h r volume :=
  (eLpNorm_convolution_schwartz_le _ hh).trans (by rw [← lowKernel, eLpNorm_lowKernel])

/-- If `h` belongs to $L^{p}$ with respect to `volume`, then `χ.blockOp j (ofFun p hh)` equals
`ofFun p (χ.memLp_blockFn j hh)`. -/
theorem blockOp_ofFun (j : ℕ) {h : V → ℂ} (hh : MemLp h p volume) :
    χ.blockOp j (ofFun p hh) = ofFun p (χ.memLp_blockFn j hh) := by
  have hconv : χ.kernel j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      ((hh.toLp h : Lp ℂ p (volume : Measure V)) : V → ℂ) = χ.blockFn j h :=
    convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hh.coeFn_toLp
  have hq : MemLp (((𝓕⁻ (χ.blockSchwartz j) : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ,
      volume] ((hh.toLp h : Lp ℂ p (volume : Measure V)) : V → ℂ)) p volume := by
    rw [← kernel, hconv]
    exact χ.memLp_blockFn j hh
  rw [blockOp, ofFun, fourierMultiplierCLM_coe_Lp _ _ hq, ofFun]
  congr 1
  exact MemLp.toLp_congr _ _ (by rw [← kernel, hconv])

/-- If `h` belongs to $L^{p}$ with respect to `volume`, then `distLpNorm p (χ.blockOp j (ofFun p
hh))` equals the $L^{p}$ seminorm of `χ.blockFn j h` for `volume`. -/
theorem distLpNorm_blockOp_ofFun (j : ℕ) {h : V → ℂ} (hh : MemLp h p volume) :
    distLpNorm p (χ.blockOp j (ofFun p hh)) = eLpNorm (χ.blockFn j h) p volume := by
  rw [blockOp_ofFun, ofFun, distLpNorm_coe, Lp.enorm_def,
    eLpNorm_congr_ae (χ.memLp_blockFn j hh).coeFn_toLp]

/-- If `h` belongs to $L^{r}$ with respect to `volume`, then `∑ j` belongs to `Finset.range (N +
1), χ.blockFn j h x = χ.lowFn N h x`. -/
theorem sum_range_blockFn (N : ℕ) {h : V → ℂ} (hh : MemLp h r volume) (x : V) :
    ∑ j ∈ Finset.range (N + 1), χ.blockFn j h x = χ.lowFn N h x := by
  simp only [blockFn, kernel]
  rw [sum_convolution_schwartz _ _ hh x, ← FourierTransform.fourierInv_sum,
    ← lowSchwartz_eq_sum]
  rfl

/-- `Δ_j = Δ_j Δ̃_j` with the window `W j = {j − 1, j, j + 1}`. -/
theorem blockFn_sum_window (j : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    χ.blockFn j (∑ i ∈ window j, χ.blockFn i h) = χ.blockFn j h := by
  obtain ⟨r', hr'⟩ := exists_inv_add_inv_eq_one r
  set M : 𝓢(V, ℂ) := ∑ i ∈ window j, 𝓕⁻ (χ.blockSchwartz i) with hM
  have hsum : (∑ i ∈ window j, χ.blockFn i h) =
      (M : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h := by
    funext x
    rw [Finset.sum_apply]
    exact sum_convolution_schwartz _ _ hh x
  have hF : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
      (𝓕⁻ (χ.blockSchwartz j)) M) = χ.blockSchwartz j := by
    rw [SchwartzMap.fourier_convolution]
    ext ξ
    rw [SchwartzMap.pairing_apply_apply, hM, FourierTransform.fourier_sum]
    simp only [FourierTransform.fourier_fourierInv_eq, sum_apply, blockSchwartz_apply,
      ContinuousLinearMap.mul_apply']
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, block_mul_sum_window]
  have hKM : χ.kernel j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (M : V → ℂ) = χ.kernel j := by
    funext x
    have h1 := congrArg 𝓕⁻ hF
    rw [FourierTransform.fourierInv_fourier_eq] at h1
    rw [kernel, ← SchwartzMap.convolution_apply, h1]
  rw [hsum, blockFn, ← YoungConvolution.convolution_assoc_mulC_of_memLp volume hr'
    (k₁ := χ.kernel j) (𝓕⁻ (χ.blockSchwartz j) : 𝓢(V, ℂ)).integrable (M.memLp r' (by rintro rfl; simp at hr') volume) hh,
    hKM, blockFn]

/-- `S_N h → h` in `L^p` for `p < ∞`. -/
theorem tendsto_lowFn (hp : p ≠ ⊤) {h : V → ℂ} (hh : MemLp h p volume) :
    Tendsto (fun N => eLpNorm (χ.lowFn N h - h) p volume) atTop (𝓝 0) := by
  set K₀ : 𝓢(V, ℂ) := 𝓕⁻ (χ.lowSchwartz 0) with hK₀
  set G : V → ℝ≥0∞ := fun t => eLpNorm (fun x => h (x - t) - h x) p volume with hG
  have hGm : Measurable G := measurable_eLpNorm_translate_sub hp hh.aestronglyMeasurable
  have hG0 : Tendsto G (𝓝 0) (𝓝 0) := PDEResLib.tendsto_eLpNorm_comp_sub_sub Fact.out hp hh
  have hGle : ∀ t, G t ≤ 2 * eLpNorm h p volume := by
    intro t
    have hmp := measurePreserving_sub_right (volume : Measure V) t
    calc G t ≤ eLpNorm (fun x => h (x - t)) p volume + eLpNorm h p volume :=
          eLpNorm_sub_le Fact.out
      _ = 2 * eLpNorm h p volume := by
          rw [show (fun x => h (x - t)) = h ∘ fun x => x - t from rfl,
            eLpNorm_comp_measurePreserving hh.aestronglyMeasurable hmp, two_mul]
  have hlim : Tendsto (fun N : ℕ => ∫⁻ y, ‖K₀ y‖ₑ * G (((2 : ℝ) ^ N)⁻¹ • y)) atTop (𝓝 0) := by
    have hfin : ∫⁻ y, ‖K₀ y‖ₑ * (2 * eLpNorm h p volume) ≠ ⊤ := by
      rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hh.eLpNorm_ne_top)]
      exact ENNReal.mul_ne_top K₀.integrable.2.ne
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hh.eLpNorm_ne_top)
    have hc : ∀ y : V, Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹ • y) atTop (𝓝 0) := by
      intro y
      have h1 : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      simpa using h1.smul_const y
    have := tendsto_lintegral_of_dominated_convergence
      (F := fun (N : ℕ) y => ‖K₀ y‖ₑ * G (((2 : ℝ) ^ N)⁻¹ • y)) (f := fun _ => 0)
      (fun y => ‖K₀ y‖ₑ * (2 * eLpNorm h p volume))
      (fun N => K₀.continuous.measurable.enorm.mul (hGm.comp (measurable_const_smul _)))
      (fun N => Eventually.of_forall fun y => mul_le_mul_right (hGle _) _) hfin
      (Eventually.of_forall fun y => by
        simpa using ENNReal.Tendsto.const_mul (hG0.comp (hc y)) (Or.inr enorm_ne_top))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun N => χ.eLpNorm_lowFn_sub_le hh N

end Cutoff

end Besov

end

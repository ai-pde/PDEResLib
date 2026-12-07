import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.YoungInterpolation

/-!
# Convolution with integrable kernels: Young's inequality and approximate identities

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `G` a real
normed space. This file treats convolution with general integrable kernels `K : E → ℝ`, with
Mathlib's convolution `K ⋆[lsmul ℝ ℝ, μ] g`, `x ↦ ∫ K t • g (x - t) dμ(t)`, for `1 ≤ p ≤ ∞` where
possible. The `Lᵖ` theory of mollifiers (normed `ContDiffBump` kernels) in
`Toolkit/MeasureTheory/Convolution/Mollifier.lean` is the special case of these results.

## Main results

* `PDEResLib.eLpNorm_convolution_lsmul_le`: **Young's inequality** `L¹ ⋆ Lᵖ → Lᵖ` for scalar
  kernels, `‖K ⋆ g‖_p ≤ ‖K‖₁ ‖g‖_p`, `1 ≤ p ≤ ∞`; `PDEResLib.ae_convolutionExistsAt_lsmul` (the
  convolution integral exists a.e.) and `PDEResLib.memLp_convolution_lsmul`.
* `PDEResLib.eLpNorm_convolution_comp_add_sub_le`: the translation modulus of `K ⋆ g` is
  controlled by the `L¹` translation modulus of the kernel,
  `‖(K ⋆ g)(· + h) - K ⋆ g‖_p ≤ ‖K(· + h) - K‖₁ ‖g‖_p`.
* `PDEResLib.tendsto_eLpNorm_comp_sub_sub`: continuity of translations in `Lᵖ`, `p < ∞`.
* `PDEResLib.eLpNorm_convolution_sub_le_lintegral`: for `∫ K = 1`,
  `‖K ⋆ g - g‖_p ≤ ∫ ‖K t‖ ‖g(· - t) - g‖_p dμ(t)` (Minkowski's integral inequality).
* **Approximate identities**, `1 ≤ p < ∞`, `g ∈ Lᵖ`: `‖K i ⋆ g - g‖_p → 0`
  * `PDEResLib.tendsto_eLpNorm_convolution_sub`: integrable kernels of integral `1`, with
    uniformly bounded `L¹` norms and vanishing `L¹` mass outside every ball;
  * `PDEResLib.tendsto_eLpNorm_convolution_sub_of_nonneg`: nonnegative such kernels;
  * `PDEResLib.tendsto_eLpNorm_convolution_sub_of_support_subset`: nonnegative kernels of integral
    `1` supported in `closedBall 0 (r i)`, `r i → 0` (no continuity is needed);
  * `PDEResLib.tendsto_eLpNorm_convolution_dilate_sub`: the dilations
    `K_ε = ε^{-n} K(ε⁻¹ ·)` of any `K ∈ L¹` with `∫ K = 1`, as `ε → 0⁺`.

## Implementation notes

* Mathlib has no Young inequality for convolutions. The general bilinear form, the a.e. existence
  of the convolution integral and its measurability are the toolkit's
  `YoungConvolution.eLpNorm_convolution_le_bilin_one_left`,
  `YoungConvolution.ae_convolutionExistsAt_bilin` and
  `YoungConvolution.aestronglyMeasurable_convolution`
  (`Toolkit/MeasureTheory/Convolution/YoungInterpolation.lean`, via Minkowski's integral
  inequality); this file only specializes them to scalar kernels.
* The approximation error is bounded by Minkowski's integral inequality
  (`MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable`).
* For `K ∈ L¹` and `g ∈ Lᵖ` the convolution integral need not exist at every point; identities
  between convolutions are therefore stated almost everywhere, which suffices for `Lᵖ` norms.
-/

open MeasureTheory Filter Set Metric Function
open scoped Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}

/-- Real scalar multiplication as a continuous bilinear map. -/
local notation "lsm" => ContinuousLinearMap.lsmul ℝ ℝ

/-! ### Young's inequality for scalar kernels -/

section Scalar

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : E → ℝ} {g : E → G}

/-- **Young's inequality** for a scalar kernel, `1 ≤ p ≤ ∞`: `‖K ⋆ g‖_p ≤ ‖K‖₁ ‖g‖_p`
(the case `L = lsmul ℝ ℝ` of `YoungConvolution.eLpNorm_convolution_le_bilin_one_left`). -/
theorem eLpNorm_convolution_lsmul_le (hK : AEStronglyMeasurable K μ)
    (hg : AEStronglyMeasurable g μ) (hp : 1 ≤ p) :
    eLpNorm (K ⋆[lsm, μ] g) p μ ≤ (∫⁻ t, ‖K t‖ₑ ∂μ) * eLpNorm g p μ := by
  refine (YoungConvolution.eLpNorm_convolution_le_bilin_one_left μ _ hK hg hp).trans ?_
  have : ‖(lsm : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc _ ≤ 1 * ((∫⁻ t, ‖K t‖ₑ ∂μ) * eLpNorm g p μ) := by gcongr
    _ = _ := one_mul _

/-- For `K ∈ L¹` and `g ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the convolution integral `∫ K t • g (x - t) dμ(t)`
exists for a.e. `x` (the case `r = 1`, `L = lsmul ℝ ℝ` of
`YoungConvolution.ae_convolutionExistsAt_bilin`). -/
theorem ae_convolutionExistsAt_lsmul (hK : Integrable K μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt K g x lsm μ :=
  YoungConvolution.ae_convolutionExistsAt_bilin μ _ (q := p) hp le_rfl (by rw [inv_one, add_comm])
    (memLp_one_iff_integrable.2 hK) hg

/-- The convolution of `K ∈ L¹` and `g ∈ Lᵖ` is in `Lᵖ`, `1 ≤ p ≤ ∞`. -/
theorem memLp_convolution_lsmul (hK : Integrable K μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    MemLp (K ⋆[lsm, μ] g) p μ :=
  ⟨YoungConvolution.aestronglyMeasurable_convolution μ _ hK.1 hg.1,
    (eLpNorm_convolution_lsmul_le hK.1 hg.1 hp).trans_lt (ENNReal.mul_lt_top hK.2 hg.2)⟩

end Scalar

/-! ### Translations -/

section Translation

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : E → ℝ} {g : E → G}

omit [NormedSpace ℝ G] in
/-- Translations of a continuous compactly supported function converge in `Lᵖ`, `p < ∞`:
`‖g(· - h) - g‖_p → 0` as `h → 0` (uniform continuity, supports in a fixed compact set). -/
theorem tendsto_eLpNorm_comp_sub_sub_of_continuous (hp' : p ≠ ⊤) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun h : E => eLpNorm (fun x => g (x - h) - g x) p μ) (𝓝 0) (𝓝 0) := by
  set S : Set E := cthickening 1 (tsupport g)
  have hS : IsCompact S := hgc.cthickening
  set A : ℝ≥0∞ := μ S ^ (1 / p.toReal)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hS.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal δ * A) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hA)
  obtain ⟨δ, hδε, hδ⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg)
    δ hδ
  filter_upwards [ball_mem_nhds (0 : E) (lt_min hη one_pos)] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_right _ _)).le
  have hsupp : ∀ {x}, g x ≠ 0 → x ∈ S := fun hx =>
    self_subset_cthickening _ (subset_tsupport g hx)
  have hsupp' : ∀ {x}, g (x - h) ≠ 0 → x ∈ S := fun {x} hx =>
    mem_cthickening_of_dist_le x (x - h) 1 _ (subset_tsupport g hx)
      (by simpa [dist_eq_norm] using hh1)
  refine (eLpNorm_sub_le_of_dist_bdd μ hp' isClosed_cthickening.measurableSet hδ.le
    (f := fun x => g (x - h)) (fun x => ?_) (fun x hx => hsupp' hx) (fun x hx => hsupp hx)).trans
    ?_
  · refine (hgη ?_).le
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hh.trans_le (min_le_left _ _)
  · exact hδε.le

end Translation

/-! ### Approximate identities -/

section ApproximateIdentity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {K : E → ℝ}
  {g : E → G}

omit [CompleteSpace G] in
/-- **Continuity of translations in `Lᵖ`**, `1 ≤ p < ∞`: `‖g(· - h) - g‖_p → 0` as `h → 0` for
`g ∈ Lᵖ(E; G)` (approximation by continuous compactly supported functions). -/
theorem tendsto_eLpNorm_comp_sub_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemLp g p μ) :
    Tendsto (fun h : E => eLpNorm (fun x => g (x - h) - g x) p μ) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨f, hfc, hgf, hf, -⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hp' hε3
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_comp_sub_sub_of_continuous (μ := μ) hp' hf hfc) (ε / 3)
    (pos_iff_ne_zero.2 hε3)] with h hh
  have hmp : MeasurePreserving (fun x : E => x - h) μ μ := measurePreserving_sub_right μ h
  have hgf' : AEStronglyMeasurable (g - f) μ := hg.1.sub hf.aestronglyMeasurable
  have h1 : eLpNorm (fun x => g (x - h) - f (x - h)) p μ ≤ ε / 3 := by
    rw [show (fun x => g (x - h) - f (x - h)) = (g - f) ∘ fun x => x - h from rfl,
      eLpNorm_comp_measurePreserving hgf' hmp]
    exact hgf
  have h3 : eLpNorm (fun x => f x - g x) p μ ≤ ε / 3 := by
    rw [show (fun x => f x - g x) = f - g from rfl, eLpNorm_sub_comm]
    exact hgf
  have hsplit : (fun x => g (x - h) - g x) = (fun x => g (x - h) - f (x - h)) +
      (fun x => f (x - h) - f x) + fun x => f x - g x := by
    funext x; simp only [Pi.add_apply]; abel
  rw [hsplit]
  refine (eLpNorm_add_le ((hgf'.comp_measurePreserving hmp).add
    ((hf.comp (continuous_sub_right h)).sub hf).aestronglyMeasurable)
    (hf.aestronglyMeasurable.sub hg.1) hp).trans ?_
  refine (add_le_add (eLpNorm_add_le (hgf'.comp_measurePreserving hmp)
    ((hf.comp (continuous_sub_right h)).sub hf).aestronglyMeasurable hp) h3).trans ?_
  calc _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 hh) le_rfl
    _ = ε := ENNReal.add_thirds ε

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The approximation error at a point as an integral against the kernel: for `∫ K = 1`,
`(K ⋆ g)(x) - g(x) = ∫ K t • (g (x - t) - g x) dμ(t)` wherever the convolution exists. -/
theorem convolution_lsmul_sub_eq_integral (hK : Integrable K μ) (hK1 : ∫ t, K t ∂μ = 1) {x : E}
    (hx : ConvolutionExistsAt K g x lsm μ) :
    (K ⋆[lsm, μ] g) x - g x = ∫ t, K t • (g (x - t) - g x) ∂μ := by
  have h3 : ∫ t, K t • g x ∂μ = g x := by rw [integral_smul_const, hK1, one_smul]
  calc (K ⋆[lsm, μ] g) x - g x = (∫ t, K t • g (x - t) ∂μ) - ∫ t, K t • g x ∂μ := by
        rw [h3]; rfl
    _ = _ := by
        have hx' : Integrable (fun t => K t • g (x - t)) μ := hx
        rw [← integral_sub hx' (hK.smul_const (g x))]
        simp only [smul_sub]

/-- **Minkowski's bound for the approximation error**: for `K ∈ L¹` with `∫ K = 1`, `g ∈ Lᵖ`,
`1 ≤ p ≤ ∞`: `‖K ⋆ g - g‖_p ≤ ∫ ‖K t‖ ‖g(· - t) - g‖_p dμ(t)`. -/
theorem eLpNorm_convolution_sub_le_lintegral (hK : Integrable K μ) (hK1 : ∫ t, K t ∂μ = 1)
    (hg : MemLp g p μ) (hp : 1 ≤ p) :
    eLpNorm (K ⋆[lsm, μ] g - g) p μ ≤
      ∫⁻ t, ‖K t‖ₑ * eLpNorm (fun x => g (x - t) - g x) p μ ∂μ := by
  have hrepr : K ⋆[lsm, μ] g - g =ᵐ[μ] fun x => ∫ t, K t • (g (x - t) - g x) ∂μ := by
    filter_upwards [ae_convolutionExistsAt_lsmul hK hg hp] with x hx
    exact convolution_lsmul_sub_eq_integral hK hK1 hx
  have hFm : AEStronglyMeasurable (fun z : E × E => K z.2 • (g (z.1 - z.2) - g z.1))
      (μ.prod μ) := by
    have h1 := hK.1.convolution_integrand lsm hg.1
    have h2 : AEStronglyMeasurable (fun z : E × E => K z.2 • g z.1) (μ.prod μ) :=
      hK.1.comp_snd.smul hg.1.comp_fst
    refine (h1.sub h2).congr (Eventually.of_forall fun z => ?_)
    simp [smul_sub]
  rw [eLpNorm_congr_ae hrepr]
  refine (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hFm hp).trans_eq ?_
  refine lintegral_congr fun t => ?_
  rw [show (fun x => K t • (g (x - t) - g x)) = K t • fun x => g (x - t) - g x from rfl,
    eLpNorm_const_smul]

/-- **Approximate identities in `Lᵖ`**, `1 ≤ p < ∞`: let `K i` be (eventually) integrable kernels
with `∫ K i = 1`, uniformly bounded `L¹` norms `∫ ‖K i‖ ≤ C < ∞`, and vanishing mass outside every
ball, `∫_{‖t‖ ≥ δ} ‖K i t‖ → 0` for each `δ > 0`. Then `‖K i ⋆ g - g‖_p → 0` for `g ∈ Lᵖ`. The
kernels may change sign. -/
theorem tendsto_eLpNorm_convolution_sub {ι : Type*} {l : Filter ι} {K : ι → E → ℝ}
    {C : ℝ≥0∞} (hKi : ∀ᶠ i in l, Integrable (K i) μ) (hK1 : ∀ᶠ i in l, ∫ t, K i t ∂μ = 1)
    (hC : C ≠ ⊤) (hKC : ∀ᶠ i in l, ∫⁻ t, ‖K i t‖ₑ ∂μ ≤ C)
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemLp g p μ) :
    Tendsto (fun i => eLpNorm (K i ⋆[lsm, μ] g - g) p μ) l (𝓝 0) := by
  set ω : E → ℝ≥0∞ := fun t => eLpNorm (fun x => g (x - t) - g x) p μ
  set M : ℝ≥0∞ := 2 * eLpNorm g p μ
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (by simp) hg.eLpNorm_ne_top
  have hωM : ∀ t, ω t ≤ M := fun t => by
    refine (eLpNorm_sub_le (hg.1.comp_measurePreserving (measurePreserving_sub_right μ t)) hg.1
      hp).trans_eq ?_
    rw [eLpNorm_comp_measurePreserving hg.1 (measurePreserving_sub_right μ t)]
    exact (two_mul _).symm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη, hηC⟩ := ENNReal.exists_pos_mul_lt hC hε2.ne'
  set η' := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  have hη'C : η' * C ≤ ε / 2 := by
    refine le_trans ?_ hηC.le
    gcongr
    exact min_le_left _ _
  obtain ⟨δ, hδ, hωδ⟩ := Metric.eventually_nhds_iff_ball.1
    (ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_comp_sub_sub hp hp' hg) η' hη')
  have htM : Tendsto (fun i => (∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) * M) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (htail δ hδ) (Or.inr hM)
  filter_upwards [hKi, hK1, hKC, ENNReal.tendsto_nhds_zero.1 htM (ε / 2) hε2]
    with i hi hi1 hiC hitail
  refine (eLpNorm_convolution_sub_le_lintegral hi hi1 hg hp).trans ?_
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : E)) (ε := δ))]
  have hη'top : η' ≠ ⊤ := (min_le_right η 1).trans_lt ENNReal.one_lt_top |>.ne
  calc _ ≤ (∫⁻ t in ball 0 δ, ‖K i t‖ₑ * η' ∂μ) + ∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ * M ∂μ := by
        refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono fun t => ?_)
        · filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
          gcongr
          exact hωδ t ht
        · gcongr
          exact hωM t
    _ = (∫⁻ t in ball 0 δ, ‖K i t‖ₑ ∂μ) * η' + (∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) * M := by
        rw [lintegral_mul_const' _ _ hη'top, lintegral_mul_const' _ _ hM]
    _ ≤ C * η' + ε / 2 := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hiC
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        rw [mul_comm]
        exact hη'C
    _ = ε := ENNReal.add_halves ε

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [CompleteSpace G] in
/-- A nonnegative integrable kernel has `L¹` norm `∫ K`. -/
theorem lintegral_enorm_eq_ofReal_integral (hK : Integrable K μ) (h0 : 0 ≤ᵐ[μ] K) :
    ∫⁻ t, ‖K t‖ₑ ∂μ = ENNReal.ofReal (∫ t, K t ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hK h0]
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with t ht
  exact Real.enorm_of_nonneg ht

/-- **Approximate identities in `Lᵖ`, nonnegative kernels**, `1 ≤ p < ∞`: if (eventually) `K i ≥ 0`
is integrable with `∫ K i = 1`, and `∫_{‖t‖ ≥ δ} K i → 0` for each `δ > 0`, then
`‖K i ⋆ g - g‖_p → 0` for `g ∈ Lᵖ`. -/
theorem tendsto_eLpNorm_convolution_sub_of_nonneg {ι : Type*} {l : Filter ι} {K : ι → E → ℝ}
    (hKi : ∀ᶠ i in l, Integrable (K i) μ) (hK0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] K i)
    (hK1 : ∀ᶠ i in l, ∫ t, K i t ∂μ = 1)
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemLp g p μ) :
    Tendsto (fun i => eLpNorm (K i ⋆[lsm, μ] g - g) p μ) l (𝓝 0) := by
  refine tendsto_eLpNorm_convolution_sub hKi hK1 ENNReal.one_ne_top ?_ htail hp hp' hg
  filter_upwards [hKi, hK0, hK1] with i hi hi0 hi1
  rw [lintegral_enorm_eq_ofReal_integral hi hi0, hi1, ENNReal.ofReal_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [CompleteSpace G] in
/-- Kernels supported in balls of radii `r i → 0` have vanishing mass outside every ball. -/
theorem tendsto_setLIntegral_compl_ball_of_support_subset {ι : Type*} {l : Filter ι}
    {K : ι → E → ℝ} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hKs : ∀ᶠ i in l, support (K i) ⊆ closedBall 0 (r i)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => ∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hKs, hr.eventually (Iio_mem_nhds hδ)] with i hi hri
  have hz : EqOn (fun t => ‖K i t‖ₑ) (fun _ => (0 : ℝ≥0∞)) (ball (0 : E) δ)ᶜ := by
    intro t ht
    have ht' : t ∉ closedBall (0 : E) (r i) := fun h' =>
      ht (mem_ball.2 ((mem_closedBall.1 h').trans_lt hri))
    simp [notMem_support.1 fun h' => ht' (hi h')]
  rw [setLIntegral_congr_fun measurableSet_ball.compl hz, lintegral_zero]

/-- **Approximate identities in `Lᵖ`, kernels with shrinking supports**, `1 ≤ p < ∞`: if
(eventually) `K i ≥ 0` is integrable, `∫ K i = 1` and `support (K i) ⊆ closedBall 0 (r i)` with
`r i → 0`, then `‖K i ⋆ g - g‖_p → 0` for `g ∈ Lᵖ`. No continuity of the kernels is needed. -/
theorem tendsto_eLpNorm_convolution_sub_of_support_subset {ι : Type*} {l : Filter ι}
    {K : ι → E → ℝ} {r : ι → ℝ} (hKi : ∀ᶠ i in l, Integrable (K i) μ)
    (hK0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] K i) (hK1 : ∀ᶠ i in l, ∫ t, K i t ∂μ = 1)
    (hKs : ∀ᶠ i in l, support (K i) ⊆ closedBall 0 (r i)) (hr : Tendsto r l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemLp g p μ) :
    Tendsto (fun i => eLpNorm (K i ⋆[lsm, μ] g - g) p μ) l (𝓝 0) :=
  tendsto_eLpNorm_convolution_sub_of_nonneg hKi hK0 hK1
    (fun _ hδ => tendsto_setLIntegral_compl_ball_of_support_subset hr hKs hδ) hp hp' hg

omit [CompleteSpace G] in
/-- Dilation preserves the integral: `∫ ε^{-n} K(ε⁻¹ x) dμ(x) = ∫ K`, `ε > 0`. -/
theorem integral_dilate (K : E → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, (ε ^ Module.finrank ℝ E)⁻¹ * K (ε⁻¹ • x) ∂μ = ∫ x, K x ∂μ := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ K hε.le, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end ApproximateIdentity

end PDEResLib

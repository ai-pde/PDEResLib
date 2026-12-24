import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# Density of test functions in `W^{s,p}(E)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. For every real order `s = k + σ` (`k = ⌊s⌋₊`, `σ = Int.fract s`),
test functions `φ ∈ 𝓓(E, F)` (Mathlib's `TestFunction` on `⊤ : Opens E`) are dense in
`W^{s,p}(E; F)` (`PDEResLib.MemWsp μ ⊤ p s`): `D^j φ → D^j f` in `Lᵖ` for `j ≤ k` and, for
noninteger `s`, `[D^k φ - D^k f]_{W^{σ,p}(E)} → 0` (Gagliardo seminorm, `D^k` in the operator
norm).

## Main results

* `PDEResLib.tendsto_fracDiffENorm_normed_convolution_sub`: **mollification converges in the
  seminorm**, `[φ i.normed μ ⋆ g - g]_{W^{s,p}(E)} → 0` for `g ∈ Lᵖ` with `[g]_{W^{s,p}(E)} < ∞`,
  every real `s`.
* `PDEResLib.exists_eLpNorm_normed_convolution_comp_add_sub_le`: a mollification of `f ∈ Lᵖ` has a
  linear translation modulus `‖v(· + h) - v‖_{Lᵖ} ≤ A ‖h‖`.
* `PDEResLib.exists_fracDiffENorm_le_of_contDiff`: `[g]_{W^{s,p}(E)} ≤ C (‖g‖_{Lᵖ} + ‖Dg‖_{Lᵖ})`
  for `C¹` functions `g`, `0 < s < 1`, with `C` independent of `g`.
* `PDEResLib.tendsto_fracDiffENorm_iteratedFDeriv_cutoff_smul_sub`: cutting off a smooth `g` with
  `D^i g ∈ Lᵖ` (`i ≤ k + 1`) at infinity converges in the seminorm of `D^k`.
* `PDEResLib.tendsto_cutoff_smul_sub`: **truncation**, `χ(c i ·) v → v` in `Lᵖ` and in the
  seminorm for `v ∈ Lᵖ` with `[v]_{W^{s,p}(E)} < ∞`, `0 < s < 1`, `χ` Lipschitz and bounded,
  `χ 0 = 1`, `c i → 0`.
* `PDEResLib.memWsp_testFunction`: test functions are in `W^{s,p}(E)`.
* **Density**: `PDEResLib.MemWsp.exists_testFunction_le` (quantitative),
  `PDEResLib.MemWsp.exists_testFunction_tendsto` (every real `s`),
  `PDEResLib.exists_testFunction_tendsto_fracDiffENorm` (`0 < s < 1`, seminorm form: `φ n → f` in
  `Lᵖ` and `[φ n - f]_{W^{s,p}(E)} → 0` for `f ∈ Lᵖ` with `[f]_{W^{s,p}(E)} < ∞`), and the bundled
  `PDEResLib.WspSpace.dense_setOf_testFunction` (inner-product `E`).

## Implementation notes

* **Mollify, then cut off.** Mollification commutes with translations, so by the translation form
  of the seminorm (`fracDiffENorm_rpow_eq_lintegral_translation`)
  `[ρ ⋆ g - g]ᵖ = ∫ ‖ρ ⋆ g_h - g_h‖ₚᵖ / ‖h‖^{n+sp} dμ(h)` with `g_h = g(· + h) - g`; the integrand
  tends to `0` for each `h` and is dominated by `2ᵖ ‖g_h‖ₚᵖ / ‖h‖^{n+sp}`, whose integral is
  `2ᵖ [g]ᵖ`. For `f ∈ W^{s,p}`, `D^k (ρ ⋆ f) = ρ ⋆ D^k f`.
* **The cutoff without a fractional Leibniz rule.** The mollification `v` is smooth with all
  derivatives in `Lᵖ`. Applying the `C¹` bound to `D^k (χ(·/R) v) - D^k v` reduces the seminorm
  to the `Lᵖ` convergence of the derivatives of orders `k` and `k + 1`, which is Core's
  `tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub`. This treats all orders `s` uniformly.
* `tendsto_cutoff_smul_sub` (the truncation lemma of the old layer, with the translation-modulus
  hypothesis replaced by the weaker `[v]_{W^{s,p}(E)} < ∞`) is not needed for the density proof.
  Its kernel part is the Lipschitz kernel `fracLipKernel` of
  `Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean`.
* The unbundled statements hold on any finite-dimensional normed `E` and measure `D^k` in the
  operator norm, as `MemWsp` does. The bundled `WspSpace` uses Frobenius norms, so its density
  statement assumes an inner product on `E`; the two norms are compared through
  `FrobeniusMultilinear.continuousLinearEquiv`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {p : ℝ≥0∞} {s : ℝ}

/-- Real scalar multiplication as a continuous bilinear map. -/
local notation "lsm" => ContinuousLinearMap.lsmul ℝ ℝ

/-! ### Mollification converges in the seminorm -/

section Mollification

omit [CompleteSpace G] in
/-- The increments of a mollification are the mollification of the increments:
`(ρ ⋆ g)(x + h) - (ρ ⋆ g)(x) = (ρ ⋆ (g(· + h) - g))(x)`. -/
theorem normed_convolution_comp_add_sub (φ : ContDiffBump (0 : E)) {g : E → G}
    (hg : LocallyIntegrable g μ) (h x : E) :
    (φ.normed μ ⋆[lsm, μ] g) (x + h) - (φ.normed μ ⋆[lsm, μ] g) x =
      (φ.normed μ ⋆[lsm, μ] fun y => g (y + h) - g y) x := by
  have hex := (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left lsm
    φ.continuous_normed hg
  simp only [convolution_def]
  rw [← integral_sub (hex (x + h)) (hex x)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_sub, add_sub_right_comm]

/-- The strongly measurable case of `tendsto_fracDiffENorm_normed_convolution_sub`. -/
private theorem tendsto_fracDiffENorm_normed_convolution_sub_aux {ι : Type*}
    {φ : ι → ContDiffBump (0 : E)} {l : Filter ι} [l.IsCountablyGenerated]
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G}
    (hgm : StronglyMeasurable g) (hg : MemLp g p μ) (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun i => fracDiffENorm μ univ p s ((φ i).normed μ ⋆[lsm, μ] g - g)) l (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hloc := hg.locallyIntegrable hp
  set u : ι → E → G := fun i => (φ i).normed μ ⋆[lsm, μ] g - g
  have hum : ∀ i, StronglyMeasurable (u i) := fun i =>
    (((φ i).hasCompactSupport_normed (μ := μ)).continuous_convolution_left lsm
      (φ i).continuous_normed hloc).stronglyMeasurable.sub hgm
  set gh : E → E → G := fun h y => g (y + h) - g y
  have hgh : ∀ h, MemLp (gh h) p μ := fun h =>
    (hg.comp_measurePreserving (measurePreserving_add_right μ h)).sub hg
  have hinc : ∀ i h, (fun x => u i (x + h) - u i x) =
      (φ i).normed μ ⋆[lsm, μ] gh h - gh h := fun i h => by
    funext x
    have := normed_convolution_comp_add_sub (φ i) hloc h x
    show ((φ i).normed μ ⋆[lsm, μ] g) (x + h) - g (x + h) - (((φ i).normed μ ⋆[lsm, μ] g) x - g x)
      = ((φ i).normed μ ⋆[lsm, μ] fun y => g (y + h) - g y) x - (g (x + h) - g x)
    rw [← this]
    abel
  have key := fun i => fracDiffENorm_rpow_eq_lintegral_translation (μ := μ) (s := s) hp0 hp'
    (hum i).aestronglyMeasurable
  set w : E → ℝ≥0∞ := fun h => ‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p.toReal)
  refine ENNReal.tendsto_zero_of_tendsto_rpow hq ?_
  change Tendsto (fun i => fracDiffENorm μ univ p s (u i) ^ p.toReal) l _
  simp_rw [key]
  rw [← lintegral_zero]
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun h => 2 ^ p.toReal * (eLpNorm (gh h) p μ ^ p.toReal / w h))
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ae_of_all _ fun h => ?_)
    ?_ (ae_of_all _ fun h => ?_)
  · -- measurability in `h`
    refine Measurable.aemeasurable (Measurable.div ?_ ((measurable_enorm).pow_const _))
    have hm (h : E) : AEStronglyMeasurable (fun x => u i (x + h) - u i x) μ :=
      (((hum i).comp_measurable (measurable_add_const h)).sub (hum i)).aestronglyMeasurable
    simp_rw [fun h => eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hm h)]
    refine Measurable.pow_const (Measurable.pow_const ?_ _) _
    have hm : Measurable fun z : E × E => ‖u i (z.2 + z.1) - u i z.2‖ₑ ^ p.toReal :=
      (((hum i).comp_measurable (measurable_snd.add measurable_fst)).sub
        ((hum i).comp_measurable measurable_snd)).enorm.pow_const _
    exact hm.lintegral_prod_right' (ν := μ)
  · -- domination by `2ᵖ ‖g(· + h) - g‖ₚᵖ / ‖h‖^{n + sp}`
    rw [hinc, ← mul_div_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    gcongr
    refine (eLpNorm_sub_le hp).trans ?_
    rw [two_mul]
    gcongr
    exact eLpNorm_normed_convolution_le _ hp (hgh h).aestronglyMeasurable
  · -- the dominating function integrates to `2ᵖ [g]ᵖ`
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)),
      ← fracDiffENorm_rpow_eq_lintegral_translation hp0 hp' hgm.aestronglyMeasurable]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp))
      (ENNReal.rpow_ne_top_of_nonneg hq.le hgs)
  · -- pointwise convergence
    rcases eq_or_ne h 0 with rfl | hh
    · simpa [ENNReal.zero_rpow_of_pos hq] using tendsto_const_nhds
    simp_rw [hinc]
    have h1 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp
      (tendsto_eLpNorm_normed_convolution_sub hφ hp hp' (hgh h))
    rw [ENNReal.zero_rpow_of_pos hq] at h1
    have hw : w h ≠ 0 := (ENNReal.rpow_pos (enorm_pos.2 hh) enorm_ne_top).ne'
    simpa using ENNReal.Tendsto.div_const h1 (Or.inr hw)

/-- **Mollification converges in the Gagliardo seminorm** on the whole space: for an additive Haar
measure `μ`, `1 ≤ p < ∞`, every real order `s` and `g ∈ Lᵖ(E; G)` with `[g]_{W^{s,p}(E)} < ∞`,
`[φ i.normed μ ⋆ g - g]_{W^{s,p}(E)} → 0` as the radii `(φ i).rOut` tend to `0`. -/
theorem tendsto_fracDiffENorm_normed_convolution_sub {ι : Type*} {φ : ι → ContDiffBump (0 : E)}
    {l : Filter ι} [l.IsCountablyGenerated] (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p μ)
    (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun i => fracDiffENorm μ univ p s ((φ i).normed μ ⋆[lsm, μ] g - g)) l (𝓝 0) := by
  set g₀ := hg.aestronglyMeasurable.mk g
  have hae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hae' : g =ᵐ[μ.restrict univ] g₀ := by rwa [Measure.restrict_univ]
  have h₀ := tendsto_fracDiffENorm_normed_convolution_sub_aux (s := s) hφ hp hp'
    hg.aestronglyMeasurable.stronglyMeasurable_mk (hg.ae_eq hae) (by rwa [← fracDiffENorm_congr_ae hae'])
  refine h₀.congr fun i => fracDiffENorm_congr_ae ?_
  filter_upwards [hae'] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx, convolution_congr lsm (EventuallyEq.refl _ _) hae]

end Mollification

/-! ### Smooth functions: the seminorm is controlled by `‖g‖_p + ‖Dg‖_p` -/

section Smooth

/-- **`C¹` functions**: for `1 ≤ p < ∞` and `0 < s < 1` there is a constant `C < ∞` such that
`[g]_{W^{s,p}(E)} ≤ C (‖g‖_{Lᵖ} + ‖Dg‖_{Lᵖ})` for every `C¹` function `g : E → G` (by the
translation form, `‖g(· + h) - g‖_{Lᵖ} ≤ min(‖h‖ ‖Dg‖_{Lᵖ}, 2 ‖g‖_{Lᵖ})`). -/
theorem exists_fracDiffENorm_le_of_contDiff (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, ContDiff ℝ 1 g →
      fracDiffENorm μ univ p s g ≤ C * (eLpNorm g p μ + eLpNorm (fderiv ℝ g) p μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set k : E → ℝ≥0∞ := fun h => ENNReal.ofReal (min (1 * ‖h‖) 2) ^ p.toReal /
    ‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p.toReal)
  have hkm : Measurable k :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_norm).min
      measurable_const)).pow_const _ |>.div (measurable_enorm.pow_const _)
  set K := ∫⁻ h, k h ∂μ
  have hK : K ≠ ⊤ := (lintegral_min_rpow_div_lt_top μ hs₀ hs₁ hq zero_le_one zero_le_two).ne
  refine ⟨K ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK, fun g hg => ?_⟩
  set N := eLpNorm g p μ + eLpNorm (fderiv ℝ g) p μ
  have hgm : AEStronglyMeasurable g μ := hg.continuous.aestronglyMeasurable
  have htr : ∀ h : E, eLpNorm (fun x => g (x + h) - g x) p μ ≤
      N * ENNReal.ofReal (min (1 * ‖h‖) 2) := by
    intro h
    rw [one_mul]
    rcases le_total ‖h‖ 2 with hh | hh
    · rw [min_eq_left hh, ofReal_norm, mul_comm]
      have := eLpNorm_sub_comp_add_le_of_contDiffOn (μ := μ) isOpen_univ hg.contDiffOn
        (A := univ) (h := h) (fun _ _ _ _ => mem_univ _) hp hp'
      rw [Measure.restrict_univ] at this
      exact this.trans (by gcongr; exact le_add_self)
    · have htr : eLpNorm (fun x => g (x + h)) p μ = eLpNorm g p μ :=
        eLpNorm_comp_measurePreserving hgm (measurePreserving_add_right μ h)
      rw [min_eq_right hh, ENNReal.ofReal_ofNat, mul_two]
      refine (eLpNorm_sub_le hp).trans ?_
      rw [htr]
      gcongr <;> exact le_self_add
  rw [← ENNReal.rpow_le_rpow_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    fracDiffENorm_rpow_eq_lintegral_translation hp0 hp' hgm]
  calc _ ≤ ∫⁻ h, N ^ p.toReal * k h ∂μ := lintegral_mono fun h => ?_
    _ = K * N ^ p.toReal := by rw [lintegral_const_mul _ hkm, mul_comm]
  simp only [k]
  rw [← mul_div_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  gcongr
  exact htr h

end Smooth

/-! ### Cutting off at infinity -/

section Cutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end Cutoff

/-! ### Truncation of a function with finite seminorm -/

section Truncation

omit [CompleteSpace G] in
/-- **Truncation in `W^{s,p}(E)`**, `0 < s < 1`, `1 ≤ p < ∞`: let `χ` be `L`-Lipschitz with
`χ 0 = 1` and `|χ| ≤ M`, and `c i → 0`. For `v ∈ Lᵖ(E; G)` with `[v]_{W^{s,p}(E)} < ∞`, the
truncations `χ(c i ·) v` converge to `v` in `Lᵖ` and in the seminorm. The seminorm of the tail
`(χ(c i ·) - 1) v` is split as `(χ(c i x) - 1)(v x - v y) + (χ(c i x) - χ(c i y)) v y`: the
first part tends to `0` by dominated convergence, the second is bounded by
`‖v‖_{Lᵖ} ‖κ‖_{Lᵖ}` for the kernel `κ = fracLipKernel p s (L |c i|) (2M)`, whose norm is
`O(|c i|ˢ)`. -/
theorem tendsto_cutoff_smul_sub {χ : E → ℝ} {L : ℝ≥0} (hχ : LipschitzWith L χ) (hχ0 : χ 0 = 1)
    {M : ℝ} (hχM : ∀ x, |χ x| ≤ M) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {v : E → G} (hv : MemLp v p μ) (hvs : fracDiffENorm μ univ p s v ≠ ⊤) :
    Tendsto (fun i => eLpNorm (fun x => χ (c i • x) • v x - v x) p μ) l (𝓝 0) ∧
      Tendsto (fun i => fracDiffENorm μ univ p s (fun x => χ (c i • x) • v x - v x)) l
        (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hM : 1 ≤ M := by simpa [hχ0] using hχM 0
  set ψ : ι → E → ℝ := fun i x => χ (c i • x)
  have hψc : ∀ i, Continuous (ψ i) := fun i => hχ.continuous.comp (continuous_const_smul _)
  have hψ1 : ∀ i x, |ψ i x - 1| ≤ M + 1 := fun i x =>
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hχM (c i • x)])
  have hψlim : ∀ x, Tendsto (fun i => ψ i x - 1) l (𝓝 0) := fun x => by
    have h := hc.smul_const x
    rw [zero_smul] at h
    have := ((hχ.continuous.tendsto 0).comp h).sub_const 1
    rwa [hχ0, sub_self] at this
  have hw : ∀ i x, χ (c i • x) • v x - v x = (ψ i x - 1) • v x := fun i x => by
    rw [sub_smul, one_smul]
  -- `Lᵖ` convergence
  refine ⟨tendsto_eLpNorm_zero_of_dominated hp'
    (fun i => ((hψc i).aestronglyMeasurable.smul hv.aestronglyMeasurable).sub hv.aestronglyMeasurable) (hv.norm.const_mul (M + 1))
    (fun i => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_), ?_⟩
  · rw [hw, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψ1 i x) (norm_nonneg _)
  · simpa [hw] using (hψlim x).smul_const (v x)
  -- seminorm convergence: the splitting
  set e : ℝ := -(s + Module.finrank ℝ E * p⁻¹.toReal)
  set A : ι → E × E → G := fun i z => (ψ i z.1 - 1) • fracDiffQuot p s v z
  set B : ι → E × E → G := fun i z => (‖z.1 - z.2‖ ^ e * (ψ i z.1 - ψ i z.2)) • v z.2
  have hsplit : ∀ i, fracDiffQuot p s (fun x => χ (c i • x) • v x - v x) = A i + B i := by
    intro i
    funext z
    simp only [fracDiffQuot, A, B, ψ, e, Pi.add_apply]
    module
  have hQ : MemLp (fracDiffQuot p s v) p (μ.prod μ) := by
    simpa using memLp_fracDiffQuot (Ω := univ) (by simpa using hv.aestronglyMeasurable) (by simpa using hvs.lt_top)
  have hAm : ∀ i, AEStronglyMeasurable (A i) (μ.prod μ) := fun i =>
    (((hψc i).comp continuous_fst).sub continuous_const).aestronglyMeasurable.smul hQ.aestronglyMeasurable
  have hBm : ∀ i, AEStronglyMeasurable (B i) (μ.prod μ) := fun i =>
    ((((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).mul
      (((hψc i).comp continuous_fst).sub ((hψc i).comp continuous_snd)).measurable
      ).aestronglyMeasurable.smul hv.aestronglyMeasurable.comp_snd
  have hA : Tendsto (fun i => eLpNorm (A i) p (μ.prod μ)) l (𝓝 0) :=
    tendsto_eLpNorm_zero_of_dominated hp' hAm (hQ.norm.const_mul (M + 1))
      (fun i => ae_of_all _ fun z => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ1 i z.1) (norm_nonneg _))
      (ae_of_all _ fun z => by simpa using (hψlim z.1).smul_const (fracDiffQuot p s v z))
  -- the kernel part
  set a : ι → ℝ := fun i => L * |c i|
  have ha0 : ∀ i, 0 ≤ a i := fun i => mul_nonneg L.2 (abs_nonneg _)
  have hκ1 := eLpNorm_fracLipKernel_lt_top μ hp0 hp' hs₀ hs₁ zero_le_one zero_le_one
  have hκ : ∀ i, eLpNorm (fracLipKernel p s (a i) (2 * M)) p μ ≤
      ENNReal.ofReal (a i ^ s * (2 * M) ^ (1 - s)) *
        eLpNorm (fracLipKernel p s 1 1) p μ := fun i => by
    rcases (ha0 i).eq_or_lt with h0 | hpos
    · have : fracLipKernel (E := E) p s (a i) (2 * M) = 0 := by
        funext h
        simp [fracLipKernel, ← h0, min_eq_left (by linarith : (0 : ℝ) ≤ 2 * M)]
      rw [this, eLpNorm_zero]
      exact zero_le
    · exact (eLpNorm_fracLipKernel_eq_mul μ hp0 hp' hs₀.le hpos (by linarith)).le
  have hκlim : Tendsto (fun i => eLpNorm v p μ * (ENNReal.ofReal (a i ^ s * (2 * M) ^ (1 - s)) *
      eLpNorm (fracLipKernel p s 1 1) p μ)) l (𝓝 0) := by
    have ha : Tendsto a l (𝓝 0) := by
      simpa [a] using (hc.abs.const_mul (L : ℝ))
    have h1 : Tendsto (fun i => a i ^ s * (2 * M) ^ (1 - s)) l (𝓝 0) := by
      simpa [Real.zero_rpow hs₀.ne'] using
        (((Real.continuousAt_rpow_const 0 s (Or.inr hs₀.le)).tendsto.comp ha).mul_const _)
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal h1) (Or.inr hκ1.ne)) (Or.inr hv.eLpNorm_ne_top)
    simpa using h2
  have hB : ∀ i, eLpNorm (B i) p (μ.prod μ) ≤ eLpNorm v p μ *
      eLpNorm (fracLipKernel p s (a i) (2 * M)) p μ := fun i => by
    rw [← eLpNormWithoutMeasurability_eq (hBm i)]
    refine eLpNorm_prod_le_of_le_mul (ν₀ := μ) hp0 hp' le_rfl hv.aestronglyMeasurable
      (measurable_fracLipKernel p s _ _).stronglyMeasurable (ae_of_all _ fun z => ?_)
    have ht : |ψ i z.1 - ψ i z.2| ≤ a i * ‖z.1 - z.2‖ := by
      have := hχ.dist_le_mul (c i • z.1) (c i • z.2)
      rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs] at this
      simpa [ψ, a, mul_assoc] using this
    have hB2 : |ψ i z.1 - ψ i z.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hχM (c i • z.1), hχM (c i • z.2)])
    have hk := rpow_mul_le_fracLipKernel (p := p) (s := s) (h := z.1 - z.2) ht hB2
    have hκ0 : 0 ≤ fracLipKernel p s (a i) (2 * M) (z.1 - z.2) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (le_min (mul_nonneg (ha0 i) (norm_nonneg _)) (by linarith))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      mul_comm (‖v z.2‖), Real.norm_of_nonneg hκ0]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hA.add hκlim) (fun _ => zero_le) fun i => ?_
  rw [fracDiffENorm_univ, hsplit, eLpNormWithoutMeasurability_eq ((hAm i).add (hBm i))]
  exact (eLpNorm_add_le hp).trans
    (add_le_add le_rfl ((hB i).trans (by gcongr; exact hκ i)))

end Truncation

/-! ### Density of test functions -/

section Density

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

end Density

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}

end Bundled

end PDEResLib

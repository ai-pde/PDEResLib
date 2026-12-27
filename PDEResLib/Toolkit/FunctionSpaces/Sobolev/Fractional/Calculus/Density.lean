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

/-- **Translation modulus of a mollification**: for `f ∈ Lᵖ(E; G)`, `1 ≤ p < ∞`, the mollification
`v = φ.normed μ ⋆ f` satisfies `‖v(· + h) - v‖_{Lᵖ} ≤ A ‖h‖` for all `h`, with
`A = ‖Dv‖_{Lᵖ} < ∞`. -/
theorem exists_eLpNorm_normed_convolution_comp_add_sub_le (φ : ContDiffBump (0 : E))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G} (hf : MemLp f p μ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ h : E, eLpNorm (fun x => (φ.normed μ ⋆[lsm, μ] f) (x + h) -
      (φ.normed μ ⋆[lsm, μ] f) x) p μ ≤ A * ‖h‖ₑ := by
  set v := φ.normed μ ⋆[lsm, μ] f
  have hv : ContDiff ℝ ∞ v := (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _
    φ.contDiff_normed (hf.locallyIntegrable hp)
  refine ⟨eLpNorm (fderiv ℝ v) p μ, ?_, fun h => ?_⟩
  · rw [← eLpNorm_congr_norm_ae (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (hv.continuous_fderiv (by simp)).aestronglyMeasurable (Eventually.of_forall fun x =>
      norm_iteratedFDeriv_one (𝕜 := ℝ) (x := x) v)]
    exact (memLp_iteratedFDeriv_normed_convolution φ hp hp' hf 1).eLpNorm_ne_top
  · have := eLpNorm_sub_comp_add_le_of_contDiffOn (μ := μ) isOpen_univ
      (hv.of_le (by exact_mod_cast le_top)).contDiffOn (A := univ) (h := h)
      (fun _ _ _ _ => mem_univ _) hp hp'
    rw [Measure.restrict_univ, mul_comm] at this
    exact this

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- `‖D^{k+1} f x - D^{k+1} g x‖ = ‖D(D^k f) x - D(D^k g) x‖`: the currying isometry. -/
theorem norm_iteratedFDeriv_succ_sub (f g : E → F) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) f x - iteratedFDeriv ℝ (k + 1) g x‖ =
      ‖fderiv ℝ (iteratedFDeriv ℝ k f) x - fderiv ℝ (iteratedFDeriv ℝ k g) x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, comp_apply, comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

/-- **Cutting off at infinity in the seminorm**: let `χ` be smooth, compactly supported, `= 1` on
the closed unit ball, and `g` smooth with `D^i g ∈ Lᵖ` for `i ≤ k + 1`, `1 ≤ p < ∞`. Then for
`0 < σ < 1`, `[D^k (χ(·/R) g) - D^k g]_{W^{σ,p}(E)} → 0` as `R = m + 1 → ∞`. -/
theorem tendsto_fracDiffENorm_iteratedFDeriv_cutoff_smul_sub {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {k : ℕ}
    (hgp : ∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i g) p μ) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    Tendsto (fun m : ℕ => fracDiffENorm μ univ p σ (fun x => iteratedFDeriv ℝ k
      (fun y => χ (((m : ℝ) + 1)⁻¹ • y) • g y) x - iteratedFDeriv ℝ k g x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCle⟩ := exists_fracDiffENorm_le_of_contDiff (μ := μ)
    (G := E [×k]→L[ℝ] F) hp hp' hσ₀ hσ₁
  set ψ : ℕ → E → F := fun m y => χ (((m : ℝ) + 1)⁻¹ • y) • g y
  have hψ : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => (hχ.comp (contDiff_const_smul _)).smul hg
  have hd : ∀ (u : E → F), ContDiff ℝ ∞ u → ContDiff ℝ 1 (iteratedFDeriv ℝ k u) :=
    fun u hu => hu.iteratedFDeriv_right (by exact_mod_cast le_top)
  have h0 := tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub (μ := μ) hχ hχc hχ1 hg hp' hgp
    (Nat.le_succ k)
  have h1 := tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub (μ := μ) hχ hχc hχ1 hg hp' hgp le_rfl
  have hlim := ENNReal.Tendsto.const_mul (h0.add h1) (Or.inr hC)
  rw [add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun m => (hCle _ ((hd _ (hψ m)).sub (hd _ hg))).trans_eq ?_
  congr 2
  refine eLpNorm_congr_norm_ae
    (((hd _ (hψ m)).sub (hd _ hg)).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (((hψ m).continuous_iteratedFDeriv (by exact_mod_cast le_top)).sub
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [fderiv_fun_sub ((hd _ (hψ m)).differentiable one_ne_zero x)
    ((hd _ hg).differentiable one_ne_zero x),
    ← norm_iteratedFDeriv_succ_sub]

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
    simpa using memLp_fracDiffQuot (Ω := univ) (zero_lt_one.trans_le hp).ne'
      (by simpa using hv.aestronglyMeasurable) (by simpa using hvs.lt_top)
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
    refine eLpNorm_prod_le_of_le_mul (ν₀ := μ) hp0 hp' le_rfl (by fun_prop) hv.aestronglyMeasurable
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
  rw [fracDiffENorm_univ, hsplit]
  exact (eLpNorm_add_le hp).trans
    (add_le_add le_rfl ((hB i).trans (by gcongr; exact hκ i)))

end Truncation

/-! ### Density of test functions -/

section Density

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **Test functions are in `W^{s,p}(E)`** for every real `s` and `1 ≤ p < ∞`. -/
theorem memWsp_testFunction (hp : 1 ≤ p) (hp' : p ≠ ⊤) (φ : 𝓓((⊤ : Opens E), F)) :
    MemWsp μ ⊤ p s φ := by
  refine ⟨memWkp_testFunction φ, fun hσ => ?_⟩
  obtain ⟨C, hC, hCle⟩ := exists_fracDiffENorm_le_of_contDiff (μ := μ)
    (G := E [×⌊s⌋₊]→L[ℝ] F) hp hp' ((Int.fract_nonneg s).lt_of_ne' hσ) (Int.fract_lt_one s)
  rw [Opens.coe_top, fracDiffENorm_congr_ae
    (by simpa using weakIteratedFDeriv_testFunction_ae_eq (μ := μ) φ ⌊s⌋₊)]
  refine (hCle _ (φ.contDiff.iteratedFDeriv_right (by exact_mod_cast le_top))).trans_lt
    (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2
      ⟨(memLp_iteratedFDeriv_testFunction φ _).eLpNorm_lt_top, ?_⟩))
  rw [eLpNorm_congr_norm_ae 
    ((φ.contDiff.iteratedFDeriv_right (m := 1)
      (by exact_mod_cast le_top)).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (memLp_iteratedFDeriv_testFunction (p := p) φ _).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_fderiv_iteratedFDeriv)]
  exact (memLp_iteratedFDeriv_testFunction φ _).eLpNorm_lt_top

/-- **Test functions are dense in `W^{s,p}(E)`**, quantitative form: for `f ∈ W^{s,p}(E; F)`,
`s = k + σ` (`k = ⌊s⌋₊`, `σ = Int.fract s`), `1 ≤ p < ∞` and `ε > 0`, there is a test function
`ψ ∈ 𝓓(E, F)` with `‖D^j ψ - D^j f‖_{Lᵖ} ≤ ε` for all `j ≤ k` and, for noninteger `s`,
`[D^k ψ - D^k f]_{W^{σ,p}(E)} ≤ ε` (`D^k` in the operator norm, as in `MemWsp`). Mollify, then
cut off at infinity. -/
theorem MemWsp.exists_testFunction_le (hf : MemWsp μ ⊤ p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ψ : 𝓓((⊤ : Opens E), F),
      (∀ j ≤ ⌊s⌋₊, eLpNorm (fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p μ
        ≤ ε) ∧
      (Int.fract s ≠ 0 → fracDiffENorm μ univ p (Int.fract s)
        (fun x => iteratedFDeriv ℝ ⌊s⌋₊ ψ x - weakIteratedFDeriv μ ⊤ ⌊s⌋₊ f x) ≤ ε) := by
  set k := ⌊s⌋₊
  set σ := Int.fract s
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hfk : MemWkp μ ⊤ p k f := hf.memWkp
  have hfL : MemLp f p μ := by simpa using hf.memLp
  have hDf : ∀ j ≤ k, AEStronglyMeasurable (weakIteratedFDeriv μ ⊤ j f) μ := fun j hj =>
    (hfk.memLp_weakIteratedFDeriv_top hj).aestronglyMeasurable
  -- mollification
  set b : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  have hmol : ∀ᶠ i in atTop, (∀ j ∈ Finset.range (k + 1), eLpNorm (fun x => iteratedFDeriv ℝ j
      ((b i).normed μ ⋆[lsm, μ] f) x - weakIteratedFDeriv μ ⊤ j f x) p μ ≤ ε / 2) ∧
      (σ ≠ 0 → fracDiffENorm μ univ p σ (fun x => iteratedFDeriv ℝ k
        ((b i).normed μ ⋆[lsm, μ] f) x - weakIteratedFDeriv μ ⊤ k f x) ≤ ε / 2) := by
    refine ((eventually_all_finset _).2 fun j hj => ENNReal.tendsto_nhds_zero.1
      (hfk.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub hp hp'
        hb (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2).and ?_
    by_cases hσ : σ = 0
    · exact Eventually.of_forall fun _ h => absurd hσ h
    have hDs : fracDiffENorm μ univ p σ (weakIteratedFDeriv μ ⊤ k f) ≠ ⊤ := by
      simpa using (hf.2 hσ).ne
    refine (ENNReal.tendsto_nhds_zero.1 (tendsto_fracDiffENorm_normed_convolution_sub
      hb hp hp' (hfk.memLp_weakIteratedFDeriv_top le_rfl) hDs) _
      hε2).mono fun i hi _ => le_of_eq_of_le ?_ hi
    congr 1
    funext x
    rw [hfk.iteratedFDeriv_normed_convolution_top _ le_rfl x]
    rfl
  obtain ⟨i, hi1, hi2⟩ := hmol.exists
  set v := (b i).normed μ ⋆[lsm, μ] f
  have hv : ContDiff ℝ ∞ v := hfk.contDiff_normed_convolution hp _
  have hvp : ∀ j, MemLp (iteratedFDeriv ℝ j v) p μ := fun j =>
    memLp_iteratedFDeriv_normed_convolution _ hp hp' hfL j
  have hvc : ∀ j, Continuous (iteratedFDeriv ℝ j v) := fun j =>
    hv.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  -- cutoff
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ x : E, ‖x‖ ≤ 1 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by simpa [χ] using hx)
  have hcut : ∀ᶠ m : ℕ in atTop, (∀ j ∈ Finset.range (k + 1), eLpNorm (fun x => iteratedFDeriv ℝ j
      (fun y => χ (((m : ℝ) + 1)⁻¹ • y) • v y) x - iteratedFDeriv ℝ j v x) p μ ≤ ε / 2) ∧
      (σ ≠ 0 → fracDiffENorm μ univ p σ (fun x => iteratedFDeriv ℝ k
        (fun y => χ (((m : ℝ) + 1)⁻¹ • y) • v y) x - iteratedFDeriv ℝ k v x) ≤ ε / 2) := by
    refine ((eventually_all_finset _).2 fun j hj => ENNReal.tendsto_nhds_zero.1
      (tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub (μ := μ) χ.contDiff χ.hasCompactSupport
        hχ1 hv hp' (fun i _ => hvp i) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2).and ?_
    by_cases hσ : σ = 0
    · exact Eventually.of_forall fun _ h => absurd hσ h
    exact (ENNReal.tendsto_nhds_zero.1 (tendsto_fracDiffENorm_iteratedFDeriv_cutoff_smul_sub
      χ.contDiff χ.hasCompactSupport hχ1 hv hp hp' (fun i _ => hvp i)
      ((Int.fract_nonneg s).lt_of_ne' hσ) (Int.fract_lt_one s)) _ hε2).mono fun m hm _ => hm
  obtain ⟨m, hm1, hm2⟩ := hcut.exists
  set R : ℝ := (m : ℝ) + 1
  have hR : R⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  let ψ : 𝓓((⊤ : Opens E), F) := ⟨fun y => χ (R⁻¹ • y) • v y,
    (χ.contDiff.comp (contDiff_const_smul _)).smul hv,
    (χ.hasCompactSupport.comp_smul hR).smul_right, subset_univ _⟩
  have hψ : ContDiff ℝ ∞ (ψ : E → F) := ψ.contDiff
  have hcont : ∀ j, Continuous fun x => iteratedFDeriv ℝ j ψ x - iteratedFDeriv ℝ j v x :=
    fun j => (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).sub (hvc j)
  have hsplit : ∀ j, (fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) =
      (fun x => iteratedFDeriv ℝ j ψ x - iteratedFDeriv ℝ j v x) +
        fun x => iteratedFDeriv ℝ j v x - weakIteratedFDeriv μ ⊤ j f x := fun j => by
    funext x
    simp only [Pi.add_apply, sub_add_sub_cancel]
  refine ⟨ψ, fun j hj => ?_, fun hσ => ?_⟩
  · have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    rw [hsplit, ← ENNReal.add_halves ε]
    exact (eLpNorm_add_le (ε := E [×j]→L[ℝ] F) hp).trans (add_le_add (hm1 j hj') (hi1 j hj'))
  · rw [hsplit, ← ENNReal.add_halves ε]
    refine (fracDiffENorm_add_le hp ?_ ?_).trans (add_le_add (hm2 hσ) (hi2 hσ))
    · rw [Measure.restrict_univ]
      exact (hcont k).aestronglyMeasurable
    · rw [Measure.restrict_univ]
      exact (hvc k).aestronglyMeasurable.sub (hDf k le_rfl)

/-- **Test functions are dense in `W^{s,p}(E)`** for `1 ≤ p < ∞` and every real `s`: for
`f ∈ W^{s,p}(E; F)`, `s = k + σ`, there are test functions `φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f`
in `Lᵖ` for `j ≤ k` and, for noninteger `s`, `[D^k φ n - D^k f]_{W^{σ,p}(E)} → 0`. -/
theorem MemWsp.exists_testFunction_tendsto (hf : MemWsp μ ⊤ p s f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F),
      (∀ j ≤ ⌊s⌋₊, Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0)) ∧
      (Int.fract s ≠ 0 → Tendsto (fun n => fracDiffENorm μ univ p (Int.fract s)
        (fun x => iteratedFDeriv ℝ ⌊s⌋₊ (φ n) x - weakIteratedFDeriv μ ⊤ ⌊s⌋₊ f x)) atTop
          (𝓝 0)) := by
  choose φ hφ using fun n : ℕ => hf.exists_testFunction_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ)))
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨φ, fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => zero_le) fun n => (hφ n).1 j hj, fun hσ => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h0 (fun _ => zero_le) fun n => (hφ n).2 hσ⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- At order `0`, classical and weak derivatives are the values:
`D⁰φ x - D⁰f x = (φ x - f x)` under the identification `E [×0]→L[ℝ] F ≃ F`. -/
theorem iteratedFDeriv_zero_sub_weakIteratedFDeriv_zero (Ω : Opens E) (φ : E → F) (x : E) :
    iteratedFDeriv ℝ 0 φ x - weakIteratedFDeriv μ Ω 0 f x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (φ x - f x) := by
  rw [iteratedFDeriv_zero_eq_comp, weakIteratedFDeriv_zero_apply, comp_apply,
    LinearIsometryEquiv.map_sub]

/-- **Test functions are dense in `W^{s,p}(E)`, `0 < s < 1`**, seminorm form: for `f ∈ Lᵖ(E; F)`
with `[f]_{W^{s,p}(E)} < ∞`, `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E, F)` with
`‖φ n - f‖_{Lᵖ} → 0` and `[φ n - f]_{W^{s,p}(E)} → 0`. -/
theorem exists_testFunction_tendsto_fracDiffENorm (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) (hf : MemLp f p μ) (hfs : fracDiffENorm μ univ p s f ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F),
      Tendsto (fun i => eLpNorm (fun x => φ i x - f x) p μ) atTop (𝓝 0) ∧
      Tendsto (fun i => fracDiffENorm μ univ p s (fun x => φ i x - f x)) atTop (𝓝 0) := by
  have hk : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 hs₁
  have hσ : Int.fract s = s := Int.fract_eq_self.2 ⟨hs₀.le, hs₁⟩
  have hW : MemWsp μ ⊤ p s f := by
    refine ⟨by rw [hk]; exact memWkp_zero_iff.2 (by simpa using hf), fun _ => ?_⟩
    rw [hk, hσ, weakIteratedFDeriv_zero, Opens.coe_top, fracDiffENorm_linearIsometryEquiv_comp
      (continuousMultilinearCurryFin0 ℝ E F).symm f]
    exact hfs.lt_top
  obtain ⟨φ, h1, h2⟩ := hW.exists_testFunction_tendsto hp hp'
  have h2 := h2 (by rw [hσ]; exact hs₀.ne')
  rw [hσ] at h2
  have h1 := h1 _ le_rfl
  revert h1 h2
  generalize ⌊s⌋₊ = k at hk ⊢
  subst hk
  intro h2 h1
  have e0 : ∀ i, (fun x => iteratedFDeriv ℝ 0 (φ i) x - weakIteratedFDeriv μ ⊤ 0 f x) =
      fun x => (continuousMultilinearCurryFin0 ℝ E F).symm (φ i x - f x) := fun i =>
    funext fun x => iteratedFDeriv_zero_sub_weakIteratedFDeriv_zero ..
  have e1 : ∀ i, eLpNorm (fun x => iteratedFDeriv ℝ 0 (φ i) x - weakIteratedFDeriv μ ⊤ 0 f x) p μ =
      eLpNorm (fun x => φ i x - f x) p μ := fun i =>
    by rw [e0, eLpNorm_linearIsometryEquiv_comp]
  have e2 : ∀ i, fracDiffENorm μ univ p s
      (fun x => iteratedFDeriv ℝ 0 (φ i) x - weakIteratedFDeriv μ ⊤ 0 f x) =
      fracDiffENorm μ univ p s (fun x => φ i x - f x) := fun i =>
    by
      rw [e0]
      exact fracDiffENorm_linearIsometryEquiv_comp
        (continuousMultilinearCurryFin0 ℝ E F).symm _
  simp only [e1, e2] at h1 h2
  exact ⟨φ, h1, h2⟩

end Density

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}

/-- **Test functions are dense in `W^{s,p}(E; F)`**, bundled form: for `1 ≤ p < ∞` and every real
`s`, the elements of `W^{s,p}(E; F)` represented by a test function are dense. -/
theorem WspSpace.dense_setOf_testFunction (hp : p ≠ ⊤) :
    Dense {u : WspSpace μ ⊤ p s F | ∃ φ : 𝓓((⊤ : Opens E), F), (u : E → F) =ᵐ[μ] φ} := by
  intro u
  have hp1 : 1 ≤ p := Fact.out
  set k := ⌊s⌋₊
  obtain ⟨φ, h1, h2⟩ := u.memWsp.exists_testFunction_tendsto hp1 hp
  have hφ : ∀ n, MemWsp μ ⊤ p s (φ n) := fun n => memWsp_testFunction hp1 hp (φ n)
  have hw : ∀ n, (WspSpace.ofMemWsp (hφ n) : E → F) =ᵐ[μ] φ n := fun n => by
    simpa using WspSpace.coeFn_ofMemWsp (hφ n)
  refine mem_closure_of_tendsto (f := fun n => WspSpace.ofMemWsp (hφ n)) (b := atTop) ?_
    (Eventually.of_forall fun n => ⟨φ n, hw n⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => WspSpace.norm_le_add _) ?_
  rw [← add_zero (0 : ℝ)]
  have hc : ∀ v : WspSpace μ ⊤ p s F, (v.toWkpSpace : E → F) = v := fun v => rfl
  have hw' : ∀ n, (WspSpace.ofMemWsp (hφ n) : E → F) =ᵐ[μ.restrict (⊤ : Opens E)] φ n :=
    fun n => WspSpace.coeFn_ofMemWsp (hφ n)
  refine Tendsto.add ?_ ?_
  · -- the `W^{k,p}` part
    simp only [WspSpace.toWkpSpace_sub]
    rw [← tendsto_iff_norm_sub_tendsto_zero, WkpSpace.tendsto_iff_eLpNorm]
    intro j hj
    have e : ∀ n, eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ ⊤ j u x)
        p μ = eLpNorm (fun x => weakIteratedFDeriv μ ⊤ j (WspSpace.ofMemWsp (hφ n)).toWkpSpace x -
          weakIteratedFDeriv μ ⊤ j u.toWkpSpace x) p (μ.restrict (⊤ : Opens E)) := fun n => by
      rw [hc, hc]
      simp only [restrict_top_eq]
      refine eLpNorm_congr_ae ?_
      have h₁ := weakIteratedFDeriv_congr_ae (j := j) (hw' n)
      have h₂ := weakIteratedFDeriv_testFunction_ae_eq (μ := μ) (φ n) j
      simp only [restrict_top_eq] at h₁ h₂
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      rw [hx₁, hx₂]
    exact (h1 j hj).congr e
  · -- the fractional part, through the homogeneous seminorm
    by_cases hσ : Int.fract s = 0
    · simp only [WspSpace.fracDiffQuotLp_of_fract_eq_zero hσ, norm_zero]
      exact tendsto_const_nhds
    set T : (E [×k]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F k :=
      (FrobeniusMultilinear.continuousLinearEquiv E F k).symm.toContinuousLinearMap
    have hb : ∀ n, homogeneousWspENorm μ ⊤ p s ⇑(WspSpace.ofMemWsp (hφ n) - u) ≤
        ‖T‖ₑ * fracDiffENorm μ univ p (Int.fract s)
          (fun x => iteratedFDeriv ℝ k (φ n) x - weakIteratedFDeriv μ ⊤ k u x) := by
      intro n
      have hae : (⇑(WspSpace.ofMemWsp (hφ n) - u) : E → F) =ᵐ[μ.restrict (⊤ : Opens E)]
          ⇑(φ n) - ⇑u := by
        filter_upwards [Lp.coeFn_sub (WspSpace.ofMemWsp (hφ n)).toLp u.toLp, hw' n] with x h₁ h₂
        rw [Pi.sub_apply, ← h₂, ← Pi.sub_apply, ← h₁]
        rfl
      have hg : MemWkp μ ⊤ p k (⇑(φ n) - ⇑u) :=
        (memWkp_testFunction (φ n)).sub u.memWsp.memWkp
      rw [homogeneousWspENorm_congr_ae hae,
        homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, hg.hasWeakFTaylorSeriesUpTo⟩]
      refine (fracDiffENorm_continuousLinearMap_comp_le T _).trans_eq ?_
      congr 1
      have h₁ := (memWkp_testFunction (μ := μ) (p := p) (k := k) (φ n)).weakIteratedFDeriv_sub
        u.memWsp.memWkp le_rfl
      have h₂ := weakIteratedFDeriv_testFunction_ae_eq (μ := μ) (φ n) k
      simp only [Opens.coe_top] at h₁ h₂ ⊢
      refine fracDiffENorm_congr_ae ?_
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      rw [hx₁, Pi.sub_apply, hx₂]
    have hlim : Tendsto (fun n => homogeneousWspENorm μ ⊤ p s
        ⇑(WspSpace.ofMemWsp (hφ n) - u)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
      simpa using ENNReal.Tendsto.const_mul (h2 hσ) (Or.inr enorm_ne_top)
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    refine this.congr fun n => ?_
    simp only [comp_apply, ← WspSpace.enorm_fracDiffQuotLp hσ]
    rfl

end Bundled

end PDEResLib

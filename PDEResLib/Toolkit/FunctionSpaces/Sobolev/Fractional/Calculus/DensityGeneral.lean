import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Mollification with general kernels in the Gagliardo seminorm

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `G` a real
Banach space and `1 ≤ p < ∞`. `Sobolev/Fractional/Calculus/Density.lean` proves that mollification
with normed `ContDiffBump` kernels converges in the Gagliardo seminorm and that mollifications have
a linear translation modulus. This file proves both for general kernels `K : E → ℝ`, with the
convolution `K ⋆[lsmul ℝ ℝ, μ] g` and the approximate identities of
`Toolkit/MeasureTheory/Convolution/ApproximateIdentity.lean`.

## Main results

* `PDEResLib.tendsto_fracDiffENorm_convolution_sub`: **mollification converges in the seminorm**,
  `[K i ⋆ g - g]_{W^{s,p}(E)} → 0` for `g ∈ Lᵖ` with `[g]_{W^{s,p}(E)} < ∞`, every real `s`, along
  integrable kernels with `∫ K i = 1`, uniformly bounded `L¹` norms and vanishing mass outside
  every ball (kernels of any sign).
* Special cases: `PDEResLib.tendsto_fracDiffENorm_convolution_sub_of_nonneg` (nonnegative
  kernels), `PDEResLib.tendsto_fracDiffENorm_convolution_sub_of_support_subset` (nonnegative
  kernels of integral `1` supported in `closedBall 0 (r i)`, `r i → 0`; no continuity is needed)
  and `PDEResLib.tendsto_fracDiffENorm_convolution_dilate_sub` (dilations `ε^{-n} K(ε⁻¹ ·)` of any
  `K ∈ L¹` with `∫ K = 1`).
* `PDEResLib.exists_eLpNorm_convolution_comp_add_sub_le_of_lipschitzWith`: for a compactly
  supported Lipschitz kernel `K` and `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the convolution `v = K ⋆ f` has a
  linear translation modulus `‖v(· + h) - v‖_{Lᵖ} ≤ A ‖h‖`.

## Implementation notes

* The proof of the seminorm convergence is the one of
  `PDEResLib.tendsto_fracDiffENorm_normed_convolution_sub`: by the translation form of the
  seminorm, `[K ⋆ g - g]ᵖ = ∫ ‖K ⋆ g_h - g_h‖ₚᵖ / ‖h‖^{n+sp} dμ(h)` with `g_h = g(· + h) - g`
  (the increments commute with the convolution almost everywhere,
  `PDEResLib.convolution_lsmul_comp_add_sub_ae_eq_increment`), and dominated convergence with the
  bound `(C + 1)ᵖ ‖g_h‖ₚᵖ / ‖h‖^{n+sp}` (Young's inequality), whose integral is `(C + 1)ᵖ [g]ᵖ`.
* For `K ∈ L¹` the convolution `K ⋆ g` need only exist almost everywhere; it is a.e. strongly
  measurable (`YoungConvolution.aestronglyMeasurable_convolution`), which is all the seminorm
  needs.
-/

open MeasureTheory Filter Set Metric Function
open scoped Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "lsm" => ContinuousLinearMap.lsmul ℝ ℝ

/-! ### Mollification converges in the seminorm -/

section Seminorm

omit [NormedSpace ℝ G] in
/-- `h ↦ ‖u(· + h) - u‖_{Lᵖ}` is measurable for a.e. strongly measurable `u`, `0 < p < ∞`. -/
theorem measurable_eLpNorm_comp_add_sub {u : E → G}
    (hu : AEStronglyMeasurable u μ) (hp0 : p ≠ 0) (hp' : p ≠ ⊤) :
    Measurable fun h => eLpNorm (fun x => u (x + h) - u x) p μ := by
  set u₀ := hu.mk u
  have hR : ∀ h : E, eLpNorm (fun x => u (x + h) - u x) p μ =
      eLpNorm (fun x => u₀ (x + h) - u₀ x) p μ := fun h => by
    refine eLpNorm_congr_ae ?_
    filter_upwards [(measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp
      hu.ae_eq_mk, hu.ae_eq_mk] with x h₁ h₂
    simp only [Function.comp_apply] at h₁
    rw [h₁, h₂]
  simp only [hR]
  have hmh : ∀ h : E, AEStronglyMeasurable (fun x => u₀ (x + h) - u₀ x) μ := fun h =>
    ((hu.stronglyMeasurable_mk.comp_measurable (measurable_add_const h)).sub
      hu.stronglyMeasurable_mk).aestronglyMeasurable
  simp_rw [fun h => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hmh h)]
  refine Measurable.pow_const ?_ _
  have hm : Measurable fun z : E × E => ‖u₀ (z.2 + z.1) - u₀ z.2‖ₑ ^ p.toReal :=
    ((hu.stronglyMeasurable_mk.comp_measurable (measurable_snd.add measurable_fst)).sub
      (hu.stronglyMeasurable_mk.comp_measurable measurable_snd)).enorm.pow_const _
  exact hm.lintegral_prod_right' (ν := μ)

variable [CompleteSpace G]

/-- **Mollification with general kernels converges in the Gagliardo seminorm** on the whole
space: let `1 ≤ p < ∞`, `s` real, `g ∈ Lᵖ(E; G)` with `[g]_{W^{s,p}(E)} < ∞`, and let `K i` be
(eventually) integrable kernels with `∫ K i = 1`, `∫ ‖K i‖ ≤ C < ∞`, and
`∫_{‖t‖ ≥ δ} ‖K i t‖ → 0` for every `δ > 0`. Then `[K i ⋆ g - g]_{W^{s,p}(E)} → 0`. -/
theorem tendsto_fracDiffENorm_convolution_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {K : ι → E → ℝ} {C : ℝ≥0∞}
    (hKi : ∀ᶠ i in l, Integrable (K i) μ) (hK1 : ∀ᶠ i in l, ∫ t, K i t ∂μ = 1)
    (hC : C ≠ ⊤) (hKC : ∀ᶠ i in l, ∫⁻ t, ‖K i t‖ₑ ∂μ ≤ C)
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p μ)
    (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun i => fracDiffENorm μ univ p s (K i ⋆[lsm, μ] g - g)) l (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set gh : E → E → G := fun h y => g (y + h) - g y
  have hgh : ∀ h, MemLp (gh h) p μ := fun h =>
    (hg.comp_measurePreserving (measurePreserving_add_right μ h)).sub hg
  set w : E → ℝ≥0∞ := fun h => ‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p.toReal)
  have hu : ∀ᶠ i in l, AEStronglyMeasurable (K i ⋆[lsm, μ] g - g) μ :=
    hKi.mono fun i hi =>
      (YoungConvolution.aestronglyMeasurable_convolution μ _ hi.1 hg.aestronglyMeasurable).sub hg.aestronglyMeasurable
  -- the increments of `K i ⋆ g - g` are `K i ⋆ g_h - g_h`
  have hinc : ∀ᶠ i in l, ∀ h, eLpNorm (fun x => (K i ⋆[lsm, μ] g - g) (x + h) -
      (K i ⋆[lsm, μ] g - g) x) p μ = eLpNorm (K i ⋆[lsm, μ] gh h - gh h) p μ := by
    filter_upwards [hKi] with i hi h
    refine eLpNorm_congr_ae ?_
    filter_upwards [convolution_lsmul_comp_add_sub_ae_eq_increment hi hg hp h] with x hx
    simp only [Pi.sub_apply, gh] at hx ⊢
    rw [← hx]
    abel
  refine ENNReal.tendsto_zero_of_tendsto_rpow hq ?_
  have key : ∀ᶠ i in l, fracDiffENorm μ univ p s (K i ⋆[lsm, μ] g - g) ^ p.toReal =
      ∫⁻ h, eLpNorm (fun x => (K i ⋆[lsm, μ] g - g) (x + h) - (K i ⋆[lsm, μ] g - g) x) p μ
        ^ p.toReal / w h ∂μ :=
    hu.mono fun i hi => fracDiffENorm_rpow_eq_lintegral_translation hp0 hp' hi
  refine Tendsto.congr' (key.mono fun i hi => hi.symm) ?_
  rw [← lintegral_zero]
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun h => (C + 1) ^ p.toReal * (eLpNorm (gh h) p μ ^ p.toReal / w h)) ?_ ?_ ?_
    (ae_of_all _ fun h => ?_)
  · -- measurability in `h`
    filter_upwards [hu] with i hi
    exact (((measurable_eLpNorm_comp_add_sub hi hp0 hp').pow_const _).div
      (measurable_enorm.pow_const _)).aemeasurable
  · -- domination by `(C + 1)ᵖ ‖g_h‖ₚᵖ / ‖h‖^{n + sp}`
    filter_upwards [hKi, hKC, hinc] with i hi hiC hii
    refine ae_of_all _ fun h => ?_
    rw [hii h, ← mul_div_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    gcongr
    refine (eLpNorm_sub_le hp).trans ?_
    rw [add_mul, one_mul]
    gcongr
    exact (eLpNorm_convolution_lsmul_le hi.1 (hgh h).aestronglyMeasurable hp).trans (by gcongr)
  · -- the dominating function integrates to `(C + 1)ᵖ [g]ᵖ`
    have hC1 : (C + 1) ^ p.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩)
    rw [lintegral_const_mul' _ _ hC1,
      ← fracDiffENorm_rpow_eq_lintegral_translation hp0 hp' hg.aestronglyMeasurable]
    exact ENNReal.mul_ne_top hC1 (ENNReal.rpow_ne_top_of_nonneg hq.le hgs)
  · -- pointwise convergence
    rcases eq_or_ne h 0 with rfl | hh
    · simpa [ENNReal.zero_rpow_of_pos hq] using tendsto_const_nhds
    have h1 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp
      (tendsto_eLpNorm_convolution_sub hKi hK1 hC hKC htail hp hp' (hgh h))
    rw [ENNReal.zero_rpow_of_pos hq] at h1
    have hw : w h ≠ 0 := (ENNReal.rpow_pos (enorm_pos.2 hh) enorm_ne_top).ne'
    refine (by simpa using ENNReal.Tendsto.div_const h1 (Or.inr hw) :
      Tendsto (fun i => eLpNorm (K i ⋆[lsm, μ] gh h - gh h) p μ ^ p.toReal / w h) l
        (𝓝 0)).congr' ?_
    filter_upwards [hinc] with i hi
    rw [hi h]

/-- **Mollification with nonnegative kernels converges in the Gagliardo seminorm**: as
`tendsto_fracDiffENorm_convolution_sub`, for (eventually) nonnegative integrable kernels `K i`
with `∫ K i = 1` and `∫_{‖t‖ ≥ δ} K i → 0` for every `δ > 0`. -/
theorem tendsto_fracDiffENorm_convolution_sub_of_nonneg {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {K : ι → E → ℝ} (hKi : ∀ᶠ i in l, Integrable (K i) μ)
    (hK0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] K i) (hK1 : ∀ᶠ i in l, ∫ t, K i t ∂μ = 1)
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ∫⁻ t in (ball 0 δ)ᶜ, ‖K i t‖ₑ ∂μ) l (𝓝 0))
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p μ)
    (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun i => fracDiffENorm μ univ p s (K i ⋆[lsm, μ] g - g)) l (𝓝 0) := by
  refine tendsto_fracDiffENorm_convolution_sub hKi hK1 ENNReal.one_ne_top ?_ htail hp hp' hg hgs
  filter_upwards [hKi, hK0, hK1] with i hi hi0 hi1
  rw [lintegral_enorm_eq_ofReal_integral hi hi0, hi1, ENNReal.ofReal_one]

/-- **Mollification with kernels of shrinking supports converges in the Gagliardo seminorm**: for
`1 ≤ p < ∞`, `s` real, `g ∈ Lᵖ` with `[g]_{W^{s,p}(E)} < ∞` and (eventually) nonnegative
integrable kernels `K i` with `∫ K i = 1` and `support (K i) ⊆ closedBall 0 (r i)`, `r i → 0`:
`[K i ⋆ g - g]_{W^{s,p}(E)} → 0`. No continuity of the kernels is needed. -/
theorem tendsto_fracDiffENorm_convolution_sub_of_support_subset {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {K : ι → E → ℝ} {r : ι → ℝ}
    (hKi : ∀ᶠ i in l, Integrable (K i) μ) (hK0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] K i)
    (hK1 : ∀ᶠ i in l, ∫ t, K i t ∂μ = 1) (hKs : ∀ᶠ i in l, support (K i) ⊆ closedBall 0 (r i))
    (hr : Tendsto r l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p μ)
    (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun i => fracDiffENorm μ univ p s (K i ⋆[lsm, μ] g - g)) l (𝓝 0) :=
  tendsto_fracDiffENorm_convolution_sub_of_nonneg hKi hK0 hK1
    (fun _ hδ => tendsto_setLIntegral_compl_ball_of_support_subset hr hKs hδ) hp hp' hg hgs

/-- **Dilations of an integrable kernel converge in the Gagliardo seminorm**: for `K ∈ L¹(E)` with
`∫ K = 1` (of any sign), `1 ≤ p < ∞`, `s` real and `g ∈ Lᵖ` with `[g]_{W^{s,p}(E)} < ∞`,
`[K_ε ⋆ g - g]_{W^{s,p}(E)} → 0` as `ε → 0⁺`, `K_ε = ε^{-n} K(ε⁻¹ ·)`, `n = dim E`. -/
theorem tendsto_fracDiffENorm_convolution_dilate_sub {K : E → ℝ} (hK : Integrable K μ)
    (hK1 : ∫ t, K t ∂μ = 1) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p μ)
    (hgs : fracDiffENorm μ univ p s g ≠ ⊤) :
    Tendsto (fun ε : ℝ => fracDiffENorm μ univ p s
      ((fun x => (ε ^ Module.finrank ℝ E)⁻¹ * K (ε⁻¹ • x)) ⋆[lsm, μ] g - g)) (𝓝[>] 0)
      (𝓝 0) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact tendsto_fracDiffENorm_convolution_sub (hpos.mono fun ε hε => integrable_dilate hK hε)
    (hpos.mono fun ε hε => (integral_dilate K hε).trans hK1) hK.2.ne
    (hpos.mono fun ε hε => (lintegral_enorm_dilate K hε).le)
    (fun _ hδ => tendsto_setLIntegral_compl_ball_dilate hK hδ) hp hp' hg hgs

end Seminorm

/-! ### Translation modulus of a mollification -/

section Lipschitz

/-- **Translation modulus of a mollification with a Lipschitz kernel**: for a compactly supported
Lipschitz `K : E → ℝ`, `1 ≤ p ≤ ∞` and `f ∈ Lᵖ(E; G)`, the convolution `v = K ⋆ f` satisfies
`‖v(· + h) - v‖_{Lᵖ} ≤ A ‖h‖` for all `h`, with `A = 2 μ(tsupport K) Lip(K) ‖f‖_{Lᵖ} < ∞`. -/
theorem exists_eLpNorm_convolution_comp_add_sub_le_of_lipschitzWith {K : E → ℝ} {L : ℝ≥0}
    (hK : LipschitzWith L K) (hKc : HasCompactSupport K) (hp : 1 ≤ p) {f : E → G}
    (hf : MemLp f p μ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ h : E, eLpNorm (fun x => (K ⋆[lsm, μ] f) (x + h) -
      (K ⋆[lsm, μ] f) x) p μ ≤ A * ‖h‖ₑ := by
  refine ⟨2 * μ (tsupport K) * L * eLpNorm f p μ, ?_, fun h => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      hKc.measure_lt_top.ne) ENNReal.coe_ne_top) hf.eLpNorm_ne_top
  · refine (eLpNorm_convolution_comp_add_sub_le
      (hK.continuous.integrable_of_hasCompactSupport hKc) hf hp h).trans ?_
    calc (∫⁻ t, ‖K (t + h) - K t‖ₑ ∂μ) * eLpNorm f p μ
        ≤ 2 * μ (tsupport K) * L * ‖h‖ₑ * eLpNorm f p μ := by
          gcongr
          exact lintegral_enorm_comp_add_sub_le_of_lipschitzWith hK h
      _ = 2 * μ (tsupport K) * L * eLpNorm f p μ * ‖h‖ₑ := by ring

end Lipschitz

end PDEResLib

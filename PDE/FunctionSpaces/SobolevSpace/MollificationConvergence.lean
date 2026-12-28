import PDE.FunctionSpaces.SobolevSpace.Mollification
import PDE.Background.MeasureTheory.MollifiersAndConvolution
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Convergence of mollifications in `Lᵖ`

Mollification along the standard bump sequence `η_n` (`rOut = 1/(n+1)`) converges:

* `tendsto_eLpNorm_convolution_normed_sub`: for `g ∈ Lᵖ(ℝᵈ)`, `1 ≤ p < ∞`,
  `‖g ⋆ η_n − g‖_{Lᵖ(ℝᵈ)} → 0` (approximate by a continuous compactly supported function,
  Young's inequality `eLpNorm_convolution_normed_le`, and dominated convergence for the
  continuous piece);
* `tendsto_eLpNorm_mollify_sub`: the same for the Sobolev-side mollification `mollify η_n U f`
  of an `Lᵖ(U)` class, measured in `Lᵖ(U)`;
* `ae_tendsto_mollify_class`: a.e. convergence on `U` (Lebesgue differentiation) for the class
  mollification;
* `fderiv_mollify_eq_mollify_weakDeriv`: the first-order case of `mollify_weakDeriv`.

These are the analytic inputs for the Sobolev chain rule and product rule
(`ChainRuleLipschitz.lean`, `ProductRuleSobolev.lean`).
-/

open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The scalar multiplication pairing on `ℝ` is symmetric. -/
theorem lsmul_real_flip :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
  ext
  simp

/-- Commutativity of the convolution with a normalized bump. -/
theorem convolution_normed_comm (φ : ContDiffBump (0 : Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume
      = φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [convolution_eq_swap, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

/-- **Young's inequality for the normalized bump** on functions:
`‖g ⋆ η‖_{Lᵖ(ℝᵈ)} ≤ ‖g‖_{Lᵖ(ℝᵈ)}` for `1 ≤ p < ∞`. -/
theorem eLpNorm_convolution_normed_le (φ : ContDiffBump (0 : Fin d → ℝ))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hp1 : 1 ≤ p)
    {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) p volume
      ≤ eLpNorm g p volume := by
  set g₀ := hg.mk g with hg₀def
  have hg₀meas : StronglyMeasurable g₀ := hg.stronglyMeasurable_mk
  have h_ae : g =ᵐ[volume] g₀ := hg.ae_eq_mk
  have hconv : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume)
      = fun x ↦ ∫ t, g₀ t • φ.normed volume (x - t) := by
    funext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    exact integral_congr_ae (h_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  have hconv_meas : AEStronglyMeasurable (fun x ↦ ∫ t, g₀ t • φ.normed volume (x - t)) volume := by
    rw [← hconv]
    exact hg.convolution _ φ.continuous_normed.aestronglyMeasurable
  have hpt_bound : ∀ x : Fin d → ℝ, ‖(∫ t, g₀ t • φ.normed volume (x - t))‖ₑ
      ≤ ∫⁻ t, ‖g₀ t‖ₑ * ‖φ.normed volume (x - t)‖ₑ := by
    intro x
    refine (enorm_integral_le_lintegral_enorm _).trans
      (le_of_eq (lintegral_congr fun t ↦ ?_))
    rw [smul_eq_mul, enorm_mul]
  have hmass : (∫⁻ y, ‖φ.normed volume y‖ₑ) = 1 := lintegral_enorm_normed φ
  have hw_meas : Measurable fun z : Fin d → ℝ ↦ ‖φ.normed volume z‖ₑ :=
    φ.continuous_normed.measurable.enorm
  have hF_meas : Measurable fun t ↦ ‖g₀ t‖ₑ := hg₀meas.measurable.enorm
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp1
  rw [hconv, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hconv_meas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc (∫⁻ x, ‖(∫ t, g₀ t • φ.normed volume (x - t))‖ₑ ^ p.toReal)
      ≤ ∫⁻ x, (∫⁻ t, ‖g₀ t‖ₑ * ‖φ.normed volume (x - t)‖ₑ) ^ p.toReal := by
        refine lintegral_mono fun x ↦ ?_
        exact ENNReal.rpow_le_rpow (hpt_bound x) (by positivity)
    _ ≤ ∫⁻ x, ‖g₀ x‖ₑ ^ p.toReal :=
        lintegral_convolution_pow_le (w := fun z ↦ ‖φ.normed volume z‖ₑ) (F := fun t ↦ ‖g₀ t‖ₑ)
          hpR hw_meas hF_meas hmass
    _ = ∫⁻ x, ‖g x‖ₑ ^ p.toReal := by
        refine lintegral_congr_ae (h_ae.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]

/-- The convolution of a bounded function with a normalized bump is bounded by the same
constant. -/
theorem abs_convolution_normed_le (φ : ContDiffBump (0 : Fin d → ℝ))
    {g : (Fin d → ℝ) → ℝ} (_hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (x : Fin d → ℝ) :
    |(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x| ≤ C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : Integrable (fun t ↦ C * φ.normed volume (x - t)) volume :=
    (integrable_normed_shift φ x).const_mul C
  have hbound : ∀ t, ‖g t * φ.normed volume (x - t)‖ ≤ C * φ.normed volume (x - t) := by
    intro t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_right (hC t) (φ.nonneg_normed _)
  calc |∫ t, g t * φ.normed volume (x - t)|
      = ‖∫ t, g t * φ.normed volume (x - t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, C * φ.normed volume (x - t) :=
        norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
    _ = C := by rw [integral_const_mul, integral_normed_shift, mul_one]

/-- The convolution with a bump of outer radius `≤ 1` of a compactly supported function is
supported in the closed `1`-thickening of its support. -/
theorem convolution_normed_eq_zero_of_notMem (φ : ContDiffBump (0 : Fin d → ℝ))
    (hr : φ.rOut ≤ 1) {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hx : x ∉ cthickening 1 (tsupport g)) :
    (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) :=
    hne
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := g) (g := φ.normed volume) hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsub
  rw [φ.support_normed_eq] at hb
  apply hx
  refine mem_cthickening_of_dist_le x a 1 _ (subset_tsupport g ha) ?_
  rw [← hab, dist_eq_norm, add_sub_cancel_left]
  exact le_trans (le_of_lt (mem_ball_zero_iff.mp hb)) hr

/-- **Convergence for continuous compactly supported functions**: `h ⋆ η_n → h` in `Lᵖ(ℝᵈ)`
(`p < ∞`), by dominated convergence. -/
theorem tendsto_eLpNorm_convolution_sub_of_continuous
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x - h x)
      p volume) atTop (𝓝 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  -- bound on `h`
  obtain ⟨C₀, hC₀⟩ := hhc.isCompact.exists_bound_of_continuousOn hh.continuousOn
  set C : ℝ := max C₀ 0 with hCdef
  have hC : ∀ x, |h x| ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport h
    · exact le_trans (hC₀ x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hC0 : 0 ≤ C := le_max_right _ _
  set K' := cthickening 1 (tsupport h) with hK'def
  have hK'c : IsCompact K' := hhc.isCompact.cthickening
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  -- the sequence of functions and its convolution
  set conv : ℕ → (Fin d → ℝ) → ℝ := fun n ↦
    h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume with hconv
  have hconv_cont : ∀ n, Continuous (conv n) := fun n ↦
    (Mollifier.stdBumpSeq n).hasCompactSupport_normed.continuous_convolution_right _
      hh.locallyIntegrable (Mollifier.stdBumpSeq n).continuous_normed
  have hrOut : ∀ n, (Mollifier.stdBumpSeq (d := d) n).rOut ≤ 1 := by
    intro n
    rw [Mollifier.stdBumpSeq_rOut]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hvanish : ∀ n, ∀ x, x ∉ K' → conv n x - h x = 0 := by
    intro n x hx
    have h1 : conv n x = 0 := convolution_normed_eq_zero_of_notMem _ (hrOut n) hx
    have h2 : h x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hx (self_subset_cthickening _ hm))
    rw [h1, h2, sub_zero]
  have hbdd : ∀ n, ∀ x, ‖conv n x - h x‖ₑ ^ p.toReal ≤
      K'.indicator (fun _ ↦ (ENNReal.ofReal (2 * C)) ^ p.toReal) x := by
    intro n x
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.rpow_le_rpow ?_ hpR.le
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |conv n x - h x| ≤ |conv n x| + |h x| := abs_sub _ _
        _ ≤ C + C := add_le_add
            (abs_convolution_normed_le _ hh.aestronglyMeasurable hC x) (hC x)
        _ = 2 * C := by ring
    · rw [Set.indicator_of_notMem hx, hvanish n x hx, enorm_zero, ENNReal.zero_rpow_of_pos hpR]
  -- dominated convergence at the `lintegral` level
  have hlint : Tendsto (fun n ↦ ∫⁻ x, ‖conv n x - h x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    have h0 : (∫⁻ (x : Fin d → ℝ), ‖(0 : ℝ)‖ₑ ^ p.toReal) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hpR]
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence
      (K'.indicator (fun _ ↦ (ENNReal.ofReal (2 * C)) ^ p.toReal)) ?_ ?_ ?_ ?_
    · intro n
      exact ((hconv_cont n).sub hh).measurable.enorm.pow_const _
    · intro n; exact Eventually.of_forall (hbdd n)
    · rw [lintegral_indicator hK'm, setLIntegral_const]
      exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpR.le ENNReal.ofReal_ne_top)
        hK'c.measure_lt_top).ne
    · refine Eventually.of_forall (fun x ↦ ?_)
      have hpt' : Tendsto (fun n ↦ conv n x) atTop (𝓝 (h x)) := by
        have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
          (φ := fun n ↦ Mollifier.stdBumpSeq (d := d) n)
          Mollifier.tendsto_stdBumpSeq_rOut hh x
        refine this.congr (fun n ↦ ?_)
        show ((Mollifier.stdBumpSeq (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x
          = (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x
        rw [convolution_normed_comm]
      have hsub : Tendsto (fun n ↦ conv n x - h x) atTop (𝓝 0) := by
        have := hpt'.sub (tendsto_const_nhds (x := h x))
        rwa [sub_self] at this
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_enorm.tendsto _).comp hsub)
  -- pass to the `eLpNorm`
  have heq : ∀ n, eLpNorm (fun x ↦ conv n x - h x) p volume
      = (∫⁻ x, ‖conv n x - h x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := fun n ↦
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (by fun_prop)
  show Tendsto (fun n ↦ eLpNorm (fun x ↦ conv n x - h x) p volume) atTop (𝓝 0)
  simp_rw [heq]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint

/-- **Convergence of mollifications in `Lᵖ(ℝᵈ)`**: for `g ∈ Lᵖ(ℝᵈ)`, `1 ≤ p < ∞`,
`‖g ⋆ η_n − g‖_{Lᵖ} → 0` along the standard bump sequence. -/
theorem tendsto_eLpNorm_convolution_normed_sub
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p volume) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x - g x)
      p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, hε.ne']
  -- continuous compactly supported approximation
  obtain ⟨h, hhc, hgh, hh, hhLp⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hpt hε3
  have hloc_g : LocallyIntegrable g volume := hg.locallyIntegrable hp1
  have hloc_h : LocallyIntegrable h volume := hhLp.locallyIntegrable hp1
  have hloc_gh : LocallyIntegrable (g - h) volume := hloc_g.sub hloc_h
  -- convergence of the continuous piece
  have hcont := tendsto_eLpNorm_convolution_sub_of_continuous hp0 hpt hh hhc
  rw [ENNReal.tendsto_nhds_zero] at hcont
  filter_upwards [hcont (ε / 3) (pos_iff_ne_zero.mpr hε3)] with n hn
  set φ := Mollifier.stdBumpSeq (d := d) n with hφ
  -- pointwise decomposition
  have hex_g : ConvolutionExists g (φ.normed volume) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right _ hloc_g φ.continuous_normed
  have hex_h : ConvolutionExists h (φ.normed volume) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right _ hloc_h φ.continuous_normed
  have hsplit : ∀ x,
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - g x
      = ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
        + ((h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x)
        + (h x - g x) := by
    intro x
    have hsub : ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
        = (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
          - (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, Pi.sub_apply, sub_smul]
      exact integral_sub (hex_g x) (hex_h x)
    rw [hsub]; ring
  -- measurability of the pieces
  have hm1 : AEStronglyMeasurable
      ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) volume :=
    (φ.hasCompactSupport_normed.continuous_convolution_right _ hloc_gh
      φ.continuous_normed).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x ↦
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) volume :=
    ((φ.hasCompactSupport_normed.continuous_convolution_right _ hloc_h
      φ.continuous_normed).sub hh).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun x ↦ h x - g x) volume :=
    hhLp.aestronglyMeasurable.sub hg.aestronglyMeasurable
  -- Young for the first piece
  have h1 : eLpNorm ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) p volume
      ≤ ε / 3 :=
    (eLpNorm_convolution_normed_le φ hp0 hpt hp1
      (hg.aestronglyMeasurable.sub hhLp.aestronglyMeasurable)).trans hgh
  have h3 : eLpNorm (fun x ↦ h x - g x) p volume ≤ ε / 3 := by
    have : (fun x ↦ h x - g x) = h - g := rfl
    rw [this, eLpNorm_sub_comm]; exact hgh
  calc eLpNorm (fun x ↦
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - g x) p volume
      = eLpNorm (fun x ↦
          ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
          + ((h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x)
          + (h x - g x)) p volume := by
        congr 1; funext x; exact hsplit x
    _ ≤ eLpNorm (fun x ↦
          ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x
          + ((h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x)) p volume
        + eLpNorm (fun x ↦ h x - g x) p volume :=
        eLpNorm_add_le hp1
    _ ≤ (eLpNorm ((g - h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) p volume
          + eLpNorm (fun x ↦
            (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) p volume)
        + eLpNorm (fun x ↦ h x - g x) p volume :=
        add_le_add (eLpNorm_add_le hp1) le_rfl
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add h1 hn) h3
    _ = ε := ENNReal.add_thirds ε

/-- **Convergence of the class mollification in `Lᵖ(U)`**: for an `Lᵖ(U)` class `f`
(`1 ≤ p < ∞`), `‖mollify η_n U f − f‖_{Lᵖ(U)} → 0`. -/
theorem tendsto_eLpNorm_mollify_sub (hU : IsOpen U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} (hf : MemLp f p (μU d U)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ mollify (Mollifier.stdBumpSeq n) U f x - f x) p (μU d U))
      atTop (𝓝 0) := by
  have hext : MemLp (extZ U f) p volume := by
    rw [extZ, memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet]; exact hf
  have hglob := tendsto_eLpNorm_convolution_normed_sub hp1 hpt hext
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglob
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  calc eLpNorm (fun x ↦ mollify (Mollifier.stdBumpSeq n) U f x - f x) p (μU d U)
      = eLpNorm (fun x ↦ mollify (Mollifier.stdBumpSeq n) U f x - extZ U f x) p (μU d U) := by
        refine eLpNorm_congr_ae ((extZ_ae_eq hU.measurableSet f).mono fun x hx ↦ ?_)
        dsimp only; rw [hx]
    _ ≤ eLpNorm (fun x ↦ mollify (Mollifier.stdBumpSeq n) U f x - extZ U f x) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := rfl

/-- **A.e. convergence of the class mollification** on `U` for a locally integrable class. -/
theorem ae_tendsto_mollify_class (hU : IsOpen U) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : LocallyIntegrableOn (f : (Fin d → ℝ) → ℝ) U volume) :
    ∀ᵐ x ∂(μU d U), Tendsto (fun n ↦ mollify (Mollifier.stdBumpSeq n) U f x) atTop
      (𝓝 ((f : (Fin d → ℝ) → ℝ) x)) := by
  have h := Mollifier.ae_tendsto_mollify hU hf
  unfold μU
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [h] with x hx hxU
  refine (hx hxU).congr (fun n ↦ ?_)
  rw [mollify_eq_integral_muU _ hU]
  rfl

/-- **First-order case of `mollify_weakDeriv`**: `∂ᵢ(mollify η U u) x = mollify η U (∂ᵢu) x`
whenever the closed `rOut`-ball around `x` lies in `U`. -/
theorem fderiv_mollify_eq_mollify_weakDeriv {p : ℝ≥0∞} [Fact (1 ≤ p)] {hU : IsOpen U}
    (φ : ContDiffBump (0 : Fin d → ℝ)) (u : WkpU d 1 p U hU) (i : Fin d)
    (x : Fin d → ℝ) (hx : Metric.closedBall x φ.rOut ⊆ U) :
    fderiv ℝ (mollify φ U u.val.val) x (Pi.single i 1)
      = mollify φ U (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i)) x := by
  have h := mollify_weakDeriv φ u 1 le_rfl (fun _ ↦ i) x hx
  have h1 : (iteratedFDeriv ℝ ((1 : ℕ+) : ℕ) (mollify φ U u.val.val) x) (unitSeq (fun _ ↦ i))
      = fderiv ℝ (mollify φ U u.val.val) x (Pi.single i 1) := by
    show (iteratedFDeriv ℝ 1 (mollify φ U u.val.val) x) (unitSeq (n := 1) (fun _ ↦ i)) = _
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [← h1]
  exact h

/-- Support of the convolution with a bump of radius `≤ δ` of a function supported in `K'`:
contained in `cthickening δ K'` (variant of `tsupport_convolution_normed_subset` without the
compactness of `K'`). -/
theorem tsupport_convolution_normed_subset' {K' : Set (Fin d → ℝ)} {h : (Fin d → ℝ) → ℝ}
    (hh : Function.support h ⊆ K') (φ : ContDiffBump (0 : Fin d → ℝ)) {δ : ℝ}
    (hδ : φ.rOut ≤ δ) :
    tsupport (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) ⊆ cthickening δ K' := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := h) (g := φ.normed volume) hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsub
  rw [φ.support_normed_eq] at hb
  refine mem_cthickening_of_dist_le x a δ _ (hh ha) ?_
  rw [← hab, dist_eq_norm, add_sub_cancel_left]
  exact le_trans (le_of_lt (mem_ball_zero_iff.mp hb)) hδ

/-! ## Local `L¹` convergence for locally integrable classes -/

/-- **Locality of the mollification**: if the open `rOut`-ball around `x` lies in `K'`, then
`mollify φ U f x` only sees `f` on `K'`. -/
theorem mollify_eq_convolution_indicator (φ : ContDiffBump (0 : Fin d → ℝ))
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) {K' : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : ball x φ.rOut ⊆ K') :
    mollify φ U f x
      = (K'.indicator (extZ U f) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x := by
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ K'
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    have h0 : φ.normed volume (x - t) = 0 := by
      have hnot : x - t ∉ Function.support (φ.normed volume) := by
        rw [φ.support_normed_eq]
        intro hmem
        apply ht
        apply hx
        rw [mem_ball, dist_comm, dist_eq_norm]
        exact mem_ball_zero_iff.mp hmem
      exact Function.notMem_support.mp hnot
    rw [h0, smul_zero, smul_zero]

/-- **Local `L¹` convergence of mollifications**: for a locally integrable class `f` on `U` and a
compact `K ⊆ U`, `∫_K |mollify η_n U f − f| → 0`. -/
theorem tendsto_setIntegral_abs_mollify_sub (hU : IsOpen U) {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : LocallyIntegrableOn (f : (Fin d → ℝ) → ℝ) U volume) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun n ↦ ∫ x in K, |mollify (Mollifier.stdBumpSeq n) U f x - f x|) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening δ K with hK'
  have hK'c : IsCompact K' := hK.cthickening
  have hK'U : K' ⊆ U := hKδ
  set h : (Fin d → ℝ) → ℝ := K'.indicator (extZ U f) with hhdef
  -- `h ∈ L¹(ℝᵈ)`
  have hh : MemLp h 1 volume := by
    rw [hhdef, memLp_indicator_iff_restrict hK'c.isClosed.measurableSet.nullMeasurableSet, memLp_one_iff_integrable]
    have h1 : IntegrableOn (f : (Fin d → ℝ) → ℝ) K' volume :=
      hf.integrableOn_compact_subset hK'U hK'c
    exact h1.congr_fun (fun x hx ↦ (Set.indicator_of_mem (hK'U hx) _).symm)
      hK'c.isClosed.measurableSet
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable le_rfl
  have hconv := tendsto_eLpNorm_convolution_normed_sub le_rfl ENNReal.one_ne_top hh
  -- the global `L¹` error dominates the local one, eventually
  have hev : ∀ᶠ n in atTop, ∫ x in K, |mollify (Mollifier.stdBumpSeq n) U f x - f x|
      ≤ (eLpNorm (fun x ↦
          (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x
          - h x) 1 volume).toReal := by
    have hr := (Mollifier.tendsto_stdBumpSeq_rOut (d := d)).eventually (gt_mem_nhds hδ)
    filter_upwards [hr] with n hn
    set φ := Mollifier.stdBumpSeq (d := d) n with hφ
    have hloc : ∀ x ∈ K, mollify φ U f x - f x
        = (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x := by
      intro x hx
      have hball : ball x φ.rOut ⊆ K' :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall hn.le).trans
          (closedBall_subset_cthickening hx δ))
      rw [mollify_eq_convolution_indicator φ f hball]
      congr 1
      rw [hhdef, Set.indicator_of_mem (self_subset_cthickening _ hx), extZ,
        Set.indicator_of_mem (hKU hx)]
    have hcont : Continuous (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) :=
      φ.hasCompactSupport_normed.continuous_convolution_right _ hh_loc φ.continuous_normed
    have hint : Integrable (fun x ↦
        (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) volume :=
      (hcont.integrable_of_hasCompactSupport ?_).sub (memLp_one_iff_integrable.mp hh)
    swap
    · exact HasCompactSupport.of_support_subset_isCompact hK'c.cthickening
        ((subset_tsupport _).trans
          (tsupport_convolution_normed_subset' Set.support_indicator_subset φ hn.le))
    calc ∫ x in K, |mollify φ U f x - f x|
        = ∫ x in K, |(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x| :=
          setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦ by rw [hloc x hx]
      _ ≤ ∫ x, |(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x| :=
          setIntegral_le_integral hint.norm (ae_of_all _ fun x ↦ abs_nonneg _)
      _ = (eLpNorm (fun x ↦
            (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) x - h x) 1 volume).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm hint.1, ← integral_norm_eq_lintegral_enorm hint.1]
          simp [Real.norm_eq_abs]
  have hlim : Tendsto (fun n ↦ (eLpNorm (fun x ↦
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Mollifier.stdBumpSeq (d := d) n).normed volume) x
        - h x) 1 volume).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    rw [ENNReal.toReal_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ setIntegral_nonneg hK.isClosed.measurableSet
      fun x _ ↦ abs_nonneg _) hev


end Sobolev

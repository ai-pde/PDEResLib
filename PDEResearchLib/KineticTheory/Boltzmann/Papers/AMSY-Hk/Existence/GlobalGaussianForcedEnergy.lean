import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianModeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianMild
import PDEResearchLib.Toolkit.MeasureTheory.L2ProductConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Closure of the forced Gaussian mode estimate in time -/

open Set MeasureTheory Filter PDEResLib
open scoped Topology NNReal ENNReal InnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3

/-- Assume `S.IsBound 1 0`, `F` is integrable on `Ioo 0 T`, and `t ∈ Icc 0 T`. Then the map `fun r
=> S (t - r) (F r)` is integrable between `0` and `t` with respect to `volume`. -/
private theorem intervalIntegrable_modeForcing (S : C0Semigroup ℂ V) (hS : S.IsBound 1 0)
    {T t : ℝ} {F : ℝ → V} (hF : IntegrableOn F (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => S (t - r) (F r)) volume 0 t := by
  let S₀ (q : ℝ) := (S (max q 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × V => S₀ p.1 p.2 := by
    refine S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) ?_
    exact fun p => ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (q : ℝ) : ‖S₀ q‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max q 0) (le_max_right q 0)
  have hFC : IntegrableOn F (Icc 0 T) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hInt := Duhamel.TimeDependent.intervalIntegrable_forcing_integrand S₀ hSc hS₀ hFC ht
  refine hInt.congr fun r hr => ?_
  have hr' : r ∈ Icc 0 t := by simpa only [uIcc_of_le ht.1] using uIoc_subset_uIcc hr
  change S (max (t - r) 0) (F r) = _
  rw [max_eq_left (sub_nonneg.mpr hr'.2)]

/-- Assume `S.IsBound 1 0`, `F` is integrable on `Ioo 0 T`, and `t ∈ Icc 0 T`. Then the norm of
`S.mild 0 F t` is bounded above by `∫ r in Ioo 0 T, ‖F r‖`. -/
private theorem norm_modeMild_zero_le (S : C0Semigroup ℂ V) (hS : S.IsBound 1 0)
    {T t : ℝ} {F : ℝ → V} (hF : IntegrableOn F (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    ‖S.mild 0 F t‖ ≤ ∫ r in Ioo 0 T, ‖F r‖ := by
  have hFt := hF.mono_set (Ioo_subset_Ioo_right ht.2)
  rw [C0Semigroup.mild, map_zero, zero_add, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_of_norm_le hFt.norm ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    have h : ‖S (t - r)‖ ≤ 1 := by
      simpa using hS (t - r) (sub_nonneg.mpr hr.2.le)
    exact ((S (t - r)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg (F r))).trans_eq (one_mul _))
  · exact setIntegral_mono_set hF.norm (ae_of_all _ fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall (Ioo_subset_Ioo_right ht.2))

/-- Assume `S.IsBound 1 0`, `F` is integrable on `Ioo 0 T`, `G` is integrable on `Ioo 0 T`, and `t
∈ Icc 0 T`. Then `S.mild 0 (fun r => F r - G r) t` equals `S.mild 0 F t - S.mild 0 G t`. -/
private theorem modeMild_zero_sub (S : C0Semigroup ℂ V) (hS : S.IsBound 1 0)
    {T t : ℝ} {F G : ℝ → V} (hF : IntegrableOn F (Ioo 0 T)) (hG : IntegrableOn G (Ioo 0 T))
    (ht : t ∈ Icc 0 T) :
    S.mild 0 (fun r => F r - G r) t = S.mild 0 F t - S.mild 0 G t := by
  simp only [C0Semigroup.mild, map_zero, zero_add, map_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_modeForcing S hS hF ht)
    (intervalIntegrable_modeForcing S hS hG ht)

/-- If `F` is integrable with respect to `μ` and `G` is integrable with respect to `μ`, then `(∫
r, ‖F r - G r‖ ∂μ)` equals the norm of `hF.toL1 F - hG.toL1 G`. -/
private theorem mode_forcing_ae_of_approximation {μ : Measure ℝ} {F G : ℝ → V}
    (hF : Integrable F μ) (hG : Integrable G μ) :
    (∫ r, ‖F r - G r‖ ∂μ) = ‖hF.toL1 F - hG.toL1 G‖ := by
  have hsub : Integrable (fun r => F r - G r) μ := hF.sub hG
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
    integral_norm_eq_lintegral_enorm hsub.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  have h := (Lp.coeFn_sub (hF.toL1 F) (hG.toL1 G)).trans
    (hF.coeFn_toL1.sub hG.coeFn_toL1)
  exact h.symm.mono fun _ he => congrArg enorm he

/-- Assume `u` is integrable with respect to `μ`, `∀ j, Integrable (U j) μ`, `b` converges to `0`
at infinity, and `∀ j, ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j`. Then `(fun j => ∫ t, L (U j t) ∂μ)`
converges to `(∫ t, L (u t) ∂μ)` at infinity. -/
private theorem tendsto_integral_clm_of_uniform_diff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (L : E →L[ℂ] ℂ) {u : ℝ → E} {U : ℕ → ℝ → E}
    (hu : Integrable u μ) (hU : ∀ j, Integrable (U j) μ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ j, ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j) :
    Tendsto (fun j => ∫ t, L (U j t) ∂μ) atTop (𝓝 (∫ t, L (u t) ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun j => (μ Set.univ).toReal * (‖L‖ * b j))
    (fun _ => norm_nonneg _) (fun j => ?_) ?_
  · rw [← integral_sub (L.integrable_comp (hU j)) (L.integrable_comp hu)]
    refine (norm_integral_le_of_norm_le (integrable_const (‖L‖ * b j)) ?_).trans_eq ?_
    · exact (hd j).mono fun t ht => by
        rw [← map_sub]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    · rw [integral_const]
      rfl
  · simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hb)

/-- If `vSeq` converges to `v` at infinity and `∀ j, (vSeq j : ℝ → E) =ᵐ[μ] f j`, then `(fun j =>
∫ t, C (f j t) ∂μ)` converges to `(∫ t, C (v t) ∂μ)` at infinity. -/
private theorem tendsto_integral_clm_of_lpTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure ℝ}
    [IsFiniteMeasure μ] (C : E →L[ℂ] ℂ) {v : Lp E 2 μ} {vSeq : ℕ → Lp E 2 μ}
    (hv : Tendsto vSeq atTop (𝓝 v)) {f : ℕ → ℝ → E}
    (hf : ∀ j, (vSeq j : ℝ → E) =ᵐ[μ] f j) :
    Tendsto (fun j => ∫ t, C (f j t) ∂μ) atTop (𝓝 (∫ t, C (v t) ∂μ)) := by
  let c : Lp ℂ 2 μ := (memLp_const (μ := μ) (1 : ℂ)).toLp (fun _ => 1)
  let J : Lp E 2 μ →L[ℂ] E := (ContinuousLinearMap.lsmul ℂ (E := E) ℂ).lpPairing μ 2 2 c
  have hJ (g : Lp E 2 μ) : J g = ∫ t, g t ∂μ := by
    rw [show J g = _ from ContinuousLinearMap.lpPairing_eq_integral ..]
    have hc : (c : ℝ → ℂ) =ᵐ[μ] fun _ => 1 := (memLp_const (μ := μ) (1 : ℂ)).coeFn_toLp
    exact integral_congr_ae (hc.mono fun t ht => by
      change c t • g t = g t
      rw [ht, one_smul])
  have hC (g : Lp E 2 μ) : (C.comp J) g = ∫ t, C (g t) ∂μ := by
    rw [ContinuousLinearMap.comp_apply, hJ, C.integral_comp_comm
      ((Lp.memLp g).integrable (by norm_num))]
  have h := ((C.comp J).continuous.tendsto v).comp hv
  rw [hC] at h
  refine h.congr fun j => ?_
  rw [Function.comp_apply, hC]
  exact integral_congr_ae ((hf j).mono fun _ he => congrArg C he)

/-- If `vSeq` converges to `v` at infinity and `∀ j, (vSeq j : ℝ → E) =ᵐ[μ] f j`, then `(fun j =>
∫ t, C (f j t) ∂μ)` converges to `(∫ t, C (g t) ∂μ)` at infinity. -/
private theorem tendsto_integral_clm_of_lpOne {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure ℝ}
    (C : E →L[ℂ] ℂ) {v : Lp E 1 μ} {vSeq : ℕ → Lp E 1 μ}
    (hv : Tendsto vSeq atTop (𝓝 v)) {f : ℕ → ℝ → E} {g : ℝ → E}
    (hf : ∀ j, (vSeq j : ℝ → E) =ᵐ[μ] f j) (hg : (v : ℝ → E) =ᵐ[μ] g) :
    Tendsto (fun j => ∫ t, C (f j t) ∂μ) atTop (𝓝 (∫ t, C (g t) ∂μ)) := by
  let J := MeasureTheory.L1.integralCLM' (α := ℝ) (E := E) (μ := μ) ℂ
  have hC (p : Lp E 1 μ) : (C.comp J) p = ∫ t, C (p t) ∂μ := by
    rw [ContinuousLinearMap.comp_apply, show J p = ∫ t, p t ∂μ by
      calc
        J p = MeasureTheory.L1.integral p := (MeasureTheory.L1.integral_eq' (𝕜 := ℂ) p).symm
        _ = _ := MeasureTheory.L1.integral_eq_integral p,
      C.integral_comp_comm (memLp_one_iff_integrable.1 (Lp.memLp p))]
  have h := ((C.comp J).continuous.tendsto v).comp hv
  rw [hC, integral_congr_ae (hg.mono fun _ he => congrArg C he)] at h
  refine h.congr fun j => ?_
  rw [Function.comp_apply, hC]
  exact integral_congr_ae ((hf j).mono fun _ he => congrArg C he)

/-- Assume `F` is integrable with respect to `μ`, `u` is almost everywhere strongly measurable
with respect to `μ`, and `∀ᵐ t ∂μ, ‖u t‖ ≤ A`. Then `fun t => RCLike.re ⟪F t, u t⟫_ℂ` is
integrable with respect to `μ`. -/
private theorem integrable_modePower {μ : Measure ℝ} {F u : ℝ → V}
    (hF : Integrable F μ) (hu : AEStronglyMeasurable u μ)
    {A : ℝ} (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ A) :
    Integrable (fun t => RCLike.re ⟪F t, u t⟫_ℂ) μ := by
  refine (hF.norm.mul_const A).mono' (hF.aestronglyMeasurable.inner hu).re ?_
  exact hb.mono fun t ht => (RCLike.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))

/-- Convergence of the force and solution approximants gives convergence of their integrated real
energy pairings. -/
private theorem tendsto_integral_modePower {μ : Measure ℝ} {F u : ℝ → V}
    {Fm U : ℕ → ℝ → V} (hF : Integrable F μ) (hFm : ∀ j, Integrable (Fm j) μ)
    (hu : AEStronglyMeasurable u μ) (hU : ∀ j, AEStronglyMeasurable (U j) μ)
    {A : ℝ} {B b : ℕ → ℝ} (hA : ∀ᵐ t ∂μ, ‖u t‖ ≤ A)
    (hB : ∀ j, ∀ᵐ t ∂μ, ‖U j t‖ ≤ B j)
    (hUsub : ∀ j, ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j)
    (hb : Tendsto b atTop (𝓝 0))
    (hFm' : Tendsto (fun j => (hFm j).toL1 (Fm j)) atTop (𝓝 (hF.toL1 F))) :
    Tendsto (fun j => ∫ t, RCLike.re ⟪Fm j t, U j t⟫_ℂ ∂μ) atTop
      (𝓝 (∫ t, RCLike.re ⟪F t, u t⟫_ℂ ∂μ)) := by
  let N (j : ℕ) := ‖(hFm j).toL1 (Fm j)‖
  let d (j : ℕ) := dist ((hFm j).toL1 (Fm j)) (hF.toL1 F)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, dist_self] using hFm'.dist (tendsto_const_nhds (x := hF.toL1 F))
  have hN : Tendsto N atTop (𝓝 ‖hF.toL1 F‖) := hFm'.norm
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun j => N j * b j + d j * A)
    (fun _ => norm_nonneg _) (fun j => ?_) ?_
  · have hP := integrable_modePower (hFm j) (hU j) (hB j)
    have hQ := integrable_modePower hF hu hA
    rw [← integral_sub hP hQ]
    have hmajor := ((hFm j).norm.mul_const (b j)).add
      (((hFm j).sub hF).norm.mul_const A)
    refine (norm_integral_le_of_norm_le hmajor ?_).trans_eq ?_
    · filter_upwards [hUsub j, hA] with t ht ht'
      have he : ⟪Fm j t, U j t⟫_ℂ - ⟪F t, u t⟫_ℂ =
          ⟪Fm j t, U j t - u t⟫_ℂ + ⟪Fm j t - F t, u t⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left]
        ring
      change |(⟪Fm j t, U j t⟫_ℂ).re - (⟪F t, u t⟫_ℂ).re| ≤ _
      rw [← Complex.sub_re, he, Complex.add_re]
      exact (abs_add_le _ _).trans (add_le_add
        ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ht (norm_nonneg _))))
        ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ht' (norm_nonneg _)))))
    · change (∫ t, ‖Fm j t‖ * b j + ‖(Fm j - F) t‖ * A ∂μ) = _
      rw [integral_add ((hFm j).norm.mul_const _) (((hFm j).sub hF).norm.mul_const _),
        integral_mul_const, integral_mul_const]
      have hn : N j = ∫ t, ‖Fm j t‖ ∂μ := by
        dsimp only [N]
        rw [Lp.norm_def, eLpNorm_congr_ae (hFm j).coeFn_toL1,
          eLpNorm_one_eq_lintegral_enorm,
          integral_norm_eq_lintegral_enorm (hFm j).aestronglyMeasurable]
      dsimp only [d]
      rw [← hn, dist_eq_norm]
      simp only [Pi.sub_apply, mode_forcing_ae_of_approximation (hFm j) hF]
  · simpa only [mul_zero, zero_mul, add_zero] using (hN.mul hb).add (hd.mul tendsto_const_nhds)

/-- For zero initial data, half the terminal mode energy plus the squared $L^2$ dissipation equals
the time-integrated work of the forcing. -/
private theorem modeEnergy_eq_Lp_norm {K : CollisionKernel 3}
    (S : C0Semigroup ℂ V) {T : ℝ} (hT : 0 < T) (F : ℝ → V)
    (g : ℝ → Lp ℂ 2 K.collisionMeasure)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (he : ‖S.mild ((0 : S.generator.domain) : V) F T‖ ^ 2 / 2 +
          (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) =
        ‖(0 : V)‖ ^ 2 / 2 +
          ∫ t in (0 : ℝ)..T, RCLike.re ⟪F t, S.mild ((0 : S.generator.domain) : V) F t⟫_ℂ) :
    ‖S.mild 0 F T‖ ^ 2 / 2 + ‖hg.toLp g‖ ^ 2 =
      ∫ t in Ioo 0 T, RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ := by
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    norm_zero, zero_pow two_ne_zero, zero_div, zero_add] at he
  have hL : ‖hg.toLp g‖ ^ 2 = ∫ t in Ioo 0 T, ‖g t‖ ^ 2 := by
    rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp _)]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun _ ht =>
      congrArg (fun z : Lp ℂ 2 K.collisionMeasure => ‖z‖ ^ 2) ht)
  rw [hL]
  exact he

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- With zero initial data, the Gaussian collision form of a mild mode is
square integrable in time for integrable forcing. The bound is uniform in
the spatial frequency and uses the (L^1) norm of the forcing. -/
theorem exists_mild_collisionDifference_of_integrable {K : CollisionKernel 3} {s γ a c : ℝ}
    {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (hS : S.IsBound 1 0) {F : ℝ → V} {T : ℝ} (hT : 0 < T)
    (hF : IntegrableOn F (Ioo 0 T)) :
    ∃ g : Lp (Lp ℂ 2 K.collisionMeasure) 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (S.mild 0 F t, g t) ∈ (coreCollisionDifferenceOp K).graph) ∧
      (‖g‖ ≤ ∫ t in Ioo 0 T, ‖F t‖) ∧
      (‖S.mild 0 F T‖ ^ 2 / 2 + ‖g‖ ^ 2 =
        ∫ t in Ioo 0 T, RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ) ∧
      ∀ φ : schwartzCore 3, ⟪(φ : V), S.mild 0 F T⟫_ℂ =
        ∫ t in (0 : ℝ)..T, -⟪coreCollision hK hs hγ hkin φ, g t⟫_ℂ -
          ⟪(coreTransport n φ : V), S.mild 0 F t⟫_ℂ + ⟪(φ : V), F t⟫_ℂ := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let W := Lp ℂ 2 K.collisionMeasure
  let Smooth (F : 𝓢(ℝ, V)) := (SchwartzMap.toLpCLM ℝ V 1 μ) F
  have hDense : DenseRange Smooth := SchwartzMap.denseRange_toLpCLM ENNReal.one_ne_top
  obtain ⟨Z, hZ, hZF⟩ := mem_closure_iff_seq_limit.1 (hDense (hF.toL1 F))
  choose Fm hFm using hZ
  have hm (j : ℕ) : IntegrableOn (Fm j) (Ioo 0 T) :=
    memLp_one_iff_integrable.1 ((Fm j).memLp 1 μ)
  have hFa : Tendsto (fun j => (hm j).toL1 (Fm j)) atTop (𝓝 (hF.toL1 F)) := by
    convert hZF using 1
    funext j
    exact hFm j
  have hSmooth (P : 𝓢(ℝ, V)) :=
    exists_modeMild_collisionDifference_memLp hK hs₀ hs hγ ha haπ hc hkin hang
      n S hGen (0 : S.generator.domain) (P.smooth 1) hT
  choose g hg using hSmooth
  let G (P : 𝓢(ℝ, V)) : Lp W 2 μ := (hg P).1.toLp (g P)
  have hGraph (P : 𝓢(ℝ, V)) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (S.mild 0 P t, g P t) ∈ (coreCollisionDifferenceOp K).graph := by
    obtain ⟨hu, he⟩ := (hg P).2.1 t ht
    rw [he]
    exact (coreCollisionDifferenceOp K).mem_graph (modeOperatorFormElem ⟨_, hu⟩)
  have hBound (P : 𝓢(ℝ, V)) :
      ‖G P‖ ≤ ∫ t in Ioo 0 T, ‖P t‖ := by
    have hPi : IntegrableOn P (Ioo 0 T) := memLp_one_iff_integrable.1 (P.memLp 1 μ)
    let A := ∫ t in Ioo 0 T, ‖P t‖
    have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
    have hM (t : ℝ) (ht : t ∈ Ioo 0 T) : ‖S.mild 0 P t‖ ≤ A :=
      norm_modeMild_zero_le S hS hPi ⟨ht.1.le, ht.2.le⟩
    have hR := (hg P).2.2
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hR
    have hu : AEStronglyMeasurable (S.mild 0 P) μ :=
      ((S.continuousOn_mild (τ := T) P.continuous.continuousOn (0 : V)).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hInt := (hPi.norm.const_mul A)
    have hle : ∀ᵐ t ∂μ, ‖RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ‖ ≤ A * ‖P t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    have hIP : Integrable (fun t => RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ) μ :=
      hInt.mono' ((P.continuous.aestronglyMeasurable.inner hu).re) hle
    have hb : (∫ t in Ioo 0 T, RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ) ≤ A ^ 2 := by
      refine (integral_mono_ae hIP hInt (hle.mono fun _ h => (le_abs_self _).trans h)).trans_eq ?_
      rw [integral_const_mul, pow_two]
    have hgSq : ‖G P‖ ^ 2 = ∫ t in Ioo 0 T, ‖g P t‖ ^ 2 := by
      rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp _)]
      exact integral_congr_ae ((hg P).1.coeFn_toLp.mono fun _ he =>
        congrArg (fun z : W => ‖z‖ ^ 2) he)
    apply le_of_pow_le_pow_left₀ two_ne_zero hA
    rw [hgSq]
    have hzero : ‖((0 : S.generator.domain) : V)‖ ^ 2 / 2 = 0 := by simp
    rw [hzero, zero_add] at hR
    change ‖S.mild 0 P T‖ ^ 2 / 2 + (∫ t in Ioo 0 T, ‖g P t‖ ^ 2) =
      ∫ t in Ioo 0 T, RCLike.re ⟪P t, S.mild 0 P t⟫_ℂ at hR
    linarith [sq_nonneg ‖S.mild 0 P T‖]
  have hSub (P Q : 𝓢(ℝ, V)) : G (P - Q) = G P - G Q := by
    apply Lp.ext
    have hPi : IntegrableOn P (Ioo 0 T) := memLp_one_iff_integrable.1 (P.memLp 1 μ)
    have hQi : IntegrableOn Q (Ioo 0 T) := memLp_one_iff_integrable.1 (Q.memLp 1 μ)
    filter_upwards [(hg (P - Q)).1.coeFn_toLp, (hg P).1.coeFn_toLp, (hg Q).1.coeFn_toLp,
      Lp.coeFn_sub (G P) (G Q), ae_restrict_mem measurableSet_Ioo] with t ht hp hq hz ht'
    change (G (P - Q)) t = _
    rw [ht, hz, Pi.sub_apply, hp, hq]
    have h1 := (coreCollisionDifferenceOp K).graph.sub_mem (hGraph P t ht') (hGraph Q t ht')
    have h2 := hGraph (P - Q) t ht'
    have hs : S.mild 0 (P - Q : 𝓢(ℝ, V)) t = S.mild 0 P t - S.mild 0 Q t :=
      modeMild_zero_sub S hS hPi hQi ⟨ht'.1.le, ht'.2.le⟩
    obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff _).1 h1
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 h2
    have hxy : x = y := Subtype.ext (hx.trans (hs.symm.trans hy.symm))
    exact hy'.symm.trans (hxy ▸ hx')
  have hd (j l : ℕ) : dist (G (Fm j)) (G (Fm l)) ≤
      dist ((hm j).toL1 (Fm j)) ((hm l).toL1 (Fm l)) := by
    rw [dist_eq_norm, dist_eq_norm, ← hSub, ← mode_forcing_ae_of_approximation (hm j) (hm l)]
    exact hBound (Fm j - Fm l)
  have hGC : CauchySeq (fun j => G (Fm j)) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hFa.cauchySeq ε hε
    exact ⟨N, fun j hj => (hd j N).trans_lt (hN j hj)⟩
  obtain ⟨gLimit, hgLimit⟩ := cauchySeq_tendsto_of_complete hGC
  obtain ⟨σ, hσ, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hgLimit).exists_seq_tendsto_ae
  have hgpoint : ∀ᵐ t ∂μ, Tendsto (fun j => g (Fm (σ j)) t) atTop (𝓝 (gLimit t)) := by
    filter_upwards [hpoint, ae_all_iff.2 (fun j => (hg (Fm (σ j))).1.coeFn_toLp)]
      with t ht he
    exact ht.congr fun j => he j
  have hUdiff (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (S.mild 0 (Fm j) t) (S.mild 0 F t) ≤ dist ((hm j).toL1 (Fm j)) (hF.toL1 F) := by
    rw [dist_eq_norm, dist_eq_norm, ← modeMild_zero_sub S hS (hm j) hF ht,
      ← mode_forcing_ae_of_approximation (hm j) hF]
    exact norm_modeMild_zero_le S hS ((hm j).sub hF) ht
  have hUpoint (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun j => S.mild 0 (Fm j) t) atTop (𝓝 (S.mild 0 F t)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hFa ε hε
    exact ⟨N, fun j hj => (hUdiff j t ht).trans_lt (hN j hj)⟩
  refine ⟨gLimit, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgpoint, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact (isClosed_coreCollisionDifferenceOp K).mem_of_tendsto
      (((hUpoint t ⟨ht'.1.le, ht'.2.le⟩).comp hσ.tendsto_atTop).prodMk_nhds ht)
      (Eventually.of_forall fun j => hGraph (Fm (σ j)) t ht')
  · have hnorm : ‖hF.toL1 F‖ = ∫ r in Ioo 0 T, ‖F r‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hF.coeFn_toL1, eLpNorm_one_eq_lintegral_enorm,
        integral_norm_eq_lintegral_enorm hF.aestronglyMeasurable]
    rw [← hnorm]
    refine le_of_tendsto_of_tendsto hgLimit.norm hFa.norm (Eventually.of_forall fun j => ?_)
    have hh : ‖(hm j).toL1 (Fm j)‖ = ∫ r in Ioo 0 T, ‖Fm j r‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hm j).coeFn_toL1, eLpNorm_one_eq_lintegral_enorm,
        integral_norm_eq_lintegral_enorm (hm j).aestronglyMeasurable]
    exact (hBound (Fm j)).trans_eq hh.symm
  · let u := S.mild 0 F
    let U (j : ℕ) := S.mild 0 (Fm j)
    have hU (j : ℕ) : AEStronglyMeasurable (U j) μ :=
      ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : V)).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hu : AEStronglyMeasurable u μ :=
      aestronglyMeasurable_of_tendsto_ae atTop hU
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hUpoint t ⟨ht.1.le, ht.2.le⟩)
    let b (j : ℕ) := dist ((hm j).toL1 (Fm j)) (hF.toL1 F)
    have hb : Tendsto b atTop (𝓝 0) := by
      simpa only [b, dist_self] using hFa.dist (tendsto_const_nhds (x := hF.toL1 F))
    have hdu (j : ℕ) : ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        (dist_eq_norm (U j t) (u t)) ▸ hUdiff j t ⟨ht.1.le, ht.2.le⟩
    have hbound {Y : ℝ → V} (hY : IntegrableOn Y (Ioo 0 T)) :
        ∀ᵐ t ∂μ, ‖S.mild 0 Y t‖ ≤ ∫ t in Ioo 0 T, ‖Y t‖ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        norm_modeMild_zero_le S hS hY ⟨ht.1.le, ht.2.le⟩
    have hR := tendsto_integral_modePower hF hm hu hU (hbound hF)
      (fun j => hbound (hm j)) hdu hb hFa
    have hL := (((hUpoint T ⟨hT.le, le_rfl⟩).norm.pow 2).div_const 2).add (hgLimit.norm.pow 2)
    refine tendsto_nhds_unique hL (hR.congr fun j => ?_)
    exact (modeEnergy_eq_Lp_norm (K := K) S hT (Fm j) (g (Fm j))
      (hg (Fm j)).1 (hg (Fm j)).2.2).symm
  · intro φ
    haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    let M := innerSL ℂ (φ : V)
    let L := innerSL ℂ (coreTransport n φ : V)
    let C := innerSL ℂ (coreCollision hK hs hγ hkin φ)
    let u := S.mild 0 F
    let U (j : ℕ) := S.mild 0 (Fm j)
    have hUmeas (j : ℕ) : AEStronglyMeasurable (U j) μ :=
      ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : V)).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have humeas : AEStronglyMeasurable u μ :=
      aestronglyMeasurable_of_tendsto_ae atTop hUmeas
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hUpoint t ⟨ht.1.le, ht.2.le⟩)
    let A := ∫ t in Ioo 0 T, ‖F t‖
    have huI : Integrable u μ := by
      refine (integrable_const A).mono' humeas ?_
      exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        norm_modeMild_zero_le S hS hF ⟨ht.1.le, ht.2.le⟩
    have hUI (j : ℕ) : Integrable (U j) μ :=
      ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : V)).integrableOn_Icc
        ).mono_set Ioo_subset_Icc_self
    let b (j : ℕ) := dist ((hm j).toL1 (Fm j)) (hF.toL1 F)
    have hb : Tendsto b atTop (𝓝 0) := by
      simpa only [b, dist_self] using
        hFa.dist (tendsto_const_nhds (x := hF.toL1 F))
    have hUdist (j : ℕ) : ∀ᵐ t ∂μ, ‖U j t - u t‖ ≤ b j :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
        unfold b
        exact (dist_eq_norm (U j t) (u t)) ▸ hUdiff j t ⟨ht.1.le, ht.2.le⟩
    have hLu := tendsto_integral_clm_of_uniform_diff L huI hUI hb hUdist
    have hCg := tendsto_integral_clm_of_lpTwo C hgLimit (fun j => (hg (Fm j)).1.coeFn_toLp)
    have hMF := tendsto_integral_clm_of_lpOne M hFa
      (fun j => (hm j).coeFn_toL1) hF.coeFn_toL1
    have hLHS := (M.continuous.tendsto _).comp (hUpoint T ⟨hT.le, le_rfl⟩)
    have hRHS := (hCg.neg.sub hLu).add hMF
    have hIdentity (j : ℕ) : M (U j T) =
        -(∫ t, C (g (Fm j) t) ∂μ) - (∫ t, L (U j t) ∂μ) + ∫ t, M (Fm j t) ∂μ := by
      have he := modeMild_tested_primitive hK hs hγ hkin n S hGen (0 : S.generator.domain)
        ((Fm j).smooth 1) hT (hg (Fm j)).1 (hGraph (Fm j)) φ
      change M (U j T) = M 0 + ∫ t in (0 : ℝ)..T,
        -C (g (Fm j) t) - L (U j t) + M (Fm j t) at he
      have hCj : Integrable (fun t => C (g (Fm j) t)) μ :=
        C.integrable_comp ((hg (Fm j)).1.integrable (by norm_num))
      have hLj : Integrable (fun t => L (U j t)) μ := L.integrable_comp (hUI j)
      have hFj : Integrable (fun t => M (Fm j t)) μ := M.integrable_comp (hm j)
      have hCj' : Integrable (fun t => -C (g (Fm j) t)) μ := hCj.neg
      have hCLj : Integrable (fun t => -C (g (Fm j) t) - L (U j t)) μ := hCj'.sub hLj
      rw [map_zero, zero_add, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        integral_add hCLj hFj, integral_sub hCj' hLj, integral_neg] at he
      exact he
    have hEq := tendsto_nhds_unique hLHS (hRHS.congr fun j => (hIdentity j).symm)
    have hCI : Integrable (fun t => C (gLimit t)) μ :=
      C.integrable_comp ((Lp.memLp gLimit).integrable (by norm_num))
    have hLI : Integrable (fun t => L (u t)) μ := L.integrable_comp huI
    have hMI : Integrable (fun t => M (F t)) μ := M.integrable_comp hF
    have hCI' : Integrable (fun t => -C (gLimit t)) μ := hCI.neg
    have hCLI : Integrable (fun t => -C (gLimit t) - L (u t)) μ := hCI'.sub hLI
    change M (u T) = ∫ t in (0 : ℝ)..T, -C (gLimit t) - L (u t) + M (F t)
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      integral_add hCLI hMI, integral_sub hCI' hLI, integral_neg]
    exact hEq

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- If `F` is continuously differentiable and `0 ≤ T`, then for every `t ∈ Icc 0 T`, `Real.exp
(lam * t) • S.mild 0 F t` equals `S.mild 0 (fun r => Real.exp (lam * r) • (F r + lam • S.mild 0 F
r)) t`. -/
private theorem modeMild_exp_smul_smooth (S : C0Semigroup ℂ V) (lam : ℝ)
    {F : ℝ → V} (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, Real.exp (lam * t) • S.mild 0 F t =
      S.mild 0 (fun r => Real.exp (lam * r) • (F r + lam • S.mild 0 F r)) t := by
  let w (r : ℝ) := Real.exp (lam * r)
  let u := S.mild 0 F
  let U (r : ℝ) := w r • u r
  let G (r : ℝ) := w r • (F r + lam • u r)
  have hu : ∀ t ≥ 0, u t ∈ S.generator.domain := fun t ht =>
    (S.mild_classical (0 : S.generator.domain) hF ht).1
  have hDom (t : ℝ) (ht : t ∈ Icc 0 T) : U t ∈ S.generator.domain :=
    S.generator.domain.smul_mem (w t : ℂ) (hu t ht.1)
  have huc : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn 0
  have hGc : ContinuousOn G (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hF.continuous.continuousOn.add (huc.const_smul lam))
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt U (S.generator ⟨U t, hDom t ht⟩ + G t) (Icc 0 T) t := by
    have hW : HasDerivAt w (lam * w t) t := by
      simpa only [w, id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
    have hUc := (S.mild_classical (0 : S.generator.domain) hF ht.1).2
    have hDer := hW.hasDerivWithinAt.smul (hUc.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    refine hDer.congr_deriv ?_
    have he : (⟨U t, hDom t ht⟩ : S.generator.domain) = (w t : ℂ) • ⟨u t, hu t ht.1⟩ :=
      Subtype.ext rfl
    have he' : S.generator ⟨U t, hDom t ht⟩ = w t • S.generator ⟨u t, hu t ht.1⟩ := by
      have hmap := S.generator.toFun.map_smul (w t : ℂ) ⟨u t, hu t ht.1⟩
      change S.generator.toFun ⟨U t, hDom t ht⟩ =
        (w t : ℂ) • S.generator.toFun ⟨u t, hu t ht.1⟩
      exact (congrArg S.generator.toFun he).trans hmap
    change w t • (S.generator ⟨u t, hu t ht.1⟩ + F t) + (lam * w t) • u t =
      S.generator ⟨U t, hDom t ht⟩ + w t • (F t + lam • u t)
    rw [he', smul_add, smul_add, smul_smul, mul_comm (w t) lam]
    abel
  have hzero : U 0 = 0 := by simp [U, u, C0Semigroup.mild]
  have hh := S.eq_mild_of_classical hGc hDom hD
  rw [hzero] at hh
  exact hh

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by the exponential time weight adds the bounded forcing
term used to apply the Gaussian energy identity. -/
theorem modeMild_exp_smul (S : C0Semigroup ℂ V) (hS : S.IsBound 1 0) (lam : ℝ)
    {F : ℝ → V} {T : ℝ} (hT : 0 < T) (hF : IntegrableOn F (Ioo 0 T)) :
    ∀ t ∈ Icc 0 T, Real.exp (lam * t) • S.mild 0 F t =
      S.mild 0 (fun r => Real.exp (lam * r) • (F r + lam • S.mild 0 F r)) t := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let Smooth (F : 𝓢(ℝ, V)) := (SchwartzMap.toLpCLM ℝ V 1 μ) F
  have hDense : DenseRange Smooth := SchwartzMap.denseRange_toLpCLM ENNReal.one_ne_top
  obtain ⟨Z, hZ, hZF⟩ := mem_closure_iff_seq_limit.1 (hDense (hF.toL1 F))
  choose Fm hFm using hZ
  have hm (j : ℕ) : IntegrableOn (Fm j) (Ioo 0 T) :=
    memLp_one_iff_integrable.1 ((Fm j).memLp 1 μ)
  have hFa : Tendsto (fun j => (hm j).toL1 (Fm j)) atTop (𝓝 (hF.toL1 F)) := by
    convert hZF using 1
    funext j
    exact hFm j
  let b (j : ℕ) := dist ((hm j).toL1 (Fm j)) (hF.toL1 F)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, dist_self] using hFa.dist (tendsto_const_nhds (x := hF.toL1 F))
  let u := S.mild 0 F
  let U (j : ℕ) := S.mild 0 (Fm j)
  have hD (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖U j t - u t‖ ≤ b j := by
    have he : b j = ∫ r, ‖Fm j r - F r‖ ∂μ :=
      (dist_eq_norm _ _).trans (mode_forcing_ae_of_approximation (hm j) hF).symm
    rw [he]
    change ‖S.mild 0 (Fm j) t - S.mild 0 F t‖ ≤ _
    rw [← modeMild_zero_sub S hS (hm j) hF ht]
    exact norm_modeMild_zero_le S hS ((hm j).sub hF) ht
  have hUt (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun j => U j t) atTop (𝓝 (u t)) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => hD j t ht) hb)
  have hUm (j : ℕ) : AEStronglyMeasurable (U j) μ :=
    ((S.continuousOn_mild (τ := T) (Fm j).continuous.continuousOn (0 : V)).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hum : AEStronglyMeasurable u μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hUm
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hUt t ⟨ht.1.le, ht.2.le⟩)
  let w (r : ℝ) := Real.exp (lam * r)
  let C := Real.exp (|lam| * T)
  have hw (r : ℝ) (hr : r ∈ Icc 0 T) : ‖w r‖ ≤ C := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (calc
      lam * r ≤ |lam| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr.1
      _ ≤ |lam| * T := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _))
  let R (h z : ℝ → V) (r : ℝ) := w r • (h r + lam • z r)
  have hR {h z : ℝ → V} (hh : Integrable h μ) (hz : AEStronglyMeasurable z μ)
      {A : ℝ} (hA : ∀ᵐ r ∂μ, ‖z r‖ ≤ A) : Integrable (R h z) μ := by
    have hz' : Integrable z μ := (integrable_const A).mono' hz hA
    change Integrable (w • (h + lam • z)) μ
    apply (hh.add (hz'.smul lam)).bdd_smul C
    · fun_prop
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => hw r (Ioo_subset_Icc_self hr)
  have hRu : Integrable (R F u) μ := hR hF hum
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      norm_modeMild_zero_le S hS hF (Ioo_subset_Icc_self hr))
  have hRU (j : ℕ) : Integrable (R (Fm j) (U j)) μ := hR (hm j) (hUm j)
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      norm_modeMild_zero_le S hS (hm j) (Ioo_subset_Icc_self hr))
  intro t ht
  have hV (j : ℕ) : ‖S.mild 0 (R (Fm j) (U j)) t - S.mild 0 (R F u) t‖ ≤
      C * (b j + |lam| * b j * (μ univ).toReal) := by
    rw [← modeMild_zero_sub S hS (hRU j) hRu ht]
    refine (norm_modeMild_zero_le S hS ((hRU j).sub hRu) ht).trans ?_
    have hmaj := (((hm j).sub hF).norm.add (integrable_const (|lam| * b j))).const_mul C
    refine (integral_mono_ae ((hRU j).sub hRu).norm hmaj ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      change ‖R (Fm j) (U j) r - R F u r‖ ≤ C * (‖(Fm j - F) r‖ + |lam| * b j)
      have he : (Fm j r + lam • U j r) - (F r + lam • u r) =
          (Fm j r - F r) + lam • (U j r - u r) := by rw [smul_sub]; abel
      dsimp only [R]
      rw [← smul_sub, he, norm_smul]
      refine mul_le_mul (hw r (Ioo_subset_Icc_self hr)) ((norm_add_le _ _).trans ?_)
        (norm_nonneg _) (Real.exp_pos _).le
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (hD j r (Ioo_subset_Icc_self hr)) (abs_nonneg _))
    · change (∫ r, C * (‖(Fm j - F) r‖ + |lam| * b j) ∂μ) = _
      dsimp only [b]
      rw [integral_const_mul, integral_add ((hm j).sub hF).norm (integrable_const _),
        integral_const, dist_eq_norm]
      simp only [Pi.sub_apply, mode_forcing_ae_of_approximation (hm j) hF, smul_eq_mul]
      rw [show (volume.restrict (Ioo 0 T)).real univ = (μ univ).toReal from rfl]
      ring
  have hv : Tendsto (fun j => S.mild 0 (R (Fm j) (U j)) t) atTop
      (𝓝 (S.mild 0 (R F u) t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) hV ?_
    simpa only [mul_zero, zero_mul, add_zero] using
      tendsto_const_nhds.mul (hb.add ((tendsto_const_nhds.mul hb).mul tendsto_const_nhds))
  have hL := tendsto_const_nhds (x := w t) |>.smul (hUt t ht)
  refine tendsto_nhds_unique hL (hv.congr fun j => ?_)
  exact (modeMild_exp_smul_smooth S lam ((Fm j).smooth 1) hT.le t ht).symm

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted Gaussian collision dissipation is bounded by the weighted
time L² norms of the mild solution and its forcing, uniformly in the mode and horizon. -/
theorem exists_weighted_mode_collisionDifference {K : CollisionKernel 3} {s γ a c : ℝ}
    {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (S : C0Semigroup ℂ V) (hGen : S.generator = modeOperator K n)
    (hS : S.IsBound 1 0) {F : ℝ → V} {T lam : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam)
    (hF : IntegrableOn F (Ioo 0 T))
    (hF₂ : MemLp (fun t => Real.exp (lam * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp (fun t => Real.exp (lam * t) • S.mild 0 F t) 2
        (volume.restrict (Ioo 0 T))) :
    let x (t : ℝ) := Real.exp (lam * t) • S.mild 0 F t
    let y (t : ℝ) := Real.exp (lam * t) • F t
    ∃ d : Lp (Lp ℂ 2 K.collisionMeasure) 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (x t, d t) ∈ (coreCollisionDifferenceOp K).graph) ∧
      ‖d‖ ^ 2 ≤ ∫ t in Ioo 0 T, ‖y t‖ ^ 2 / 2 + (lam + 1 / 2) * ‖x t‖ ^ 2 := by
  intro x y
  let μ := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let G (t : ℝ) := Real.exp (lam * t) • (F t + lam • S.mild 0 F t)
  have hG (t : ℝ) : G t = y t + lam • x t := by
    change Real.exp (lam * t) • (F t + lam • S.mild 0 F t) =
      Real.exp (lam * t) • F t + lam • (Real.exp (lam * t) • S.mild 0 F t)
    rw [smul_add, smul_comm (Real.exp (lam * t)) lam]
  have hx : MemLp x 2 μ := hu₂
  have hy : MemLp y 2 μ := hF₂
  have hG₂ : MemLp G 2 μ := (hy.add (hx.const_smul lam)).ae_eq (ae_of_all _ fun t => (hG t).symm)
  have hGi : IntegrableOn G (Ioo 0 T) := hG₂.integrable (by norm_num)
  obtain ⟨d, hd, _, hE, _⟩ := exists_mild_collisionDifference_of_integrable hK hs₀ hs hγ ha haπ
    hc hkin hang n S hGen hS hT hGi
  have h_eq (t : ℝ) (ht : t ∈ Icc 0 T) : x t = S.mild 0 G t :=
    modeMild_exp_smul S hS lam hT hF t ht
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    rw [h_eq t (Ioo_subset_Icc_self ht')]
    exact ht
  · have hg : (fun t => RCLike.re ⟪G t, S.mild 0 G t⟫_ℂ) =ᵐ[μ]
        fun t => RCLike.re ⟪G t, x t⟫_ℂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [h_eq t (Ioo_subset_Icc_self ht)]
    rw [integral_congr_ae hg] at hE
    have hProd := hG₂.norm.integrable_mul hx.norm
    have hI : Integrable (fun t => RCLike.re ⟪G t, x t⟫_ℂ) μ :=
      hProd.mono' (hG₂.aestronglyMeasurable.inner hx.aestronglyMeasurable).re
        (ae_of_all _ fun _ => (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hXX := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    have hYY := (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).1 hy
    refine (le_add_of_nonneg_left (by positivity : 0 ≤ ‖S.mild 0 G T‖ ^ 2 / 2)).trans
      (hE.le.trans (integral_mono_ae hI ((hYY.div_const 2).add
        (hXX.const_mul (lam + 1 / 2))) (ae_of_all _ fun t => ?_)))
    calc
      RCLike.re ⟪G t, x t⟫_ℂ ≤ ‖G t‖ * ‖x t‖ :=
        (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      _ ≤ (‖y t‖ + lam * ‖x t‖) * ‖x t‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [hG]
        exact (norm_add_le _ _).trans_eq
          (congrArg (‖y t‖ + ·) ((norm_smul lam (x t)).trans (by
            rw [Real.norm_of_nonneg hlam])))
      _ ≤ _ := by nlinarith [sq_nonneg (‖y t‖ - ‖x t‖)]

end KineticTheory.Boltzmann.AMSY

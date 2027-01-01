import PDEResLib.Toolkit.MeasureTheory.Lp.L2NormSqIntegral
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Mild solutions of dissipative evolution equations are weak solutions with an energy identity

Let `S` be a contraction semigroup on a complex Hilbert space `H` with generator `A`, and let
`D : H →ₗ.[ℂ] K` be a closed operator into a Hilbert space `K` that measures the dissipation of
`A`: `D(A) ⊆ D(D)` and `re ⟪A x, x⟫ = -‖D x‖²` (`C0Semigroup.HasDissipation`). This is the
setting of a Gårding-form problem `∂ₜ u = A u + F` whose operator generates a `C₀`-semigroup
(for example `A = -D†D + B` with `B` skew), written in semigroup form.

For forcing `F ∈ L¹(0, T; H)` the mild (Duhamel) solution `u = ∫₀ᵗ S(t − r) F(r) dr` then
satisfies:

* `D u ∈ L²(0, T; K)` with `‖D u‖_{L²} ≤ ‖F‖_{L¹}` and the **energy identity**
  `‖u(T)‖²/2 + ∫₀ᵀ ‖D u‖² = ∫₀ᵀ re ⟪F, u⟫`;
* the **weak equation**: for every test `φ ∈ H` whose pairing with `A` is represented as
  `⟪φ, A x⟫ = -⟪ψ, D x⟫ - ⟪χ, x⟫` on `D(A)`,
  `⟪φ, u(T)⟫ = ∫₀ᵀ (-⟪ψ, D u⟫ - ⟪χ, u⟫ + ⟪φ, F⟫)`.

The proof is the classical one for smooth forcing (`C0Semigroup.mild_classical`) followed by
density of smooth functions in `L¹(0, T; H)` and closedness of `D`.

The exponential weight `e^{λt} u` is the mild solution with forcing `e^{λt}(F + λ u)`
(`C0Semigroup.exp_smul_mild`), which gives the weighted bound
`‖e^{λt} D u‖²_{L²} ≤ ∫ ‖e^{λt} F‖²/2 + (λ + 1/2) ‖e^{λt} u‖²`
(`C0Semigroup.HasDissipation.exists_weighted_dissipation`).

## Main results

* `C0Semigroup.HasDissipation.exists_mild_dissipation`;
* `C0Semigroup.exp_smul_mild`;
* `C0Semigroup.HasDissipation.exists_weighted_dissipation`.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

noncomputable section

namespace C0Semigroup

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `D` measures the dissipation of the generator of `S`: `D(A) ⊆ D(D)`,
`re ⟪A x, x⟫ = -‖D x‖²` on `D(A)`, and `D` is closed. -/
structure HasDissipation (S : C0Semigroup ℂ H) (D : H →ₗ.[ℂ] K) : Prop where
  /-- The domain of the generator lies in the domain of `D`. -/
  domain_le : S.generator.domain ≤ D.domain
  /-- The dissipation identity `re ⟪A x, x⟫ = -‖D x‖²`. -/
  re_inner_generator : ∀ x : S.generator.domain,
    RCLike.re ⟪S.generator x, (x : H)⟫_ℂ = -‖D ⟨x, domain_le x.property⟩‖ ^ 2
  /-- The operator `D` is closed. -/
  isClosed : D.IsClosed

namespace HasDissipation

variable {S : C0Semigroup ℂ H} {D : H →ₗ.[ℂ] K}

/-- The operator `D`, extended by zero to all of `H`. -/
private def extend (D : H →ₗ.[ℂ] K) (x : H) : K := by
  classical exact if h : x ∈ D.domain then D ⟨x, h⟩ else 0

omit [CompleteSpace H] [CompleteSpace K] in
private theorem extend_apply {D : H →ₗ.[ℂ] K} {x : H} (h : x ∈ D.domain) :
    extend D x = D ⟨x, h⟩ :=
  dite_eq_left h

omit [CompleteSpace H] [CompleteSpace K] in
private theorem extend_sub {D : H →ₗ.[ℂ] K} {x y : H} (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    extend D (x - y) = extend D x - extend D y := by
  rw [extend_apply hx, extend_apply hy, extend_apply (D.domain.sub_mem hx hy)]
  exact D.toFun.map_sub ⟨x, hx⟩ ⟨y, hy⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- `D` is a contraction on the graph of the generator, for the graph norm. -/
private theorem norm_extend_le (hD : HasDissipation S D) (v : S.generator.graph) :
    ‖extend D v.1.1‖ ≤ ‖v‖ := by
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 v.2
  have h := hD.re_inner_generator y
  rw [← extend_apply (hD.domain_le y.2), hy', hy] at h
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have h1 := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) v.1.2 v.1.1))
  have h2 : ‖v.1.1‖ ≤ ‖v‖ := le_max_left _ _
  have h3 : ‖v.1.2‖ ≤ ‖v‖ := le_max_right _ _
  nlinarith [norm_nonneg v.1.1, norm_nonneg v.1.2]

/-! ### Smooth forcing -/

omit [CompleteSpace K] in
/-- For smooth forcing and zero datum, `D u` is square integrable in time and the energy identity
holds. -/
private theorem memLp_extend_mild (hD : HasDissipation S D) {F : ℝ → H} (hF : ContDiff ℝ 1 F)
    {T : ℝ} (hT : 0 < T) :
    MemLp (fun t ↦ extend D (S.mild 0 F t)) 2 (volume.restrict (Ioo 0 T)) ∧
      ‖S.mild 0 F T‖ ^ 2 / 2 + ∫ t in Ioo 0 T, ‖extend D (S.mild 0 F t)‖ ^ 2 =
        ∫ t in Ioo 0 T, RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ := by
  classical
  set u := S.mild 0 F
  have hcl (t : ℝ) (ht : 0 < t) : ∃ h : u t ∈ S.generator.domain,
      HasDerivAt u (S.generator ⟨_, h⟩ + F t) t := by
    obtain ⟨h, hd⟩ := S.mild_classical (0 : S.generator.domain) hF ht.le
    exact ⟨h, hd.hasDerivAt (Ici_mem_nhds ht)⟩
  have hu : ContinuousOn u (Icc 0 T) := S.continuousOn_mild hF.continuous.continuousOn 0
  -- measurability, by continuity of `D` on the graph of the generator
  have hm : AEStronglyMeasurable (fun t ↦ extend D (u t)) (volume.restrict (Ioo 0 T)) := by
    have hy (t : ℝ) (ht : t ∈ Ioo 0 T) : (u t, deriv u t - F t) ∈ S.generator.graph := by
      obtain ⟨h, hd⟩ := hcl t ht.1
      rw [hd.deriv, add_sub_cancel_right]
      exact S.generator.mem_graph ⟨_, h⟩
    let z (t : ℝ) : S.generator.graph := if h : t ∈ Ioo 0 T then ⟨_, hy t h⟩ else 0
    have hze (t : ℝ) (ht : t ∈ Ioo 0 T) : (z t : H × H) = (u t, deriv u t - F t) :=
      congrArg Subtype.val (dite_eq_left ht)
    have hz : AEStronglyMeasurable z (volume.restrict (Ioo 0 T)) := by
      refine Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 ?_
      refine AEStronglyMeasurable.congr (((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).prodMk ((aestronglyMeasurable_deriv u _).sub
          hF.continuous.aestronglyMeasurable)) ?_
      exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hze t ht).symm
    have hL : Continuous fun v : S.generator.graph ↦ extend D v.1.1 := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun v w ↦ ?_).continuous
      have hmem (v : S.generator.graph) : v.1.1 ∈ D.domain :=
        hD.domain_le (LinearPMap.mem_domain_of_mem_graph v.2)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← extend_sub (hmem v) (hmem w)]
      exact hD.norm_extend_le (v - w)
    exact (hL.comp_aestronglyMeasurable hz).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by simp [hze t ht])
  -- the function `E t = ∫₀ᵗ re ⟪F, u⟫ - ‖u t‖² / 2` has the derivative `‖D u‖²`
  have hP : ContinuousOn (fun t ↦ RCLike.re ⟪F t, u t⟫_ℂ) (Icc 0 T) :=
    RCLike.continuous_re.comp_continuousOn (hF.continuous.continuousOn.inner hu)
  have hPi := hP.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hEc : ContinuousOn (fun t ↦ (∫ r in (0 : ℝ)..t, RCLike.re ⟪F r, u r⟫_ℂ) - ‖u t‖ ^ 2 / 2)
      (Icc 0 T) :=
    (uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval' hPi left_mem_uIcc).sub
      ((hu.norm.pow 2).div_const 2)
  have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t ↦
      (∫ r in (0 : ℝ)..t, RCLike.re ⟪F r, u r⟫_ℂ) - ‖u t‖ ^ 2 / 2) (‖extend D (u t)‖ ^ 2) t := by
    intro t ht
    obtain ⟨h, hd⟩ := hcl t ht.1
    let := InnerProductSpace.rclikeToReal ℂ H
    have hPd := intervalIntegral.integral_hasDerivAt_right (hPi.mono_set (uIcc_subset_uIcc_left
      (Icc_subset_uIcc (Ioo_subset_Icc_self ht))))
      ((hP.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hP.continuousAt (Icc_mem_nhds ht.1 ht.2))
    refine (hPd.sub (hd.norm_sq.div_const 2)).congr_deriv ?_
    have hR := hD.re_inner_generator ⟨_, h⟩
    rw [← extend_apply (hD.domain_le h)] at hR
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, inner_add_left, _root_.map_add, hR]
    ring
  have hdi := intervalIntegral.integrableOn_deriv_of_nonneg hEc hEd fun t _ ↦ sq_nonneg _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hEc hEd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hdi)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 (hdi.mono_set Ioo_subset_Ioc_self), ?_⟩
  have hu0 : u 0 = 0 := by simp [u, C0Semigroup.mild]
  rw [hu0, intervalIntegral.integral_same,
    PDEResLib.TimeDependent.intervalIntegral_eq_setIntegral_Ioo hT.le,
    PDEResLib.TimeDependent.intervalIntegral_eq_setIntegral_Ioo hT.le] at hFTC
  rw [hFTC]
  simp

end HasDissipation

/-! ### Integrable forcing -/

section Forcing

variable {S : C0Semigroup ℂ H} {T t : ℝ} {F G : ℝ → H}

/-- The Duhamel integrand of an integrable forcing is integrable, and the Duhamel term is
continuous on `[0, T]`. -/
private theorem forcing_spec (hS : S.IsBound 1 0) (hF : IntegrableOn F (Ioo 0 T)) :
    (∀ t ∈ Icc 0 T, IntervalIntegrable (fun r ↦ S (t - r) (F r)) volume 0 t) ∧
      ContinuousOn (S.mild 0 F) (Icc 0 T) := by
  let S₀ (q : ℝ) := (S (max q 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × H ↦ S₀ p.1 p.2 :=
    S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (q : ℝ) : ‖S₀ q‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max q 0) (le_max_right q 0)
  have hFC : IntegrableOn F (Icc 0 T) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have he {t r : ℝ} (hr : r ≤ t) : S₀ (t - r) (F r) = S (t - r) (F r) := by
    change S (max (t - r) 0) (F r) = _
    rw [max_eq_left (sub_nonneg.mpr hr)]
  refine ⟨fun t ht ↦ (Duhamel.TimeDependent.intervalIntegrable_forcing_integrand S₀ hSc hS₀ hFC
    ht).congr fun r hr ↦ he (uIoc_of_le ht.1 ▸ hr).2,
    (Duhamel.TimeDependent.continuousOn_duhamelForcing S₀ hSc hS₀ hFC).congr fun t ht ↦ ?_⟩
  rw [C0Semigroup.mild, _root_.map_zero, zero_add]
  exact intervalIntegral.integral_congr fun r hr ↦ (he (uIcc_of_le ht.1 ▸ hr).2).symm

omit [CompleteSpace H] in
/-- The Duhamel term is bounded by the `L¹` norm of the forcing. -/
private theorem norm_mild_zero_le (hS : S.IsBound 1 0) (hF : IntegrableOn F (Ioo 0 T))
    (ht : t ∈ Icc 0 T) : ‖S.mild 0 F t‖ ≤ ∫ r in Ioo 0 T, ‖F r‖ := by
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  rw [C0Semigroup.mild, _root_.map_zero, zero_add,
    PDEResLib.TimeDependent.intervalIntegral_eq_setIntegral_Ioo ht.1]
  refine (norm_integral_le_of_norm_le (hF.mono_set hsub).norm ?_).trans
    (setIntegral_mono_set hF.norm (ae_of_all _ fun _ ↦ norm_nonneg _) (.of_forall hsub))
  exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
    simpa using hS.norm_apply_le (sub_nonneg.mpr hr.2.le) (F r)

/-- The Duhamel term is compatible with differences of the forcing. -/
private theorem mild_zero_sub (hS : S.IsBound 1 0) (hF : IntegrableOn F (Ioo 0 T))
    (hG : IntegrableOn G (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    S.mild 0 (F - G) t = S.mild 0 F t - S.mild 0 G t := by
  simp only [C0Semigroup.mild, _root_.map_zero, zero_add, Pi.sub_apply, _root_.map_sub]
  exact intervalIntegral.integral_sub ((forcing_spec hS hF).1 t ht) ((forcing_spec hS hG).1 t ht)

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
/-- Smooth approximation of an integrable forcing on `(0, T)` in `L¹`. -/
private theorem exists_smooth_approx [NormedSpace ℝ H] (hF : IntegrableOn F (Ioo 0 T)) :
    ∃ Fm : ℕ → ℝ → H, (∀ j, ContDiff ℝ 1 (Fm j)) ∧
      Tendsto (fun j ↦ ∫ t in Ioo 0 T, ‖(Fm j - F) t‖) atTop (𝓝 0) := by
  have h (j : ℕ) : ∃ G : ℝ → H, ContDiff ℝ 1 G ∧
      ∫ t in Ioo 0 T, ‖(G - F) t‖ ≤ 1 / ((j : ℝ) + 1) := by
    obtain ⟨G, -, hG, hle⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
      (memLp_one_iff_integrable.2 hF) (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    refine ⟨G, hG.of_le (mod_cast le_top), ?_⟩
    have hm : AEStronglyMeasurable (G - F) (volume.restrict (Ioo 0 T)) :=
      hG.continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable
    rw [eLpNorm_sub_comm, eLpNorm_one_eq_lintegral_eNorm hm] at hle
    rw [integral_norm_eq_lintegral_eNorm hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  choose Fm h1 h2 using h
  exact ⟨Fm, h1, squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h2
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Forcing

/-- **Convergence in `Lᵖ` of a finite measure implies convergence of the integrals.** If
`fₙ → f` in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, and `μ` is finite, then `∫ fₙ dμ → ∫ f dμ`. -/
theorem tendsto_integral_of_tendsto_eLpNorm_sub {α V : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → α → V} {f₀ : α → V} (hf : ∀ n, MemLp (f n) p μ) (hf₀ : MemLp f₀ p μ)
    (h : Tendsto (fun n ↦ eLpNorm (f n - f₀) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
  have he : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    obtain rfl | h' := eq_or_ne p ∞
    · simp
    · simpa using inv_le_one_of_one_le₀ (ENNReal.toReal_mono h' hp)
  have h0 := ENNReal.Tendsto.mul_const h
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top μ univ)))
  rw [zero_mul] at h0
  exact tendsto_integral_of_L1' _ (Eventually.of_forall fun n ↦ (hf n).integrable hp)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) fun n ↦
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp ((hf n).sub hf₀).aestronglyMeasurable)

omit [CompleteSpace H] in
/-- If `fₙ → f` in `L¹` and `vₙ → v` in `L^∞`, then `∫ re ⟪fₙ, vₙ⟫ → ∫ re ⟪f, v⟫`. -/
private theorem tendsto_integral_re_inner {μ : Measure ℝ} {f v : ℕ → ℝ → H} {f₀ v₀ : ℝ → H}
    (hf : ∀ n, MemLp (f n) 1 μ) (hf₀ : MemLp f₀ 1 μ) (hv : ∀ n, MemLp (v n) ∞ μ)
    (hv₀ : MemLp v₀ ∞ μ) (hft : Tendsto (fun n ↦ eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0))
    (hvt : Tendsto (fun n ↦ eLpNorm (v n - v₀) ∞ μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, RCLike.re ⟪f n t, v n t⟫_ℂ ∂μ) atTop
      (𝓝 (∫ t, RCLike.re ⟪f₀ t, v₀ t⟫_ℂ ∂μ)) := by
  let := InnerProductSpace.rclikeToReal ℂ H
  let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  exact PDEResLib.tendsto_integral_bilin_of_tendsto_eLpNorm B hf hf₀ hv hv₀ hft hvt

namespace HasDissipation

variable {S : C0Semigroup ℂ H} {D : H →ₗ.[ℂ] K}

/-- The right side of the weak equation, with the integrals inside the pairings. -/
private theorem integral_weak_eq {μ : Measure ℝ} {g : ℝ → K} {u F : ℝ → H} (hg : Integrable g μ)
    (hu : Integrable u μ) (hF : Integrable F μ) (φ χ : H) (ψ : K) :
    Integrable (fun t ↦ -⟪ψ, g t⟫_ℂ - ⟪χ, u t⟫_ℂ + ⟪φ, F t⟫_ℂ) μ ∧
      ∫ t, -⟪ψ, g t⟫_ℂ - ⟪χ, u t⟫_ℂ + ⟪φ, F t⟫_ℂ ∂μ =
        -⟪ψ, ∫ t, g t ∂μ⟫_ℂ - ⟪χ, ∫ t, u t ∂μ⟫_ℂ + ⟪φ, ∫ t, F t ∂μ⟫_ℂ := by
  have h1 : Integrable (fun t ↦ -⟪ψ, g t⟫_ℂ) μ := ((innerSL ℂ ψ).integrable_comp hg).neg
  have h2 : Integrable (fun t ↦ ⟪χ, u t⟫_ℂ) μ := (innerSL ℂ χ).integrable_comp hu
  have h3 : Integrable (fun t ↦ ⟪φ, F t⟫_ℂ) μ := (innerSL ℂ φ).integrable_comp hF
  have h12 : Integrable (fun t ↦ -⟪ψ, g t⟫_ℂ - ⟪χ, u t⟫_ℂ) μ := h1.sub h2
  exact ⟨h12.add h3, by
    rw [integral_add h12 h3, integral_sub h1 h2, integral_neg, integral_inner hg,
      integral_inner hu, integral_inner hF]⟩

omit [CompleteSpace K] in
/-- The weak equation for smooth forcing and zero datum. -/
private theorem inner_mild_eq (hD : HasDissipation S D) {F : ℝ → H} (hF : ContDiff ℝ 1 F) {T : ℝ}
    (hT : 0 < T) {φ χ : H} {ψ : K} (hφ : ∀ y : S.generator.domain,
      ⟪φ, S.generator y⟫_ℂ = -⟪ψ, D ⟨y, hD.domain_le y.property⟩⟫_ℂ - ⟪χ, (y : H)⟫_ℂ)
    (hI : IntegrableOn (fun t ↦ -⟪ψ, extend D (S.mild 0 F t)⟫_ℂ - ⟪χ, S.mild 0 F t⟫_ℂ +
      ⟪φ, F t⟫_ℂ) (Ioo 0 T)) :
    ⟪φ, S.mild 0 F T⟫_ℂ = ∫ t in Ioo 0 T,
      -⟪ψ, extend D (S.mild 0 F t)⟫_ℂ - ⟪χ, S.mild 0 F t⟫_ℂ + ⟪φ, F t⟫_ℂ := by
  have hu : ContinuousOn (fun t ↦ ⟪φ, S.mild 0 F t⟫_ℂ) (Icc 0 T) :=
    continuousOn_const.inner (S.continuousOn_mild hF.continuous.continuousOn 0)
  rw [← PDEResLib.TimeDependent.intervalIntegral_eq_setIntegral_Ioo hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hu (fun t ht ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hI)]
  · simp [C0Semigroup.mild]
  obtain ⟨h, hd⟩ := S.mild_classical (0 : S.generator.domain) hF ht.1.le
  refine (((innerSL ℂ φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hd.hasDerivAt (Ici_mem_nhds ht.1))).congr_deriv ?_
  change ⟪φ, S.generator ⟨_, h⟩ + F t⟫_ℂ = _
  rw [inner_add_right, hφ ⟨_, h⟩, ← extend_apply (hD.domain_le h)]
  rfl

omit [CompleteSpace K] in
/-- `‖D u‖_{L²} ≤ ‖F‖_{L¹}` for smooth forcing and zero datum. -/
private theorem norm_toLp_extend_le (hD : HasDissipation S D) (hS : S.IsBound 1 0) {F : ℝ → H}
    (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T) :
    ‖(hD.memLp_extend_mild hF hT).1.toLp‖ ≤ ∫ t in Ioo 0 T, ‖F t‖ := by
  have hFi : IntegrableOn F (Ioo 0 T) :=
    hF.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine le_of_pow_le_pow_left₀ two_ne_zero (integral_nonneg fun _ ↦ norm_nonneg _) ?_
  rw [L2NormSq.norm_toLp_sq_eq_integral]
  have h := (hD.memLp_extend_mild hF hT).2
  have h2 : ∫ t in Ioo 0 T, RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ ≤
      ∫ t in Ioo 0 T, ‖F t‖ * ∫ t in Ioo 0 T, ‖F t‖ := by
    have hc : ContinuousOn (fun t ↦ RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ) (Icc 0 T) :=
      RCLike.continuous_re.comp_continuousOn (hF.continuous.continuousOn.inner
        (S.continuousOn_mild hF.continuous.continuousOn 0))
    have hi := hc.integrableOn_Icc.mono_set (μ := volume) (Ioo_subset_Icc_self (a := 0) (b := T))
    refine setIntegral_mono_on hi (hFi.norm.mul_const _) measurableSet_Ioo fun t ht ↦ ?_
    exact ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (by gcongr; exact norm_mild_zero_le hS hFi (Ioo_subset_Icc_self ht))
  rw [integral_mul_const, ← pow_two] at h2
  linarith [sq_nonneg ‖S.mild 0 F T‖]

omit [CompleteSpace K] in
/-- `‖D u - D v‖_{L²} ≤ ‖F - G‖_{L¹}` for the solutions `u`, `v` with smooth forcing `F`, `G` and
zero datum. -/
private theorem norm_toLp_extend_sub_le (hD : HasDissipation S D) (hS : S.IsBound 1 0)
    {F G : ℝ → H} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) {T : ℝ} (hT : 0 < T) :
    ‖(hD.memLp_extend_mild hF hT).1.toLp - (hD.memLp_extend_mild hG hT).1.toLp‖ ≤
      ∫ t in Ioo 0 T, ‖F t - G t‖ := by
  have hs : ContDiff ℝ 1 (F - G) := hF.sub hG
  have hi {F : ℝ → H} (hF : ContDiff ℝ 1 F) : IntegrableOn F (Ioo 0 T) :=
    hF.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmem {F : ℝ → H} (hF : ContDiff ℝ 1 F) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      S.mild 0 F t ∈ D.domain :=
    hD.domain_le (S.mild_classical (0 : S.generator.domain) hF ht.1.le).1
  rw [← MemLp.toLp_sub, MemLp.toLp_congr _ (hD.memLp_extend_mild hs hT).1
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)]
  · exact hD.norm_toLp_extend_le hS hs hT
  change _ = extend D (S.mild 0 (F - G) t)
  rw [mild_zero_sub hS (hi hF) (hi hG) (Ioo_subset_Icc_self ht), extend_sub (hmem hF ht)
    (hmem hG ht)]
  rfl

/-- **Mild solutions are weak solutions with the energy identity.** For a contraction semigroup
whose generator has the dissipation `‖D x‖²` and forcing `F ∈ L¹(0, T; H)`, the mild solution
`u` with zero datum has `D u ∈ L²(0, T; K)`, `‖D u‖ ≤ ‖F‖_{L¹}`,
`‖u(T)‖²/2 + ‖D u‖² = ∫₀ᵀ re ⟪F, u⟫`, and satisfies the weak equation against every test
`φ` with `⟪φ, A x⟫ = -⟪ψ, D x⟫ - ⟪χ, x⟫` on `D(A)`. -/
theorem exists_mild_dissipation (hD : HasDissipation S D) (hS : S.IsBound 1 0) {F : ℝ → H}
    {T : ℝ} (hT : 0 < T) (hF : IntegrableOn F (Ioo 0 T)) :
    ∃ g : Lp K 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (S.mild 0 F t, g t) ∈ D.graph) ∧
      (‖g‖ ≤ ∫ t in Ioo 0 T, ‖F t‖) ∧
      (‖S.mild 0 F T‖ ^ 2 / 2 + ‖g‖ ^ 2 =
        ∫ t in Ioo 0 T, RCLike.re ⟪F t, S.mild 0 F t⟫_ℂ) ∧
      ∀ φ χ : H, ∀ ψ : K, (∀ y : S.generator.domain,
          ⟪φ, S.generator y⟫_ℂ = -⟪ψ, D ⟨y, hD.domain_le y.property⟩⟫_ℂ - ⟪χ, (y : H)⟫_ℂ) →
        ⟪φ, S.mild 0 F T⟫_ℂ =
          ∫ t in (0 : ℝ)..T, -⟪ψ, g t⟫_ℂ - ⟪χ, S.mild 0 F t⟫_ℂ + ⟪φ, F t⟫_ℂ := by
  set μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨Fm, hFm, hb⟩ := exists_smooth_approx hF
  have hm (j : ℕ) : IntegrableOn (Fm j) (Ioo 0 T) :=
    (hFm j).continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set b : ℕ → ℝ := fun j ↦ ∫ t in Ioo 0 T, ‖(Fm j - F) t‖
  have hg (j : ℕ) := (hD.memLp_extend_mild (hFm j) hT).1
  have hmem (j : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) : S.mild 0 (Fm j) t ∈ D.domain :=
    hD.domain_le (S.mild_classical (0 : S.generator.domain) (hFm j) ht.1.le).1
  -- uniform convergence of the Duhamel terms
  have hud (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖S.mild 0 (Fm j) t - S.mild 0 F t‖ ≤ b j := by
    rw [← mild_zero_sub hS (hm j) hF ht]
    exact norm_mild_zero_le hS ((hm j).sub hF) ht
  have hut (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun j ↦ S.mild 0 (Fm j) t) atTop (𝓝 (S.mild 0 F t)) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hud j t ht) hb)
  have hF1 (j : ℕ) : MemLp (Fm j) 1 μ := memLp_one_iff_integrable.2 (hm j)
  have hF0 : MemLp F 1 μ := memLp_one_iff_integrable.2 hF
  have hFt : Tendsto (fun j ↦ eLpNorm (Fm j - F) 1 μ) atTop (𝓝 0) := by
    refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hb).congr fun j ↦ ?_
    rw [ofReal_integral_norm_eq_lintegral_eNorm ((hm j).sub hF),
      eLpNorm_one_eq_lintegral_eNorm ((hm j).sub hF).1]
  have hutp {v : ℝ → H} (hv : IntegrableOn v (Ioo 0 T)) : MemLp (S.mild 0 v) ∞ μ :=
    .of_bound (((forcing_spec hS hv).2.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) _ ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        norm_mild_zero_le hS hv (Ioo_subset_Icc_self ht))
  have hutop : Tendsto (fun j ↦ eLpNorm (S.mild 0 (Fm j) - S.mild 0 F) ∞ μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hb) (fun _ ↦ bot_le) fun j ↦ ?_
    simpa using eLpNorm_le_of_ae_bound (p := ∞) (μ := μ)
      ((hutp (hm j)).sub (hutp hF)).aestronglyMeasurable ((ae_restrict_mem
      measurableSet_Ioo).mono fun t ht ↦ hud j t (Ioo_subset_Icc_self ht))
  -- convergence of the dissipations in `L²`
  have hGC : CauchySeq fun j ↦ (hg j).toLp := by
    have hb2 : Tendsto (fun p : ℕ × ℕ ↦ b p.1 + b p.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq, ← add_zero (0 : ℝ)]
      exact (hb.comp tendsto_fst).add (hb.comp tendsto_snd)
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_)
      hb2)
    rw [dist_eq_norm, ← integral_add ((hm _).sub hF).norm ((hm _).sub hF).norm]
    refine (hD.norm_toLp_extend_sub_le hS (hFm _) (hFm _) hT).trans (integral_mono
      ((hm _).sub (hm _)).norm (((hm _).sub hF).norm.add ((hm _).sub hF).norm) fun t ↦ ?_)
    simpa using norm_sub_le_norm_sub_add_norm_sub (Fm p.1 t) (F t) (Fm p.2 t) |>.trans_eq
      (by rw [norm_sub_rev (F t)])
  obtain ⟨g, hgl⟩ := cauchySeq_tendsto_of_complete hGC
  obtain ⟨σ, hσ, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hgl).exists_seq_tendsto_ae
  refine ⟨g, ?_, ?_, ?_, fun φ χ ψ hφ ↦ ?_⟩
  · filter_upwards [hpt, ae_all_iff.2 fun j ↦ (hg (σ j)).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    refine hD.isClosed.mem_of_tendsto
      (((hut t (Ioo_subset_Icc_self ht)).comp hσ.tendsto_atTop).prodMk_nhds h1)
      (Eventually.of_forall fun j ↦ ?_)
    rw [h2 j, extend_apply (hmem _ t ht)]
    exact D.mem_graph ⟨_, hmem _ t ht⟩
  · refine le_of_tendsto_of_tendsto' hgl.norm (zero_add (∫ t, ‖F t‖ ∂μ) ▸ hb.add_const _)
      fun j ↦ (hD.norm_toLp_extend_le hS (hFm j) hT).trans ?_
    rw [← integral_add ((hm j).sub hF).norm hF.norm]
    exact integral_mono (hm j).norm (((hm j).sub hF).norm.add hF.norm) fun t ↦
      norm_le_norm_sub_add _ _
  · let := InnerProductSpace.rclikeToReal ℂ H
    have hE := tendsto_integral_re_inner hF1 hF0 (fun j ↦ hutp (hm j)) (hutp hF) hFt hutop
    refine tendsto_nhds_unique ((((hut T ⟨hT.le, le_rfl⟩).norm.pow 2).div_const 2).add
      (hgl.norm.pow 2)) (hE.congr fun j ↦ ?_)
    rw [L2NormSq.norm_toLp_sq_eq_integral, (hD.memLp_extend_mild (hFm j) hT).2]
  · have hi1 {v : ℝ → H} (hv : IntegrableOn v (Ioo 0 T)) : Integrable (S.mild 0 v) μ :=
      (hutp hv).integrable le_top
    have hi2 : Integrable g μ := (Lp.memLp g).integrable one_le_two
    rw [PDEResLib.TimeDependent.intervalIntegral_eq_setIntegral_Ioo hT.le,
      (integral_weak_eq hi2 (hi1 hF) hF φ χ ψ).2]
    have hgi := tendsto_integral_of_tendsto_eLpNorm_sub one_le_two hg (Lp.memLp g)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg _ (Lp.memLp g)).1 (by simpa using hgl))
    have hui := tendsto_integral_of_tendsto_eLpNorm_sub le_top (fun j ↦ hutp (hm j)) (hutp hF) hutop
    have hFi := tendsto_integral_of_tendsto_eLpNorm_sub le_rfl hF1 hF0 hFt
    refine tendsto_nhds_unique (tendsto_const_nhds.inner (hut T ⟨hT.le, le_rfl⟩))
      (((((tendsto_const_nhds.inner hgi).neg).sub (tendsto_const_nhds.inner hui)).add
        (tendsto_const_nhds.inner hFi)).congr fun j ↦ ?_)
    have hw := integral_weak_eq ((hg j).integrable one_le_two) (hi1 (hm j)) (hm j) φ χ ψ
    rw [hD.inner_mild_eq (hFm j) hT hφ hw.1, hw.2]

end HasDissipation

/-! ### Exponential time weights -/

section Weight

variable (S : C0Semigroup ℂ H)

/-- The exponentially weighted mild solution `e^{λt} u` is the mild solution with forcing
`e^{λt} (F + λ u)`. -/
theorem exp_smul_mild (hS : S.IsBound 1 0) (lam : ℝ)
    {F : ℝ → H} {T : ℝ} (hF : IntegrableOn F (Ioo 0 T)) :
    ∀ t ∈ Icc 0 T, Real.exp (lam * t) • S.mild 0 F t =
      S.mild 0 (fun r ↦ Real.exp (lam * r) • (F r + lam • S.mild 0 F r)) t := by
  intro t ht
  -- `Φ r = ∫₀ʳ S (t - s) F(s) ds = S (t - r) u(r)`, and `e^{λr} Φ r` is integrated by parts
  have hp := (forcing_spec hS hF).1 t ht
  have hΦ : ∀ r ∈ Icc 0 t, ∫ s in (0 : ℝ)..r, S (t - s) (F s) = S (t - r) (S.mild 0 F r) := by
    intro r hr
    rw [C0Semigroup.mild, _root_.map_zero, zero_add, ← (S (t - r)).intervalIntegral_comp_comm
      ((forcing_spec hS hF).1 r ⟨hr.1, hr.2.trans ht.2⟩)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    rw [← S.map_add_apply (sub_nonneg.2 hr.2) (sub_nonneg.2 hs.2), sub_add_sub_cancel]
  have hc (r : ℝ) : HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * r) * lam) r := by
    simpa using ((hasDerivAt_id r).const_mul lam).exp
  have hci : Continuous fun r ↦ Real.exp (lam * r) * lam := by fun_prop
  have hpi {r : ℝ} (hr : r ∈ Icc 0 t) := hp.mono_set (uIcc_subset_uIcc_left
    (Icc_subset_uIcc hr))
  have h := PDEResLib.TimeDependent.integral_eq_sub_of_bilinear (a := 0) (b := t)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).flip
    (P := fun r ↦ ∫ s in (0 : ℝ)..r, S (t - s) (F s)) (Q := fun r ↦ Real.exp (lam * r))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 hp)
    (hci.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (fun s hs r hr ↦ intervalIntegral.integral_interval_sub_left (hpi hr) (hpi hs))
    (fun s _ r _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hc x)
      (hci.intervalIntegrable _ _)).symm) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    intervalIntegral.integral_same, smul_zero, sub_zero] at h
  rw [C0Semigroup.mild, C0Semigroup.mild, _root_.map_zero, zero_add, zero_add, ← h]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le ht.1] at hr
  simp only [hΦ r hr, ContinuousLinearMap.map_smul_of_tower, _root_.map_add, smul_add, mul_smul]

end Weight

/-- **Weighted dissipation bound.** With `x = e^{λt} u` and `y = e^{λt} F`, `λ ≥ 0`:
`‖e^{λt} D u‖²_{L²(0,T;K)} ≤ ∫₀ᵀ ‖y‖²/2 + (λ + 1/2) ‖x‖²`. The bound is independent of `T`
and of the semigroup. -/
theorem HasDissipation.exists_weighted_dissipation {S : C0Semigroup ℂ H} {D : H →ₗ.[ℂ] K}
    (hD : HasDissipation S D) (hS : S.IsBound 1 0) {F : ℝ → H} {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 ≤ lam) (hF : IntegrableOn F (Ioo 0 T))
    (hF₂ : MemLp (fun t ↦ Real.exp (lam * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp (fun t ↦ Real.exp (lam * t) • S.mild 0 F t) 2
        (volume.restrict (Ioo 0 T))) :
    let x (t : ℝ) := Real.exp (lam * t) • S.mild 0 F t
    let y (t : ℝ) := Real.exp (lam * t) • F t
    ∃ d : Lp K 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (x t, d t) ∈ D.graph) ∧
      ‖d‖ ^ 2 ≤ ∫ t in Ioo 0 T, ‖y t‖ ^ 2 / 2 + (lam + 1 / 2) * ‖x t‖ ^ 2 := by
  intro x y
  let μ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let G (t : ℝ) := Real.exp (lam * t) • (F t + lam • S.mild 0 F t)
  have hG (t : ℝ) : G t = y t + lam • x t := by
    change Real.exp (lam * t) • (F t + lam • S.mild 0 F t) =
      Real.exp (lam * t) • F t + lam • (Real.exp (lam * t) • S.mild 0 F t)
    rw [smul_add, smul_comm (Real.exp (lam * t)) lam]
  have hx : MemLp x 2 μ := hu₂
  have hy : MemLp y 2 μ := hF₂
  have hG₂ : MemLp G 2 μ := (hy.add (hx.const_smul lam)).ae_eq (ae_of_all _ fun t ↦ (hG t).symm)
  have hGi : IntegrableOn G (Ioo 0 T) := hG₂.integrable (by norm_num)
  obtain ⟨d, hd, _, hE, _⟩ := hD.exists_mild_dissipation hS hT hGi
  have h_eq (t : ℝ) (ht : t ∈ Icc 0 T) : x t = S.mild 0 G t := S.exp_smul_mild hS lam hF t ht
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    rw [h_eq t (Ioo_subset_Icc_self ht')]
    exact ht
  · have hg : (fun t ↦ RCLike.re ⟪G t, S.mild 0 G t⟫_ℂ) =ᵐ[μ]
        fun t ↦ RCLike.re ⟪G t, x t⟫_ℂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [h_eq t (Ioo_subset_Icc_self ht)]
    rw [integral_congr_ae hg] at hE
    have hProd := hG₂.norm.integrable_mul hx.norm
    have hI : Integrable (fun t ↦ RCLike.re ⟪G t, x t⟫_ℂ) μ :=
      hProd.mono' (hG₂.aestronglyMeasurable.inner hx.aestronglyMeasurable).re
        (ae_of_all _ fun _ ↦ (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hXX := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    have hYY := (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).1 hy
    refine (le_add_of_nonneg_left (by positivity : 0 ≤ ‖S.mild 0 G T‖ ^ 2 / 2)).trans
      (hE.le.trans (integral_mono_ae hI ((hYY.div_const 2).add
        (hXX.const_mul (lam + 1 / 2))) (ae_of_all _ fun t ↦ ?_)))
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

end C0Semigroup

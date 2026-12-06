import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.AECompactExhaustion

/-!
# Functions with zero weak differential are constant

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` an
open set and `F` a real Banach space. A locally integrable function on `Ω` with zero weak
differential is a.e. constant on `Ω` when `Ω` is convex or connected.

## Main results

* `PDEResLib.exists_ae_eq_const_of_hasWeakFDeriv_zero_of_convex`: a function integrable on a convex
  open set with zero weak differential is a.e. constant there; and
  `PDEResLib.exists_ae_eq_const_of_hasWeakFDeriv_zero`: the same on a connected open set, for a
  locally integrable function;
* `PDEResLib.WkpSpace.exists_ae_eq_const_of_derivLp_eq_zero`: the bundled form, for
  `u ∈ W^{k,p}(Ω; F)` with `Du = 0` on a connected open set.

## Implementation notes

The mollifications `ρ_ε ⋆ f` are smooth with zero differential on the convex sets `Ω_ε`
(`PDEResLib.convex_shrinkOpens`), hence constant there, and converge to `f` in `L¹` on compact
subsets of `Ω`; the constants converge to the average of `f` on a fixed ball. The connected case
follows from the convex case on balls by a clopen argument. The passage from compact subsets of
`Ω` to `Ω` is `PDEResLib.ae_restrict_of_forall_isCompact`
(`Toolkit/MeasureTheory/Integrals/AECompactExhaustion.lean`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### Functions with zero weak differential -/

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}

/-- **Functions with zero weak differential on a convex set are constant**: if `Ω` is open and
convex, `f` is integrable on `Ω` and `Df = 0` weakly on `Ω`, then `f` is a.e. equal on `Ω` to a
constant. -/
theorem exists_ae_eq_const_of_hasWeakFDeriv_zero_of_convex (hΩc : Convex ℝ (Ω : Set E))
    {f : E → F} (hfi : IntegrableOn f Ω μ) (hf : HasWeakFDeriv μ Ω f 0) :
    ∃ C : F, ∀ᵐ x ∂μ.restrict Ω, f x = C := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · refine ⟨0, ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => ?_⟩
    rw [hΩe] at hx
    exact hx.elim
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  set K₀ := closedBall x₀ (r₀ / 2)
  have hK₀Ω : K₀ ⊆ Ω := (closedBall_subset_ball (half_lt_self hr₀)).trans hball
  have hK₀c : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀m : MeasurableSet K₀ := measurableSet_closedBall
  have hK₀pos : μ K₀ ≠ 0 := (measure_closedBall_pos μ x₀ (half_pos hr₀)).ne'
  have hK₀fin : μ K₀ ≠ ∞ := hK₀c.measure_lt_top.ne
  have hreal : μ.real K₀ ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hK₀pos, hK₀fin⟩
  set C : F := ⨍ x in K₀, f x ∂μ
  refine ⟨C, ae_restrict_of_forall_isCompact Ω.isOpen fun K hK hKΩ => ?_⟩
  set K' := K ∪ K₀
  have hK' : IsCompact K' := hK.union hK₀c
  have hK'Ω : K' ⊆ Ω := union_subset hKΩ hK₀Ω
  set φ : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set ψ : ℕ → E → F := fun j => (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hloc : LocallyIntegrableOn f Ω μ := (hf.2 0).1
  have hconv := tendsto_eLpNorm_restrict_normed_convolution_sub (μ := μ) hK' hK'Ω hφ le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 hfi)
  -- eventually `ψ j` is smooth near `K'` and constant there
  have hev : ∀ᶠ j in atTop, K' ⊆ shrinkOpens Ω (φ j).rOut ∧
      ∀ x ∈ K', ψ j x = ψ j x₀ := by
    filter_upwards [hφ.eventually (hK'.eventually_subset_shrinkOpens hK'Ω)] with j hj
    refine ⟨hj, fun x hx => ?_⟩
    set Ωj := shrinkOpens Ω (φ j).rOut
    have hdiff : DifferentiableOn ℝ (ψ j) Ωj :=
      (contDiffOn_normed_convolution (φ j) hloc).differentiableOn (by simp)
    have hzero : ∀ y ∈ (Ωj : Set E), fderivWithin ℝ (ψ j) Ωj y = 0 := fun y hy => by
      rw [fderivWithin_of_isOpen Ωj.isOpen hy, hf.fderiv_normed_convolution (φ j) hy]
      simp [convolution_def]
    exact (convex_shrinkOpens hΩc _).is_const_of_fderivWithin_eq_zero hdiff hzero (hj hx)
      (hj (Or.inr (mem_closedBall_self (half_pos hr₀).le)))
  -- the constants `ψ j x₀` converge to `C`
  have hL1 : Tendsto (fun j => eLpNorm (ψ j - f) 1 (μ.restrict K₀)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
      fun j => eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_right le_rfl)
  have hint : Tendsto (fun j => ∫ x in K₀, ψ j x ∂μ) atTop (𝓝 (∫ x in K₀, f x ∂μ)) := by
    refine tendsto_integral_of_L1 f (hfi.mono_set hK₀Ω).aestronglyMeasurable ?_ ?_
    · filter_upwards [hev] with j hj
      exact ((contDiffOn_normed_convolution (φ j) hloc).continuousOn.mono
        (subset_union_right.trans hj.1)).integrableOn_compact hK₀c
    · simpa [eLpNorm_one_eq_lintegral_enorm] using hL1
  have hc : Tendsto (fun j => ψ j x₀) atTop (𝓝 C) := by
    rw [show C = (μ.real K₀)⁻¹ • ∫ x in K₀, f x ∂μ from setAverage_eq μ f K₀]
    refine (hint.const_smul (μ.real K₀)⁻¹).congr' ?_
    filter_upwards [hev] with j hj
    rw [setIntegral_congr_fun hK₀m fun x hx => hj.2 x (Or.inr hx), setIntegral_const, smul_smul,
      inv_mul_cancel₀ hreal, one_smul]
  -- hence `f = C` a.e. on `K`
  have hfK : AEStronglyMeasurable f (μ.restrict K) :=
    (hfi.mono_set hKΩ).aestronglyMeasurable
  have hbound : ∀ᶠ j in atTop, eLpNorm (f - fun _ => C) 1 (μ.restrict K) ≤
      eLpNorm (ψ j - f) 1 (μ.restrict K') + ‖ψ j x₀ - C‖ₑ * μ K := by
    filter_upwards [hev] with j hj
    have hae : (f - fun _ => C) =ᵐ[μ.restrict K] -(ψ j - f) + fun _ => ψ j x₀ - C := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp [hj.2 x (Or.inl hx)]
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le ?_ aestronglyMeasurable_const le_rfl).trans (add_le_add ?_ ?_)
    · exact (((contDiffOn_normed_convolution (φ j) hloc).continuousOn.mono
        (subset_union_left.trans hj.1)).aestronglyMeasurable hK.measurableSet).sub hfK |>.neg
    · rw [eLpNorm_neg]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_left le_rfl)
    · rw [eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top, Measure.restrict_apply_univ]
      simp
  have hlim : Tendsto (fun j => eLpNorm (ψ j - f) 1 (μ.restrict K') + ‖ψ j x₀ - C‖ₑ * μ K)
      atTop (𝓝 (0 + ‖C - C‖ₑ * μ K)) :=
    hconv.add (ENNReal.Tendsto.mul_const ((continuous_enorm.tendsto _).comp
      (hc.sub tendsto_const_nhds)) (Or.inr hK.measure_lt_top.ne))
  rw [sub_self, enorm_zero, zero_mul, add_zero] at hlim
  have h0 : eLpNorm (f - fun _ => C) 1 (μ.restrict K) = 0 :=
    le_antisymm (ge_of_tendsto hlim hbound) bot_le
  rw [eLpNorm_eq_zero_iff (hfK.sub aestronglyMeasurable_const) one_ne_zero] at h0
  filter_upwards [h0] with x hx
  simpa [sub_eq_zero] using hx

/-- **Functions with zero weak differential on a connected set are constant**: if `Ω` is open and
preconnected and `Df = 0` weakly on `Ω` (`f` locally integrable on `Ω`, as part of the
definition), then `f` is a.e. equal on `Ω` to a constant. -/
theorem exists_ae_eq_const_of_hasWeakFDeriv_zero (hΩ : IsPreconnected (Ω : Set E)) {f : E → F}
    (hf : HasWeakFDeriv μ Ω f 0) : ∃ C : F, ∀ᵐ x ∂μ.restrict Ω, f x = C := by
  have hloc : LocallyIntegrableOn f Ω μ := (hf.2 0).1
  -- `f` is a.e. constant on small balls around each point of `Ω`
  have hball : ∀ x ∈ (Ω : Set E), ∃ r > 0, ball x r ⊆ Ω ∧
      ∃ c : F, ∀ᵐ y ∂μ.restrict (ball x r), f y = c := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    have hsub' : ball x (r / 2) ⊆ Ω := (ball_subset_ball (half_le_self hr.le)).trans hsub
    refine ⟨r / 2, half_pos hr, hsub', ?_⟩
    have hfi : IntegrableOn f (ball x (r / 2)) μ :=
      (hloc.integrableOn_compact_subset ((closedBall_subset_ball (half_lt_self hr)).trans hsub)
        (isCompact_closedBall x _)).mono_set ball_subset_closedBall
    exact exists_ae_eq_const_of_hasWeakFDeriv_zero_of_convex (Ω := ⟨ball x (r / 2), isOpen_ball⟩)
      (convex_ball x _) hfi (hf.mono hsub')
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · refine ⟨0, ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => ?_⟩
    rw [hΩe] at hx
    exact hx.elim
  obtain ⟨r₀, hr₀, hsub₀, C, hC⟩ := hball x₀ hx₀
  -- the open sets of points near which `f = C`, resp. `f = c ≠ C`
  set u : Set E := {x | ∃ r > 0, ∀ᵐ y ∂μ.restrict (ball x r), f y = C}
  set v : Set E := {x | ∃ r > 0, ∃ c ≠ C, ∀ᵐ y ∂μ.restrict (ball x r), f y = c}
  have hsmall : ∀ (x : E) (r : ℝ) (y : E), y ∈ ball x r → ball y (r - dist y x) ⊆ ball x r :=
    fun x r y _ =>
    ball_subset_ball' (le_of_eq (sub_add_cancel r (dist y x)))
  have hu : IsOpen u := by
    refine Metric.isOpen_iff.2 fun x ⟨r, hr, hae⟩ => ⟨r, hr, fun y hy => ?_⟩
    exact ⟨r - dist y x, sub_pos.2 hy, ae_restrict_of_ae_restrict_of_subset (hsmall x r y hy) hae⟩
  have hv : IsOpen v := by
    refine Metric.isOpen_iff.2 fun x ⟨r, hr, c, hc, hae⟩ => ⟨r, hr, fun y hy => ?_⟩
    exact ⟨r - dist y x, sub_pos.2 hy, c, hc,
      ae_restrict_of_ae_restrict_of_subset (hsmall x r y hy) hae⟩
  have hdisj : Disjoint u v := by
    refine Set.disjoint_left.2 fun x ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, c, hc, h₂⟩ => ?_
    have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    haveI : (ae (μ.restrict (ball x (min r₁ r₂)))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos μ x hr).ne'
    obtain ⟨y, hy₁, hy₂⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (min_le_left _ _)) h₁).and (ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (min_le_right _ _)) h₂)).exists
    exact hc (hy₂.symm.trans hy₁)
  have hcov : (Ω : Set E) ⊆ u ∪ v := fun x hx => by
    obtain ⟨r, hr, -, c, hc⟩ := hball x hx
    by_cases hcC : c = C
    · exact Or.inl ⟨r, hr, hcC ▸ hc⟩
    · exact Or.inr ⟨r, hr, c, hcC, hc⟩
  have hΩu : (Ω : Set E) ⊆ u :=
    hΩ.subset_left_of_subset_union hu hv hdisj hcov ⟨x₀, hx₀, r₀, hr₀, hC⟩
  -- cover each compact subset of `Ω` by finitely many such balls
  refine ⟨C, ae_restrict_of_forall_isCompact Ω.isOpen fun K hK hKΩ => ?_⟩
  have hKu : ∀ x ∈ K, ∃ r > 0, ∀ᵐ y ∂μ.restrict (ball x r), f y = C := fun x hx => hΩu (hKΩ hx)
  choose! r hr hae using hKu
  obtain ⟨t, htK, hcovK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x))
    fun x hx => ball_mem_nhds x (hr x hx)
  exact ae_restrict_of_ae_restrict_of_subset hcovK
    ((ae_restrict_biUnion_finset_iff _ _ _).2 fun x hx => hae x (htK x hx))

end Constant

/-! ### Sobolev functions with zero differential -/

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **A Sobolev function with zero differential on a connected open set is constant**: if
`u ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, has `Du = 0` (`WkpSpace.derivLp 1 hk u = 0`) and `Ω` is
preconnected, then `u` is a.e. equal on `Ω` to a constant. -/
theorem WkpSpace.exists_ae_eq_const_of_derivLp_eq_zero (hΩ : IsPreconnected (Ω : Set E))
    (hk : 1 ≤ k) {u : WkpSpace μ Ω p k F} (hu : WkpSpace.derivLp 1 hk u = 0) :
    ∃ C : F, ∀ᵐ x ∂μ.restrict Ω, u x = C := by
  have hD : weakFDeriv μ Ω (u : E → F) =ᵐ[μ.restrict Ω] 0 := by
    filter_upwards [WkpSpace.coeFn_derivLp 1 hk u, Lp.coeFn_zero
      (FrobeniusMultilinear E F 1) p (μ.restrict Ω)] with x h1 h2
    rw [hu, h2] at h1
    have h3 : weakIteratedFDeriv μ Ω 1 (u : E → F) x = 0 := by
      rw [← FrobeniusMultilinear.ofFrobenius_toFrobenius (weakIteratedFDeriv μ Ω 1 _ x), ← h1]
      rfl
    simp [weakFDeriv, h3]
  exact exists_ae_eq_const_of_hasWeakFDeriv_zero hΩ
    ((u.memWkp.hasWeakFDeriv_weakFDeriv hk).congr_ae (ae_eq_refl _) hD)

end Space

end PDEResLib

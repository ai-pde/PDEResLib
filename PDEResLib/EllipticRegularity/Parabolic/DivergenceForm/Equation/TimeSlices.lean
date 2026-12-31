import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Testing
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From test functions in time to pairs of times

An inequality `m' + G ≤ 0` in the sense of distributions on an interval gives
`m(t₂) + ∫_{t₁}^{t₂} G ≤ m(t₁)` for almost all times `t₁ ≤ t₂`. Applied to the tested parabolic
inequality it controls the integrals of a convex function of the solution over time slices.

## Main results

* `exists_forall_add_integral_le`: the one-dimensional statement.
* `exists_forall_slice_le`: for `∂ₜu + P − ∇·R ≤ 0` and `w = H'(u)`,
  `∫ ζ H(u(t₂)) + ∫_{t₁}^{t₂} ∫ (P ζ w + ⟪R, ∇(ζ w)⟫) ≤ ∫ ζ H(u(t₁))`.

## Implementation notes

The exceptional set of times does not depend on the pair `(t₁, t₂)`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapters II and III.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions ENNReal Topology ContDiff Convolution

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- **Distributional inequalities in time**: if `∫ χ G ≤ ∫ χ' m` for all test functions `χ ≥ 0` on
`(T₀, T₁)`, then `m(t₂) + ∫_{t₁}^{t₂} G ≤ m(t₁)` for all `t₁ ≤ t₂` outside a null set. -/
theorem exists_forall_add_integral_le {T₀ T₁ : ℝ} {m G : ℝ → ℝ}
    (hm : IntegrableOn m (Ioo T₀ T₁)) (hG : IntegrableOn G (Ioo T₀ T₁))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo T₀ T₁ →
      (∀ t, 0 ≤ χ t) → ∫ t in Ioo T₀ T₁, χ t * G t ≤ ∫ t in Ioo T₀ T₁, deriv χ t * m t) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → m t₂ + ∫ t in t₁..t₂, G t ≤ m t₁ := by
  set m' : ℝ → ℝ := (Ioo T₀ T₁).indicator m
  set G' : ℝ → ℝ := (Ioo T₀ T₁).indicator G
  have hm' : Integrable m' := (integrable_indicator_iff measurableSet_Ioo).2 hm
  have hG' : Integrable G' := (integrable_indicator_iff measurableSet_Ioo).2 hG
  set ρ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ bumpOfRadius ℝ (1 / ((n : ℝ) + 1))
  have hρr (n : ℕ) : (ρ n).rOut = 1 / ((n : ℝ) + 1) := bumpOfRadius_rOut Nat.one_div_pos_of_nat
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
    simp only [hρr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  set M : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] m'
  set Γ : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G'
  have hsm (n : ℕ) : ContDiff ℝ ∞ ((ρ n).normed (volume : Measure ℝ)) := (ρ n).contDiff_normed
  have hae : ∀ᵐ t, Tendsto (fun n ↦ M n t) atTop (𝓝 (m' t)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hρ
      (.of_forall fun n ↦ (bumpOfRadius_rOut_eq_two_mul_rIn _).le) hm'.locallyIntegrable
  have hΓc (n : ℕ) : Continuous (Γ n) :=
    (ρ n).hasCompactSupport_normed.continuous_convolution_left _ (hsm n).continuous
      hG'.locallyIntegrable
  have hMd (n : ℕ) (t : ℝ) : HasDerivAt (M n)
      ((deriv ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] m') t) t :=
    (ρ n).hasCompactSupport_normed.hasDerivAt_convolution_left _ ((hsm n).of_le (by simp))
      hm'.locallyIntegrable t
  refine ⟨{t | Tendsto (fun n ↦ M n t) atTop (𝓝 (m' t))} ∩ Ioo T₀ T₁, ?_, inter_subset_right, ?_⟩
  · filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with t h1 h2
    exact ⟨h1, h2⟩
  rintro t₁ ⟨h1, ht₁⟩ t₂ ⟨h2, ht₂⟩ h12
  have e1 : m' t₁ = m t₁ := indicator_of_mem ht₁ _
  have e2 : m' t₂ = m t₂ := indicator_of_mem ht₂ _
  rw [mem_ofPred_eq, e1] at h1
  rw [mem_ofPred_eq, e2] at h2
  have hsub : uIoc t₁ t₂ ⊆ Ioo T₀ T₁ := by
    rw [uIoc_of_le h12]
    exact fun t ht ↦ ⟨ht₁.1.trans ht.1, ht.2.trans_lt ht₂.2⟩
  have hΓlim : Tendsto (fun n ↦ ∫ t in t₁..t₂, Γ n t) atTop (𝓝 (∫ t in t₁..t₂, G t)) := by
    have hL : Tendsto (fun n ↦ eLpNorm (Γ n - G') 1 volume) atTop (𝓝 0) :=
      tendsto_eLpNorm_normed_convolution_sub hρ le_rfl (by simp)
        (memLp_one_iff_integrable.2 hG')
    have eG : ∫ t in t₁..t₂, G t = ∫ t in Ioc t₁ t₂, G' t := by
      rw [intervalIntegral.integral_of_le h12]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact (indicator_of_mem (hsub (by rwa [uIoc_of_le h12])) _).symm
    simp only [eG, intervalIntegral.integral_of_le h12]
    refine tendsto_integral_of_L1' _ (.of_forall fun n ↦
      (hΓc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  have hr : 0 < min (t₁ - T₀) (T₁ - t₂) := lt_min (sub_pos.2 ht₁.1) (sub_pos.2 ht₂.2)
  have hstep : ∀ᶠ n in atTop, M n t₂ + ∫ t in t₁..t₂, Γ n t ≤ M n t₁ := by
    filter_upwards [hρ.eventually (Iio_mem_nhds hr)] with n hn
    have hder : ∀ t ∈ Icc t₁ t₂,
        (deriv ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] m') t ≤ -Γ n t := by
      intro t ht
      set χ : ℝ → ℝ := fun s ↦ (ρ n).normed volume (t - s)
      have hχ : ContDiff ℝ ∞ χ := (hsm n).comp (contDiff_const.sub contDiff_id)
      have hs : Function.support χ ⊆ closedBall t (ρ n).rOut := fun s hs ↦ by
        have := support_normed_subset_closedBall (ρ n) (μ := volume) hs
        rwa [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at this
      have hts : tsupport χ ⊆ closedBall t (ρ n).rOut := closure_minimal hs isClosed_closedBall
      have hball : closedBall t (ρ n).rOut ⊆ Ioo T₀ T₁ := by
        rw [Real.closedBall_eq_Icc]
        have h3 := (lt_min_iff.1 hn)
        exact fun s hs ↦ ⟨by linarith [hs.1, ht.1, h3.1], by linarith [hs.2, ht.2, h3.2]⟩
      have h4 := h χ hχ ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts)
        (hts.trans hball) fun s ↦ (ρ n).nonneg_normed _
      have hdχ (s : ℝ) : deriv χ s = -deriv ((ρ n).normed volume) (t - s) :=
        deriv_comp_const_sub _ _ _
      have h5 : ∫ s in Ioo T₀ T₁, χ s * G s = Γ n t := by
        rw [← integral_indicator measurableSet_Ioo]
        refine Eq.trans ?_ (convolution_eq_swap _).symm
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo T₀ T₁ <;> simp [G', χ, hs]
      have h6 : ∫ s in Ioo T₀ T₁, deriv χ s * m s =
          -(deriv ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] m') t := by
        rw [← integral_indicator measurableSet_Ioo, convolution_eq_swap, ← integral_neg]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo T₀ T₁ <;> simp [m', hdχ, hs]
      linarith [h4.trans_eq h6, h5]
    have hi : IntervalIntegrable (fun t ↦ -Γ n t) volume t₁ t₂ :=
      (hΓc n).neg.intervalIntegrable _ _
    have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le h12
      (g := M n) (g' := deriv ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] m')
      (φ := fun t ↦ -Γ n t) (fun t _ ↦ (hMd n t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hMd n t).hasDerivWithinAt)
      ((hΓc n).neg.integrableOn_Icc) (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩)
    rw [intervalIntegral.integral_neg] at hle
    linarith
  exact le_of_tendsto_of_tendsto (h2.add hΓlim) h1 hstep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Lebesgue measure of a cylinder is a product measure. -/
theorem restrict_timeCylinder (T₀ T₁ : ℝ) (Ω : Opens E) :
    (volume : Measure (ℝ × E)).restrict (timeCylinder T₀ T₁ Ω) =
      (volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E)) :=
  (Measure.prod_restrict _ _).symm

variable {T₀ T₁ : ℝ} {Ω : Opens E} {u P w : ℝ × E → ℝ} {R : ℝ × E → E}
  {Dw : ℝ × E → E →L[ℝ] ℝ} {ζ : E → ℝ}

/-- The integrand of the tested inequality is integrable. -/
private theorem integrableOn_tested (hP : MemLp P 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hR : MemLp R 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) (hw : MemL2H1 T₀ T₁ Ω w Dw)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    IntegrableOn (fun z ↦ (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z))
      (timeCylinder T₀ T₁ Ω) := by
  set Q := timeCylinder T₀ T₁ Ω
  have hζD : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hζc.exists_bound_of_continuous hζ.continuous
  obtain ⟨M', hM'⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous hζD
  have hζm : AEStronglyMeasurable (fun z : ℝ × E ↦ ζ z.2) (volume.restrict (Q : Set (ℝ × E))) :=
    (hζ.continuous.comp continuous_snd).aestronglyMeasurable
  have b1 : MemLp (fun z : ℝ × E ↦ ζ z.2) ⊤ (volume.restrict (Q : Set (ℝ × E))) :=
    memLp_top_of_bound hζm M (.of_forall fun z ↦ hM z.2)
  have b2 : MemLp (fun z : ℝ × E ↦ fderiv ℝ ζ z.2) ⊤ (volume.restrict (Q : Set (ℝ × E))) :=
    memLp_top_of_bound (hζD.comp continuous_snd).aestronglyMeasurable M'
      (.of_forall fun z ↦ hM' z.2)
  have c1 : MemLp (fun z ↦ ζ z.2 • Dw z) 2 (volume.restrict (Q : Set (ℝ × E))) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 b1 hw.memLp_deriv
  have c2 : MemLp (fun z ↦ w z • fderiv ℝ ζ z.2) 2 (volume.restrict (Q : Set (ℝ × E))) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hw.memLp b2
  have c3 : MemLp (fun z ↦ ζ z.2 * w z) 2 (volume.restrict (Q : Set (ℝ × E))) :=
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 2 b1 hw.memLp
  exact (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1
      (MemLp.add c1 c2) hR)).add
      (memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hP c3))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The differential of a product of a function of time and a function of space. -/
private theorem fderiv_mul_prod {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hζ : Differentiable ℝ ζ)
    (z : ℝ × E) : fderiv ℝ (fun z : ℝ × E ↦ χ z.1 * ζ z.2) z (1, 0) = deriv χ z.1 * ζ z.2 ∧
      spatialPart (fderiv ℝ (fun z : ℝ × E ↦ χ z.1 * ζ z.2) z) = χ z.1 • fderiv ℝ ζ z.2 := by
  have hd : HasFDerivAt (fun z : ℝ × E ↦ χ z.1 * ζ z.2)
      (χ z.1 • (fderiv ℝ ζ z.2).comp (ContinuousLinearMap.snd ℝ ℝ E) +
        ζ z.2 • (fderiv ℝ χ z.1).comp (ContinuousLinearMap.fst ℝ ℝ E)) z :=
    ((hχ z.1).hasFDerivAt.comp z hasFDerivAt_fst).mul
      ((hζ z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  rw [hd.fderiv]
  refine ⟨by simp [mul_comm], ?_⟩
  ext v
  simp [spatialPart]

/-- The tested inequality for a product cutoff, as an inequality for integrals in time. -/
private theorem integral_time_le (hu : MemLp u 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hP : MemLp P 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hR : MemLp R 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (heq : ∀ φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z in timeCylinder T₀ T₁ Ω,
        (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, R z) + P z * φ z) ≤ 0)
    (hw : MemL2H1 T₀ T₁ Ω w Dw) (hw0 : ∀ z, 0 ≤ w z) {H : ℝ → ℝ}
    (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) (timeCylinder T₀ T₁ Ω)) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) (hζ0 : ∀ x, 0 ≤ ζ x)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ Ioo T₀ T₁) (hχ0 : ∀ t, 0 ≤ χ t)
    (hHζ' : Integrable (fun z ↦ ζ z.2 * H (u z))
      ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E)))) :
    ∫ t in Ioo T₀ T₁, χ t * ∫ x in Ω, ((ζ x • Dw (t, x) + w (t, x) • fderiv ℝ ζ x) (R (t, x)) +
        P (t, x) * (ζ x * w (t, x))) ≤
      ∫ t in Ioo T₀ T₁, deriv χ t * ∫ x in Ω, ζ x * H (u (t, x)) := by
  set Q := timeCylinder T₀ T₁ Ω
  set K : ℝ × E → ℝ := fun z ↦
    (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z)
  have hK' : Integrable K ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E))) := by
    rw [← restrict_timeCylinder]; exact integrableOn_tested hP hR hw hζ hζc
  set ψ : ℝ × E → ℝ := fun z ↦ χ z.1 * ζ z.2
  have hψ : ContDiff ℝ ∞ ψ := (hχ.comp contDiff_fst).mul (hζ.comp contDiff_snd)
  have hs : tsupport ψ ⊆ tsupport χ ×ˢ tsupport ζ := by
    refine closure_minimal (fun z hz ↦ ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hψc : HasCompactSupport ψ :=
    (hχc.isCompact.prod hζc.isCompact).of_isClosed_subset (isClosed_tsupport _) hs
  have hd := fderiv_mul_prod (hχ.differentiable (by simp)) (hζ.differentiable (by simp))
  have key := integral_cutoff_convex_le hu hP hR heq hw.memLp hw.memLp_deriv hw.hasWeakLineDeriv
    hw0 hH hHi hψ hψc (hs.trans (prod_mono hχT hζΩ)) fun z ↦ mul_nonneg (hχ0 _) (hζ0 _)
  obtain ⟨N, hN⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨N', hN'⟩ := hχc.deriv.exists_bound_of_continuous (hχ.continuous_deriv (by simp))
  have i1 : Integrable (fun z : ℝ × E ↦ χ z.1 * K z)
      ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E))) :=
    Integrable.bdd_mul hK' (hχ.continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun z ↦ hN z.1)
  have i2 : Integrable (fun z : ℝ × E ↦ deriv χ z.1 * (ζ z.2 * H (u z)))
      ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E))) :=
    Integrable.bdd_mul hHζ' ((hχ.continuous_deriv (by simp)).comp
      continuous_fst).aestronglyMeasurable (.of_forall fun z ↦ hN' z.1)
  have e1 : ∫ z in Q, ((ψ z • Dw z + w z • spatialPart (fderiv ℝ ψ z)) (R z) +
      P z * (ψ z * w z)) = ∫ t in Ioo T₀ T₁, χ t * ∫ x in Ω, K (t, x) := by
    simp only [← integral_const_mul]
    rw [restrict_timeCylinder, ← integral_prod _ i1]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [(hd z).2, ψ, K, add_apply, smul_apply, smul_eq_mul]
    ring
  have e2 : ∫ z in Q, fderiv ℝ ψ z (1, 0) * H (u z) =
      ∫ t in Ioo T₀ T₁, deriv χ t * ∫ x in Ω, ζ x * H (u (t, x)) := by
    simp only [← integral_const_mul]
    rw [restrict_timeCylinder, ← integral_prod _ i2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [ψ, (hd z).1]
    ring
  rw [e1, e2] at key
  exact key

/-- **The tested inequality between two times.** Let `∂ₜu + P − ∇·R ≤ 0` weakly on the cylinder
`(T₀, T₁) × Ω`, let `w ≥ 0` in `L²(H¹)` be a subgradient of `H` at `u`, and let `ζ ≥ 0` be a spatial
cutoff. Then `∫ ζ H(u(t₂)) + ∫_{t₁}^{t₂} ∫ (⟪R, ∇(ζ w)⟫ + P ζ w) ≤ ∫ ζ H(u(t₁))` for all times
`t₁ ≤ t₂` outside a null set. -/
theorem exists_forall_slice_le (hu : MemLp u 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hP : MemLp P 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hR : MemLp R 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (heq : ∀ φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z in timeCylinder T₀ T₁ Ω,
        (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, R z) + P z * φ z) ≤ 0)
    (hw : MemL2H1 T₀ T₁ Ω w Dw) (hw0 : ∀ z, 0 ≤ w z) {H : ℝ → ℝ}
    (hH : ∀ z y, H (u z) + w z * (y - u z) ≤ H y)
    (hHi : IntegrableOn (fun z ↦ H (u z)) (timeCylinder T₀ T₁ Ω)) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) (hζ0 : ∀ x, 0 ≤ ζ x) :
    IntegrableOn (fun z ↦ (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z))
      (timeCylinder T₀ T₁ Ω) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x in Ω, ζ x * H (u (t₂, x))) +
        ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E),
          ((ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z)) ≤
        ∫ x in Ω, ζ x * H (u (t₁, x)) := by
  obtain ⟨M, hM⟩ := hζc.exists_bound_of_continuous hζ.continuous
  have hζm : AEStronglyMeasurable (fun z : ℝ × E ↦ ζ z.2)
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    (hζ.continuous.comp continuous_snd).aestronglyMeasurable
  have hK := integrableOn_tested hP hR hw hζ hζc
  set K : ℝ × E → ℝ := fun z ↦
    (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z)
  refine ⟨hK, ?_⟩
  have hHζ : IntegrableOn (fun z ↦ ζ z.2 * H (u z)) (timeCylinder T₀ T₁ Ω) :=
    Integrable.bdd_mul hHi hζm (.of_forall fun z ↦ hM z.2)
  have hK' : Integrable K ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E))) := by
    rw [← restrict_timeCylinder]; exact hK
  have hHζ' : Integrable (fun z ↦ ζ z.2 * H (u z))
      ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E))) := by
    rw [← restrict_timeCylinder]; exact hHζ
  have htime : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo T₀ T₁ →
      (∀ t, 0 ≤ χ t) → ∫ t in Ioo T₀ T₁, χ t * ∫ x in Ω, K (t, x) ≤
        ∫ t in Ioo T₀ T₁, deriv χ t * ∫ x in Ω, ζ x * H (u (t, x)) :=
    fun χ hχ hχc hχT hχ0 ↦ integral_time_le (H := H) hu hP hR heq hw hw0 hH hHi hζ hζc hζΩ hζ0
      hχ hχc hχT hχ0 hHζ'
  obtain ⟨S, hS, hST, hle⟩ := exists_forall_add_integral_le hHζ'.integral_prod_left
    hK'.integral_prod_left htime
  refine ⟨S, hS, hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have hsub : Ioc t₁ t₂ ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩
  have hF : ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set E), K z = ∫ t in Ioc t₁ t₂, ∫ x in Ω, K (t, x) :=
    setIntegral_prod K (hK.mono_set (prod_mono hsub Subset.rfl))
  rw [hF, ← intervalIntegral.integral_of_le h12]
  exact hle t₁ h1 t₂ h2 h12

end EllipticRegularity.Parabolic

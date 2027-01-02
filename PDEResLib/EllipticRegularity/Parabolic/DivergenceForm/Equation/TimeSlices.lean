import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Testing
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.MonotoneDirection
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional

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

The exceptional set of times does not depend on the pair `(t₁, t₂)`. In the one-dimensional
statement the sum of `m` and a primitive of `G` is nonincreasing in the sense of distributions, and
`exists_ae_monotone_inner` applies.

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
  rcases le_or_gt T₁ T₀ with hT | hT
  · exact ⟨∅, by simp [Ioo_eq_empty_of_le hT], empty_subset _, by simp⟩
  have hG' : Integrable ((Ioo T₀ T₁).indicator G) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hG
  -- the sum of `m` and a primitive of `G` is nonincreasing
  set P : ℝ → ℝ := fun t ↦ ∫ s in T₀..t, (Ioo T₀ T₁).indicator G s
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hG'.intervalIntegrable) _
  have hPi : IntegrableOn P (Ioo T₀ T₁) := hP.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let Ω : Opens ℝ := ⟨Ioo T₀ T₁, isOpen_Ioo⟩
  have hle : ∀ w : ℝ, 0 ≤ inner ℝ w (-1 : ℝ) → ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) →
      ∫ t in Ω, fderiv ℝ φ t w * (m + P) t ≤ 0 := by
    intro w hw φ hφ
    have hφs : tsupport φ ⊆ Ioo T₀ T₁ := φ.tsupport_subset
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.deriv.exists_bound_of_continuous
      (φ.contDiff.continuous_deriv (by simp))
    have hi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo T₀ T₁) volume) :
        IntegrableOn (fun t ↦ deriv φ t * g t) (Ioo T₀ T₁) := Integrable.bdd_mul hg
      (φ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable (.of_forall hC)
    have h1 := setIntegral_deriv_smul_primitive hG' (fun t ht ↦ indicator_of_notMem ht G)
      (φ.contDiff.of_le (by simp)) hφs
    have h2 : ∫ t in Ioo T₀ T₁, φ t • (Ioo T₀ T₁).indicator G t = ∫ t in Ioo T₀ T₁, φ t * G t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp only [indicator_of_mem ht,
        smul_eq_mul]
    have h3 : ∫ t in Ioo T₀ T₁, fderiv ℝ φ t w * (m + P) t =
        w * ((∫ t in Ioo T₀ T₁, deriv φ t * m t) + ∫ t in Ioo T₀ T₁, deriv φ t * P t) := by
      rw [← integral_add (hi hm) (hi hPi), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [fderiv_eq_smul_deriv, smul_eq_mul, Pi.add_apply]
      ring
    refine h3.trans_le (mul_nonpos_of_nonpos_of_nonneg (by simpa using hw) ?_)
    simp only [smul_eq_mul] at h1 h2
    linarith [h φ φ.contDiff φ.hasCompactSupport hφs hφ]
  obtain ⟨N, hN, hle⟩ := exists_ae_monotone_inner (convex_Ioo _ _) (hm.add hPi) hle
  refine ⟨Ioo T₀ T₁ \ N, ?_, sdiff_subset, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN)] with t h1 h2 using ⟨h1, h2⟩
  · have h3 : m t₂ + P t₂ ≤ m t₁ + P t₁ := hle t₂ h2 t₁ h1 (by simpa using h12)
    have h4 : P t₂ - P t₁ = ∫ t in t₁..t₂, G t := by
      rw [intervalIntegral.integral_interval_sub_left hG'.intervalIntegrable
        hG'.intervalIntegrable]
      refine intervalIntegral.integral_congr fun t ht ↦ indicator_of_mem ?_ G
      rw [uIcc_of_le h12] at ht
      exact ⟨h1.1.1.trans_le ht.1, ht.2.trans_lt h2.1.2⟩
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Lebesgue measure of a cylinder is a product measure. -/
theorem restrict_timeCylinder (T₀ T₁ : ℝ) (Ω : Opens E) :
    (volume : Measure (ℝ × E)).restrict (timeCylinder T₀ T₁ Ω) =
      (volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (Ω : Set E)) :=
  (Measure.prod_restrict _ _).symm

variable {T₀ T₁ : ℝ} {Ω : Opens E} {u P w : ℝ × E → ℝ} {R : ℝ × E → E}
  {Dw : ℝ × E → E →L[ℝ] ℝ} {ζ : E → ℝ}

/-- The tested field with a bounded weight with bounded gradient is integrable. -/
theorem integrable_weighted_field (hw : MemL2H1 T₀ T₁ Ω w Dw) (hζ : ContDiff ℝ ∞ ζ) {N N' : ℝ}
    (hζN : ∀ x, ‖ζ x‖ ≤ N) (hζD : ∀ x, ‖fderiv ℝ ζ x‖ ≤ N')
    (hP : MemLp P 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hR : MemLp R 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) :
    IntegrableOn (fun z ↦ (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z))
      (timeCylinder T₀ T₁ Ω) := by
  have b1 : MemLp (fun z : ℝ × E ↦ ζ z.2) ⊤ (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
    memLp_top_of_bound (hζ.continuous.comp continuous_snd).aestronglyMeasurable N
      (.of_forall fun z ↦ hζN z.2)
  have b2 : MemLp (fun z : ℝ × E ↦ fderiv ℝ ζ z.2) ⊤ (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
    memLp_top_of_bound ((hζ.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable
      N' (.of_forall fun z ↦ hζD z.2)
  have c1 := (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 b1 hw.memLp_deriv
  have c2 := (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hw.memLp b2
  have c3 := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 2 b1 hw.memLp
  exact (integrable_clm_apply (c1.add c2) hR).add (hP.integrable_mul c3)

/-- The integrand of the tested inequality is integrable. -/
private theorem integrableOn_tested (hP : MemLp P 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hR : MemLp R 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) (hw : MemL2H1 T₀ T₁ Ω w Dw)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    IntegrableOn (fun z ↦ (ζ z.2 • Dw z + w z • fderiv ℝ ζ z.2) (R z) + P z * (ζ z.2 * w z))
      (timeCylinder T₀ T₁ Ω) := by
  obtain ⟨M, hM⟩ := hζc.exists_bound_of_continuous hζ.continuous
  obtain ⟨M', hM'⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous (hζ.continuous_fderiv (by simp))
  exact integrable_weighted_field hw hζ hM hM' hP hR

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

import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Oscillatory
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.SchwartzFamily
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.PeetreInequality

/-!
# Rules for oscillatory integrals

This file proves the rules for the oscillatory integral `∬ e^{−2πi y·η} B(y, η) dy dη` that lead to
the formulas for adjoints and products of pseudodifferential operators.

## Main results

* `oscIntegral_integral`: the oscillatory integral commutes with an integral over a parameter.
* `oscIntegral_fourierChar_smul`: multiplication by `e^{2πi y·ξ}` is a translation by `ξ` in `η`.

## Implementation notes

Every rule holds for absolutely convergent integrals by Fubini's theorem and translation
invariance. It passes to the general case through the cutoffs `oscCutoff n` and
`IsAmplitude.tendsto_oscIntegral`.
-/

open MeasureTheory Filter
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

noncomputable section

namespace PDEResLib

/-! ### Peetre's inequality for the bracket -/

/-- **Peetre's inequality** for the bracket: `⟨ξ + η⟩^m ≤ 2^{|m|/2} ⟨ξ⟩^m ⟨η⟩^{|m|}`. -/
theorem bracket_add_rpow_le {V : Type*} [SeminormedAddCommGroup V] (ξ η : V) (m : ℝ) :
    bracket (ξ + η) ^ m ≤ 2 ^ (|m| / 2) * bracket ξ ^ m * bracket η ^ |m| := by
  have h := Peetre.peetre (ξ + η) ξ (m / 2)
  have h1 : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ h1, add_sub_cancel_left,
    abs_div, abs_two] at h
  rw [bracket_rpow_eq, bracket_rpow_eq, bracket_rpow_eq]
  linarith

/-- Peetre's inequality for the bracket of a pair. -/
theorem pairBracket_add_rpow_le {E : Type*} [NormedAddCommGroup E] (p q : E × E) (m : ℝ) :
    pairBracket (p + q) ^ m ≤ 2 ^ (|m| / 2) * pairBracket p ^ |m| * pairBracket q ^ m := by
  have h := bracket_add_rpow_le (WithLp.toLp 2 q) (WithLp.toLp 2 p) m
  rw [add_comm, ← WithLp.toLp_add] at h
  exact h.trans_eq (by simp only [pairBracket]; ring)

variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {M : ℝ}

/-! ### Integrals over a parameter -/

section Parameter

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {B : T → E × E → H} {h : T → ℝ}

omit [MeasurableSpace T] [MeasurableSpace E] [BorelSpace E] in
/-- The product of the family `B` with a cutoff is an amplitude of every growth. -/
private theorem isAmplitude_oscCutoff_smul (hB : IsAmplitude M B) (n : ℕ) (M' : ℝ) :
    IsAmplitude M' fun t q ↦ oscCutoff n q • B t q := by
  have h1 := IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasSymbolBounds_of_hasCompactSupport (ι := T) (contDiff_oscCutoff (E := E) n)
      (hasCompactSupport_oscCutoff n) (continuous_pairBracket_rpow (M' - M))
      fun q ↦ Real.rpow_pos_of_pos (pairBracket_pos q) _) hB
  simpa only [sub_add_cancel, ContinuousLinearMap.lsmul_apply] using h1

variable [TopologicalSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An integral of amplitudes is an amplitude. -/
theorem isAmplitude_integral [CompleteSpace H] (hB : IsAmplitude M B) (hh : Integrable h μ)
    (hcont : ∀ n : ℕ, Continuous fun z : (E × E) × T ↦ iteratedFDeriv ℝ n (B z.2) z.1) :
    IsAmplitude M fun (_ : Unit) q ↦ ∫ t, h t • B t q ∂μ :=
  HasSymbolBounds.integral (ι := Unit) (f := fun k ↦ B k.2) (HasSymbolBounds.reindex hB Prod.snd)
    (fun q ↦ pairBracket_rpow_nonneg _ _) (continuous_pairBracket_rpow M) (r := fun _ ↦ 1)
    continuous_const (fun _ v ↦ by simp) hh fun _ n q ↦
      ((hcont n).comp (Continuous.prodMk_right q)).aestronglyMeasurable

/-- The integrands with cutoffs are integrable on the product space. -/
private theorem integrable_prod_oscCutoff (hB : IsAmplitude M B) (hh : Integrable h μ)
    (hcont : Continuous fun z : (E × E) × T ↦ B z.2 z.1) (n : ℕ) :
    Integrable (fun z : T × (E × E) ↦ h z.1 • oscPhase z.2 • oscCutoff n z.2 • B z.1 z.2)
      (μ.prod volume) := by
  have hM₀ : -(Module.finrank ℝ (E × E) : ℝ) - 1 < -Module.finrank ℝ (E × E) := sub_one_lt _
  obtain ⟨C, hC⟩ := (isAmplitude_oscCutoff_smul hB n (-Module.finrank ℝ (E × E) - 1)).norm_le
  have hf : Continuous fun z : T × (E × E) ↦ oscPhase z.2 • oscCutoff n z.2 • B z.1 z.2 :=
    (continuous_oscPhase.comp continuous_snd).smul
      (((contDiff_oscCutoff n).continuous.comp continuous_snd).smul
        (hcont.comp (continuous_snd.prodMk continuous_fst)))
  refine ((hh.norm.mul_prod (integrable_pairBracket_rpow (E := E) hM₀)).const_mul C).mono'
    (hh.1.comp_fst.smul hf.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  have h1 := hC z.1 z.2
  rw [norm_smul, norm_smul, norm_oscPhase, one_mul]
  calc ‖h z.1‖ * ‖oscCutoff n z.2 • B z.1 z.2‖
      ≤ ‖h z.1‖ * (C * pairBracket z.2 ^ (-(Module.finrank ℝ (E × E) : ℝ) - 1)) := by gcongr
    _ = _ := by ring

omit [TopologicalSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T]
  [MeasurableSpace T] in
/-- The oscillatory integral of a function with cutoff is an integral. -/
private theorem oscIntegral_oscCutoff_eq (hB : IsAmplitude M B) (n : ℕ) (t : T) :
    h t • (oscIntegral fun q ↦ oscCutoff n q • B t q)
      = ∫ q, h t • oscPhase q • oscCutoff n q • B t q := by
  rw [integral_smul, (isAmplitude_oscCutoff_smul hB n _).oscIntegral_eq_integral (sub_one_lt _) t]

/-- The oscillatory integrals of a family of amplitudes are integrable in the parameter. -/
theorem integrable_oscIntegral (hB : IsAmplitude M B) (hh : Integrable h μ)
    (hcont : Continuous fun z : (E × E) × T ↦ B z.2 z.1) :
    Integrable (fun t ↦ h t • oscIntegral (B t)) μ := by
  obtain ⟨C, -, hC⟩ := hB.exists_norm_oscIntegral_le
  refine (hh.norm.mul_const C).mono' ?_ (.of_forall fun t ↦ ?_)
  · refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
      (.of_forall fun t ↦ (hB.tendsto_oscIntegral_oscCutoff t).const_smul (h t))
    simp only [oscIntegral_oscCutoff_eq hB]
    exact (integrable_prod_oscCutoff hB hh hcont n).1.integral_prod_right'
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

/-- **Fubini's theorem for oscillatory integrals.** The oscillatory integral of `∫ h(t) B_t dμ(t)`
is the integral of the oscillatory integrals of `B_t`, if `h` is integrable and the amplitudes
`B_t` have uniform bounds. -/
theorem oscIntegral_integral [SFinite μ] [CompleteSpace H] (hB : IsAmplitude M B)
    (hh : Integrable h μ)
    (hcont : ∀ n : ℕ, Continuous fun z : (E × E) × T ↦ iteratedFDeriv ℝ n (B z.2) z.1) :
    (oscIntegral fun q ↦ ∫ t, h t • B t q ∂μ) = ∫ t, h t • oscIntegral (B t) ∂μ := by
  have hcont0 : Continuous fun z : (E × E) × T ↦ B z.2 z.1 := by
    have h1 := (hcont 0).norm
    have h2 := (continuousMultilinearCurryFin0 ℝ (E × E) H).continuous.comp (hcont 0)
    exact h2
  have hΦ := isAmplitude_integral hB hh hcont
  have h1 := hΦ.tendsto_oscIntegral_oscCutoff ()
  have h2 (n : ℕ) : (oscIntegral fun q ↦ oscCutoff n q • ∫ t, h t • B t q ∂μ)
      = ∫ t, h t • (oscIntegral fun q ↦ oscCutoff n q • B t q) ∂μ := by
    rw [(isAmplitude_oscCutoff_smul (T := Unit) hΦ n _).oscIntegral_eq_integral (sub_one_lt _) ()]
    simp only [oscIntegral_oscCutoff_eq hB]
    rw [integral_integral_swap (f := fun t q ↦ h t • oscPhase q • oscCutoff n q • B t q)
      (integrable_prod_oscCutoff hB hh hcont0 n)]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    simp only [← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [smul_comm (h t)]
  simp only [h2] at h1
  refine tendsto_nhds_unique h1 ?_
  obtain ⟨C, -, hC⟩ := hB.oscCutoff_smul.exists_norm_oscIntegral_le
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖h t‖ * C) (fun n ↦ ?_)
    (hh.norm.mul_const C) (fun n ↦ .of_forall fun t ↦ ?_)
    (.of_forall fun t ↦ (hB.tendsto_oscIntegral_oscCutoff t).const_smul (h t))
  · simp only [oscIntegral_oscCutoff_eq hB]
    exact (integrable_prod_oscCutoff hB hh hcont0 n).1.integral_prod_right'
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (n, t)) (norm_nonneg _)

end Parameter

/-- **The oscillatory integral of an interval integral** of amplitudes. -/
theorem oscIntegral_intervalIntegral [CompleteSpace H] {B : ℝ → E × E → H} {a b : ℝ} (hab : a ≤ b)
    (hB : IsAmplitude M fun t : Set.Icc a b ↦ B t)
    (hsm : ContDiff ℝ ∞ fun z : (E × E) × ℝ ↦ B z.2 z.1) :
    IntervalIntegrable (fun t ↦ oscIntegral (B t)) volume a b ∧
      (oscIntegral fun q ↦ ∫ t in a..b, B t q) = ∫ t in a..b, oscIntegral (B t) := by
  let π₀ : ℝ → Set.Icc a b := Set.projIcc a b hab
  have h1 : IsAmplitude M fun t ↦ B (π₀ t) := HasSymbolBounds.reindex hB π₀
  have hπ : Continuous fun z : (E × E) × ℝ ↦ (z.1, (π₀ z.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd))
  have hcont (n : ℕ) : Continuous fun z : (E × E) × ℝ ↦ iteratedFDeriv ℝ n (B (π₀ z.2)) z.1 :=
    (continuous_iteratedFDeriv_prodMk hsm n).comp hπ
  have hh : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc a b)) := by
    simp
  have heq {G : Type _} [NormedAddCommGroup G] (g : ℝ → G) :
      (fun t ↦ g (π₀ t)) =ᵐ[volume.restrict (Set.Ioc a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [π₀, Set.projIcc_of_mem hab (Set.Ioc_subset_Icc_self ht)]
  have hcont0 : Continuous fun z : (E × E) × ℝ ↦ B (π₀ z.2) z.1 :=
    hsm.continuous.comp hπ
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have h2 := integrable_oscIntegral h1 hh hcont0
    simp only [one_smul] at h2
    exact h2.congr (heq fun t ↦ oscIntegral (B t))
  · have h2 := oscIntegral_integral h1 hh hcont
    simp only [one_smul] at h2
    simp only [intervalIntegral.integral_of_le hab]
    rw [← integral_congr_ae (heq fun t ↦ oscIntegral (B t)), ← h2]
    congr 1
    ext q
    exact (integral_congr_ae (heq fun t ↦ B t q)).symm

/-! ### Modulation and translation -/

section Translation

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The functions `(y, η) ↦ e^{2πi y·ξ}` have bounded derivatives, for fixed `ξ`. -/
private theorem hasSymbolBounds_fourierChar_fst (ξ : E) :
    HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ (0 : ℝ)) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (_ : ι) q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) := by
  have h1 : HasSymbolBounds (fun _ : E ↦ (1 : ℝ)) (fun _ ↦ ‖bracket ξ‖₊ • normSeminorm ℝ E)
      fun (_ : ι) x ↦ (𝐞 ⟪x, ξ⟫ : ℂ) := by
    refine ⟨fun _ ↦ contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const), fun n ↦ ?_⟩
    obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_fourierChar_inner_le (E := E) n
    exact ⟨C, fun _ x v ↦ by simpa using hC n le_rfl ξ x v⟩
  refine h1.comp_clm (fun _ ↦ zero_le_one) (fun _ ↦ ContinuousLinearMap.fst ℝ E E) (A := 1)
    (by simp) (norm_nonneg (bracket ξ)) fun _ q v ↦ ?_
  change ‖bracket ξ‖ * ‖v.1‖ ≤ ‖bracket ξ‖ * ‖v‖
  gcongr
  exact norm_fst_le v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Translations of amplitudes are amplitudes. -/
theorem IsAmplitude.comp_add {B : ι → E × E → H} (hB : IsAmplitude M B) (p : E × E) :
    IsAmplitude M fun i q ↦ B i (p + q) :=
  HasSymbolBounds.comp_add_clm hB (fun q ↦ pairBracket_rpow_nonneg _ _) (fun _ ↦ p)
    (fun _ ↦ ContinuousLinearMap.id ℝ (E × E)) (fun _ q ↦ pairBracket_add_rpow_le p q M)
    zero_le_one fun _ _ v ↦ by simp

/-- **Modulation becomes translation**: multiplying an amplitude by `e^{2πi y·ξ}` has the same
effect on the oscillatory integral as replacing `η` by `ξ + η`. -/
theorem oscIntegral_fourierChar_smul {A : E × E → H} (hA : IsAmplitude M fun _ : Unit ↦ A)
    (ξ : E) : (oscIntegral fun q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) • A q)
      = oscIntegral fun q ↦ A (q.1, ξ + q.2) := by
  let M₀ : ℝ := -Module.finrank ℝ (E × E) - 1
  have hM₀ : M₀ < -Module.finrank ℝ (E × E) := sub_one_lt _
  have hshift (q : E × E) : (q.1, ξ + q.2) = (0, ξ) + q := by ext <;> simp
  simp only [hshift]
  have hmod {ι' : Type _} {M' : ℝ} {B : ι' → E × E → H} (hB : IsAmplitude M' B) :
      IsAmplitude M' fun i q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) • B i q := by
    simpa using IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
      (hasSymbolBounds_fourierChar_fst ξ) hB
  -- The functions with cutoff.
  have hcA := HasSymbolBounds.reindex hA.oscCutoff_smul fun n : ℕ ↦ (n, ())
  have hcut (n : ℕ) : IsAmplitude M₀ fun (_ : Unit) q ↦ oscCutoff n q • A q := by
    simpa using IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasSymbolBounds_of_hasCompactSupport (ι := Unit) (contDiff_oscCutoff (E := E) n)
        (hasCompactSupport_oscCutoff n) (continuous_pairBracket_rpow (M₀ - M))
        fun q ↦ Real.rpow_pos_of_pos (pairBracket_pos q) _) hA
  have hev (q : E × E) : ∀ᶠ n : ℕ in atTop, (fun q ↦ oscCutoff n q • A q) =ᶠ[𝓝 q] A := by
    filter_upwards [eventually_oscCutoff_eq_one q] with n hn
    filter_upwards [hn] with r hr
    simp [hr]
  have h1 : Tendsto (fun n : ℕ ↦ oscIntegral fun q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) • oscCutoff n q • A q) atTop
      (𝓝 (oscIntegral fun q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) • A q)) := by
    refine (hmod hcA).tendsto_oscIntegral (hmod hA) fun q ↦ ?_
    filter_upwards [hev q] with n hn
    filter_upwards [hn] with r hr
    rw [hr]
  have h2 : Tendsto (fun n : ℕ ↦ oscIntegral fun q ↦ oscCutoff n ((0, ξ) + q) • A ((0, ξ) + q))
      atTop (𝓝 (oscIntegral fun q ↦ A ((0, ξ) + q))) := by
    refine (IsAmplitude.comp_add hcA (0, ξ)).tendsto_oscIntegral (hA.comp_add (0, ξ)) fun q ↦ ?_
    filter_upwards [hev ((0, ξ) + q)] with n hn
    exact hn.comp_tendsto ((continuous_const_add ((0 : E), ξ)).tendsto q)
  refine tendsto_nhds_unique (h1.congr fun n ↦ ?_) h2
  rw [(hmod (hcut n)).oscIntegral_eq_integral hM₀ (),
    ((hcut n).comp_add (0, ξ)).oscIntegral_eq_integral hM₀ ()]
  have := isAddHaarMeasure_volume_prod (E := E)
  rw [← integral_add_left_eq_self _ ((0 : E), ξ)]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [oscPhase, smul_smul, Prod.fst_add, Prod.snd_add, zero_add]
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_right]
  congr 4
  ring

end Translation

end PDEResLib

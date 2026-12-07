import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalGaussianDamping
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianMild

/-! # Moving the bounded cutoff feedback into the Gaussian semigroup -/

open MeasureTheory Set Filter
open scoped Topology ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Assume `S.IsBound 1 0`, `0 ≤ t`, and `F` is integrable on `Ioo 0 t`. Then the map `fun r => S
(t - r) (F r)` is integrable between `0` and `t` with respect to `volume`. -/
theorem integrable_cutoffDuhamel (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    {F : ℝ → X} {t : ℝ} (ht : 0 ≤ t) (hF : IntegrableOn F (Ioo 0 t)) :
    IntervalIntegrable (fun r => S (t - r) (F r)) volume 0 t := by
  let S₀ (r : ℝ) := (S (max r 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × X => S₀ p.1 p.2 := by
    refine S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) ?_
    exact fun p => ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (r) : ‖S₀ r‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max r 0) (le_max_right r 0)
  have hF' : IntegrableOn F (Icc 0 t) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  refine (Duhamel.TimeDependent.intervalIntegrable_forcing_integrand S₀ hSc hS₀ hF'
    (right_mem_Icc.mpr ht)).congr fun r hr => ?_
  have hr' := uIoc_subset_uIcc hr
  rw [uIcc_of_le ht] at hr'
  exact congrArg (fun q => S q (F r)) (max_eq_left (sub_nonneg.mpr hr'.2))

/-- Assume `S.IsBound 1 0`, `t ∈ Icc 0 T`, `F` is integrable on `Ioo 0 T`, and `P` is integrable
on `Ioo 0 T`. Then the norm of `S.mild 0 P t - S.mild 0 F t` is bounded above by `∫ r in Ioo 0 T,
‖P r - F r‖`. -/
private theorem norm_mild_sub_le_of_integrable (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    {F P : ℝ → X} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hF : IntegrableOn F (Ioo 0 T)) (hP : IntegrableOn P (Ioo 0 T)) :
    ‖S.mild 0 P t - S.mild 0 F t‖ ≤ ∫ r in Ioo 0 T, ‖P r - F r‖ := by
  have hsmall : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hPi := integrable_cutoffDuhamel S hS ht.1 (hP.mono_set hsmall)
  have hFi := integrable_cutoffDuhamel S hS ht.1 (hF.mono_set hsmall)
  simp only [C0Semigroup.mild, map_zero, zero_add]
  rw [← intervalIntegral.integral_sub hPi hFi, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_of_norm_le ((hP.sub hF).mono_set hsmall).norm ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    rw [← map_sub]
    have hb : ‖S (t - r)‖ ≤ 1 := by simpa using hS (t - r) (sub_nonneg.mpr hr.2.le)
    exact ((S (t - r)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  · exact setIntegral_mono_set (hP.sub hF).norm (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall hsmall)

/-- On the common generator domain, bounded perturbation adds the bounded operator to the
generator action. -/
private theorem generator_perturbed_apply (S U : C0Semigroup ℂ X) (B : X →L[ℂ] X)
    (h : U.generator = C0Semigroup.addBounded S.generator B)
    (x : U.generator.domain) :
    let hx : x.val ∈ S.generator.domain :=
      (congrArg LinearPMap.domain h) ▸ x.property
    U.generator x = S.generator ⟨x.val, hx⟩ + B x.val := by
  intro hx
  obtain ⟨z, hz, hz'⟩ := (LinearPMap.mem_graph_iff
    (C0Semigroup.addBounded S.generator B)).mp
    (congrArg LinearPMap.graph h ▸ U.generator.mem_graph x)
  have he : z = ⟨x.val, hx⟩ := Subtype.ext hz
  rw [he, C0Semigroup.addBounded_apply] at hz'
  exact hz'.symm

/-- If `U.generator = C0Semigroup.addBounded S.generator B` and `F` is continuously
differentiable, then for every `t ∈ Icc 0 T`, `U.mild 0 F t` equals `S.mild 0 (fun r => F r + B
(U.mild 0 F r)) t`. -/
private theorem dampedMild_eq_from_smooth (S U : C0Semigroup ℂ X) (B : X →L[ℂ] X)
    (h : U.generator = C0Semigroup.addBounded S.generator B)
    {F : ℝ → X} (hF : ContDiff ℝ 1 F) {T : ℝ} :
    ∀ t ∈ Icc 0 T, U.mild 0 F t = S.mild 0 (fun r => F r + B (U.mild 0 F r)) t := by
  let u := U.mild 0 F
  let G (r : ℝ) := F r + B (u r)
  have hG : ContinuousOn G (Icc 0 T) :=
    hF.continuous.continuousOn.add
      (B.continuous.comp_continuousOn (U.continuousOn_mild hF.continuous.continuousOn 0))
  have hdom (r : ℝ) (hr : r ∈ Icc 0 T) : u r ∈ U.generator.domain :=
    (U.mild_classical (0 : U.generator.domain) hF hr.1).1
  have hdom' (r : ℝ) (hr : r ∈ Icc 0 T) : u r ∈ S.generator.domain :=
    (congrArg LinearPMap.domain h) ▸ hdom r hr
  have hD (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt u (S.generator ⟨u r, hdom' r hr⟩ + G r) (Icc 0 T) r := by
    have hd := (U.mild_classical (0 : U.generator.domain) hF hr.1).2
    refine (hd.mono Icc_subset_Ici_self).congr_deriv ?_
    have hh := generator_perturbed_apply S U B h ⟨u r, hdom r hr⟩
    change U.generator ⟨u r, hdom r hr⟩ = S.generator ⟨u r, hdom' r hr⟩ + B (u r) at hh
    change U.generator ⟨u r, hdom r hr⟩ + F r = _
    rw [hh]
    unfold G
    abel
  have h0 : u 0 = 0 := by simp [u, C0Semigroup.mild]
  intro t ht
  have he := S.eq_mild_of_classical hG hdom' hD t ht
  rw [h0] at he
  exact he

/-- Duhamel variation of constants with the bounded feedback moved
between the source and generator, for an integrable forcing. -/
theorem dampedMild_eq_with_feedback (S U : C0Semigroup ℂ X)
    (hS : S.IsBound 1 0) (hU : U.IsBound 1 0) (B : X →L[ℂ] X)
    (hGen : U.generator = C0Semigroup.addBounded S.generator B)
    {F : ℝ → X} {T : ℝ} (hT : 0 < T) (hF : IntegrableOn F (Ioo 0 T)) :
    ∀ t ∈ Icc 0 T, U.mild 0 F t = S.mild 0 (fun r => F r + B (U.mild 0 F r)) t := by
  let μ := volume.restrict (Ioo 0 T)
  have hFI : Integrable F μ := hF
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let Smooth (F : 𝓢(ℝ, X)) := (SchwartzMap.toLpCLM ℝ X 1 μ) F
  have hDense : DenseRange Smooth := SchwartzMap.denseRange_toLpCLM ENNReal.one_ne_top
  obtain ⟨Z, hZ, hZF⟩ := mem_closure_iff_seq_limit.1 (hDense (hFI.toL1 F))
  choose P hP using hZ
  have hPI (j : ℕ) : Integrable (P j) μ := memLp_one_iff_integrable.mp ((P j).memLp 1 μ)
  have hL1 : Tendsto (fun j => (hPI j).toL1 (P j)) atTop (𝓝 (hFI.toL1 F)) := by
    convert hZF using 1
    funext j
    exact hP j
  let e (j : ℕ) := ∫ t, ‖P j t - F t‖ ∂μ
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h (j : ℕ) : e j = ‖(hPI j).toL1 (P j) - hFI.toL1 F‖ := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
      change (∫ t, ‖((P j : ℝ → X) - F) t‖ ∂μ) = _
      rw [integral_norm_eq_lintegral_enorm ((hPI j).sub hFI).aestronglyMeasurable]
      congr 1
      apply lintegral_congr_ae
      have hh := (Lp.coeFn_sub ((hPI j).toL1 (P j)) (hFI.toL1 F)).trans
        ((hPI j).coeFn_toL1.sub hFI.coeFn_toL1)
      exact hh.symm.mono fun _ ht => congrArg enorm ht
    have hh := (hL1.sub (tendsto_const_nhds (x := hFI.toL1 F))).norm
    simpa only [sub_self, norm_zero, ← h] using hh
  let u := U.mild 0 F
  let v (j : ℕ) := U.mild 0 (P j)
  have hV (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖v j t - u t‖ ≤ e j :=
    norm_mild_sub_le_of_integrable U hU ht hF (hPI j)
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun j => v j t) atTop (𝓝 (u t)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun j => hV j t ht) he0)
  have hvi (j : ℕ) : Integrable (v j) μ :=
    ((U.continuousOn_mild (τ := T) (P j).continuous.continuousOn (0 : X)).integrableOn_Icc
      ).mono_set Ioo_subset_Icc_self
  have hui : Integrable u μ := by
    have ha : AEStronglyMeasurable u μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hvi j).1)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hv t (Ioo_subset_Icc_self ht))
    refine (integrable_const (∫ r, ‖F r‖ ∂μ)).mono' ha ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    simpa only [u, C0Semigroup.mild, map_zero, zero_add, sub_zero, Pi.zero_apply,
      intervalIntegral.integral_zero] using
      norm_mild_sub_le_of_integrable U hU (Ioo_subset_Icc_self ht) (F := 0)
        (P := F) (integrable_zero _ _ _) hF
  let G (r : ℝ) := F r + B (u r)
  let Q (j : ℕ) (r : ℝ) := P j r + B (v j r)
  have hG : Integrable G μ := hF.add (B.integrable_comp hui)
  have hQ (j : ℕ) : Integrable (Q j) μ := (hPI j).add (B.integrable_comp (hvi j))
  intro t ht
  have hBound (j : ℕ) :
      ‖S.mild 0 (Q j) t - S.mild 0 G t‖ ≤ (1 + (μ univ).toReal * ‖B‖) * e j := by
    refine (norm_mild_sub_le_of_integrable S hS ht hG (hQ j)).trans ?_
    have hMajor := ((hPI j).sub hFI).norm.add (integrable_const (‖B‖ * e j))
    refine (integral_mono_ae ((hQ j).sub hG).norm hMajor ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      change ‖(P j r + B (v j r)) - (F r + B (u r))‖ ≤ ‖P j r - F r‖ + ‖B‖ * e j
      rw [show (P j r + B (v j r)) - (F r + B (u r)) =
        (P j r - F r) + B (v j r - u r) by rw [map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add (le_refl _)
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV j r (Ioo_subset_Icc_self hr))
          (norm_nonneg _))))
    · change (∫ r, ‖((P j : ℝ → X) - F) r‖ + ‖B‖ * e j ∂μ) = _
      rw [integral_add ((hPI j).sub hFI).norm (integrable_const _), integral_const]
      change e j + (μ univ).toReal * (‖B‖ * e j) = _
      ring
  have hR : Tendsto (fun j => S.mild 0 (Q j) t) atTop (𝓝 (S.mild 0 G t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hBound ?_)
    simpa only [mul_zero] using tendsto_const_nhds.mul he0
  exact tendsto_nhds_unique (hv t ht) (hR.congr fun j =>
    (dampedMild_eq_from_smooth S U B hGen ((P j).smooth 1) t ht).symm)

/-- If `S.IsBound 1 0` and `F` is integrable on `Ioo 0 T`, then `S.mild 0 F` is continuous on `Icc
0 T`. -/
theorem continuousOn_mild_cutoff_forcing (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    {F : ℝ → X} {T : ℝ} (hF : IntegrableOn F (Ioo 0 T)) :
    ContinuousOn (S.mild 0 F) (Icc 0 T) := by
  let S₀ (r : ℝ) := (S (max r 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × X => S₀ p.1 p.2 := by
    refine S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) ?_
    exact fun p => ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (r) : ‖S₀ r‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max r 0) (le_max_right r 0)
  have hF' : IntegrableOn F (Icc 0 T) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  refine (Duhamel.TimeDependent.continuousOn_duhamelForcing S₀ hSc hS₀ hF').congr ?_
  intro t ht
  simp only [C0Semigroup.mild, map_zero, zero_add]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  change S (t - r) (F r) = S (max (t - r) 0) (F r)
  rw [max_eq_left (sub_nonneg.mpr hr.2)]

/-- Equivalence of the Volterra equation with bounded feedback and the
source equation of the perturbed semigroup. -/
theorem eqOn_volterra_mild_damped (S U : C0Semigroup ℂ X)
    (hS : S.IsBound 1 0) (hU : U.IsBound 1 0) (C : X →L[ℂ] X)
    (hGen : U.generator = C0Semigroup.addBounded S.generator (-C))
    {F u : ℝ → X} {T : ℝ} (hT : 0 < T) (hF : IntegrableOn F (Ioo 0 T))
    (hu : ContinuousOn u (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (F r - C (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - C (u r))) :
    EqOn u (U.mild 0 F) (Icc 0 T) := by
  let v := U.mild 0 F
  have hv := continuousOn_mild_cutoff_forcing U hU hF
  refine eqOn_gaussianVolterra S hS C hu hv hEq ?_
  intro t ht
  let G (r : ℝ) := F r - C (v r)
  have hvI : IntegrableOn v (Ioo 0 T) := hv.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI : IntegrableOn G (Ioo 0 T) := hF.sub (C.integrable_comp hvI)
  refine ⟨integrable_cutoffDuhamel S hS ht.1 (hI.mono_set (Ioo_subset_Ioo_right ht.2)), ?_⟩
  have he := dampedMild_eq_with_feedback S U hS hU (-C) hGen hT hF t ht
  simp only [C0Semigroup.mild, map_zero, zero_add, ContinuousLinearMap.neg_apply,
    ← sub_eq_add_neg] at he
  simpa only [v, C0Semigroup.mild, map_zero, zero_add] using he

end KineticTheory.Boltzmann.AMSY

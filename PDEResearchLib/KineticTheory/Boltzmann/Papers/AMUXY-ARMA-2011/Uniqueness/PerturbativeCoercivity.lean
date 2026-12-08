import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveClasses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.FrozenParticleDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.FrozenUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.MaxwellianCoercivity

/-! # Physical coercivity of small perturbations -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "qM" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

/-- The small perturbation condition supplies the strong raw coercivity
inequality on the compact velocity tests used by the comparison. -/
theorem exists_rawCoercivity_of_perturbative {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) :
    ∃ ε > 0, ∀ {F P : ℝ → Phase → ℝ},
      Measurable (fun y : ℝ × Phase => P y.1 y.2) →
      (∀ t z, F t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * P t z) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        eLpNorm (fun v => P t (x, v)) 2 volume ≤ ENNReal.ofReal ε) →
      HasRawCoercivityOnCompactTests K γ s T F (fun ψ => (nonIsotropicEnergy K ψ).toReal) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨ε, C, hε, hC, hBase⟩ := exists_small_gaussian_perturbation_coercivity hK hβ
  let c := frozenMaxwellianScale
  let ρ : ℝ := 1 / 4
  have hρ : 0 < ρ - 0 * T := by norm_num [ρ]
  have hphys (p : ℝ) (t : ℝ) (v : V) :
      muKappa ρ 0 t v * (c * (qM v + p)) =
        stdMaxwellian 3 v + Real.sqrt (stdMaxwellian 3 v) * p := by
    have hqm : qM v = Real.sqrt (stdMaxwellian 3 v) := by
      rw [stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
    rw [← mul_assoc, mul_comm (muKappa _ _ _ _) c, show c * muKappa ρ 0 t v =
      Real.sqrt (stdMaxwellian 3 v) from (sqrt_maxwellian_eq_scaled_frozenGauge t v).symm,
      hqm, mul_add, ← pow_two, Real.sq_sqrt (stdMaxwellian_pos v).le]
  refine ⟨ε / 2, half_pos hε, fun {F P} hP hF hSmall => ⟨1 / 4, C, by norm_num, hC, ?_⟩⟩
  filter_upwards [hSmall, ae_restrict_mem measurableSet_Ioo] with t ht hti
  intro ψ hψ q hq A hA hFin hI
  let M := (weightedVelocityEnergy (max (γ + 2 * s) 0) ψ).toReal
  let D := (nonIsotropicEnergy K ψ).toReal
  obtain ⟨L, hL⟩ := exists_rawCompactDiagonal (ρ := ρ) (κ := 0) hK hγ le_rfl hT hρ
    (Ioo_subset_Icc_self hti) ψ hψ
  have hQ : ∀ᵐ x : V, (1 / 4 : ℝ) * D - C * M ≤ -q x := by
    filter_upwards [ht, hq] with x hx hxq
    let p (v : V) := P t (x, v)
    have hp : Measurable p :=
      hP.comp (show Measurable (fun v : V => (t, x, v)) by fun_prop)
    have hM : MemLp p 2 volume := ⟨hp.aestronglyMeasurable, hx.trans_lt ENNReal.ofReal_lt_top⟩
    let u := hM.toLp p
    let uM := (qM).toLp 2 volume
    let i := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
    have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hi u)
    choose f hf using hv
    have hlim' := hlim.congr fun n => (hf n).symm
    have hu : ‖u‖ ≤ ε / 2 := by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
        (ENNReal.toReal_ofReal (half_pos hε).le)
    have hevent := hlim'.norm.eventually_lt_const (hu.trans_lt (by linarith : ε / 2 < ε))
    have hlimL := (L.continuous.tendsto (c • (uM + u))).comp
      ((hlim'.const_add uM).const_smul c)
    have hQ' : (1 / 4 : ℝ) * D - C * M ≤ -L (c • (uM + u)) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimL.neg
      filter_upwards [hevent] with n hn
      have he : i (c • (qM + f n)) = c • (uM + i (f n)) := by rw [map_smul, map_add]; rfl
      change _ ≤ -L (c • (uM + i (f n)))
      rw [← he]
      have hNorm : (eLpNorm (f n) 2 (volume : Measure V)).toReal ≤ ε := by
        rw [← eLpNorm_congr_ae ((f n).coeFn_toLp 2 volume), ← Lp.enorm_def, toReal_enorm]
        exact hn.le
      have hb := hBase (f n) ψ hNorm
      have hRaw (v : V) : muKappa ρ 0 t v * (c • (qM + f n)) v =
          stdMaxwellian 3 v + Real.sqrt (stdMaxwellian 3 v) * f n v := hphys (f n v) t v
      change _ ≤ -L ((c • (qM + f n)).toLp 2 volume)
      rw [rawCompactDiagonal_eq_schwartz hK (by norm_num [ρ]) hL, funext hRaw]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
          (velocityEnergy_mono (le_max_left _ _) ψ)) hC) _).trans hb
    have hGaugeRep : (c • (uM + u) : L²) =ᵐ[volume] fun v => c * (qM v + p v) :=
      (Lp.coeFn_smul _ _).trans (((Lp.coeFn_add _ _).trans
        (((qM).coeFn_toLp 2 volume).add hM.coeFn_toLp)).const_smul c)
    have hm : Measurable (fun v => c * (qM v + p v)) :=
      measurable_const.mul ((qM).continuous.measurable.add hp)
    have hq' := hL hm hGaugeRep
    simp only [hphys, p] at hq'
    simp only [hF] at hxq
    exact (congrArg Neg.neg (tendsto_nhds_unique hq' hxq)) ▸ hQ'
  haveI : IsFiniteMeasure ((volume : Measure V).restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hFin⟩
  have hInt := integral_mono_ae (integrable_const ((1 / 4 : ℝ) * D - C * M))
    hI.neg (ae_restrict_of_ae hQ)
  simpa only [setIntegral_const, Measure.real, smul_eq_mul, mul_comm ((volume A).toReal),
    Pi.neg_apply, integral_neg, D, M] using hInt

/-- Theorem 4.3 for the printed polynomial perturbation weight. -/
theorem exists_eq_of_perturbative {K : CollisionKernel 3} {s γ T w : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hT : 0 < T) (hw : 3 / 2 + max (max (γ + 2 * s) 0) (|γ| / 2) < w) :
    ∃ ε > 0, ∀ {F₀ : Phase → ℝ} {F G f g : ℝ → Phase → ℝ},
      IsWeakSolutionF K T F₀ F → IsWeakSolutionF K T F₀ G → Etilde T s F → Etilde T s G →
      (∀ t z, F t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * f t z) →
      (∀ t z, G t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g t z) →
      (∃ N : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        WeightedVelocitySobolevBound s w (fun v => f t (x, v)) N ∧
          WeightedVelocitySobolevBound s w (fun v => g t (x, v)) N) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        eLpNorm (fun v => f t (x, v)) 2 volume ≤ ENNReal.ofReal ε) →
      ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t := by
  by_cases hβ : 2 ≤ γ + 2 * s
  · have hw' : 3 / 2 + (γ + 2 * s) < w := by
      linarith [(le_max_left (γ + 2 * s) 0).trans (le_max_left _ (|γ| / 2))]
    obtain ⟨ε, hε, h⟩ := exists_eq_of_hard_perturbative hK hγ hβ hT hw'
    exact ⟨ε, hε, fun hf hg hF hG => h hf hg hF.2.1 hG.2.1⟩
  · obtain ⟨ε, hε, h⟩ := exists_rawCoercivity_of_perturbative hK hγ hT.le
    refine ⟨ε, hε, ?_⟩
    intro F₀ F G f g hf hg hF hG hF' hG' hB hS
    have hm : Measurable (fun y : ℝ × Phase => f y.1 y.2) := by
      have he : (fun y : ℝ × Phase => f y.1 y.2) = fun y =>
          (F y.1 y.2 - stdMaxwellian 3 y.2.2) / Real.sqrt (stdMaxwellian 3 y.2.2) := by
        funext y
        rw [hF', add_sub_cancel_left, mul_div_cancel_left₀ _
          (Real.sqrt_pos.2 (stdMaxwellian_pos _)).ne']
      rw [he]
      have hm' : Measurable (fun y : ℝ × Phase => stdMaxwellian 3 y.2.2) :=
        continuous_maxwellian.measurable.comp (measurable_snd.comp measurable_snd)
      exact (hf.2.1.sub hm').div (Real.continuous_sqrt.measurable.comp hm')
    exact hF.eq_of_strongCoercivity hK hγ (lt_of_not_ge hβ) hT hf hg hG (h hm hF' hS)

end KineticTheory.Boltzmann.AMUXY.ARMA

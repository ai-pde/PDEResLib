import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianFourierLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianTest

/-! # Combining the Gaussian regularity of the spatial derivatives -/

open MeasureTheory Set PDEResLib
open scoped NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assume `∀ (a : SpatialDerivative) (n : Modes), (phaseFourierCoeff s (derivativeWeight m₀ k a)
n (z a)).toDistribution = (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (f.component
a)).toDistribution`. Then `z` belongs to `weightedJetSubmodule s m₀ k`. -/
private theorem phaseComponents_mem_weightedSubmodule {s k : ℝ} {m₀ : ℝ≥0}
    (z : PhaseJet s m₀ k) (f : WeightedJet 0 m₀ k)
    (he : ∀ (a : SpatialDerivative) (n : Modes),
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (z a)).toDistribution =
        (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (f.component a)).toDistribution) :
    z ∈ weightedJetSubmodule s m₀ k := by
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro n
  apply sub_eq_zero.mpr
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff s _ n (z a))) =
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
      (phaseFourierCoeff s _ n (z none))
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  rw [he a n, he none n]
  exact f.toDistribution_phaseFourierCoeff_component a n

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted Sobolev components of the Gaussian field assemble in the
closed spatial derivative graph. Their energy is the sum over the components. -/
theorem exists_gaussianSobolevTrajectory_of_phaseProfiles
    {s k : ℝ} {m₀ : ℝ≥0} {μ : Measure ℝ} {u : ℝ → GaussianSpatialSpace}
    (v : ∀ a : SpatialDerivative, Lp (PhaseL2 s (derivativeWeight m₀ k a)) 2 μ)
    (hV : ∀ a : SpatialDerivative, ∀ᵐ t ∂μ, ∀ n : Modes,
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (v a t)).toDistribution =
        (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n
          ((gaussianSpatialEmbedding m₀ k (u t)).component a)).toDistribution) :
    ∃ z : ℝ → WeightedJet s m₀ k, MemLp z 2 μ ∧
      (∀ᵐ t ∂μ, ∀ a : SpatialDerivative, (z t).component a = v a t) ∧
      (∫ t, ‖z t‖ ^ 2 ∂μ) = ∑ a : SpatialDerivative, ‖v a‖ ^ 2 := by
  classical
  let q (t : ℝ) : PhaseJet s m₀ k := WithLp.toLp 2 (fun a => v a t)
  have hq (t : ℝ) : ‖q t‖ ^ 2 = ∑ a : SpatialDerivative, ‖v a t‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ (q t)
  let single (a : SpatialDerivative) (x : PhaseL2 s (derivativeWeight m₀ k a)) :
      PhaseJet s m₀ k := PiLp.single 2 a x
  have hsingle (a : SpatialDerivative) : Continuous (single a) := by
    apply (PiLp.continuous_toLp 2 (fun b : SpatialDerivative =>
      PhaseL2 s (derivativeWeight m₀ k b))).comp
    apply continuous_pi
    intro b
    by_cases h : b = a
    · subst b
      refine continuous_id.congr ?_
      intro x
      change x = (Pi.single a x : ∀ b : SpatialDerivative,
        PhaseL2 s (derivativeWeight m₀ k b)) a
      simp
    · simpa only [Pi.single_eq_of_ne h] using
        (continuous_const : Continuous (fun _ : PhaseL2 s (derivativeWeight m₀ k a) =>
          (0 : PhaseL2 s (derivativeWeight m₀ k b))))
  have heq (t : ℝ) : q t = ∑ a : SpatialDerivative, single a (v a t) := by
    apply PiLp.ext
    intro a
    change v a t = (∑ b : SpatialDerivative, single b (v b t)) a
    let P := PiLp.proj 2 (𝕜 := ℂ) (fun b : SpatialDerivative =>
      PhaseL2 s (derivativeWeight m₀ k b)) a
    change v a t = P (∑ b : SpatialDerivative, single b (v b t))
    rw [map_sum, Finset.sum_eq_single a]
    · change v a t = (single a (v a t)) a
      simp [single]
    · intro b _ hb
      change (single b (v b t)) a = 0
      simp [single, PiLp.single_eq_of_ne 2 hb.symm]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hqm : AEStronglyMeasurable q μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ (fun a _ =>
      (hsingle a).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (v a)))).congr
      (ae_of_all _ fun t => (heq t).symm)
  have hIntegrable (a : SpatialDerivative) : Integrable (fun t => ‖v a t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v a))).mp (Lp.memLp (v a))
  have hqr : Integrable (fun t => ‖q t‖ ^ 2) μ :=
    (integrable_finset_sum Finset.univ fun a _ => hIntegrable a).congr
      (ae_of_all _ fun t => (hq t).symm)
  let J := weightedJetSubmodule s m₀ k
  have hMem : ∀ᵐ t ∂μ, q t ∈ J :=
    (ae_all_iff.mpr hV).mono fun t ht =>
      phaseComponents_mem_weightedSubmodule (q t) (gaussianSpatialEmbedding m₀ k (u t)) ht
  let z (t : ℝ) : WeightedJet s m₀ k := if h : q t ∈ J then ⟨q t, h⟩ else 0
  have he : (fun t => (z t).val) =ᵐ[μ] q :=
    hMem.mono fun t ht => by
      change (z t).val = q t
      rw [show z t = ⟨q t, ht⟩ from dif_pos ht]
  have hzm : AEStronglyMeasurable z μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 (hqm.congr he.symm)
  have hn : (fun t => ‖z t‖ ^ 2) =ᵐ[μ] (fun t => ‖q t‖ ^ 2) :=
    he.mono fun t ht => congrArg (fun x : PhaseJet s m₀ k => ‖x‖ ^ 2) ht
  refine ⟨z, (memLp_two_iff_integrable_sq_norm hzm).mpr (hqr.congr hn.symm),
    he.mono (fun t ht a => congrArg (fun x : PhaseJet s m₀ k => x a) ht), ?_⟩
  rw [integral_congr_ae hn]
  simp_rw [hq]
  rw [integral_finset_sum Finset.univ (fun a _ => hIntegrable a)]
  exact Finset.sum_congr rfl fun a _ => (L2NormSq.norm_sq_eq_integral (v a)).symm

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian Duhamel summand has time-weighted Sobolev dissipation
with every fixed polynomial velocity weight, uniformly in the horizon. -/
theorem exists_gaussianSpatial_weighted_dissipation
    {K : CollisionKernel 3} {s γ a c lam : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ (GaussianVelocitySpace 3))
    (hGen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)
    (hlam : 0 ≤ lam) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {T : ℝ} (hT : 0 < T) (u F : ℝ → GaussianSpatialSpace),
      let μ := volume.restrict (Ioo 0 T)
      let U (t : ℝ) := Real.exp (lam * t) • u t
      let Y (t : ℝ) := Real.exp (lam * t) • F t
      IntegrableOn F (Ioo 0 T) → MemLp U 2 μ → MemLp Y 2 μ →
      (∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (F r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (F r)) →
      ∃ z : ℝ → WeightedJet s m₀ k, MemLp z 2 μ ∧
        (∀ᵐ t ∂μ, ∀ a n,
          (phaseFourierCoeff s (derivativeWeight m₀ k a) n ((z t).component a)).toDistribution =
            (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n
              ((gaussianSpatialEmbedding m₀ k (U t)).component a)).toDistribution) ∧
        (∫ t, ‖z t‖ ^ 2 ∂μ) ≤ C * ((∫ t, ‖U t‖ ^ 2 ∂μ) + ∫ t, ‖Y t‖ ^ 2 ∂μ) := by
  classical
  let G := GaussianVelocitySpace 3
  let J := GaussianSpatialSpace
  let H := GaussianPhaseSpace 3
  choose A hA hLift using fun a : SpatialDerivative =>
    exists_gaussianWeightedPhase_of_modeFormGraph hK hs₀ hs hγ hγ₁ ha haπ hc hkm hkin hang
      (derivativeWeight m₀ k a)
  let C := (2 + lam) * ∑ a : SpatialDerivative, A a
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hA a)
  refine ⟨C, hC, fun {T} hT u F => ?_⟩
  intro μ U Y hF hU hY hEq
  have hp : 0 ≤ γ + 2 * s := by positivity
  let P (a : SpatialDerivative) : J →L[ℂ] H := GaussianSpatialSpace.component a
  have hMemU (a : SpatialDerivative) : MemLp (fun t => P a (U t)) 2 μ :=
    (P a).comp_memLp' hU
  have hMemY (a : SpatialDerivative) : MemLp (fun t => P a (Y t)) 2 μ :=
    (P a).comp_memLp' hY
  have hCompat (a : SpatialDerivative) (n : Modes) :
      ∀ᵐ t ∂μ, torusModeCoeff G n (P a (u t)) =
        (S n).mild 0 (fun r => torusModeCoeff G n (P a (F r))) t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hti : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    exact (congrArg ((torusModeCoeff G n).comp (P a)) (hEq t hti).2).trans
      (gaussianSpatialComponentMode_duhamel S hS a n F ht.1.le (hEq t hti).1)
  have hPU (a : SpatialDerivative) (t : ℝ) : P a (U t) = Real.exp (lam * t) • P a (u t) :=
    ((P a).restrictScalars ℝ).map_smul _ _
  have hPY (a : SpatialDerivative) (t : ℝ) : P a (Y t) = Real.exp (lam * t) • P a (F t) :=
    ((P a).restrictScalars ℝ).map_smul _ _
  have hMode (a : SpatialDerivative) :=
    exists_weighted_gaussianSpatial_collisionDifference hK hs₀ hs hp ha haπ hc hkin hang
      S hGen hS hT hlam ((P a).integrable_comp hF) (hCompat a)
      ((hMemY a).ae_eq (ae_of_all _ (hPY a))) ((hMemU a).ae_eq (ae_of_all _ (hPU a)))
  choose d hd using hMode
  have hV (a : SpatialDerivative) := hLift a (d a) (hMemU a) (hd a).2.1.summable
    ((hd a).1.mono fun t ht n =>
      (congrArg (torusModeCoeff G n) (hPU a t)).symm ▸ ht n)
  choose v hv using hV
  have hV' (a : SpatialDerivative) : ∀ᵐ t ∂μ, ∀ n : Modes,
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (v a t)).toDistribution =
        (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n
          ((gaussianSpatialEmbedding m₀ k (U t)).component a)).toDistribution :=
    (hv a).1.mono fun t ht n =>
      (ht n).trans (congrArg (fun g : PhaseL2 0 (derivativeWeight m₀ k a) =>
        (phaseFourierCoeff 0 _ n g).toDistribution)
        (gaussianSpatialEmbedding_component m₀ k (U t) a)).symm
  obtain ⟨z, hz, hZv, hZn⟩ := exists_gaussianSobolevTrajectory_of_phaseProfiles v hV'
  refine ⟨z, hz, ?_, ?_⟩
  · filter_upwards [hZv, ae_all_iff.2 hV'] with t ht he a n
    exact (congrArg (fun g : PhaseL2 s (derivativeWeight m₀ k a) =>
      (phaseFourierCoeff s _ n g).toDistribution) (ht a)).trans (he a n)
  · let I := ∫ t, ‖U t‖ ^ 2 ∂μ
    let L := ∫ t, ‖Y t‖ ^ 2 ∂μ
    have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
    have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
    have hNorm (z : J) (a : SpatialDerivative) : ‖P a z‖ ≤ ‖z‖ :=
      PiLp.norm_apply_le z.val a
    have hComp (z : ℝ → J) (hz : MemLp z 2 μ) (a : SpatialDerivative) :
        (∫ t, ‖P a (z t)‖ ^ 2 ∂μ) ≤ ∫ t, ‖z t‖ ^ 2 ∂μ := by
      have ha := (P a).comp_memLp' hz
      exact integral_mono
        ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha)
        ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz)
        (fun t => pow_le_pow_left₀ (norm_nonneg _) (hNorm (z t) a) 2)
    have hB (a : SpatialDerivative) : ‖v a‖ ^ 2 ≤ (2 + lam) * A a * (I + L) := by
      have hd' := (hd a).2.2
      simp_rw [← hPU a, ← hPY a] at hd'
      have hsource : (∑' n, ‖d a n‖ ^ 2) ≤ L / 2 + (lam + 1 / 2) * I :=
        hd'.trans (add_le_add (div_le_div_of_nonneg_right (hComp Y hY a) (by norm_num))
          (mul_le_mul_of_nonneg_left (hComp U hU a) (by positivity)))
      refine (hv a).2.trans ?_
      have h0 := mul_le_mul_of_nonneg_left (add_le_add (hComp U hU a) hsource) (hA a)
      refine h0.trans ?_
      nlinarith only [mul_nonneg (hA a) hI, mul_nonneg (hA a) hL,
        mul_nonneg hlam (mul_nonneg (hA a) hL)]
    rw [hZn]
    refine (Finset.sum_le_sum fun a _ => hB a).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]


set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Fourier coefficient identification from the Gaussian construction
gives the same velocity distributions almost everywhere in space and time. -/
theorem ae_gaussianSpatial_sobolev_eq_distribution
    {s k : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) {ν : Measure ℝ}
    (u : ℝ → GaussianSpatialSpace) (z : ℝ → WeightedJet s m₀ k)
    (h : ∀ᵐ t ∂ν, ∀ a n,
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n ((z t).component a)).toDistribution =
        (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n
          ((gaussianSpatialEmbedding m₀ k (u t)).component a)).toDistribution) :
    ∀ᵐ t ∂ν, ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        ((gaussianSpatialEmbedding m₀ k (u t)).component a x).toDistribution := by
  filter_upwards [h] with t ht a
  let J := WeightedJet.inclusion (m₀ := m₀) (k := k) hs le_rfl
  have he : (J (z t)).component a = (gaussianSpatialEmbedding m₀ k (u t)).component a := by
    apply phaseFourierCoeff_injective 0 (derivativeWeight m₀ k a)
    funext n
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact (WeightedJet.toDistribution_coeff_inclusion hs le_rfl (z t) a n).trans (ht a n)
  rw [← he]
  exact (WeightedJet.toDistribution_component_inclusion hs le_rfl (z t) a).mono fun _ h =>
    h.symm

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianEmbedding
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication
import PDEResearchLib.Toolkit.MeasureTheory.WeightedLpIntersection

/-! # Lifting the Gaussian collision regularity to polynomial weights -/

open MeasureTheory PDEResLib TemperedDistribution
open scoped ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "L" => GaussianVelocitySpace 3

/-- The square root of the Maxwellian multiplied by the velocity weight of order `k`, as a complex
Schwartz test. -/
private def weightedSqrtMaxwellianSchwartz (k : ℝ) : 𝓢(V, ℂ) :=
  (weightedSchwartzCLM k (stdMaxwellianPowerRealSchwartz 3 (1 / 2) one_half_pos)).postcompCLM
    Complex.ofRealCLM

/-- `weightedSqrtMaxwellianSchwartz k v` equals `bracketWeight k v * (Real.sqrt (stdMaxwellian 3
v) : ℂ)`. -/
private theorem weightedSqrtMaxwellianSchwartz_apply (k : ℝ) (v : V) :
    weightedSqrtMaxwellianSchwartz k v =
      bracketWeight k v * (Real.sqrt (stdMaxwellian 3 v) : ℂ) := by
  simp only [weightedSqrtMaxwellianSchwartz, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    weightedSchwartzCLM_apply, congrFun (coe_sqrtMaxwellianSchwartz (d := 3)) v,
    bracketWeight_eq, Complex.ofReal_mul]

/-- `(gaussianEmbedding 3 k u).toDistribution` equals `smulLeftCLM ℂ (fun v => (Real.sqrt
(stdMaxwellian 3 v) : ℂ)) (u : 𝓢'(V, ℂ))`. -/
private theorem toDistribution_gaussianEmbedding (k : ℝ) (u : L) :
    (gaussianEmbedding 3 k u).toDistribution =
      smulLeftCLM ℂ (fun v => (Real.sqrt (stdMaxwellian 3 v) : ℂ)) (u : 𝓢'(V, ℂ)) := by
  let G := (stdMaxwellianPowerRealSchwartz 3 (1 / 2) one_half_pos).postcompCLM Complex.ofRealCLM
  have hG : (G : V → ℂ) = fun v => (Real.sqrt (stdMaxwellian 3 v) : ℂ) := by
    funext v
    simpa only [G, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
      using congrArg Complex.ofReal (congrFun (coe_sqrtMaxwellianSchwartz (d := 3)) v)
  rw [← hG]
  ext φ
  rw [toDistribution_apply_eq_integral_velocityRepresentative, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [ae_velocityRepresentative_gaussianEmbedding k u] with v hv
  rw [hv, SchwartzMap.smulLeftCLM_apply_apply G.hasTemperateGrowth, smul_eq_mul, ← mul_assoc]
  change φ v * (Real.sqrt (stdMaxwellian 3 v) : ℂ) * u v = G v * φ v * u v
  rw [mul_comm (φ v), congrFun hG v]

/-- `smulLeftCLM ℂ (bracketWeight k) (gaussianEmbedding 3 k u).toDistribution` equals `smulLeftCLM
ℂ (weightedSqrtMaxwellianSchwartz k : V → ℂ) (u : 𝓢'(V, ℂ))`. -/
private theorem smulLeftCLM_bracketWeight_gaussianEmbedding (k : ℝ) (u : L) :
    smulLeftCLM ℂ (bracketWeight k) (gaussianEmbedding 3 k u).toDistribution =
      smulLeftCLM ℂ (weightedSqrtMaxwellianSchwartz k : V → ℂ) (u : 𝓢'(V, ℂ)) := by
  rw [toDistribution_gaussianEmbedding]
  let G := (stdMaxwellianPowerRealSchwartz 3 (1 / 2) one_half_pos).postcompCLM Complex.ofRealCLM
  have hG : (G : V → ℂ) = fun v => (Real.sqrt (stdMaxwellian 3 v) : ℂ) := by
    funext v
    simpa only [G, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
      using congrArg Complex.ofReal (congrFun (coe_sqrtMaxwellianSchwartz (d := 3)) v)
  rw [← hG, smulLeftCLM_smulLeftCLM_apply G.hasTemperateGrowth (hasTemperateGrowth_bracketWeight _)]
  have hW : (G : V → ℂ) * bracketWeight k = (weightedSqrtMaxwellianSchwartz k : V → ℂ) := by
    funext v
    rw [Pi.mul_apply, congrFun hG v, weightedSqrtMaxwellianSchwartz_apply, mul_comm]
  rw [hW]

/-- The Gaussian fractional regularity is sufficient for every polynomial
weighted Sobolev space of the physical summand. -/
theorem memWeightedSobolev_gaussianEmbedding {s k : ℝ} (u : L)
    (hu : MemSobolev s 2 (u : 𝓢'(V, ℂ))) :
    MemWeightedSobolev s k 2 (gaussianEmbedding 3 k u).toDistribution := by
  rw [memWeightedSobolev_iff, smulLeftCLM_bracketWeight_gaussianEmbedding]
  exact BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz _ hu

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The physical Gaussian summand inherits quantitative Sobolev bounds at every
polynomial velocity weight from the unweighted Gaussian velocity Sobolev norm. -/
theorem exists_weightedSobolev_gaussianEmbedding_norm_le (s k : ℝ) :
    ∃ A ≥ (0 : ℝ), ∀ (u : L) (hu : MemSobolev s 2 (u : 𝓢'(V, ℂ))),
      ‖(WeightedBesselPotentialSpace.ofMemWeightedSobolev (memWeightedSobolev_gaussianEmbedding
        (k := k) u hu) : WeightedBesselPotentialSpace V ℂ s k 2)‖ ≤
        A * ‖(BesselPotentialSpace.ofMemSobolev hu : BesselPotentialSpace V ℂ s 2)‖ := by
  let φ := weightedSqrtMaxwellianSchwartz k
  refine ⟨2 ^ (|s| / 2) * ∫ ζ : V, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 (φ : V → ℂ) ζ‖,
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity), fun u hu => ?_⟩
  let v := WeightedBesselPotentialSpace.ofMemWeightedSobolev
    (memWeightedSobolev_gaussianEmbedding (k := k) u hu)
  let w := BesselPotentialSpace.ofMemSobolev
    (BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz φ hu)
  change ‖v‖ ≤ _
  have he : v.toBessel = w := by
    apply BesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_toBessel,
      show v.toDistribution = _ from rfl, BesselPotentialSpace.toDistribution_ofMemSobolev]
    exact smulLeftCLM_bracketWeight_gaussianEmbedding k u
  have hn : ‖v.toBessel‖ = ‖v‖ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s k 2).norm_map v
  exact (hn.symm.trans (congrArg norm he)).le.trans
    (BesselPotentialSpace.norm_ofMemSobolev_smulLeftCLM_schwartz_le φ hu)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized collision graph maps continuously to each polynomial
Sobolev velocity space of the physical Gaussian perturbation. -/
theorem exists_formGraph_weightedSobolevMap
    {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Set.Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (k : ℝ) :
    ∃ A : (coreCollisionDifferenceOp K).graph →L[ℂ]
        WeightedBesselPotentialSpace V ℂ s k 2,
      ∀ z, (A z).toDistribution = (gaussianEmbedding 3 k z.val.1).toDistribution := by
  let D := coreCollisionDifferenceOp K
  obtain ⟨C, hC, hNorm⟩ :=
    exists_gaussianSobolev_norm_sq_le_form_norm hK hs₀ hs hγ hγ₁ ha haπ hc hkm hkin hang
  obtain ⟨B, hB, hWeighted⟩ := exists_weightedSobolev_gaussianEmbedding_norm_le s k
  let q (z : D.graph) : D.domain := ⟨z.val.1, LinearPMap.mem_domain_of_mem_graph z.property⟩
  let F (z : D.graph) : WeightedBesselPotentialSpace V ℂ s k 2 :=
    WeightedBesselPotentialSpace.ofMemWeightedSobolev
      (memWeightedSobolev_gaussianEmbedding z.val.1 (hNorm (q z)).choose)
  have hF (z : D.graph) :
      (F z).toDistribution = (gaussianEmbedding 3 k z.val.1).toDistribution := rfl
  let L₀ : D.graph →ₗ[ℂ] WeightedBesselPotentialSpace V ℂ s k 2 :=
    { toFun := F
      map_add' := fun z u => WeightedBesselPotentialSpace.toDistribution_injective (by
        rw [hF, WeightedBesselPotentialSpace.toDistribution_add, hF, hF]
        change (gaussianEmbedding 3 k (z.val.1 + u.val.1)).toDistribution = _
        rw [map_add, WeightedBesselPotentialSpace.toDistribution_add])
      map_smul' := fun a u => WeightedBesselPotentialSpace.toDistribution_injective (by
        rw [hF, WeightedBesselPotentialSpace.toDistribution_smul, hF]
        change (gaussianEmbedding 3 k (a • u.val.1)).toDistribution = _
        rw [map_smul, WeightedBesselPotentialSpace.toDistribution_smul]
        rfl) }
  refine ⟨L₀.mkContinuous (B * Real.sqrt (2 * C)) ?_, hF⟩
  intro z
  have he : D (q z) = z.val.2 := by
    obtain ⟨v, hv, hD⟩ := (LinearPMap.mem_graph_iff D).1 z.property
    exact (congrArg D (Subtype.ext hv.symm)).trans hD
  have hC' := (hNorm (q z)).choose_spec.trans_eq
    (congrArg (fun u => C * (‖u‖ ^ 2 + ‖z.val.1‖ ^ 2)) he)
  have hside : ‖z.val.2‖ ^ 2 + ‖z.val.1‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    change _ ≤ 2 * max ‖z.val.1‖ ‖z.val.2‖ ^ 2
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
  have hZ := hC'.trans (mul_le_mul_of_nonneg_left hside hC.le)
  have hroot : ‖(BesselPotentialSpace.ofMemSobolev (hNorm (q z)).choose :
      BesselPotentialSpace V ℂ s 2)‖ ≤ Real.sqrt (2 * C) * ‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hZ.trans_eq (by ring)
  change ‖F z‖ ≤ _
  exact ((hWeighted z.val.1 (hNorm (q z)).choose).trans
    (mul_le_mul_of_nonneg_left hroot hB)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Square-integrable trajectories in the closed Gaussian collision graph lift
to physical polynomial Sobolev trajectories with the same distributions. -/
theorem exists_memLp_weightedSobolev_of_formGraph
    {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Set.Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (k : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} {u : ℝ → L} {g : ℝ → Lp ℂ 2 K.collisionMeasure},
      MemLp u 2 μ → MemLp g 2 μ → (∀ᵐ t ∂μ, (u t, g t) ∈ (coreCollisionDifferenceOp K).graph) →
      ∃ v : ℝ → WeightedBesselPotentialSpace V ℂ s k 2, MemLp v 2 μ ∧
        (∀ᵐ t ∂μ, (v t).toDistribution = (gaussianEmbedding 3 k (u t)).toDistribution) ∧
        (∫ t, ‖v t‖ ^ 2 ∂μ) ≤ C * ((∫ t, ‖u t‖ ^ 2 ∂μ) + ∫ t, ‖g t‖ ^ 2 ∂μ) := by
  classical
  obtain ⟨A, hA⟩ :=
    exists_formGraph_weightedSobolevMap hK hs₀ hs hγ hγ₁ ha haπ hc hkm hkin hang k
  refine ⟨‖A‖ ^ 2, sq_nonneg _, fun {μ u g} hu hg hGraph => ?_⟩
  let D := coreCollisionDifferenceOp K
  let z (t : ℝ) : D.graph := if h : (u t, g t) ∈ D.graph then ⟨(u t, g t), h⟩ else 0
  have hzEq : (fun t => (z t : L × Lp ℂ 2 K.collisionMeasure)) =ᵐ[μ] fun t => (u t, g t) :=
    hGraph.mono fun t ht => by
      change (z t).val = (u t, g t)
      rw [show z t = ⟨(u t, g t), ht⟩ from dif_pos ht]
  have hzm : AEStronglyMeasurable z μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
      ((hu.1.prodMk hg.1).congr hzEq.symm)
  let v (t : ℝ) := A (z t)
  have hvm : AEStronglyMeasurable v μ := A.continuous.comp_aestronglyMeasurable hzm
  have huI := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have hgI := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  have hI : Integrable (fun t => ‖A‖ ^ 2 * (‖u t‖ ^ 2 + ‖g t‖ ^ 2)) μ :=
    (huI.add hgI).const_mul _
  have hLe : ∀ᵐ t ∂μ, ‖v t‖ ^ 2 ≤ ‖A‖ ^ 2 * (‖u t‖ ^ 2 + ‖g t‖ ^ 2) := by
    filter_upwards [hzEq] with t ht
    have hx := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (z t)) 2
    rw [mul_pow] at hx
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    change max ‖(z t).val.1‖ ‖(z t).val.2‖ ^ 2 ≤ _
    rw [show (z t).val = (u t, g t) from ht]
    rcases le_total ‖u t‖ ‖g t‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hvI : Integrable (fun t => ‖v t‖ ^ 2) μ :=
    hI.mono' (hvm.norm.pow 2) (hLe.mono fun t ht => by simpa [Real.norm_eq_abs] using ht)
  refine ⟨v, (memLp_two_iff_integrable_sq_norm hvm).2 hvI, ?_, ?_⟩
  · exact hzEq.mono fun t ht => (hA (z t)).trans
      (congrArg (fun r => (gaussianEmbedding 3 k r).toDistribution) (congrArg Prod.fst ht))
  · refine (integral_mono_ae hvI hI hLe).trans_eq ?_
    rw [integral_const_mul, integral_add huI hgI]

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GraphSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GraphTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedEquation

/-! # Spatial integration of the weighted collision source -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "W" => PlainCollisionGraph
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "L²" => Lp ℝ 2 (volume : Measure V)

private theorem integral_decay_mul_graphNorm_le {K : CollisionKernel 3} {r : V → ℝ}
    (hr : MemLp r 2 volume) (h : W K) :
    (∫ x : V, r x * ‖(plainGraphSections K h) x‖) ≤ ‖hr.toLp r‖ * ‖h‖ := by
  let g := plainGraphSections K h
  let hg := (Lp.memLp g).norm
  have he : (∫ x : V, r x * ‖g x‖) = ⟪hr.toLp r, hg.toLp (fun x => ‖g x‖)⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  rw [he]
  have hnorm : ‖hg.toLp (fun x => ‖g x‖)‖ = ‖h‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    exact (plainGraphSections K).norm_map h
  exact (real_inner_le_norm _ _).trans_eq (congrArg (‖hr.toLp r‖ * ·) hnorm)

private def integral_sectionPairing {Y G E U : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [AddCommGroup G] [Module ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (j : G →ₗ[ℝ] Lp E 2 ν) (R : Y → E →ₗ[ℝ] U) (B : Y → U →L[ℝ] ℝ)
    (hi : ∀ h : G, Integrable (fun x => B x (R x (j h x))) ν) : G →ₗ[ℝ] ℝ where
  toFun h := ∫ x, B x (R x (j h x)) ∂ν
  map_add' h k := by
    rw [← integral_add (hi h) (hi k), map_add]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (j h) (j k)] with x hx
    simp only [hx, Pi.add_apply, map_add]
  map_smul' a h := by
    change _ = a • ∫ x, B x (R x (j h x)) ∂ν
    rw [← integral_smul, map_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a (j h)] with x hx
    simp only [hx, Pi.smul_apply, map_smul]

/-- The spatially integrated collision pairing defines a square-integrable source in the
phase graph dual. Its action on every graph test is the integral of the velocity pairing. -/
theorem exists_memLp_spatialCollisionSource {K : CollisionKernel 3} {s γ α ℓ : ℝ}
    {μ : Measure ℝ} [SFinite μ] (hα : 3 / 2 < α) (C : ℝ) (hC : 0 ≤ C)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖d‖)
    (B : ℝ × V → Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ)
    (hjoint : ∀ h : W K, AEStronglyMeasurable
      (fun p : ℝ × V => B p (R p.2 ((plainGraphSections K h) p.2))) (μ.prod volume))
    (hslice : ∀ᵐ t ∂μ, ∀ h : W K, AEStronglyMeasurable
      (fun x : V => B (t, x) (R x ((plainGraphSections K h) x))) volume)
    {b : ℝ → ℝ} (hb : MemLp b 2 μ) (hB : ∀ᵐ t ∂μ, ∀ᵐ x : V, ‖B (t, x)‖ ≤ ‖b t‖) :
    ∃ F : ℝ → StrongDual ℝ (W K), MemLp F 2 μ ∧ ∀ᵐ t ∂μ, ∀ h : W K,
      Integrable (fun x : V => B (t, x) (R x ((plainGraphSections K h) x))) volume ∧
        F t h = ∫ x : V, B (t, x) (R x ((plainGraphSections K h) x)) := by
  classical
  let r (x : V) := bracket x ^ (-α)
  have hr : MemLp r 2 volume := memLp_spatialDecay hα
  let s (t : ℝ) (h : W K) (x : V) := B (t, x) (R x ((plainGraphSections K h) x))
  have hI : ∀ᵐ t ∂μ, ∀ h, Integrable (s t h) volume ∧
      ‖∫ x, s t h x‖ ≤ (C * ‖hr.toLp r‖ * ‖b t‖) * ‖h‖ := by
    filter_upwards [hslice, hB] with t hm hbt
    intro h
    let g := plainGraphSections K h
    have hG := hr.integrable_mul (Lp.memLp g).norm
    have hh : ∀ᵐ x : V, ‖s t h x‖ ≤ (‖b t‖ * C) * (r x * ‖g x‖) := by
      filter_upwards [hbt] with x hx
      calc
        _ ≤ ‖B (t, x)‖ * ‖R x (g x)‖ := (B (t, x)).le_opNorm _
        _ ≤ ‖b t‖ * (C * r x * ‖g x‖) :=
          mul_le_mul hx (hR x (g x)) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    refine ⟨(hG.const_mul _).mono' (hm h) hh, ?_⟩
    calc
      _ ≤ ∫ x, (‖b t‖ * C) * (r x * ‖g x‖) :=
        norm_integral_le_of_norm_le (hG.const_mul _) hh
      _ ≤ (‖b t‖ * C) * (‖hr.toLp r‖ * ‖h‖) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_decay_mul_graphNorm_le hr h) (by positivity)
      _ = _ := by ring
  let q (t : ℝ) : W K →ₗ[ℝ] ℝ := if ht : ∀ h, Integrable (s t h) volume then
    integral_sectionPairing (plainGraphSections K).toLinearMap R (fun x => B (t, x)) ht
    else 0
  have hq : ∀ᵐ t ∂μ, ∀ h, q t h = ∫ x, s t h x := by
    filter_upwards [hI] with t ht h
    dsimp only [q]
    rw [dif_pos fun k => (ht k).1]
    rfl
  have hqm (h : W K) : AEMeasurable (fun t => q t h) μ :=
    ((hjoint h).integral_prod_right').aemeasurable.congr (hq.mono fun t ht => (ht h).symm)
  letI := secondCountableTopology_plainCollisionGraph K
  have hb' := hb.norm.const_mul (C * ‖hr.toLp r‖)
  have hBound : ∀ᵐ t ∂μ, ∀ h, ‖q t h‖ ≤ ‖C * ‖hr.toLp r‖ * ‖b t‖‖ * ‖h‖ := by
    filter_upwards [hI, hq] with t ht he h
    rw [he, Real.norm_of_nonneg (show 0 ≤ C * ‖hr.toLp r‖ * ‖b t‖ by positivity)]
    exact (ht h).2
  obtain ⟨F, hF, he⟩ := exists_memLp_dual_of_core (LinearMap.id : W K →ₗ[ℝ] W K)
    denseRange_id hqm hb' hBound
  exact ⟨F, hF, (hI.and (he.and hq)).mono fun _ ht h =>
    ⟨(ht.1 h).1, (ht.2.1 h).trans (ht.2.2 h)⟩⟩

/-- A uniform velocity L² bound on the first slot and an L²-time majorant for
the second slot give the time integrability of the graph-dual collision source. -/
theorem exists_memLp_modifiedCollisionSource
    {K : CollisionKernel 3} {s γ α ℓ T w : ℝ} {μ : Measure ℝ} [SFinite μ]
    (hs : 0 ≤ s) (hα : 3 / 2 < α) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    {weight : Phase → ℝ} (hweight : ContDiff ℝ ∞ weight)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖d‖)
    (hRep : ∀ x d, (weightedSobolevToL2 hs (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (weight (x, v) * d.toL2 v) : ℝ) : ℂ)))
    (time : ℝ → Set.Icc 0 T)
    (Γ : Set.Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ)
    (hΓ : ∀ t f g h, ‖Γ t f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖)
    {f : ℝ × V → L²} {g : ℝ × V → Hᵣ s w}
    (hf : AEStronglyMeasurable f (μ.prod volume)) (hg : AEStronglyMeasurable g (μ.prod volume))
    (hΓm : ∀ {h : ℝ × V → Hᵣ s (γ / 2 - ℓ)}, AEStronglyMeasurable h (μ.prod volume) →
      AEStronglyMeasurable (fun p => Γ (time p.1) (f p) (g p) (h p)) (μ.prod volume))
    {M : ℝ} (hM : 0 ≤ M) {b : ℝ → ℝ} (hb : MemLp b 2 μ)
    (hfg : ∀ᵐ t ∂μ, ∀ᵐ x : V, ‖f (t, x)‖ ≤ M ∧ ‖g (t, x)‖ ≤ ‖b t‖) :
    ∃ F : ℝ → StrongDual ℝ (W K), MemLp F 2 μ ∧ ∀ᵐ t ∂μ, ∀ h : W K,
      let B (x : V) := Γ (time t) (f (t, x)) (g (t, x)) (R x ((plainGraphSections K h) x))
      Integrable B volume ∧ F t h = ∫ x, B x := by
  let B (p : ℝ × V) := Γ (time p.1) (f p) (g p)
  have hmeas (h : W K) :=
    aestronglyMeasurable_weightedGraphTest hs hweight.continuous.measurable R hRep h
  refine exists_memLp_spatialCollisionSource hα C hC R hR B
    (fun h => hΓm (hmeas h).comp_snd) ?_ (hb.norm.const_mul (A * M)) ?_
  · filter_upwards [hf.prodMk_left, hg.prodMk_left] with t ht ht'
    intro h
    have hc : Continuous (fun q : L² × Hᵣ s w × Hᵣ s (γ / 2 - ℓ) =>
        Γ (time t) q.1 q.2.1 q.2.2) :=
      (((Γ (time t)).continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
    exact hc.comp_aestronglyMeasurable (ht.prodMk (ht'.prodMk (hmeas h)))
  · filter_upwards [hfg] with t ht
    filter_upwards [ht] with x hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ A * M * ‖b t‖)]
    refine (B (t, x)).opNorm_le_bound (by positivity) fun h => (hΓ _ _ _ _).trans ?_
    gcongr
    exacts [hx.1, hx.2]

/-- A graph-dual velocity pairing with compact cutoff agreement gives the source
on the weighted separated phase tests in the energy theorem. -/
theorem compactModifiedCollision_weight_separated_of_graphSource
    {K : CollisionKernel 3} {s γ ℓ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    {weight : Phase → ℝ} (hweight : ContDiff ℝ ∞ weight)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hRep : ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (weight (x, v) * d.toL2 v) : ℝ) : ℂ)))
    {f g : ℝ × Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hfg : ∀ᵐ p : ℝ × V ∂(volume.restrict (Ioo 0 T)).prod volume,
      eLpNorm (fun v => f (p.1, p.2, v)) 2 volume ≤ M ∧
      eLpNorm (fun v => g (p.1, p.2, v)) 2 volume ≤ N)
    (B : ℝ × V → Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ)
    (hCut : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V, ∀ h : 𝓢(V, ℝ),
      HasCompactSupport (h : V → ℝ) →
      Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t
        (fun v => f (t, x, v)) (fun v => g (t, x, v)) h)
        (𝓝[>] 0) (𝓝 (B (t, x) (WeightedBesselPotentialSpace.ofRealSchwartzₗ
          s (γ / 2 - ℓ) h))))
    {F : ℝ → StrongDual ℝ (W K)}
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ h : W K,
      F t h = ∫ x : V, B (t, x) (R x ((plainGraphSections K h) x)))
    (φ : smoothCollisionCore) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) :
    compactModifiedCollision K ρ κ f g
      (weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) weight hweight) =
      ∫ t in Ioo 0 T, F t (hK.smoothGraphLinear 0 0 0 φ) * η t := by
  let φw := weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) weight hweight
  obtain ⟨hi, hlim⟩ := tendsto_modifiedCutoffPhaseCollision_integral hK hκ hT φw hf hg hM hN hfg
  change compactModifiedCollision K ρ κ f g φw = _
  rw [compactModifiedCollision, hlim.limUnder_eq, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hCut, hF] with t ht hFt
  rw [hFt, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ht, ae_weightedVelocityGraphTest_smoothGraphLinear hK hweight R hRep φ] with
    x hx hR
  let ψ := weightedCoreVelocityTest hweight φ x
  have hψ : HasCompactSupport (ψ : V → ℝ) := hasCompactSupport_weightedCoreVelocityTest hweight φ x
  have hφ : (fun v : V => φw.toFun (t, x, v)) = ((η t • ψ : 𝓢(V, ℝ)) : V → ℝ) := by
    ext v
    change weight (x, v) * (η t * φ.1 (x, v)) = (η t • ψ) v
    rw [smul_apply, smul_eq_mul, weightedCoreVelocityTest_apply]
    ring
  have hL := hx (η t • ψ) (hψ.smul_left)
  simp only [hφ, hL.limUnder_eq, hR, map_smul, smul_eq_mul]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA

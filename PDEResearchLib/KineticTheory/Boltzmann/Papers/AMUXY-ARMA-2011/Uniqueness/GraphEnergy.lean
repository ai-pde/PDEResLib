import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.WeakSolutions.PhaseEquation

/-! # Applying compact transport regularization to the weighted phase equation -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "X" => smoothCollisionCore
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2

/-- A time factor times a compact phase test, supported before the terminal time. -/
def separatedPhaseTest {T : ℝ} (φ : X) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) : WeakSolutions.PhaseTest 3 T where
  toFun y := η y.1 * φ.1 y.2
  smooth := (hη.comp contDiff_fst).mul (φ.2.1.comp contDiff_snd)
  compact := HasCompactSupport.intro (hηc.isCompact.prod φ.2.2.isCompact) fun y hy => by
    rcases not_and_or.mp (mt mem_prod.mpr hy) with ht | hz
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  vanishesBeforeEnd := by
    obtain ⟨τ, hτ, h⟩ := hEnd
    exact ⟨τ, hτ, fun t ht z => by simp [h t ht]⟩

theorem freeDerivative_separatedPhaseTest {T : ℝ} (φ : X) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) (t : ℝ) (z : Phase) :
    (separatedPhaseTest φ η hη hηc hEnd).freeDerivative t z =
      deriv η t * φ.1 z + η t * (phaseTransportCore φ).1 z := by
  let f := φ.1
  have hf : Differentiable ℝ f := φ.2.1.differentiable (by simp)
  have hη' : Differentiable ℝ η := hη.differentiable (by simp)
  have h (m : ℝ × Phase) :
      fderiv ℝ (fun y : ℝ × Phase => η y.1 * f y.2) (t, z) m =
        (deriv η t * m.1) * f z + η t * fderiv ℝ f z m.2 := by
    change fderiv ℝ ((η ∘ Prod.fst) * (f ∘ Prod.snd)) (t, z) m = _
    rw [fderiv_mul (hη'.differentiableAt.comp _ differentiableAt_fst)
      (hf.differentiableAt.comp _ differentiableAt_snd)]
    rw [fderiv_comp _ hη'.differentiableAt differentiableAt_fst,
      fderiv_comp _ hf.differentiableAt differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd, smul_eq_mul]
    ring
  unfold PhaseTest.freeDerivative
  change fderiv ℝ (fun y : ℝ × Phase => η y.1 * f y.2) (t, z) (1, 0) +
      ∑ j : Fin 3, z.2 j * fderiv ℝ (fun y : ℝ × Phase => η y.1 * f y.2) (t, z)
        (0, phaseDirection (.inl j)) = _
  simp only [h, mul_zero, zero_mul, zero_add, mul_one, map_zero, add_zero, phaseTransportCore_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := fderiv_smoothPhaseDerivatives φ.2.1 0 (.inl j) z
  rw [smoothPhaseDerivatives_zero, zero_add] at hd
  rw [show f = φ.1 from rfl, hd]
  ring

private theorem inner_core_eq_integral {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : H) {f : Phase → ℝ}
    (hp : (p : Phase → ℝ) =ᵐ[volume] f) (φ : X) :
    ⟪p, J K (hK.smoothGraphLinear 0 0 0 φ)⟫ = ∫ z, f z * φ.1 z := by
  rw [plainFieldL2_smoothGraphLinear_zero, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp, (compactCoreSchwartz φ).coeFn_toLp 2 volume] with z hz hc
  have hc' : (compactCoreSchwartz φ) z = φ.1 z := rfl
  simp [hz, hc, hc', mul_comm]

/-- The graph dual of a phase L² source agrees with the physical separated test. -/
theorem integral_separated_eq_graphSource {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {p : ℝ → H} {f : ℝ → Phase → ℝ}
    (hp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (p t : Phase → ℝ) =ᵐ[volume] f t)
    (φ : X) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) :
    (∫ t in Ioo 0 T, ∫ z, f t z * (separatedPhaseTest φ η hη hηc hEnd).toFun (t, z)) =
      ∫ t in Ioo 0 T, (plainCollisionTriple hK).j (p t) (hK.smoothGraphLinear 0 0 0 φ) * η t := by
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [GelfandTriple.j_apply]
  change _ = ⟪p t, J K (hK.smoothGraphLinear 0 0 0 φ)⟫ * η t
  rw [inner_core_eq_integral hK (p t) ht, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [separatedPhaseTest]; ring

private theorem integral_freeDerivative_separated_eq {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : H) {f : Phase → ℝ}
    (hp : (p : Phase → ℝ) =ᵐ[volume] f)
    (φ : X) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) (t : ℝ) :
    (∫ z, f z * (separatedPhaseTest φ η hη hηc hEnd).freeDerivative t z) =
      ⟪p, J K (hK.smoothGraphLinear 0 0 0 φ)⟫ * deriv η t +
        ⟪p, J K (hK.smoothGraphLinear 0 0 0 (phaseTransportCore φ))⟫ * η t := by
  have hi (ψ : X) : Integrable (fun z => f z * ψ.1 z) volume := by
    have hψ : MemLp ψ.1 2 volume :=
      ψ.2.1.continuous.memLp_of_hasCompactSupport ψ.2.2
    exact ((Lp.memLp p).ae_eq hp).integrable_mul hψ
  simp only [inner_core_eq_integral hK p hp, ← integral_mul_const]
  rw [← integral_add ((hi φ).mul_const _) ((hi (phaseTransportCore φ)).mul_const _)]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [freeDerivative_separatedPhaseTest]
  ring

/-- The compact weak equation gives the energy identity once the collision and lower-order
source is represented in the order-zero collision graph dual. -/
theorem ae_energy_eq_of_graph_source {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hT : 0 < T)
    {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} {source : WeakSolutions.PhaseTest 3 T → ℝ}
    (hEq : HasPhaseWeakEquation 3 T f₀ f source)
    {u₀ : H} {u : ℝ → W K} {F : ℝ → StrongDual ℝ (W K)}
    (hu₀ : (u₀ : Phase → ℝ) =ᵐ[volume] f₀)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (J K (u t) : Phase → ℝ) =ᵐ[volume] f t)
    (hsource : ∀ (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0), source (separatedPhaseTest φ η hη hηc hEnd) =
        ∫ t in Ioo 0 T, F t (hK.smoothGraphLinear 0 0 0 φ) * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖J K (u t)‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  let B := {b : ℚ // 0 < (b : ℝ) ∧ (b : ℝ) < T}
  let I (b : B) := Ioo (0 : ℝ) (b.1 : ℝ)
  have hsub (b : B) : I b ⊆ Ioo 0 T := fun _ ht => ⟨ht.1, ht.2.trans b.2.2⟩
  have hcover : Ioo 0 T = ⋃ b : B, I b := by
    ext t
    simp only [mem_iUnion]
    refine ⟨fun ht => ?_, fun ⟨b, hb⟩ => hsub b hb⟩
    obtain ⟨b, hb, hbT⟩ := exists_rat_btwn ht.2
    exact ⟨⟨b, ht.1.trans hb, hbT⟩, ht.1, hb⟩
  rw [hcover, ae_restrict_iUnion_iff]
  intro b
  have hμ : (volume : Measure ℝ).restrict (I b) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set _ (hsub b)
  have hub := hu.mono_measure hμ
  have hFb := hF.mono_measure hμ
  refine AA.hardComponentEnergy_eq hK b.2.1 u₀ hub hFb ?_
  intro φ η hη hEnd
  let L := hK.smoothGraphLinear 0 0 0
  let χ : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by positivity, by linarith⟩
  let θ (t : ℝ) := χ t * η t
  have hθ (t : ℝ) (ht : t ∈ Icc 0 T) : θ =ᶠ[𝓝 t] η := by
    have hi : t ∈ Metric.ball (0 : ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (by dsimp [χ]; linarith)
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hi] with r hr
    change χ r * η r = η r
    rw [show χ r = (1 : ℝ) from hr, one_mul]
  have hθs : ContDiff ℝ ∞ θ := χ.contDiff.mul hη
  have hθc : HasCompactSupport θ := χ.hasCompactSupport.mul_right
  have hθe : ∃ τ < T, ∀ t ≥ τ, θ t = 0 :=
    ⟨b.1, b.2.2, fun t ht => by simp [θ, hEnd t ht]⟩
  have h := (hEq.2.2 (separatedPhaseTest φ θ hθs hθc hθe)).2
  rw [hsource, show (fun z => f₀ z *
      (separatedPhaseTest φ θ hθs hθc hθe).toFun (0, z)) =
      (fun z => f₀ z * φ.1 z * θ 0) by funext z; dsimp [separatedPhaseTest]; ring,
    integral_mul_const, ← inner_core_eq_integral hK u₀ hu₀,
    (hθ 0 ⟨le_rfl, hT.le⟩).self_of_nhds] at h
  let P (t : ℝ) := ⟪J K (u t), J K (L φ)⟫ * deriv η t
  let Q (t : ℝ) := ⟪J K (u t), J K (L (phaseTransportCore φ))⟫ * η t
  let R (t : ℝ) := F t (L φ) * η t
  have hP : (∫ t in Ioo 0 T, ∫ z, f t z *
      (separatedPhaseTest φ θ hθs hθc hθe).freeDerivative t z) = ∫ t in Ioo 0 T, P t + Q t := by
    apply integral_congr_ae
    filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo] with t ht hti
    rw [integral_freeDerivative_separated_eq hK (J K (u t)) ht,
      (hθ t (Ioo_subset_Icc_self hti)).deriv_eq,
      (hθ t (Ioo_subset_Icc_self hti)).self_of_nhds]
  have hR : (∫ t in Ioo 0 T, F t (L φ) * θ t) = ∫ t in Ioo 0 T, R t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [(hθ t (Ioo_subset_Icc_self ht)).self_of_nhds]
  rw [hP, hR] at h
  have he (t : ℝ) (ht : t ∈ Ioo 0 T \ I b) : (b.1 : ℝ) ≤ t :=
    le_of_not_gt fun hb => ht.2 ⟨ht.1.1, hb⟩
  have hd {t : ℝ} (ht : (b.1 : ℝ) < t) : deriv η t = 0 := by
    have hh : η =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hEnd r hr.le
    simpa using hh.deriv_eq
  have hPQ' := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := fun t => P t + Q t)
    measurableSet_Ioo.nullMeasurableSet (hsub b) (by
      filter_upwards [volume.ae_ne (b.1 : ℝ)] with t hne
      intro ht
      simp [P, Q, hd ((he t ht).lt_of_ne hne.symm), hEnd t (he t ht)])
  have hR' := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := R)
    measurableSet_Ioo (hsub b) (fun t ht => by simp [R, hEnd t (he t ht)])
  rw [hPQ', hR'] at h
  have hη₁ : Continuous η := hη.continuous
  have hη₂ : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hInt (G : W K →L[ℝ] ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
      IntegrableOn (fun t => G (u t) * a t) (I b) := by
    have hui : IntegrableOn (fun t => G (u t)) (I b) :=
      (G.comp_memLp' hub).integrable (by norm_num)
    exact hui.mul_continuousOn_of_subset ha.continuousOn measurableSet_Ioo
      isCompact_Icc Ioo_subset_Icc_self
  have hIp : IntegrableOn P (I b) :=
    hInt (((innerSL ℝ).flip (J K (L φ))).comp (J K)) (deriv η) hη₂
  have hIq : IntegrableOn Q (I b) :=
    hInt (((innerSL ℝ).flip (J K (L (phaseTransportCore φ)))).comp (J K)) η hη₁
  have hIr : IntegrableOn R (I b) := by
    have hii : IntegrableOn (fun t => F t (L φ)) (I b) :=
      ((ContinuousLinearMap.apply ℝ ℝ (L φ)).comp_memLp'
      hFb).integrable (by norm_num)
    exact hii.mul_continuousOn_of_subset hη₁.continuousOn measurableSet_Ioo
      isCompact_Icc Ioo_subset_Icc_self
  rw [integral_add hIp hIq] at h
  have hFin : (∫ t in I b, (F t (L φ) + ⟪J K (u t), J K (L (phaseTransportCore φ))⟫) * η t) =
      (∫ t in I b, R t) + ∫ t in I b, Q t := by
    simp only [add_mul]
    exact integral_add hIr hIq
  change -(∫ t in I b, P t) = η 0 * ⟪u₀, J K (L φ)⟫ + _
  rw [hFin]
  linarith only [h]

end KineticTheory.Boltzmann.AMUXY.ARMA

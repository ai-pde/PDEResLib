import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.DampedCutoffEnergy

/-! # Passage to the limit in the velocity-cutoff energy identity -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "PTest" => WeakSolutions.PhaseTest 3

/-- A single weighted velocity moment suffices for the integrated energy identity
with quadratic damping. -/
theorem ae_energy_eq_of_graph_source_quadraticDamping
    {K : CollisionKernel 3} {s γ T κ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hT : 0 < T)
    {f : ℝ → Phase → ℝ} {source : PTest T → ℝ}
    (hEq : HasPhaseWeakEquation 3 T 0 f source)
    {u : ℝ → W K} {Q : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] f t)
    (hD : Integrable (fun y : ℝ × Phase => (1 + ‖y.2.2‖ ^ 2) * f y.1 y.2 ^ 2)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hSource : ∀ (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
      source (separatedPhaseTest φ η hη hηc hEnd) =
        ∫ t in Ioo 0 T, (Q t (hK.smoothGraphLinear 0 0 0 φ) -
          ∫ z : Phase, κ * (1 + ‖z.2‖ ^ 2) * f t z * φ.val z) * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖plainFieldL2 K (u t)‖ ^ 2 =
      2 * ∫ τ in 0..t, Q τ (u τ) - ∫ z : Phase, κ * (1 + ‖z.2‖ ^ 2) * f τ z ^ 2 := by
  let ν := volume.restrict (Ioo 0 T)
  let P := plainVelocityCutoff hK
  let d (y : ℝ × Phase) := κ * (1 + ‖y.2.2‖ ^ 2) * f y.1 y.2 ^ 2
  let dn (n : ℕ) (y : ℝ × Phase) := velocityCutoff n y.2 ^ 2 * d y
  let c (t : ℝ) := Q t (u t)
  let cn (n : ℕ) (t : ℝ) := Q t (P n (P n (u t)))
  let work (t : ℝ) := c t - ∫ z, d (t, z)
  let workN (n : ℕ) (t : ℝ) := cn n t - ∫ z, dn n (t, z)
  obtain ⟨A, a₀, hA, _⟩ := exists_velocityCutoff_bounds
  obtain ⟨C, hC⟩ := exists_norm_plainVelocityCutoff_le hK
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hχ (n : ℕ) : Measurable (fun y : ℝ × Phase => velocityCutoff n y.2 ^ 2) :=
    ((contDiff_velocityCutoff n).continuous.measurable.comp measurable_snd).pow_const 2
  have hχA (n : ℕ) (z : Phase) : ‖velocityCutoff n z ^ 2‖ ≤ (A : ℝ) ^ 2 := by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA n z) _
  have hd : Integrable d (ν.prod volume) := by
    simpa only [d, mul_assoc] using hD.const_mul κ
  have hdn (n : ℕ) : Integrable (dn n) (ν.prod volume) :=
    hd.bdd_mul (hχ n).aestronglyMeasurable (ae_of_all _ fun y => hχA n y.2)
  have hq {v : ℝ → W K} (hv : MemLp v 2 ν) : Integrable (fun t => Q t (v t)) ν := by
    refine (hQ.norm.integrable_mul hv.norm).mono'
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ (W K))).aestronglyMeasurable_comp₂ hQ.1 hv.1)
      (ae_of_all _ fun t => (Q t).le_opNorm (v t))
  have hc : Integrable c ν := hq hu
  have hcn (n : ℕ) : Integrable (cn n) ν := hq (((P n).comp (P n)).comp_memLp' hu)
  have hi : Integrable work ν := hc.sub hd.integral_prod_left
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun n => ∫ τ in 0..t, workN n τ) atTop
      (𝓝 (∫ τ in 0..t, work τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    let μ := volume.restrict (Ioc 0 t)
    have hsub : Ioc 0 t ⊆ Ioo 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
    have hle : μ ≤ ν := Measure.restrict_mono hsub le_rfl
    have hple : μ.prod (volume : Measure Phase) ≤ ν.prod volume := Measure.prod_mono hle le_rfl
    have hlimc : Tendsto (fun n => ∫ τ, cn n τ ∂μ) atTop (𝓝 (∫ τ, c τ ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun τ => C ^ 2 * (‖Q τ‖ * ‖u τ‖))
        (Eventually.of_forall fun n => ((hcn n).mono_measure hle).1)
        (Eventually.of_forall fun n => ae_of_all _ fun τ => ?_)
        (((hQ.norm.integrable_mul hu.norm).const_mul _).mono_measure hle) (ae_of_all _ fun τ => ?_)
      · have hP := (P n).le_of_opNorm_le (hC n)
        have hN := (hP (P n (u τ))).trans (mul_le_mul_of_nonneg_left (hP (u τ)) hC₀)
        exact ((Q τ).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans_eq (by ring))
      · have ha := tendsto_plainVelocityCutoff hK (u τ)
        have h' : Tendsto (fun n => P n (P n (u τ))) atTop (𝓝 (u τ)) :=
          ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ (W K))
            hC ha ha
        exact (Q τ).continuous.continuousAt.tendsto.comp h'
    have hlimd : Tendsto (fun n => ∫ y, dn n y ∂μ.prod volume) atTop
        (𝓝 (∫ y, d y ∂μ.prod volume)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y => (A : ℝ) ^ 2 * ‖d y‖)
        (Eventually.of_forall fun n => ((hdn n).mono_measure hple).1)
        (Eventually.of_forall fun n => ae_of_all _ fun y => ?_)
        ((hd.norm.const_mul _).mono_measure hple) (ae_of_all _ fun y => ?_)
      · rw [show dn n y = velocityCutoff n y.2 ^ 2 * d y from rfl, norm_mul]
        exact mul_le_mul_of_nonneg_right (hχA n y.2) (norm_nonneg _)
      · simpa only [dn, one_pow, one_mul] using
          (((tendsto_velocityCutoff y.2).pow 2).mul_const (d y))
    simp only [intervalIntegral.integral_of_le ht.1.le]
    change Tendsto (fun n => ∫ τ, workN n τ ∂μ) atTop (𝓝 (∫ τ, work τ ∂μ))
    have hN (n : ℕ) : (∫ τ, workN n τ ∂μ) =
        (∫ τ, cn n τ ∂μ) - ∫ y, dn n y ∂μ.prod volume := by
      rw [show workN n = fun τ => cn n τ - ∫ z, dn n (τ, z) from rfl,
        integral_sub ((hcn n).mono_measure hle) ((hdn n).mono_measure hple).integral_prod_left,
        ← integral_prod _ ((hdn n).mono_measure hple)]
    have he : (∫ τ, work τ ∂μ) = (∫ τ, c τ ∂μ) - ∫ y, d y ∂μ.prod volume := by
      rw [show work = fun τ => c τ - ∫ z, d (τ, z) from rfl,
        integral_sub (hc.mono_measure hle) (hd.mono_measure hple).integral_prod_left,
        ← integral_prod _ (hd.mono_measure hple)]
    simpa only [hN, he] using (hlimc.sub hlimd).congr fun n => (hN n).symm
  have hE (n : ℕ) : ∀ᵐ t ∂ν, ‖phaseVelocityCutoffL2 n (plainFieldL2 K (u t))‖ ^ 2 =
      ‖phaseVelocityCutoffL2 n 0‖ ^ 2 + 2 * ∫ τ in 0..t, workN n τ := by
    have h := ae_energy_eq_of_velocityCutoff_damping hK hT hEq hu hQ hRep hSource n
    refine h.mono fun t ht => ?_
    rw [plainFieldL2_plainVelocityCutoff] at ht
    simp only [map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    rw [ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ _
    change _ - _ = _ - _
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only [dn, d]; ring
  obtain ⟨_, _, hE', he⟩ := ae_norm_sq_eq_of_cutoff_energy (u₀ := (0 : H)) hT hi
    tendsto_phaseVelocityCutoffL2 hE hlim
  filter_upwards [hE', ae_restrict_mem measurableSet_Ioo] with t ht ht'
  rw [← ht, he t (Ioo_subset_Icc_self ht'), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]

end KineticTheory.Boltzmann.AMUXY.ARMA

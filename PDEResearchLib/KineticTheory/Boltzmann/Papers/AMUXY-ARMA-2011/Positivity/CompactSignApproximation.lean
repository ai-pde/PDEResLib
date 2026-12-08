import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.SmoothSign
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.VelocitySignConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PolynomialSlices

/-! # Compact smooth disjoint sign approximations in the collision form -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal ContDiff SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private theorem exists_compact_collision_approximation
    {K : CollisionKernel 3} {s γ b M : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hb : 0 ≤ b) (hγ : s + γ / 2 ≤ b)
    {g : V → ℝ} (hg : Measurable g) (hU : WeightedVelocitySobolevBound s b g M) :
    ∃ F : ℕ → S, (∀ n, HasCompactSupport (F n : V → ℝ)) ∧ MemLp g 2 volume ∧
      MemLp (velocityCollisionVector g) 2 K.collisionMeasure ∧
      (∀ᵐ v : V, Tendsto (fun n => F n v) atTop (𝓝 (g v))) ∧
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - g) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (velocityCollisionVector (F n) - velocityCollisionVector g)
        2 K.collisionMeasure) atTop (𝓝 0) := by
  obtain ⟨u, U, hu, hU, _⟩ := hU
  obtain ⟨G, hGc, hG⟩ := exists_compact_approximation_of_weightedSobolev U
  let U₀ := velocitySobolevInclusion hK.s_pos.le hb U
  let U₁ := velocitySobolevInclusion (a := s) le_rfl hγ U
  have hU₀ := toDistribution_velocitySobolevInclusion hK.s_pos.le hb U
  have hU₁ := toDistribution_velocitySobolevInclusion (a := s) le_rfl hγ U
  have hG₀ := hG 0 hK.s_pos.le 0 hb U₀ hU₀
  have hG₁ := hG s le_rfl _ hγ U₁ hU₁
  have hLp := tendsto_toLp_of_schwartz hu (hU₀.trans hU) hG₀
  obtain ⟨j, hj, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  let F (n : ℕ) := G (j n)
  have hj' := hj.tendsto_atTop
  have hFpt : ∀ᵐ v : V, Tendsto (fun n => F n v) atTop (𝓝 (g v)) := by
    have he := ae_all_iff.mpr (fun n => (G (j n)).coeFn_toLp 2 volume)
    filter_upwards [hpt, he, hu] with v hv he hu
    rw [hu] at hv
    exact hv.congr fun n => he n
  have hF₂ := (tendsto_eLpNorm_weighted_schwartz_sub le_rfl hu (hU₀.trans hU) hG₀).comp hj'
  simp only [Real.rpow_zero, one_mul] at hF₂
  obtain ⟨C, hC, hbound⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hrep : (weightedSobolevToL2 hK.s_pos.le U₁.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (s + γ / 2) * g v : ℝ) : ℂ)) :=
    (weightedSobolevToL2_ae_of_real_repr hK.s_pos.le (hU₁.trans hU)).trans
    (hu.mono fun v hv => by simp only [hv])
  have hfin := ne_top_of_le_ne_top (show C * ‖U₁‖ₑ ^ 2 ≠ ⊤ by finiteness) (hbound hg U₁ hrep)
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hg] at hfin
  have hmem : MemLp (velocityCollisionVector g) 2 K.collisionMeasure :=
    ⟨(measurable_velocityCollisionVector hg).aestronglyMeasurable, lt_top_iff_ne_top.mpr
      fun h => hfin (by rw [h]; norm_num)⟩
  refine ⟨F, fun n => hGc _, (Lp.memLp u).ae_eq hu, hmem, hFpt, hF₂, ?_⟩
  have hlim := (tendsto_nonIsotropicEnergy_schwartz_sub hK hg hu (hU₁.trans hU) hG₁).comp hj'
  have hroot := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hroot
  refine hroot.congr fun n => ?_
  change nonIsotropicEnergy K ((F n : V → ℝ) - g) ^ (1 / 2 : ℝ) = _
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K
    ((F n).continuous.measurable.sub hg), velocityCollisionVector_sub, ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul]
  norm_num

private theorem exists_compact_lipschitz_approximation
    {K : CollisionKernel 3} {F : ℕ → S} {g : V → ℝ} {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hFc : ∀ n, HasCompactSupport (F n : V → ℝ)) (hg : Measurable g)
    (hg₂ : MemLp g 2 volume) (hgC : MemLp (velocityCollisionVector g) 2 K.collisionMeasure)
    (hp : ∀ n, LipschitzWith 1 (p n)) (hq : LipschitzWith 1 q)
    (hp₀ : ∀ n, p n 0 = 0) (hq₀ : q 0 = 0) (hps : ∀ n, ContDiff ℝ ∞ (p n))
    (hpt : ∀ᵐ v : V, Tendsto (fun n => p n (F n v)) atTop (𝓝 (q (g v))))
    (hF₂ : Tendsto (fun n => eLpNorm ((F n : V → ℝ) - g) 2 volume) atTop (𝓝 0))
    (hFC : Tendsto (fun n => eLpNorm (velocityCollisionVector (F n) - velocityCollisionVector g)
      2 K.collisionMeasure) atTop (𝓝 0)) :
    ∃ P : ℕ → S, (∀ n, HasCompactSupport (P n : V → ℝ)) ∧
      (∀ n v, P n v = p n (F n v)) ∧
      Tendsto (fun n => eLpNorm ((P n : V → ℝ) - q ∘ g) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => nonIsotropicEnergy K ((P n : V → ℝ) - q ∘ g)) atTop (𝓝 0) := by
  have hc n : HasCompactSupport (p n ∘ (F n : V → ℝ)) := (hFc n).comp_left (hp₀ n)
  let P (n : ℕ) := (hc n).toSchwartzMap ((hps n).comp (F n).smooth')
  have he n : (P n : V → ℝ) = p n ∘ F n := rfl
  have hmeas := fun n => (F n).continuous.measurable
  refine ⟨P, hc, fun _ _ => rfl, ?_, ?_⟩
  · simpa only [he] using tendsto_eLpNorm_sub_comp_of_lipschitz hp hq hp₀ hq₀ hmeas hg hg₂ hpt hF₂
  · have h := tendsto_velocityCollisionVector_comp_of_lipschitz hp hq hp₀ hq₀
      hmeas hg hgC hpt hFC
    have h' := ((ENNReal.continuous_pow 2).tendsto 0).comp h
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h'
    refine h'.congr fun n => ?_
    rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K
      ((P n).continuous.measurable.sub (hq.continuous.measurable.comp hg)),
      velocityCollisionVector_sub, he]
    rfl

/-- Compact smooth approximations of both signs preserve disjointness and
converge in velocity L² and in the collision form. -/
theorem exists_compact_sign_approximation
    {K : CollisionKernel 3} {s γ b M : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hb : 0 ≤ b) (hγ : s + γ / 2 ≤ b)
    {g : V → ℝ} (hg : Measurable g) (hU : WeightedVelocitySobolevBound s b g M) :
    ∃ P N : ℕ → S, (∀ n, HasCompactSupport (P n : V → ℝ)) ∧
      (∀ n, HasCompactSupport (N n : V → ℝ)) ∧
      (∀ n v, 0 ≤ P n v ∧ N n v ≤ 0 ∧ P n v * N n v = 0) ∧
      Tendsto (fun n => eLpNorm ((P n : V → ℝ) - fun v => max (g v) 0) 2 volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((N n : V → ℝ) - fun v => min (g v) 0) 2 volume)
        atTop (𝓝 0) ∧
      nonIsotropicEnergy K g ≠ ⊤ ∧ MemLp g 2 volume ∧
      Tendsto (fun n => nonIsotropicEnergy K ((P n : V → ℝ) - fun v => max (g v) 0))
        atTop (𝓝 0) ∧
      Tendsto (fun n => nonIsotropicEnergy K ((N n : V → ℝ) - fun v => min (g v) 0))
        atTop (𝓝 0) := by
  obtain ⟨F, hFc, hg₂, hgC, hFpt, hF₂, hFC⟩ := exists_compact_collision_approximation hK hb hγ hg hU
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε₀ (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let p (n : ℕ) := smoothPositivePart (ε n)
  let m (n : ℕ) (r : ℝ) := -p n (-r)
  have hp₀ n : p n 0 = 0 := smoothPositivePart_eq_zero (hε₀ n) le_rfl
  have hm₀ n : m n 0 = 0 := by simp [m, hp₀]
  have hp n : LipschitzWith 1 (p n) := lipschitzWith_smoothPositivePart _
  have hm n : LipschitzWith 1 (m n) := by
    have hh : LipschitzWith 1 (fun r : ℝ => -r) := isometry_neg.lipschitz
    change LipschitzWith 1 (-(fun r : ℝ => p n (-r)))
    simpa only [one_mul, Function.comp_def] using ((hp n).comp hh).neg
  have hps n : ContDiff ℝ ∞ (p n) := contDiff_smoothPositivePart _
  have hms n : ContDiff ℝ ∞ (m n) := ((hps n).comp contDiff_id.neg).neg
  have hpt : ∀ᵐ v : V, Tendsto (fun n => p n (F n v)) atTop (𝓝 (max (g v) 0)) :=
    hFpt.mono fun _ hv => tendsto_smoothPositivePart hε₀ hε hv
  have hmt : ∀ᵐ v : V, Tendsto (fun n => m n (F n v)) atTop (𝓝 (min (g v) 0)) := by
    filter_upwards [hFpt] with v hv
    have h := (tendsto_smoothPositivePart hε₀ hε hv.neg).neg
    have he : max (-g v) 0 = -min (g v) 0 := by
      simpa only [neg_zero] using max_neg_neg (g v) 0
    rw [he, neg_neg] at h
    exact h
  obtain ⟨P, hPc, hP, hP₂, hPC⟩ := exists_compact_lipschitz_approximation hFc hg hg₂ hgC
    hp (LipschitzWith.id.max_const 0) hp₀ (max_self 0) hps hpt hF₂ hFC
  obtain ⟨N, hNc, hN, hN₂, hNC⟩ := exists_compact_lipschitz_approximation hFc hg hg₂ hgC
    hm (LipschitzWith.id.min_const 0) hm₀ (min_self 0) hms hmt hF₂ hFC
  refine ⟨P, N, hPc, hNc, ?_, hP₂, hN₂, ?_, hg₂, hPC, hNC⟩
  · intro n v
    rw [hP, hN]
    refine ⟨smoothPositivePart_nonneg (hε₀ n) _, neg_nonpos.mpr
      (smoothPositivePart_nonneg (hε₀ n) _), ?_⟩
    rcases le_total (F n v) 0 with h | h
    · rw [show p n (F n v) = 0 from smoothPositivePart_eq_zero (hε₀ n) h, zero_mul]
    · rw [show m n (F n v) = 0 by
        dsimp [m, p]
        rw [smoothPositivePart_eq_zero (hε₀ n) (neg_nonpos.mpr h), neg_zero], mul_zero]
  · rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hg]
    exact ne_top_of_lt (ENNReal.pow_lt_top hgC.eLpNorm_lt_top)

end KineticTheory.Boltzmann.AMUXY.ARMA

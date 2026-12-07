import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement

/-! # Nonnegativity under strong convergence of the zeroth phase component -/

open MeasureTheory Filter Set PDEResLib
open scoped NNReal Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `f` converges to `u` at infinity and `∀ j, ∀ᵐ x ∂μ, 0 ≤ M x + f j x`, then for almost every
`x` with respect to `μ`, `M x + u x` is nonnegative. -/
private theorem ae_add_nonneg_of_tendsto_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} {M : X → ℝ}
    (hu : Tendsto f atTop (𝓝 u)) (h : ∀ j, ∀ᵐ x ∂μ, 0 ≤ M x + f j x) :
    ∀ᵐ x ∂μ, 0 ≤ M x + u x := by
  obtain ⟨ns, _, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [ht, ae_all_iff.mpr h] with x hx hN
  exact ge_of_tendsto' (tendsto_const_nhds.add hx) (fun n => hN (ns n))

/-- Assume `f` converges to `u` at infinity and `∀ j, ∀ᵐ v : Vel 3 ∂volume, 0 ≤ stdMaxwellian 3 v
+ (velocityRepresentative (f j) v).re`. Then for almost every `v : Vel 3` with respect to
`volume`, `stdMaxwellian 3 v + (velocityRepresentative u v).re` is nonnegative. -/
private theorem velocity_density_nonneg_limit {w : ℝ}
    {f : ℕ → WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2}
    {u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2} (hu : Tendsto f atTop (𝓝 u))
    (h : ∀ j, ∀ᵐ v : Vel 3 ∂volume, 0 ≤ stdMaxwellian 3 v + (velocityRepresentative (f j) v).re) :
    ∀ᵐ v : Vel 3 ∂volume, 0 ≤ stdMaxwellian 3 v + (velocityRepresentative u v).re := by
  let W := weightedVelocityReal w
  let M (v : Vel 3) := bracket v ^ w * stdMaxwellian 3 v
  have he (j : ℕ) : ∀ᵐ v : Vel 3 ∂volume, 0 ≤ M v + W (f j) v := by
    filter_upwards [h j, ae_weightedVelocityReal w (f j)] with v hv hW
    change 0 ≤ bracket v ^ w * stdMaxwellian 3 v + weightedVelocityReal w (f j) v
    rw [hW, ← mul_add]
    exact mul_nonneg (bracket_rpow_nonneg _ _) hv
  have ht := ae_add_nonneg_of_tendsto_L2 ((W.continuous.tendsto u).comp hu) he
  filter_upwards [ht, ae_weightedVelocityReal w u] with v hv hW
  change 0 ≤ bracket v ^ w * stdMaxwellian 3 v + weightedVelocityReal w u v at hv
  rw [hW, ← mul_add] at hv
  exact nonneg_of_mul_nonneg_right hv (bracket_rpow_pos _ _)

set_option synthInstance.maxHeartbeats 150000 in
/-- Nonnegativity is closed under strong convergence of the top
phase component at any fixed velocity weight. -/
theorem WeightedJet.hasNonnegativeDensity_of_tendsto_component {m₀ : ℝ≥0} {k : ℝ}
    {f : ℕ → WeightedJet 0 m₀ k} {u : WeightedJet 0 m₀ k}
    (hu : Tendsto (fun j => (f j).component none) atTop (𝓝 (u.component none)))
    (h : ∀ j, (f j).HasNonnegativeDensity) : u.HasNonnegativeDensity := by
  obtain ⟨ns, _, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [ht, ae_all_iff.mpr h] with x hx hN
  exact velocity_density_nonneg_limit hx (fun j => hN (ns j))

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The closed nonnegative constraint passes to the strong time-phase limit
used in (7.27). -/
theorem ae_hasNonnegativeDensity_of_tendsto_phase_time {m₀ : ℝ≥0} {k : ℝ}
    {ν : Measure ℝ} {f : ℕ → ℝ → WeightedJet 0 m₀ k} {u : ℝ → WeightedJet 0 m₀ k}
    (hf : ∀ j, MemLp (fun t => (f j t).component none) 2 ν)
    (hu : MemLp (fun t => (u t).component none) 2 ν)
    (h : ∀ j, ∀ᵐ t ∂ν, (f j t).HasNonnegativeDensity)
    (ht : Tendsto (fun j => (hf j).toLp _) atTop (𝓝 (hu.toLp _))) :
    ∀ᵐ t ∂ν, (u t).HasNonnegativeDensity := by
  obtain ⟨ns, _, hn⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hf' : ∀ᵐ t ∂ν, ∀ j, ((hf j).toLp _) t = (f j t).component none :=
    ae_all_iff.mpr fun j => (hf j).coeFn_toLp
  filter_upwards [hn, hf', hu.coeFn_toLp, ae_all_iff.mpr h] with t ht hf' hu' h
  exact WeightedJet.hasNonnegativeDensity_of_tendsto_component
    ((hu' ▸ ht).congr fun j => hf' (ns j)) (fun j => h (ns j))

end KineticTheory.Boltzmann.AMSY

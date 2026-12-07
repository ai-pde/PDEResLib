import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace

/-! # Strong approximation in the weighted energy spaces -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option synthInstance.maxHeartbeats 150000 in
/-- The auxiliary velocity weight of the viscous approximation gives the
collision-test space in (7.10). The weak derivative components remain
the same velocity distributions. -/
def viscousJetToCollisionTest {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (hm : 1 ≤ (m₀ : ℝ)) (hγ : γ ≤ 1) :
    WeightedJet 1 m₀ (k + 3 * (m₀ : ℝ)) →L[ℂ]
      WeightedJet s m₀ (k + γ / 2 + 2 * s) :=
  WeightedJet.inclusion hs (by linarith)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
/-- Assume `s ≤ 1`, `1 ≤ (m₀ : ℝ)`, `γ ≤ 1`, and `u` belongs to $L^2$ with respect to
`volume.restrict (Ioo 0 T)`. Then the map `fun time => viscousJetToCollisionTest hs hm hγ (u
time)` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. -/
theorem memLp_viscousJetToCollisionTest {s γ k T : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (hm : 1 ≤ (m₀ : ℝ)) (hγ : γ ≤ 1)
    {u : ℝ → WeightedJet 1 m₀ (k + 3 * (m₀ : ℝ))}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun time => viscousJetToCollisionTest hs hm hγ (u time)) 2
      (volume.restrict (Ioo 0 T)) := by
  exact ((viscousJetToCollisionTest (k := k) hs hm hγ).comp_memLp (hu.toLp _)).ae_eq
    (hu.coeFn_toLp.fun_comp _)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Spatial regularization by exhausting Fourier projections converges in
the time-integrated jet norm, including the full viscous velocity norm. -/
theorem tendsto_eLpNorm_spatialProjection_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {s k : ℝ} {m₀ : ℝ≥0} {u : X → WeightedJet s m₀ k} (hu : MemLp u 2 ν)
    (S : ℕ → Finset (Fin 3 → ℤ)) (hS : Tendsto S atTop atTop) :
    Tendsto (fun j => eLpNorm (fun time => (∑ n ∈ S j, (u time).spatialMode n) - u time) 2 ν)
      atTop (𝓝 0) := by
  classical
  have hcont (j : ℕ) :
      Continuous (fun f : WeightedJet s m₀ k => (∑ n ∈ S j, f.spatialMode n) - f) :=
    (continuous_finsetSum _ fun n _ => WeightedJet.continuous_spatialMode n).sub continuous_id
  refine tendsto_eLpNorm_zero_of_dominated (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fun j => (hcont j).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (hu.norm.const_mul (2 : ℝ))
    (fun j => ae_of_all _ fun time => ?_) (ae_of_all _ fun time => ?_)
  · have hh := (u time).norm_sum_spatialMode_le (S j)
    exact (norm_sub_le _ _).trans (by linarith)
  · have h := ((u time).hasSum_spatialMode).comp hS
    have ht : Tendsto (fun _ : ℕ => u time) atTop (𝓝 (u time)) := tendsto_const_nhds
    simpa only [sub_self, Function.comp_apply] using h.sub ht

end KineticTheory.Boltzmann.AMSY

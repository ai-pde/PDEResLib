import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.PureDissipationTest

/-!
# Extension to pure collision-energy tests

As for Proposition 4.3, the weighted estimate of Proposition 4.6 (p. 978) measures the test `h` only
by its non-isotropic norm `‖h‖_{B⁰₀}`. This file extends any continuous linear functional on the
plain collision graph that is bounded by the collision norm to tests of finite collision energy,
which need not be square integrable in the soft range.

## Main results

* `IsPowerLawNonCutoff.exists_pureCollisionTestValue`: every sequence converging to a pure energy
  test in the collision norm gives the same limit of the functional.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "I" => derivativeOrders 0 0

/-- The representative of a difference of plain graph elements is the difference of the
representatives. -/
private theorem plainCollisionGraph_rep_sub {K : CollisionKernel 3}
    (u v : PlainCollisionGraph K) {f g : Phase → ℝ}
    (hf : u.toEnergy.representative =ᵐ[volume] f) (hg : v.toEnergy.representative =ᵐ[volume] g) :
    (u - v).toEnergy.representative =ᵐ[volume] (f - g) := by
  let a : PhaseDerivativeIndex I := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  rw [← plainCollisionGraph_component_eq (u - v) a, map_sub]
  change ⇑(u.toEnergy.components a - v.toEnergy.components a) =ᵐ[volume] f - g
  exact (Lp.coeFn_sub _ _).trans (by
    rw [plainCollisionGraph_component_eq u a, plainCollisionGraph_component_eq v a]
    exact hf.sub hg)

/-- A functional bounded by `A` times the collision norm is Lipschitz with respect to the collision
energy of the difference of representatives. -/
private theorem enorm_sub_pairing_le {K : CollisionKernel 3}
    (F : PlainCollisionGraph K →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ w, ‖F w‖ ≤ A * phaseCollisionNorm w)
    {u v : PlainCollisionGraph K} {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (huf : u.toEnergy.representative =ᵐ[volume] f) (hvg : v.toEnergy.representative =ᵐ[volume] g) :
    ‖F u - F v‖ₑ ≤ ENNReal.ofReal A * sliceDissipation K (f - g) ^ (1 / 2 : ℝ) := by
  rw [← map_sub]
  have h := ENNReal.ofReal_le_ofReal (hF (u - v))
  rw [ENNReal.ofReal_mul hA, ofReal_norm] at h
  unfold phaseCollisionNorm at h
  rwa [ofReal_norm, plainCollisionGraph_norm_eq _ (hf.sub hg)
    (plainCollisionGraph_rep_sub u v huf hvg)] at h

/-- Two sequences converging to the same test in collision energy have asymptotically equal values
under a collision-bounded functional. This gives independence of the approximation. -/
private theorem tendsto_plainTestDist
    {K : CollisionKernel 3} (F : PlainCollisionGraph K →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ w, ‖F w‖ ≤ A * phaseCollisionNorm w) {f : Phase → ℝ} (hf : Measurable f)
    {ι : Type*} {l : Filter ι} {u₁ u₂ : ι → PlainCollisionGraph K}
    {f₁ f₂ : ι → Phase → ℝ} (h₁ : ∀ n, Measurable (f₁ n)) (h₂ : ∀ n, Measurable (f₂ n))
    (hu₁ : ∀ n, (u₁ n).toEnergy.representative =ᵐ[volume] f₁ n)
    (hu₂ : ∀ n, (u₂ n).toEnergy.representative =ᵐ[volume] f₂ n)
    (ht₁ : Tendsto (fun n => sliceDissipation K (f₁ n - f)) l (𝓝 0))
    (ht₂ : Tendsto (fun n => sliceDissipation K (f₂ n - f)) l (𝓝 0)) :
    Tendsto (fun n => dist (F (u₁ n)) (F (u₂ n))) l (𝓝 0) := by
  have ht := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0)
  have hbound (n : ι) : ‖F (u₁ n) - F (u₂ n)‖ₑ ≤ ENNReal.ofReal A *
      (sliceDissipation K (f₁ n - f) ^ (1 / 2 : ℝ) +
        sliceDissipation K (f₂ n - f) ^ (1 / 2 : ℝ)) := by
    exact (enorm_sub_pairing_le F hA hF (h₁ n) (h₂ n) (hu₁ n) (hu₂ n)).trans
      (mul_le_mul' le_rfl (sliceRoot_sub_le (h₁ n) (h₂ n) hf))
  have hR := ENNReal.Tendsto.const_mul ((ht.comp ht₁).add (ht.comp ht₂))
    (a := ENNReal.ofReal A) (Or.inr ENNReal.ofReal_ne_top)
  simp only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), zero_add, mul_zero] at hR
  have hE := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
    (fun _ => bot_le) hbound
  simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_enorm, dist_eq_norm] using
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hE)

/-- Any sequence converging to a pure-energy test in the collision norm
gives the same pairing, even if the limit lacks ordinary L². -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_pureCollisionTestValue
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (F : PlainCollisionGraph K →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ w, ‖F w‖ ≤ A * phaseCollisionNorm w)
    {f : Phase → ℝ} (hf : Measurable f) (hD : sliceDissipation K f ≠ ⊤) :
    ∃ z : ℝ,
      ‖z‖ₑ ≤ ENNReal.ofReal A * sliceDissipation K f ^ (1 / 2 : ℝ) ∧
      ∀ (u : ℕ → PlainCollisionGraph K) (fₙ : ℕ → Phase → ℝ),
        (∀ n, Measurable (fₙ n)) →
        (∀ n, (u n).toEnergy.representative =ᵐ[volume] fₙ n) →
        Tendsto (fun n => sliceDissipation K (fₙ n - f)) atTop (𝓝 0) →
        Tendsto (fun n => F (u n)) atTop (𝓝 z) := by
  obtain ⟨hv, hvt⟩ := hK.velocityCutoff_approximation_pureDissipation hf hD
  let g (n : ℕ) := velocityCutoff n * f
  choose v hvg _ using fun n => exists_plainCollisionGraph (K := K)
    (hv n).1 (hv n).2.1 (hv n).2.2
  have hg (n : ℕ) : Measurable (g n) := (hv n).1
  have hc : CauchySeq (fun n => F (v n)) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    rw [← prod_atTop_atTop_eq]
    exact tendsto_plainTestDist F hA hF hf
      (u₁ := fun m : ℕ × ℕ => v m.1) (u₂ := fun m => v m.2)
      (fun m : ℕ × ℕ => hg m.1) (fun m => hg m.2)
      (fun m => hvg m.1) (fun m => hvg m.2) (hvt.comp tendsto_fst) (hvt.comp tendsto_snd)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, ?_, fun u fₙ hfm hum hft => ?_⟩
  · have hW (n : ℕ) : ‖F (v n)‖ₑ ≤ ENNReal.ofReal A *
        sliceDissipation K (g n) ^ (1 / 2 : ℝ) := by
      have h := ENNReal.ofReal_le_ofReal (hF (v n))
      unfold phaseCollisionNorm at h
      rwa [ENNReal.ofReal_mul hA, ofReal_norm, ofReal_norm, plainCollisionGraph_norm_eq _ (hg n)
        (hvg n)] at h
    have ht := tendsto_sliceRoot_of_tendsto_sub hf hD hg hvt
    exact le_of_tendsto_of_tendsto (continuous_enorm.tendsto _ |>.comp hz)
      (ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)) (Eventually.of_forall hW)
  · apply tendsto_iff_dist_tendsto_zero.2
    have h := (tendsto_plainTestDist F hA hF hf hfm hg hum hvg hft hvt).add
      (tendsto_iff_dist_tendsto_zero.1 hz)
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)

end KineticTheory.Boltzmann.AMUXY.JFA

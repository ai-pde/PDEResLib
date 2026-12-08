import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CoreBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.TestLinearity

/-!
# Continuity of the physical pairing on the spatial solution graph

The physical weak equation of (1.3) contains the undifferentiated collision pairing
`∫ (Γ(f(x, ·), g(x, ·)), h(x, ·))_{L²_v} dx` of the order-zero fields. This file defines it on the
spatial dissipation graph (`N ≥ 3`), bounds its integrand by the order-zero case of Proposition 4.3,
and shows that it is continuous in each slot and agrees with the paper's pairing on measurable
representatives.

## Main results

* `rawSpatialField`: the order-zero field stored in the spatial graph.
* `spatialPhysicalGraphPairing`: the integrated pairing on the graph.
* `continuous_spatialPhysicalGraphPairing_slot`: continuity in each argument.
* `spatialPhysicalGraphPairing_eq_physical`: agreement with the physical pairing.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "wt" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (wt ∘ (fun _ => 0))
local notation "V" => Vel 3

/-- The order-zero coordinate of the spatial index set. -/
private def zeroIndex (N : ℕ) : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩

/-- The order-zero field stored by the pure spatial solution graph. -/
def rawSpatialField {K : CollisionKernel 3} {N : ℕ} (u : W K N) : Phase → ℝ :=
  u.toEnergy.components (zeroIndex N)

/-- The order-zero field of a graph element is measurable. -/
theorem rawSpatialField_measurable {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    Measurable (rawSpatialField u) := (Lp.stronglyMeasurable _).measurable

/-- The order-zero field lies in ordinary L² and has finite collision energy. -/
theorem rawSpatialField_finite {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    MemLp (rawSpatialField u) 2 volume ∧ sliceDissipation K (rawSpatialField u) ≠ ⊤ := by
  refine ⟨Lp.memLp _, ?_⟩
  apply ne_top_of_le_ne_top u.finite_dissipation
  unfold phaseDissipation
  exact Finset.single_le_sum (f := fun a => sliceDissipation K (u.toEnergy.components a))
    (fun _ _ => bot_le) (Finset.mem_univ (zeroIndex N))

/-- The order-zero field is the zeroth spatial component of the unit-weight graph. -/
private theorem rawSpatialField_eq_component {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    rawSpatialField u = spatialComponents (spatialUnitGraph u).toEnergy 0 := by
  rw [show (0 : PhaseMultiIndex 3 3) = (zeroIndex N).val from rfl, spatialComponents_apply,
    (spatialUnitGraph_invariant u).1]
  rfl

/-- The order-zero field of a difference is the difference of the fields almost everywhere. -/
theorem rawSpatialField_sub {K : CollisionKernel 3} {N : ℕ} (u v : W K N) :
    rawSpatialField (u - v) =ᵐ[volume] rawSpatialField u - rawSpatialField v := by
  exact Lp.coeFn_sub (u.toEnergy.components (zeroIndex N))
    (v.toEnergy.components (zeroIndex N))

/-- The zero bracket weight leaves the stored field unchanged. -/
theorem rawSpatialField_eq_representative {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    rawSpatialField u = u.toEnergy.representative := by
  funext z
  change rawSpatialField u z = phaseComponentRepresentative _ _ (zeroIndex N).val z
  rw [phaseComponentRepresentative_apply]
  change _ = (bracket z.2 ^ (0 : ℝ))⁻¹ * rawSpatialField u z
  rw [Real.rpow_zero, inv_one, one_mul]

/-- The undifferentiated velocity pairing integrated over position, on the
spatial energy graph used for the local solution. -/
def spatialPhysicalGraphPairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (u : Fin 3 → W K N) : ℝ :=
  spatialCollisionPairing hK hγ (rawSpatialField (u 0)) (rawSpatialField (u 1))
    (rawSpatialField (u 2))

/-- The integrand of the physical pairing satisfies `∫ |integrand| dx ≤ C ∏ᵢ ‖uᵢ‖_W`. This is the
order-zero case of the component bound of Proposition 4.3 and uses `N ≥ 3`. -/
private theorem exists_spatialPhysicalGraphIntegrand_bound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Fin 3 → W K N,
      let f := rawSpatialField ∘ u
      (∫⁻ x : V, ‖spatialCollisionIntegrand hK hγ (f 0) (f 1) (f 2) x‖ₑ) ≤
        C * ∏ i, ‖u i‖ₑ := by
  obtain ⟨C, hC, hbound⟩ := hK.exists_spatialCollisionPairing_components_le hsoft hγ
  refine ⟨2 * C, by finiteness, fun u => ?_⟩
  intro f
  have h₃ : sliceDissipation K (f 2) ^ (1 / 2 : ℝ) ≤ ‖u 2‖ₑ := by
    have h := ENNReal.rpow_le_rpow ((Finset.single_le_sum
      (f := fun a => sliceDissipation K ((u 2).toEnergy.components a))
      (fun _ _ => bot_le) (Finset.mem_univ (zeroIndex N))) :
      sliceDissipation K (f 2) ≤ phaseDissipation K (u 2).toEnergy)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    change sliceDissipation K (f 2) ^ (1 / 2 : ℝ) ≤
      phaseDissipation K (u 2).toEnergy ^ (1 / 2 : ℝ) at h
    rw [phaseDissipation_root_eq_coordinates] at h
    exact h.trans (by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le _ (u 2).coordinates))
  have hW (v : W K N) :
      phaseDissipation K (spatialUnitGraph v).toEnergy ^ (1 / 2 : ℝ) ≤ ‖v‖ₑ := by
    rw [phaseDissipation_root_eq_coordinates, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((spatialUnitGraph_invariant v).2.2.trans_le
      (WithLp.norm_snd_le _ v.coordinates))
  have hE (v : W K N) : ‖(spatialUnitGraph v).toEnergy‖ₑ ≤ ‖v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, (spatialUnitGraph_invariant v).2.1]
    exact ENNReal.ofReal_le_ofReal v.norm_toEnergy_le
  have hi := hbound hN (spatialUnitGraph (u 0)) (spatialUnitGraph (u 1)) (zeroIndex N) (zeroIndex N)
    (by simp [zeroIndex]) (rawSpatialField_measurable (u 2)) (rawSpatialField_finite (u 2)).1
    (rawSpatialField_finite (u 2)).2
  have h₀ (j : Fin 3) : f j = spatialComponents (spatialUnitGraph (u j)).toEnergy 0 :=
    rawSpatialField_eq_component (u j)
  rw [h₀ 0, h₀ 1]
  refine hi.trans ((mul_le_mul' (mul_le_mul_right (add_le_add
    (mul_le_mul' (hE (u 0)) (hW (u 1))) (mul_le_mul' (hW (u 0)) (hE (u 1)))) _) h₃).trans_eq ?_)
  simp only [Fin.prod_univ_three, ← two_mul]
  ac_rfl

/-- The integrand of the physical pairing is integrable in position. -/
private theorem spatialPhysicalGraphIntegrand_integrable {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (u : Fin 3 → W K N) :
    let f := rawSpatialField ∘ u
    Integrable (spatialCollisionIntegrand hK hγ (f 0) (f 1) (f 2)) volume := by
  intro f
  obtain ⟨C, hC, hBound⟩ := exists_spatialPhysicalGraphIntegrand_bound hK hsoft hγ hN
  exact ⟨aestronglyMeasurable_spatialCollisionIntegrand hK hγ
    (rawSpatialField_measurable _) (rawSpatialField_measurable _) (rawSpatialField_measurable _)
    (rawSpatialField_finite _).1 (rawSpatialField_finite _).1 (rawSpatialField_finite _).1
    (rawSpatialField_finite _).2 (rawSpatialField_finite _).2 (rawSpatialField_finite _).2,
    hasFiniteIntegral_iff_enorm.mpr ((hBound u).trans_lt (by
      rw [Fin.prod_univ_three]
      finiteness))⟩

/-- The physical pairing is additive (in the subtraction form) in each of its three slots. -/
private theorem spatialPhysicalGraphPairing_sub_slot {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (F : Fin 3 → W K N) (i : Fin 3) (u v : W K N) :
    let B := spatialPhysicalGraphPairing hK hγ
    B (Function.update F i (u - v)) = B (Function.update F i u) - B (Function.update F i v) := by
  intro B
  let R := rawSpatialField ∘ F
  have he (w : W K N) : rawSpatialField ∘ Function.update F i w =
      Function.update R i (rawSpatialField w) := by
    funext j
    by_cases hj : j = i <;> simp [R, hj]
  have hI (w : W K N) :
      let G := Function.update R i (rawSpatialField w)
      Integrable (spatialCollisionIntegrand hK hγ (G 0) (G 1) (G 2)) volume := by
    simp only [← he w]
    exact spatialPhysicalGraphIntegrand_integrable hK hsoft hγ hN (Function.update F i w)
  have hs := spatialCollisionPairing_sub_slot hK hγ R i
    (rawSpatialField_measurable u) (rawSpatialField_measurable v)
    (rawSpatialField_finite u).1 (rawSpatialField_finite v).1
    (rawSpatialField_finite u).2 (rawSpatialField_finite v).2
    (fun w hw => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hI u
      · exact hI v)
  change B (Function.update F i (u - v)) = _
  let P (g : Fin 3 → Phase → ℝ) := spatialCollisionPairing hK hγ (g 0) (g 1) (g 2)
  change P (rawSpatialField ∘ Function.update F i (u - v)) =
    P (rawSpatialField ∘ Function.update F i u) - P (rawSpatialField ∘ Function.update F i v)
  rw [he u, he v]
  refine Eq.trans ?_ hs
  let G := Function.update F i (u - v)
  let S := Function.update R i (rawSpatialField u - rawSpatialField v)
  refine spatialCollisionPairing_congr_ae hK hγ
    (f := rawSpatialField ∘ G) (g := S) (fun _ => rawSpatialField_measurable _)
    (fun j => ?_) (fun _ => (rawSpatialField_finite _).1)
    (fun _ => (rawSpatialField_finite _).2) (fun j => ?_)
  · by_cases hj : j = i
    · subst j
      simpa [S] using (rawSpatialField_measurable u).sub (rawSpatialField_measurable v)
    · simpa [S, R, hj] using rawSpatialField_measurable (F j)
  · by_cases hj : j = i
    · subst j
      simpa [G, S] using rawSpatialField_sub u v
    · simp [G, S, R, hj]

/-- The physical pairing is continuous in each of its graph arguments. -/
theorem continuous_spatialPhysicalGraphPairing_slot {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (F : Fin 3 → W K N) (i : Fin 3) :
    Continuous (fun u => spatialPhysicalGraphPairing hK hγ (Function.update F i u)) := by
  obtain ⟨C, hC, hB⟩ := exists_spatialPhysicalGraphIntegrand_bound hK hsoft hγ hN
  let c := C * ∏ j ∈ Finset.univ.erase i, ‖F j‖ₑ
  have hc : c ≠ ⊤ := by
    unfold c
    exact ENNReal.mul_ne_top hC (ENNReal.prod_ne_top fun _ _ => enorm_ne_top)
  suffices LipschitzWith c.toNNReal
      (fun u => spatialPhysicalGraphPairing hK hγ (Function.update F i u)) from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_
  simp only [dist_eq_norm, ← spatialPhysicalGraphPairing_sub_slot hK hsoft hγ hN F i]
  have hb := hB (Function.update F i (u - v))
  have hh := (enorm_integral_le_lintegral_enorm _).trans hb
  have he : C * ∏ j, ‖Function.update F i (u - v) j‖ₑ = c * ‖u - v‖ₑ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    rw [Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
    dsimp [c]
    ac_rfl
  rw [he, ← ENNReal.coe_toNNReal hc] at hh
  simpa only [spatialPhysicalGraphPairing, spatialCollisionPairing, Function.comp_apply,
    ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) hh

/-- The graph value agrees with the paper's physical pairing on any measurable
representatives of its three ordinary velocity fields. -/
theorem spatialPhysicalGraphPairing_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (u : Fin 3 → W K N) (g : Fin 3 → Phase → ℝ)
    (hg : ∀ i, Measurable (g i))
    (he : ∀ i, (u i).toEnergy.representative =ᵐ[volume] g i) :
    spatialPhysicalGraphPairing hK hγ u = physicalPhaseCollision K (g 0) (g 1) (g 2) := by
  let f := rawSpatialField ∘ u
  have hfg (i : Fin 3) : f i =ᵐ[volume] g i := by
    exact (EventuallyEq.of_eq (rawSpatialField_eq_representative (u i))).trans (he i)
  have h₂ (i : Fin 3) := (rawSpatialField_finite (u i)).1.ae_eq (hfg i)
  have hD (i : Fin 3) : sliceDissipation K (g i) ≠ ⊤ := by
    have hm : Measurable (f i) := rawSpatialField_measurable (u i)
    rw [sliceDissipation_eq_eLpNorm_sq K (hg i),
      ← eLpNorm_congr_ae (phaseCollisionVector_congr_ae K (hfg i)),
      ← sliceDissipation_eq_eLpNorm_sq K hm]
    exact (rawSpatialField_finite (u i)).2
  exact (spatialCollisionPairing_congr_ae hK hγ (fun _ => rawSpatialField_measurable _) hg
    (fun _ => (rawSpatialField_finite _).1) (fun _ => (rawSpatialField_finite _).2) hfg).trans
    (hK.spatialCollisionPairing_eq_physical hγ g hg h₂ hD)

end KineticTheory.Boltzmann.AMUXY.JFA

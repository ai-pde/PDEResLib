import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedMomentSplit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.SpatialProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.TestLinearity

/-!
# Coordinate evaluation of the spatial energy form

The proof of (6.11) (p. 996) begins with `(∂^α_x Γ(g, g), ∂^α_x g) = (∂^α_x Γ(g, g), ∂^α_x g₂)`,
because `Γ(g, g)` is orthogonal to the null space `N` of collision invariants, and then expands
`∂^α_x Γ(g, g)` by the spatial Leibniz rule. This file provides both steps on the spatial
dissipation graph: the continuous spatial energy form equals an explicit Leibniz sum of integrated
velocity pairings of graph components, and every term of that sum vanishes when the test is the
macroscopic part of a graph element.

## Main results

* `IsPowerLawNonCutoff.exists_spatialGraphComponent_integrand_bound`: integrability of one Leibniz
  term.
* `spatialComponentGraphPairing`, `spatialLeibnizIndices`, `spatialEnergyGraphPairing`: the Leibniz
  sum.
* `spatialEnergyCollisionForm_eq_graphPairing`: the continuous energy form is the Leibniz sum.
* `spatialEnergyGraphPairing_macro_eq_zero`: the macroscopic part of the test does not contribute.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "I" => PhaseDerivativeIndex
local notation "Ix" => fun N => I (derivativeOrders N 0)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))
local notation "C" => smoothCollisionCore

/-- Whether expressed with the unit weight or the zero bracket exponent,
the spatial derivative is the same L² representative. -/
theorem AMUXY.JFA.spatialComponents_spatialUnitGraph {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : Ix N) :
    spatialComponents (spatialUnitGraph u).toEnergy a.val = u.toEnergy.components a := by
  rw [spatialComponents_apply _ a, (spatialUnitGraph_invariant u).1]

/-- Each stored spatial derivative lies in the ordinary phase graph. -/
theorem AMUXY.JFA.finite_spatialGraphComponent {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : Ix N) :
    Measurable (u.toEnergy.components a : Phase → ℝ) ∧
      MemLp (u.toEnergy.components a : Phase → ℝ) 2 volume ∧
      sliceDissipation K (u.toEnergy.components a) ≠ ⊤ := by
  exact ⟨(Lp.stronglyMeasurable _).measurable, Lp.memLp _,
    ne_top_of_le_ne_top u.finite_dissipation (Finset.single_le_sum
      (f := fun b => sliceDissipation K (u.toEnergy.components b))
      (fun _ _ => bot_le) (Finset.mem_univ a))⟩

/-- The energy norm of the unit-weight description is bounded by the graph norm. -/
private theorem AMUXY.JFA.enorm_spatialUnitGraph_energy_le {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) : ‖(spatialUnitGraph u).toEnergy‖ₑ ≤ ‖u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, (spatialUnitGraph_invariant u).2.1]
  exact ENNReal.ofReal_le_ofReal u.norm_toEnergy_le

/-- The dissipation of the unit-weight description is bounded by the graph norm. -/
private theorem AMUXY.JFA.enorm_spatialUnitGraph_dissipation_le {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) : phaseDissipation K (spatialUnitGraph u).toEnergy ^ (1 / 2 : ℝ) ≤ ‖u‖ₑ := by
  rw [phaseDissipation_root_eq_coordinates, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((spatialUnitGraph_invariant u).2.2.trans_le
    (WithLp.norm_snd_le _ u.coordinates))

/-- The spatial integrand for one admissible Leibniz term is integrable
and controlled by the product of graph norms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialGraphComponent_integrand_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {N : ℕ}, 3 ≤ N →
      ∀ (a b c : Ix N), (∑ j, (a.val + b.val) j) ≤ N → ∀ u : Fin 3 → W K N,
      let F := ![(u 0).toEnergy.components a, (u 1).toEnergy.components b,
        (u 2).toEnergy.components c]
      let Q := spatialCollisionIntegrand hK hγ (F 0) (F 1) (F 2)
      Integrable Q volume ∧ (∫⁻ x, ‖Q x‖ₑ) ≤ B * ∏ j, ‖u j‖ₑ := by
  obtain ⟨B, hB, hBound⟩ := hK.exists_spatialCollisionPairing_components_le hsoft hγ
  refine ⟨2 * B, by finiteness, fun {N} hN a b c hab u => ?_⟩
  intro F Q
  have hf := finite_spatialGraphComponent (u 0) a
  have hg := finite_spatialGraphComponent (u 1) b
  have hh := finite_spatialGraphComponent (u 2) c
  have hRoot : sliceDissipation K ((u 2).toEnergy.components c) ^ (1 / 2 : ℝ) ≤ ‖u 2‖ₑ := by
    rw [← spatialComponents_spatialUnitGraph (u 2) c]
    exact (ENNReal.rpow_le_rpow (sliceDissipation_spatialComponents_le (spatialUnitGraph (u 2)) c)
      (by norm_num)).trans (enorm_spatialUnitGraph_dissipation_le (u 2))
  have h := hBound hN (spatialUnitGraph (u 0)) (spatialUnitGraph (u 1)) a b hab hh.1 hh.2.1 hh.2.2
  rw [spatialComponents_spatialUnitGraph, spatialComponents_spatialUnitGraph] at h
  have hQ : (∫⁻ x, ‖Q x‖ₑ) ≤ (2 * B) * ∏ j, ‖u j‖ₑ := by
    refine h.trans ((mul_le_mul' (mul_le_mul_right (add_le_add
      (mul_le_mul' (enorm_spatialUnitGraph_energy_le (u 0))
        (enorm_spatialUnitGraph_dissipation_le (u 1)))
      (mul_le_mul' (enorm_spatialUnitGraph_dissipation_le (u 0))
        (enorm_spatialUnitGraph_energy_le (u 1)))) _) hRoot).trans_eq ?_)
    simp only [Fin.prod_univ_three, ← two_mul]
    ac_rfl
  exact ⟨⟨aestronglyMeasurable_spatialCollisionIntegrand hK hγ hf.1 hg.1 hh.1 hf.2.1 hg.2.1
    hh.2.1 hf.2.2 hg.2.2 hh.2.2, hasFiniteIntegral_iff_enorm.mpr
      (hQ.trans_lt (by rw [Fin.prod_univ_three]; finiteness))⟩, hQ⟩

/-- The velocity pairing at three specified spatial derivative coordinates. -/
def AMUXY.JFA.spatialComponentGraphPairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (a : Fin 3 → Ix N) (u : Fin 3 → W K N) : ℝ :=
  let F (j : Fin 3) := ((u j).toEnergy.components (a j) : Phase → ℝ)
  spatialCollisionPairing hK hγ (F 0) (F 1) (F 2)

/-- The component pairing is additive (in the subtraction form) in each of its three slots. -/
private theorem AMUXY.JFA.spatialComponentGraphPairing_sub_slot {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Fin 3 → Ix N) (ha : (∑ j, ((a 0).val + (a 1).val) j) ≤ N)
    (u : Fin 3 → W K N) (i : Fin 3) (v w : W K N) :
    let F := spatialComponentGraphPairing hK hγ a
    F (Function.update u i (v - w)) = F (Function.update u i v) - F (Function.update u i w) := by
  intro F
  let U (j : Fin 3) := ((u j).toEnergy.components (a j) : Phase → ℝ)
  let R (u : W K N) := (u.toEnergy.components (a i) : Phase → ℝ)
  let A (z : W K N) (j : Fin 3) :=
    ((Function.update u i z j).toEnergy.components (a j) : Phase → ℝ)
  let P (f : Fin 3 → Phase → ℝ) := spatialCollisionPairing hK hγ (f 0) (f 1) (f 2)
  have hA (z : W K N) : A z = Function.update U i (R z) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [A, R]
    · simp [A, U, h]
  obtain ⟨_, _, hBound⟩ := hK.exists_spatialGraphComponent_integrand_bound hsoft hγ
  have hI (z : W K N) : Integrable
      (spatialCollisionIntegrand hK hγ (A z 0) (A z 1) (A z 2)) volume :=
    (hBound hN (a 0) (a 1) (a 2) ha (Function.update u i z)).1
  have hv := finite_spatialGraphComponent v (a i)
  have hw := finite_spatialGraphComponent w (a i)
  have hsub := spatialCollisionPairing_sub_slot hK hγ U i hv.1 hw.1 hv.2.1 hw.2.1 hv.2.2 hw.2.2
    (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · simpa only [hA] using hI v
      · simpa only [hA] using hI w)
  change P (A (v - w)) = P (A v) - P (A w)
  rw [hA v, hA w]
  refine Eq.trans ?_ hsub
  let B := Function.update U i (R v - R w)
  have hF (j : Fin 3) := finite_spatialGraphComponent (Function.update u i (v - w) j) (a j)
  refine spatialCollisionPairing_congr_ae hK hγ (f := A (v - w)) (g := B)
    (fun j => (hF j).1) (fun j => ?_) (fun j => (hF j).2.1) (fun j => (hF j).2.2)
    (fun j => ?_)
  · by_cases h : j = i
    · subst j
      simpa [B, R] using hv.1.sub hw.1
    · simpa [B, U, h] using (finite_spatialGraphComponent (u j) (a j)).1
  · rw [hA]
    by_cases h : j = i
    · subst j
      simp only [B, Function.update_self]
      change ((v.toEnergy.components (a i) - w.toEnergy.components (a i) : PhaseL2 3 3) :
        Phase → ℝ) =ᵐ[volume] R v - R w
      exact Lp.coeFn_sub _ _
    · simp [B, h]

/-- The component pairing is continuous in each slot, by the bound of
`exists_spatialGraphComponent_integrand_bound`. -/
private theorem AMUXY.JFA.continuous_spatialComponentGraphPairing_slot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Fin 3 → Ix N) (ha : (∑ j, ((a 0).val + (a 1).val) j) ≤ N)
    (u : Fin 3 → W K N) (i : Fin 3) :
    Continuous (fun z => spatialComponentGraphPairing hK hγ a (Function.update u i z)) := by
  obtain ⟨B, hB, hBound⟩ := hK.exists_spatialGraphComponent_integrand_bound hsoft hγ
  let c := B * ∏ j ∈ Finset.univ.erase i, ‖u j‖ₑ
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top hB (ENNReal.prod_ne_top fun _ _ => enorm_ne_top)
  suffices LipschitzWith c.toNNReal
      (fun z => spatialComponentGraphPairing hK hγ a (Function.update u i z)) from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr fun v w => ?_
  simp only [dist_eq_norm, ← spatialComponentGraphPairing_sub_slot hK hsoft hγ hN a ha u i]
  have h : ‖spatialComponentGraphPairing hK hγ a (Function.update u i (v - w))‖ₑ ≤
      B * ∏ j, ‖Function.update u i (v - w) j‖ₑ :=
    (enorm_integral_le_lintegral_enorm _).trans
      (hBound hN (a 0) (a 1) (a 2) ha (Function.update u i (v - w))).2
  have he : B * ∏ j, ‖Function.update u i (v - w) j‖ₑ = c * ‖v - w‖ₑ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    rw [Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
    unfold c
    ac_rfl
  rw [he, ← ENNReal.coe_toNNReal hc] at h
  simpa only [spatialComponentGraphPairing, spatialCollisionPairing, ENNReal.toReal_mul,
    ENNReal.coe_toReal, toReal_enorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) h

/-- The input and test coordinates associated with a term of the
spatial Leibniz expansion. -/
def AMUXY.JFA.spatialLeibnizIndices {N : ℕ} (a : Ix N)
    (b : ↥(Finset.Iic a.val)) : Fin 3 → Ix N :=
  ![⟨b.val, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp b.property) a.property⟩,
    ⟨a.val - b.val, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩, a]

/-- Every Leibniz term fits the total order of the spatial graph. -/
theorem AMUXY.JFA.spatialLeibnizIndices_total {N : ℕ} (a : Ix N)
    (b : ↥(Finset.Iic a.val)) :
    (∑ j, ((spatialLeibnizIndices a b 0).val + (spatialLeibnizIndices a b 1).val) j) ≤ N := by
  have he (j) : b.val j + (a.val - b.val) j = a.val j :=
    Nat.add_sub_of_le (Finset.mem_Iic.mp b.property j)
  simpa only [spatialLeibnizIndices, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, he]
    using a.property.1

/-- The exact Leibniz sum representing the spatial energy form on its
weak derivative graph. -/
def AMUXY.JFA.spatialEnergyGraphPairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (u : Fin 3 → W K N) : ℝ :=
  ∑ a : Ix N, ∑ b : ↥(Finset.Iic a.val), (phaseLeibnizCoefficient a.val b.val : ℝ) *
    spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a b) u

/-- The full Leibniz sum is continuous in each slot. -/
private theorem AMUXY.JFA.continuous_spatialEnergyGraphPairing_slot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (u : Fin 3 → W K N) (i : Fin 3) :
    Continuous (fun z => spatialEnergyGraphPairing hK hγ (Function.update u i z)) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_spatialComponentGraphPairing_slot hK hsoft hγ hN _
      (spatialLeibnizIndices_total a b) u i).const_mul _

/-- On smooth compactly supported inputs, the component pairing is the integrated collision form of
the classical spatial derivatives. -/
private theorem AMUXY.JFA.spatialComponentGraphPairing_smooth {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (a b c : Ix N) (f g h : C) :
    let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
    spatialComponentGraphPairing hK hγ ![a, b, c] ![L f, L g, L h] =
      spatialCollisionPairing hK hγ (spatialComponents (spatialUnitGraph (L f)).toEnergy a.val)
        (spatialComponents (spatialUnitGraph (L g)).toEnergy b.val) (smoothPhaseDerivatives h
          c.val) := by
  intro L
  rw [spatialComponents_spatialUnitGraph, spatialComponents_spatialUnitGraph]
  let U := ![(⇑((L f).toEnergy.components a) : Phase → ℝ), ⇑((L g).toEnergy.components b),
    ⇑((L h).toEnergy.components c)]
  let V := ![U 0, U 1, smoothPhaseDerivatives h c.val]
  have h₀ := finite_spatialGraphComponent (L f) a
  have h₁ := finite_spatialGraphComponent (L g) b
  have h₂ := finite_spatialGraphComponent (L h) c
  have hF (j : Fin 3) : Measurable (U j) ∧ MemLp (U j) 2 volume ∧
      sliceDissipation K (U j) ≠ ⊤ := by
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  refine spatialCollisionPairing_congr_ae hK hγ (f := U) (g := V)
    (fun j => (hF j).1) (fun j => ?_) (fun j => (hF j).2.1) (fun j => (hF j).2.2)
    (fun j => ?_)
  · fin_cases j
    · exact h₀.1
    · exact h₁.1
    · exact (smoothCollisionCoreDerivative c.val h).property.1.continuous.measurable
  · fin_cases j
    · rfl
    · rfl
    · exact smoothSpatial_component hK h c

/-- On smooth inputs, the Leibniz sum at one energy coordinate is the core energy term. -/
private theorem AMUXY.JFA.spatialEnergyGraphPairing_coordinate_smooth
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (a : Ix N) (f g h : C) :
    let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
    (∑ b : ↥(Finset.Iic a.val), (phaseLeibnizCoefficient a.val b.val : ℝ) *
      spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a b) ![L f, L g, L h]) =
      spatialEnergyCoreTerm hK a f g h := by
  intro L
  let P (b : PhaseMultiIndex 3 3) := (phaseLeibnizCoefficient a.val b : ℝ) *
    spatialCollisionPairing hK hγ (spatialComponents (spatialUnitGraph (L f)).toEnergy b)
      (spatialComponents (spatialUnitGraph (L g)).toEnergy (a.val - b)) (smoothPhaseDerivatives h
        a.val)
  have hR : spatialEnergyCoreTerm hK a f g h = ∑ b ∈ Finset.Iic a.val, P b :=
    spatialEnergyCoreTerm_eq_pairing hK hγ a f g h
  rw [hR, ← Finset.sum_coe_sort (f := P)]
  refine Finset.sum_congr rfl fun b _ => ?_
  let i := spatialLeibnizIndices a b
  have h := spatialComponentGraphPairing_smooth hK hγ (i 0) (i 1) a f g h
  have e : (![i 0, i 1, a] : Fin 3 → Ix N) = i := by
    funext j
    fin_cases j <;> rfl
  rw [e] at h
  exact congrArg ((phaseLeibnizCoefficient a.val b.val : ℝ) * ·) h

/-- On smooth inputs, the full Leibniz sum is the sum of the core energy terms. -/
private theorem AMUXY.JFA.spatialEnergyGraphPairing_smooth {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (N : ℕ) (f g h : C) :
    let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
    spatialEnergyGraphPairing hK hγ ![L f, L g, L h] =
      ∑ a : Ix N, spatialEnergyCoreTerm hK a f g h := by
  intro L
  unfold spatialEnergyGraphPairing
  exact Finset.sum_congr rfl fun a _ => spatialEnergyGraphPairing_coordinate_smooth hK hγ a f g h

/-- The continuous spatial energy form is the integrated Leibniz sum
on the same graph used by the local solution. -/
theorem AMUXY.JFA.spatialEnergyCollisionForm_eq_graphPairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hΓ : ∀ f g h : C,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix N, spatialEnergyCoreTerm hK a f g h)
    (u v w : W K N) :
    Γ u v w = spatialEnergyGraphPairing hK hγ ![u, v, w] := by
  let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
  let A := spatialEnergyGraphPairing hK hγ (N := N)
  have hL : DenseRange L := denseRange_spatialDissipationLinear hK hsoft N
  have hSlot (u : Fin 3 → W K N) (i : Fin 3) :
      Continuous (fun z => A (Function.update u i z)) :=
    continuous_spatialEnergyGraphPairing_slot hK hsoft hγ hN u i
  have hvec (u v w z : W K N) :
      Function.update (![u, v, w] : Fin 3 → W K N) 0 z = ![z, v, w] ∧
        Function.update (![u, v, w] : Fin 3 → W K N) 1 z = ![u, z, w] ∧
        Function.update (![u, v, w] : Fin 3 → W K N) 2 z = ![u, v, z] := by
    refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl
  have hg (f g : C) : Γ (L f) (L g) w = A ![L f, L g, w] := by
    have hCont : Continuous (fun z => A ![L f, L g, z]) := by
      simpa only [fun z => (hvec (L f) (L g) w z).2.2] using hSlot ![L f, L g, w] 2
    have hEq (h : C) : Γ (L f) (L g) (L h) = A ![L f, L g, L h] :=
      (hΓ f g h).trans (spatialEnergyGraphPairing_smooth hK hγ N f g h).symm
    exact congrFun (hL.equalizer (Γ (L f) (L g)).continuous hCont (funext hEq)) w
  have hf (f : C) : Γ (L f) v w = A ![L f, v, w] := by
    have hCont : Continuous (fun z => A ![L f, z, w]) := by
      simpa only [fun z => (hvec (L f) v w z).2.1] using hSlot ![L f, v, w] 1
    exact congrFun (hL.equalizer ((Γ (L f)).flip w).continuous hCont (funext (hg f))) v
  have hCont : Continuous (fun z => A ![z, v, w]) := by
    simpa only [fun z => (hvec u v w z).1] using hSlot ![u, v, w] 0
  have hΓc : Continuous (fun z => Γ z v w) :=
    (Γ.continuous.clm_apply continuous_const).clm_apply continuous_const
  exact congrFun (hL.equalizer hΓc hCont (funext hf)) u

/-- Collision invariance on a single Leibniz term: the pairings with the two inputs swapped add up
to zero when the test is a macroscopic field `(a + b·v + c|v|²) μ^{1/2}`. -/
private theorem AMUXY.JFA.spatialComponentGraphPairing_add_swap_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (a b c : Ix N) (u v w : W K N) :
    spatialComponentGraphPairing hK hγ ![a, b, c] ![u, v, spatialMacroPart hK w] +
      spatialComponentGraphPairing hK hγ ![b, a, c] ![v, u, spatialMacroPart hK w] = 0 := by
  let F := (u.toEnergy.components a : Phase → ℝ)
  let G := (v.toEnergy.components b : Phase → ℝ)
  let H := ((spatialMacroPart hK w).toEnergy.components c : Phase → ℝ)
  let P := phaseMacroProjection (w.toEnergy.components c)
  let xF := velocitySlice K F
  let xG := velocitySlice K G
  let xH := velocitySlice K H
  let B := hK.globalCollisionForm hγ
  have hH := finite_spatialGraphComponent (spatialMacroPart hK w) c
  have hp : ∀ᵐ x ∂(volume : Measure (Vel 3)),
      (fun v => H (x, v)) =ᵐ[volume] fun v => P (x, v) :=
    Measure.ae_ae_of_ae_prod (spatialMacroPart_component hK w c)
  have hEq : (fun x => B ![xF x, xG x, xH x]) =ᵐ[volume]
      fun x => -B ![xG x, xF x, xH x] := by
    filter_upwards [hp, ae_finite_velocity_section hH.1 hH.2.1 hH.2.2] with x hx h₂
    let Q := fun v => w.toEnergy.components c (x, v)
    let ψ := macroProjectionSchwartz Q
    have he : (xH x).toL2 = ψ.toLp 2 volume := by
      apply Lp.ext
      have hψ : (ψ : Vel 3 → ℝ) = fun v => P (x, v) := macroProjectionSchwartz_apply Q
      have hψ' : (ψ.toLp 2 volume : Vel 3 → ℝ) =ᵐ[volume] fun v => P (x, v) := by
        rw [← hψ]
        exact ψ.coeFn_toLp 2 volume
      exact h₂.2.2.trans (hx.trans hψ'.symm)
    have he' : xH x = hK.schwartzToVelocityDissipation ψ := velocityDissipation_ext_toL2 he
    rw [he']
    exact eq_neg_of_add_eq_zero_left
      (hK.globalCollisionForm_symmetric_eq_zero_of_macroProj hγ (xF x) (xG x) ψ
        (macroProjectionSchwartz_apply Q))
  change (∫ x, B ![xF x, xG x, xH x]) + (∫ x, B ![xG x, xF x, xH x]) = 0
  rw [integral_congr_ae hEq, integral_neg, neg_add_cancel]

/-- The involution `β ↦ α − β` of the Leibniz index set `{β ≤ α}`. -/
private def AMUXY.JFA.spatialLeibnizComplement {N : ℕ} (a : Ix N) :
    ↥(Finset.Iic a.val) ≃ ↥(Finset.Iic a.val) where
  toFun b := ⟨a.val - b.val, Finset.mem_Iic.mpr tsub_le_self⟩
  invFun b := ⟨a.val - b.val, Finset.mem_Iic.mpr tsub_le_self⟩
  left_inv b := Subtype.ext (tsub_tsub_cancel_of_le (Finset.mem_Iic.mp b.property))
  right_inv b := Subtype.ext (tsub_tsub_cancel_of_le (Finset.mem_Iic.mp b.property))

/-- The Leibniz coefficients are symmetric: `C(α, α − β) = C(α, β)`. -/
private theorem AMUXY.JFA.phaseLeibnizCoefficient_complement
    {N : ℕ} (a : Ix N) (b : ↥(Finset.Iic a.val)) :
    phaseLeibnizCoefficient a.val (a.val - b.val) = phaseLeibnizCoefficient a.val b.val := by
  unfold phaseLeibnizCoefficient
  exact Finset.prod_congr rfl fun i _ => Nat.choose_symm (Finset.mem_Iic.mp b.property i)

/-- At one coordinate `α`, the Leibniz sum of `∂^α_x Γ(u, u)` tested against a macroscopic field
vanishes: pair the term `β` with the term `α − β` and use
`spatialComponentGraphPairing_add_swap_eq_zero`. -/
private theorem AMUXY.JFA.spatialEnergyGraphPairing_macro_eq_zero_coordinate
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (a : Ix N) (u w : W K N) :
    (∑ b : ↥(Finset.Iic a.val), (phaseLeibnizCoefficient a.val b.val : ℝ) *
      spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a b)
        ![u, u, spatialMacroPart hK w]) = 0 := by
  let P (b : ↥(Finset.Iic a.val)) := (phaseLeibnizCoefficient a.val b.val : ℝ) *
    spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a b) ![u, u, spatialMacroPart hK w]
  let e := spatialLeibnizComplement a
  have hp (b : ↥(Finset.Iic a.val)) : P (e b) = -P b := by
    let i := spatialLeibnizIndices a b
    have hI : spatialLeibnizIndices a (e b) = ![i 1, i 0, i 2] := by
      funext j
      fin_cases j
      · rfl
      · apply Subtype.ext
        exact tsub_tsub_cancel_of_le (Finset.mem_Iic.mp b.property)
      · rfl
    have hz := spatialComponentGraphPairing_add_swap_eq_zero hK hγ (i 0) (i 1) a u u w
    have he : (![i 0, i 1, a] : Fin 3 → Ix N) = i := by
      funext j
      fin_cases j <;> rfl
    have he' : (![i 1, i 0, a] : Fin 3 → Ix N) = ![i 1, i 0, i 2] := rfl
    rw [he, he'] at hz
    change ((phaseLeibnizCoefficient a.val (a.val - b.val) : ℝ)) *
      spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a (e b))
        ![u, u, spatialMacroPart hK w] = -P b
    rw [phaseLeibnizCoefficient_complement, hI, eq_neg_of_add_eq_zero_right hz, mul_neg]
  have h := e.sum_comp P
  simp only [hp, Finset.sum_neg_distrib] at h
  change (∑ b, P b) = 0
  linarith only [h]

/-- Every differentiated self-collision has zero contribution when
paired with the macroscopic part of a graph test. -/
theorem AMUXY.JFA.spatialEnergyGraphPairing_macro_eq_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (u w : W K N) :
    spatialEnergyGraphPairing hK hγ ![u, u, spatialMacroPart hK w] = 0 := by
  exact Finset.sum_eq_zero fun a _ => spatialEnergyGraphPairing_macro_eq_zero_coordinate hK hγ a u w

end KineticTheory.Boltzmann

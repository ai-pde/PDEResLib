import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinear
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.OrdinarySliceEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.PureSpatialEmbedding

/-! # Spatial derivative components and their velocity slice bounds

For the energy space with spatial derivatives only (Section 5 of [AMUXY12], with the norm of
`H^N(ℝ³_x; L²(ℝ³_v))` and the dissipation `X^N`), this file names the weak derivative components
`∂^α_x u` and proves the pointwise-in-`x` bounds used in Proposition 4.3. When two more spatial
derivatives are available, the Sobolev embedding `H²(ℝ³_x) ⊂ L^∞` and Lemma 4.2,
`sup_x |||f(x, ·)||| ≲ ‖f‖_{X²}`, bound the velocity sections of `∂^α_x u` uniformly in `x`.

## Main definitions

* `AMUXY.JFA.SpatialDissipationSpace K N`: the intersection of the spatial energy space with
  finite dissipation `∑_{|α| ≤ N} ∫ |||∂^α_x u(x, ·)|||² dx`.
* `AMUXY.JFA.spatialComponents u`: the weak derivative representatives `α ↦ ∂^α_x u`.

## Main results

* `AMUXY.JFA.eLpNorm_spatialComponents_le`, `AMUXY.JFA.sliceDissipation_spatialComponents_le`:
  each component is bounded by the energy and the dissipation.
* `IsPowerLawNonCutoff.exists_velocitySlice_spatialComponents_le`: for `|α| + 2 ≤ N`, almost every
  section satisfies `‖∂^α_x u(x, ·)‖_{L²_v} ≤ C ‖u‖` and `|||∂^α_x u(x, ·)||| ≤ C D(u)^{1/2}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex

/-- The real intersection (W) for the spatial-derivative branch: spatial derivatives up to order
`N`, no velocity derivatives, unit velocity weight. -/
abbrev AMUXY.JFA.SpatialDissipationSpace (K : CollisionKernel 3) (N : ℕ) :=
  PhaseDissipationSpace K (derivativeOrders N 0) (fun _ => ContinuousWeight.one ⊤)

/-- The sum of the orders in every phase-space coordinate. -/
private def AMUXY.JFA.totalOrder (a : Idx) : ℕ := ∑ i, a i

/-- The total order is additive. -/
private theorem AMUXY.JFA.totalOrder_add (a b : Idx) :
    totalOrder (a + b) = totalOrder a + totalOrder b := by
  simp only [totalOrder, Pi.add_apply, Finset.sum_add_distrib]

/-- The velocity order is additive. -/
private theorem AMUXY.JFA.velocityOrder_add (a b : Idx) :
    velocityOrder (a + b) = velocityOrder a + velocityOrder b := by
  simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]

/-- Weak spatial derivative representatives for the unweighted energy graph: the component of
index `α` is a representative of `∂^α_x u`, and zero outside the graph indices. -/
def AMUXY.JFA.spatialComponents {N : ℕ} (u : SpatialSobolevSpace N) :=
  phaseComponentRepresentative (fun _ => ContinuousWeight.one ⊤) u.components

/-- In the spatial branch the stored components have unit velocity weight. -/
theorem AMUXY.JFA.spatialComponents_apply {N : ℕ} (u : SpatialSobolevSpace N)
    (a : I (derivativeOrders N 0)) : spatialComponents u a.val = ⇑(u.components a) := by
  rw [spatialComponents, phaseComponentRepresentative_apply]
  funext z
  simp only [unweightPhase, ContinuousWeight.one_apply, inv_one, one_mul]

/-- Measurability holds for every component, including the zero extensions past the graph. -/
theorem AMUXY.JFA.measurable_spatialComponents {N : ℕ} (u : SpatialSobolevSpace N) (a : Idx) :
    Measurable (spatialComponents u a) := by
  by_cases ha : a ∈ (derivativeOrders N 0).indices
  · rw [spatialComponents_apply u ⟨a, ha⟩]
    exact (Lp.stronglyMeasurable _).measurable
  · rw [spatialComponents, phaseComponentRepresentative, dif_neg ha]
    exact measurable_zero

/-- Admissible derivatives lie in ordinary phase-space (L^2). -/
theorem AMUXY.JFA.memLp_spatialComponents {N : ℕ} (u : SpatialSobolevSpace N)
    (a : I (derivativeOrders N 0)) : MemLp (spatialComponents u a.val) 2 volume := by
  rw [spatialComponents_apply]
  exact Lp.memLp _

/-- The ordinary norm of one derivative is bounded by the spatial energy norm. -/
theorem AMUXY.JFA.eLpNorm_spatialComponents_le {N : ℕ} (u : SpatialSobolevSpace N)
    (a : I (derivativeOrders N 0)) : eLpNorm (spatialComponents u a.val) 2 volume ≤ ‖u‖ₑ := by
  rw [spatialComponents_apply, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.components a)

/-- The collision norm of one derivative is bounded by the entire spatial dissipation. -/
theorem AMUXY.JFA.sliceDissipation_spatialComponents_le {K : CollisionKernel 3} {N : ℕ}
    (u : SpatialDissipationSpace K N) (a : I (derivativeOrders N 0)) :
    sliceDissipation K (spatialComponents u.toEnergy a.val) ≤ phaseDissipation K u.toEnergy := by
  rw [spatialComponents_apply, phaseDissipation]
  exact Finset.single_le_sum (f := fun b : I (derivativeOrders N 0) =>
    sliceDissipation K (u.toEnergy.components b)) (fun _ _ => bot_le) (Finset.mem_univ a)

/-- The spatial derivative indices available after differentiating by an index of order at most
(N − 2) contain the entire order-two family of Lemma 4.2. -/
private theorem AMUXY.JFA.add_mem_spatialOrders {N : ℕ} {a b : Idx}
    (ha : a ∈ (derivativeOrders N 0).indices) (ha₂ : totalOrder a + 2 ≤ N)
    (hb : b ∈ (derivativeOrders 2 0).indices) : a + b ∈ (derivativeOrders N 0).indices := by
  change totalOrder a ≤ N ∧ velocityOrder a ≤ 0 at ha
  change totalOrder b ≤ 2 ∧ velocityOrder b ≤ 0 at hb
  change totalOrder (a + b) ≤ N ∧ velocityOrder (a + b) ≤ 0
  rw [totalOrder_add, velocityOrder_add]
  omega

/-- Restrict the weak derivative family of a low-order derivative to the next two orders. -/
private theorem AMUXY.JFA.hasPhaseWeakDerivatives_shift_spatial {N : ℕ} {a : Idx}
    (ha : a ∈ (derivativeOrders N 0).indices) (ha₂ : totalOrder a + 2 ≤ N)
    (u : SpatialSobolevSpace N) :
    HasPhaseWeakDerivatives (derivativeOrders 2 0) (fun b => spatialComponents u (a + b)) := by
  have hu := (mem_phaseSobolevGraph_iff _ u.components).1 u.ofGraph.property
  intro b i hb
  have hab := add_mem_spatialOrders ha ha₂ hb
  rw [← add_assoc] at hab
  simpa only [spatialComponents, add_assoc] using hu (a + b) i hab

/-- Lemma 4.2 and the ordinary spatial Sobolev embedding, applied to a component
with two spatial derivatives available in the graph. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_velocitySlice_spatialComponents_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ} (u : SpatialDissipationSpace K N)
      (a : I (derivativeOrders N 0)), (∑ i, a.val i) + 2 ≤ N →
      ∀ᵐ x ∂(volume : Measure V),
        velocitySliceL2 K (spatialComponents u.toEnergy a.val) x ≤ C * ‖u.toEnergy‖ₑ ∧
        velocitySliceDissipation K (spatialComponents u.toEnergy a.val) x ≤
          C * phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hOrdinary⟩ := exists_velocityL2_slice_le_spatialPartials
  obtain ⟨B, hB, hCollision⟩ := hK.exists_sliceEnergy_le_of_weakDerivatives hsoft
  let m := (Fintype.card (I (derivativeOrders 2 0)) : ℝ≥0∞)
  let C := (A * m) ^ (1 / 2 : ℝ) + (B * m) ^ (1 / 2 : ℝ)
  refine ⟨C, by dsimp [C, m]; finiteness, fun {N} u a ha₂ => ?_⟩
  let D (b : Idx) := spatialComponents u.toEnergy (a.val + b)
  let shift (b : I (derivativeOrders 2 0)) : I (derivativeOrders N 0) :=
    ⟨a.val + b.val, add_mem_spatialOrders a.property ha₂ b.property⟩
  have hD := hasPhaseWeakDerivatives_shift_spatial a.property ha₂ u.toEnergy
  have hmeas (b : Idx) : Measurable (D b) := measurable_spatialComponents _ _
  have h₂ (b : I (derivativeOrders 2 0)) : MemLp (D b.val) 2 volume :=
    memLp_spatialComponents _ (shift b)
  have hE (b : I (derivativeOrders 2 0)) : sliceDissipation K (D b.val) ≠ ⊤ :=
    ne_top_of_le_ne_top u.finite_dissipation (sliceDissipation_spatialComponents_le u (shift b))
  have he : D 0 = spatialComponents u.toEnergy a.val := by simp [D]
  let z : I (derivativeOrders 2 0) := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  filter_upwards [hOrdinary hD hmeas h₂, hCollision hD (fun b _ => hmeas b) (fun b hb => hE ⟨b,
    hb⟩),
    ae_velocitySliceL2_sq (hmeas 0) (h₂ z) (hE z),
    ae_velocitySliceDissipation_sq (hmeas 0) (h₂ z) (hE z)] with x hx hy hl hd
  rw [← he]
  have hLbound : velocitySliceL2 K (D 0) x ^ 2 ≤ (A * m) * ‖u.toEnergy‖ₑ ^ 2 := by
    rw [hl]
    refine hx.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m] using
      Finset.sum_le_sum (s := Finset.univ) fun b _ =>
        pow_le_pow_left' (eLpNorm_spatialComponents_le u.toEnergy (shift b)) 2
  have hDbound : velocitySliceDissipation K (D 0) x ^ 2 ≤
      (B * m) * phaseDissipation K u.toEnergy := by
    rw [hd]
    refine hy.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m] using
      Finset.sum_le_sum (s := Finset.univ) fun b _ =>
        sliceDissipation_spatialComponents_le u (shift b)
  have root {P Q : ℝ≥0∞} (hp : P ^ 2 ≤ Q) : P ≤ Q ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow hp (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
    exact h
  have hl' := root hLbound
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hl'
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hl'
  have hd' := root hDbound
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hd'
  exact ⟨hl'.trans (mul_le_mul_left le_self_add _), hd'.trans (mul_le_mul_left le_add_self _)⟩

end KineticTheory.Boltzmann

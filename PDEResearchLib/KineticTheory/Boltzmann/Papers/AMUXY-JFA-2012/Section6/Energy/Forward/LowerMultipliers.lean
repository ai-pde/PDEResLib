import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialComponents
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded velocity multipliers for the weaker spatial triple

Multiplication by a nonpositive power `⟨v⟩^p` is bounded on `L²` and, because it depends only on
velocity, maps the plain collision graph into itself. This file constructs these multipliers as
continuous linear maps; the graph version is obtained from the closed graph theorem.

## Main results

* `phaseMultiplyL2`: a bounded measurable multiplier on `L²(ℝ⁶)`.
* `plainFieldL2`, `plainFieldL2_injective`: the `L²` coordinate of the plain graph.
* `plainGraphBracketMul`, `plainGraphBracketMul_representative`: multiplication by `⟨v⟩^p` on the
  graph.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "P" => PlainCollisionGraph
local notation "L" => PhaseL2 3 3

/-- The product of a bounded multiplier and a square-integrable field is square-integrable. -/
theorem memLp_mul_phaseMultiplier {a : Phase → ℝ} (ha : Measurable a)
    (ha₁ : ∀ z, ‖a z‖ ≤ 1) (f : L) :
    MemLp (fun z => a z * f z) 2 volume := by
  apply (Lp.memLp f).norm.mono' (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact ae_of_all _ fun z => by
    change ‖a z * f z‖ ≤ ‖f z‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha₁ z)

/-- A bounded measurable multiplier on the ordinary phase Hilbert space. -/
def phaseMultiplyL2 (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, ‖a z‖ ≤ 1) :
    L →L[ℝ] L := by
  let m (f : L) := (memLp_mul_phaseMultiplier ha ha₁ f).toLp _
  have hm (f : L) : (m f : Phase → ℝ) =ᵐ[volume] fun z => a z * f z :=
    (memLp_mul_phaseMultiplier ha ha₁ f).coeFn_toLp
  let A : L →ₗ[ℝ] L :=
    { toFun := m
      map_add' := fun f g => Lp.ext (by
        filter_upwards [hm (f + g), hm f, hm g, Lp.coeFn_add f g, Lp.coeFn_add (m f) (m g)]
          with z hfg hf hg h₁ h₂
        rw [hfg, h₁, h₂]
        simp only [Pi.add_apply, hf, hg, mul_add])
      map_smul' := fun r f => Lp.ext (by
        filter_upwards [hm (r • f), hm f, Lp.coeFn_smul r f, Lp.coeFn_smul r (m f)]
          with z hr hf h₁ h₂
        simp only [RingHom.id_apply]
        rw [hr, h₁, h₂]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hf, mul_left_comm]) }
  refine A.mkContinuous 1 fun f => ?_
  change ‖m f‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hm f)]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_ae ?_)
  exact ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha₁ z)

/-- The multiplier acts pointwise almost everywhere. -/
theorem phaseMultiplyL2_apply_ae (a : Phase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, ‖a z‖ ≤ 1) (f : L) :
    (phaseMultiplyL2 a ha ha₁ f : Phase → ℝ) =ᵐ[volume] fun z => a z * f z :=
  (memLp_mul_phaseMultiplier ha ha₁ f).coeFn_toLp

/-- The ordinary L² coordinate of the order-zero collision graph. -/
def plainFieldL2 (K : CollisionKernel 3) : P K →L[ℝ] L :=
  (PiLp.proj _ _ plainZeroIndex).comp
    (PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap.comp PhaseDissipationSpace.toEnergy)

/-- The `L²` coordinate of a plain graph element is its representative. -/
theorem plainFieldL2_representative {K : CollisionKernel 3} (u : P K) :
    (plainFieldL2 K u : Phase → ℝ) = u.toEnergy.representative :=
  plainCollisionGraph_component_eq u plainZeroIndex

/-- A plain graph element is determined by its `L²` coordinate, because the collision coordinate is
determined by it. -/
theorem plainFieldL2_injective (K : CollisionKernel 3) : Function.Injective (plainFieldL2 K) := by
  intro u v h
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  rw [← plainFieldL2_representative u, ← plainFieldL2_representative v, h]

/-- For `p ≤ 0`, `|⟨v⟩^p| ≤ 1`. -/
private theorem bracketMultiplier_bound (p : ℝ) (hp : p ≤ 0) (z : Phase) :
    ‖bracket z.2 ^ p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) hp

/-- For `p ≤ 0`, the field `⟨v⟩^p u` of a plain graph element `u` again lies in the plain graph. -/
private theorem exists_plainGraphBracketMul {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (hp : p ≤ 0) (u : P K) :
    ∃ v : P K, v.toEnergy.representative =ᵐ[volume]
      fun z => bracket z.2 ^ p * u.toEnergy.representative z := by
  have hD : sliceDissipation K u.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]; finiteness
  let a (z : Phase) := bracket z.2 ^ p
  have ha : Measurable a := (continuous_bracket_rpow _).measurable.comp measurable_snd
  obtain ⟨C, hC, h⟩ := hK.exists_sliceDissipation_mul_nonposWeight_le p hp
  have h₂ := memLp_mul_phaseMultiplier ha (bracketMultiplier_bound p hp) (plainFieldL2 K u)
  rw [plainFieldL2_representative] at h₂
  obtain ⟨v, hv, _⟩ := exists_plainCollisionGraph (ha.mul (measurable_plainRepresentative u)) h₂
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hD) (h (measurable_plainRepresentative u)))
  exact ⟨v, hv⟩

/-- A nonpositive bracket power acts continuously on the ordinary collision
graph. The multiplier has closed graph because its L² action is continuous. -/
def plainGraphBracketMul {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (hp : p ≤ 0) : P K →L[ℝ] P K := by
  let m (u : P K) := (exists_plainGraphBracketMul hK p hp u).choose
  let a (z : Phase) := bracket z.2 ^ p
  let A := phaseMultiplyL2 a ((continuous_bracket_rpow _).measurable.comp measurable_snd)
    (bracketMultiplier_bound p hp)
  have he (u : P K) : plainFieldL2 K (m u) = A (plainFieldL2 K u) := by
    apply Lp.ext
    rw [plainFieldL2_representative]
    have h := (exists_plainGraphBracketMul hK p hp u).choose_spec
    refine h.trans ?_
    symm
    have h' := phaseMultiplyL2_apply_ae a ((continuous_bracket_rpow _).measurable.comp
      measurable_snd) (bracketMultiplier_bound p hp) (plainFieldL2 K u)
    rwa [plainFieldL2_representative] at h'
  let B : P K →ₗ[ℝ] P K :=
    { toFun := m
      map_add' := fun u v => (plainFieldL2_injective K) (by
        rw [he, map_add, map_add, map_add, he, he])
      map_smul' := fun r u => (plainFieldL2_injective K) (by
        rw [he, map_smul, map_smul, map_smul, he, RingHom.id_apply]) }
  refine ⟨B, B.continuous_of_isClosed_graph ?_⟩
  have hGraph : (B.graph : Set (P K × P K)) =
      {z | plainFieldL2 K z.2 = A (plainFieldL2 K z.1)} := by
    ext z
    change z ∈ B.graph ↔ plainFieldL2 K z.2 = A (plainFieldL2 K z.1)
    rw [LinearMap.mem_graph_iff]
    change z.2 = m z.1 ↔ _
    rw [← he]
    exact (plainFieldL2_injective K).eq_iff.symm
  rw [hGraph]
  exact isClosed_eq ((plainFieldL2 K).continuous.comp continuous_snd)
    (A.continuous.comp ((plainFieldL2 K).continuous.comp continuous_fst))

/-- The graph multiplier acts by `⟨v⟩^p` on representatives. -/
theorem plainGraphBracketMul_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (hp : p ≤ 0) (u : P K) :
    (plainGraphBracketMul hK p hp u).toEnergy.representative =ᵐ[volume]
      fun z => bracket z.2 ^ p * u.toEnergy.representative z :=
  (exists_plainGraphBracketMul hK p hp u).choose_spec

end KineticTheory.Boltzmann.AMUXY.JFA

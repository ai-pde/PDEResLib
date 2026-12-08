import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.MacroProfileLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.DissipationRestriction

/-!
# Weighted energy and collision bounds for the macroscopic projection

For Theorem 1.5 the macroscopic part `P g` must be viewed as an element of the weighted
mixed-derivative graph. Its mixed derivatives `⟨v⟩^r ∂^α_β P g` are finite sums of spatial
derivatives of the coefficients times weighted differentiated Gaussians, which are Schwartz
functions of `v`; hence they have finite energy and collision norms. This file proves that and lifts
the macroscopic field to every such graph.

## Main results

* `weightedMacroVelocityProfile`: a weighted differentiated Gaussian profile.
* `IsPowerLawNonCutoff.finite_weightedMacroProfileDerivative`: finiteness of the collision norm.
* `IsPowerLawNonCutoff.exists_weightedMacroProfile`: the lift to the weighted graph.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => 𝓢(V, ℝ)
local notation "I" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)

/-- A bracket weight applied to a differentiated Gaussian profile. -/
def AMUXY.JFA.weightedMacroVelocityProfile (r : ℝ) (a : A) (i : HydroIdx 3) : S :=
  SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ r) (macroVelocityProfile a i)

/-- Pointwise form of the weighted profile: `⟨v⟩^r` times the differentiated Gaussian profile. -/
theorem AMUXY.JFA.weightedMacroVelocityProfile_apply (r : ℝ) (a : A) (i : HydroIdx 3) (v : V) :
    weightedMacroVelocityProfile r a i v = bracket v ^ r * macroVelocityProfile a i v := by
  have h : (fun v : V => bracket v ^ r).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  exact SchwartzMap.smulLeftCLM_apply_apply h _ _

/-- The coefficient of a mixed macroscopic derivative is the spatial derivative of the moment,
almost everywhere. -/
private theorem AMUXY.JFA.macroProfileCoefficient_ae {N M : ℕ} (u : H N)
    (a : I (derivativeOrders N M)) (i : HydroIdx 3) :
    let k : I (derivativeOrders N 0) := ⟨momentSpatialIndex (spatialPartIndex a.val),
      momentSpatialIndex_mem (spatialPart_order_le a.property)⟩
    (macroProfileCoefficient u a i : V → ℝ) =ᵐ[volume]
      velocityMoment volume (u.components k) (macroBasisSchwartz i) := by
  intro k
  let ψ := macroBasisSchwartz i
  refine (velocityMomentCLM_apply_ae (ψ.toLp 2 (volume : Measure V)) (u.components k)).trans ?_
  exact ae_of_all _ fun x => integral_congr_ae ((ψ.coeFn_toLp 2 volume).mono fun v hv =>
    congrArg (u.components k (x, v) * ·) hv)

/-- Every weighted mixed derivative of the macroscopic field has finite collision norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.finite_weightedMacroProfileDerivative
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} (u : H N) (a : I (derivativeOrders N M))
    (r : ℝ) : phaseComponentNorm K (fun z => bracket z.2 ^ r * macroProfileDerivative (M := M)
      u a.val z) ≠ ⊤ := by
  let ψ := weightedMacroVelocityProfile r a.val
  let f (z : Phase) := ∑ i : HydroIdx 3, macroProfileCoefficient u a i z.1 * ψ i z.2
  have hEq : (fun z => bracket z.2 ^ r * macroProfileDerivative (M := M) u a.val z) = f := by
    funext z
    rw [macroProfileDerivative_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [ψ, weightedMacroVelocityProfile_apply]; ring
  rw [hEq]
  have h₂ : MemLp f 2 volume := memLp_finsetSum _ fun i _ =>
    (Lp.memLp (macroProfileCoefficient u a i)).mul_prod (by norm_num) ((ψ i).memLp 2 volume)
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    ((Lp.stronglyMeasurable _).measurable.comp measurable_fst).mul ((ψ
      i).continuous.measurable.comp measurable_snd)
  refine (phaseComponentNorm_ne_top hf).2 ⟨h₂, ?_⟩
  let k : I (derivativeOrders N 0) := ⟨momentSpatialIndex (spatialPartIndex a.val),
    momentSpatialIndex_mem (spatialPart_order_le a.property)⟩
  let g := u.components k
  obtain ⟨C, hC, hBound⟩ := hK.exists_velocityMomentEnergy_le (macroBasisSchwartz (d := 3)) ψ
  have hg := (Lp.stronglyMeasurable g).measurable
  have hm : Measurable (fun z : Phase => ‖g z‖ₑ ^ (2 : ℕ)) := hg.enorm.pow_const _
  have hD : sliceDissipation K f ≤ C * eLpNorm g 2 volume ^ 2 := by
    rw [sliceDissipation, eLpNorm_two_sq]
    change _ ≤ C * ∫⁻ z : Phase, ‖g z‖ₑ ^ (2 : ℕ) ∂(volume.prod volume)
    rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hm.lintegral_prod_right']
    apply lintegral_mono_ae
    filter_upwards [ae_all_iff.mpr (macroProfileCoefficient_ae u a)] with x hx
    rw [← eLpNorm_two_sq]
    have he : (fun v => f (x, v)) =
        fun v => ∑ i, (∫ y, g (x, y) * macroBasisSchwartz i y) * ψ i v := by
      funext v
      exact Finset.sum_congr rfl fun i _ => congrArg (· * ψ i v) (hx i)
    rw [he]
    exact hBound (hg.comp (by fun_prop))
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (Lp.memLp g).eLpNorm_ne_top)) hD

/-- Lift the physical macroscopic field of a spatial energy element to
any finite mixed-derivative graph with polynomial velocity weights. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedMacroProfile
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} (p : A → ℝ) (u : H N) :
    ∃ v : W K N M p, v.toEnergy.representative =ᵐ[volume] phaseMacroProjection u.representative ∧
      ∀ a : I (derivativeOrders N M), (v.toEnergy.components a : Phase → ℝ) =ᵐ[volume]
        fun z => bracket z.2 ^ p a.val * macroProfileDerivative (M := M) u a.val z := by
  obtain ⟨v, hv, h⟩ := exists_dissipation_representative (K := K) (wt := w ∘ p)
    (macroProfileDerivative_hasWeakDerivatives (M := M) u)
    (fun a _ => macroProfileDerivative_measurable u a)
    (fun a ha => hK.finite_weightedMacroProfileDerivative u ⟨a, ha⟩ (p a))
  exact ⟨v, hv.trans (macroProfileDerivative_zero_ae u), h⟩

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.VelocityProfileDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MomentDifferentiation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.SpatialProjection

/-!
# The Gaussian macroscopic field with arbitrary velocity weights

The macroscopic part `P g = ∑ᵢ mᵢ(x) ψᵢ(v)` of a spatial energy element is a finite sum of
coefficients `mᵢ ∈ H^N(ℝ³_x)` times Gaussian profiles `ψᵢ`. Its mixed derivative `∂^α_x ∂^β_v` is
`∑ᵢ ∂^α_x mᵢ ∂^β_v ψᵢ`. This file defines these derivative families and proves that they are the
weak derivatives of `P g` for every mixed index set `(N, M)`.

## Main results

* `spatialPartIndex`, `velocityPartIndex`: the two parts of a phase index.
* `macroProfileCoefficient`, `macroVelocityProfile`, `macroProfileDerivative`: the coefficient,
  profile and derivative families.
* `macroProfileDerivative_hasWeakDerivatives`: the weak derivative property.
* `macroProfileDerivative_zero_ae`: the order-zero member is the projection.
-/

open Filter MeasureTheory MultiIndex PDEResLib
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => 𝓢(V, ℝ)
local notation "I" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The spatial part of a phase derivative index. -/
def spatialPartIndex (a : A) : Fin 3 → ℕ := fun j => a (.inl j)
/-- The velocity part of a phase derivative index. -/
def velocityPartIndex (a : A) : Fin 3 → ℕ := fun j => a (.inr j)

/-- The spatial part of an index in the `(N, M)` set has order at most `N`. -/
theorem spatialPart_order_le {N M : ℕ} {a : A}
    (ha : a ∈ (derivativeOrders N M).indices) : order (spatialPartIndex a) ≤ N := by
  have h := ha.1
  change (∑ j : Fin 3 ⊕ Fin 3, a j) ≤ N at h
  rw [Fintype.sum_sum_type] at h
  exact (Nat.le_add_right _ _).trans h

/-- A spatial derivative of a macroscopic coefficient as an ordinary square-integrable field. -/
def macroProfileCoefficient {N M : ℕ} (u : H N) (a : I (derivativeOrders N M))
    (i : HydroIdx 3) : Lp ℝ 2 (volume : Measure V) :=
  spatialEnergyMomentCLM (macroBasisSchwartz i)
    ⟨momentSpatialIndex (spatialPartIndex a.val), momentSpatialIndex_mem (spatialPart_order_le
      a.property)⟩ u

/-- A differentiated Gaussian in a mixed macroscopic derivative. -/
def macroVelocityProfile (a : A) (i : HydroIdx 3) : S :=
  schwartzVelocityDerivative (velocityPartIndex a) (macroBasisSchwartz i)

/-- Derivatives of the macroscopic field are finite sums of spatial moment
derivatives times differentiated Gaussian velocity profiles. -/
def macroProfileDerivative {N M : ℕ} (u : H N) (a : A) (z : Phase) : ℝ := by
  classical
  exact if ha : a ∈ (derivativeOrders N M).indices then
    ∑ i : HydroIdx 3, macroProfileCoefficient u ⟨a, ha⟩ i z.1 * macroVelocityProfile a i z.2
  else 0

/-- Each mixed derivative of the macroscopic field is measurable. -/
theorem macroProfileDerivative_measurable {N M : ℕ} (u : H N) (a : A) :
    Measurable (macroProfileDerivative (M := M) u a) := by
  classical
  unfold macroProfileDerivative
  split
  · exact Finset.measurable_sum _ fun i _ =>
      ((Lp.stronglyMeasurable _).measurable.comp measurable_fst).mul
        ((macroVelocityProfile a i).continuous.measurable.comp measurable_snd)
  · exact measurable_const

/-- A mixed derivative of the macroscopic field is the sum over the basis of the differentiated
coefficient times the differentiated velocity profile. -/
theorem macroProfileDerivative_eq_sum {N M : ℕ} (u : H N)
    (a : I (derivativeOrders N M)) :
    macroProfileDerivative (M := M) u a.val = fun z =>
      ∑ i : HydroIdx 3, macroProfileCoefficient u a i z.1 * macroVelocityProfile a.val i z.2 := by
  funext z
  simp only [macroProfileDerivative, dif_pos a.property]

/-- The derivative family of the macroscopic field consists of weak phase derivatives: spatial
derivatives act on the coefficients, velocity derivatives on the Schwartz profiles. -/
theorem macroProfileDerivative_hasWeakDerivatives {N M : ℕ} (u : H N) :
    HasPhaseWeakDerivatives (derivativeOrders N M) (macroProfileDerivative (M := M) u) := by
  intro a j hb
  let b := a + Pi.single j 1
  have ha : a ∈ (derivativeOrders N M).indices := (derivativeOrders N M).downward_closed
    (le_add_of_nonneg_right (fun _ => Nat.zero_le _)) hb
  let a₀ : I (derivativeOrders N M) := ⟨a, ha⟩
  let b₀ : I (derivativeOrders N M) := ⟨b, hb⟩
  change HasWeakLineDeriv volume ⊤ (macroProfileDerivative (M := M) u a₀.val) (phaseDirection j)
    (macroProfileDerivative (M := M) u b₀.val)
  rw [macroProfileDerivative_eq_sum u a₀, macroProfileDerivative_eq_sum u b₀]
  apply hasWeakLineDeriv_finset_sum
  intro i _
  cases j with
  | inl k =>
    have hv : velocityPartIndex b = velocityPartIndex a := by
      funext l
      simp [b, velocityPartIndex, Pi.add_apply]
    have hx : spatialPartIndex b = spatialPartIndex a + Pi.single k 1 := by
      funext l
      by_cases h : l = k <;> simp [b, spatialPartIndex, Pi.add_apply, h]
    have hb' : order (spatialPartIndex a + Pi.single k 1) ≤ N :=
      hx ▸ spatialPart_order_le hb
    have hc : HasWeakLineDeriv volume ⊤ (macroProfileCoefficient u a₀ i : V → ℝ)
        (EuclideanSpace.single k 1) (macroProfileCoefficient u b₀ i : V → ℝ) := by
      have h := hasWeakLineDeriv_spatialEnergyMomentCLM u (macroBasisSchwartz i)
        (spatialPart_order_le ha) k hb'
      have hIndex :
          (⟨momentSpatialIndex (spatialPartIndex a + Pi.single k 1), momentSpatialIndex_mem hb'⟩ :
              I (derivativeOrders N 0)) =
            ⟨momentSpatialIndex (spatialPartIndex b), momentSpatialIndex_mem
              (spatialPart_order_le hb)⟩ :=
        Subtype.ext (congrArg momentSpatialIndex hx.symm)
      dsimp only at h
      rw [hIndex] at h
      exact h
    change HasWeakLineDeriv volume ⊤ _ (EuclideanSpace.single k 1, 0) _
    simpa only [macroVelocityProfile, show velocityPartIndex b₀.val = velocityPartIndex a₀.val
      from hv]
      using hc.velocityTensor (Lp.memLp _) (Lp.memLp _) ((macroVelocityProfile a i).memLp 2 volume)
  | inr k =>
    have hx : spatialPartIndex b = spatialPartIndex a := by
      funext l
      simp [b, spatialPartIndex, Pi.add_apply]
    have hv : velocityPartIndex b = velocityPartIndex a + Pi.single k 1 := by
      funext l
      by_cases h : l = k <;> simp [b, velocityPartIndex, Pi.add_apply, h]
    have hc : macroProfileCoefficient u b₀ i = macroProfileCoefficient u a₀ i :=
      congrArg (fun j : I (derivativeOrders N 0) => spatialEnergyMomentCLM (macroBasisSchwartz i)
        j u)
        (Subtype.ext (congrArg momentSpatialIndex hx))
    change HasWeakLineDeriv volume ⊤ _ (0, EuclideanSpace.single k 1) _
    rw [hc]
    simp only [macroVelocityProfile, show velocityPartIndex b₀.val = velocityPartIndex a +
      Pi.single k 1 from hv]
    exact (hasWeakLineDeriv_schwartzVelocityDerivative (velocityPartIndex a)
      (macroBasisSchwartz i) k).spatialTensor ((macroVelocityProfile a i).memLp 2 volume)
      ((schwartzVelocityDerivative (velocityPartIndex a + Pi.single k 1)
        (macroBasisSchwartz i)).memLp 2 volume) (Lp.memLp _)

/-- The order-zero member of the derivative family is the macroscopic projection `P g`. -/
theorem macroProfileDerivative_zero_ae {N M : ℕ} (u : H N) :
    macroProfileDerivative (M := M) u 0 =ᵐ[volume] phaseMacroProjection u.representative := by
  let a : I (derivativeOrders N M) := ⟨0, (derivativeOrders N M).zero_mem⟩
  change macroProfileDerivative (M := M) u a.val =ᵐ[volume] _
  rw [macroProfileDerivative_eq_sum]
  have h (i : HydroIdx 3) : ∀ᵐ z : Phase ∂volume, macroProfileCoefficient u a i z.1 =
      velocityMoment volume u.representative (macroBasisSchwartz i) z.1 := by
    have he : (⟨momentSpatialIndex (spatialPartIndex a.val),
        momentSpatialIndex_mem (spatialPart_order_le a.property)⟩ : I (derivativeOrders N 0)) =
        ⟨0, (derivativeOrders N 0).zero_mem⟩ := by
      apply Subtype.ext
      change momentSpatialIndex (spatialPartIndex 0) = 0
      rw [show spatialPartIndex (0 : A) = 0 from rfl, momentSpatialIndex_zero]
    simp only [macroProfileCoefficient, he]
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure V))
      (ν := (volume : Measure V))).ae (spatialEnergyMomentCLM_zero_apply_ae u (macroBasisSchwartz
        i))
  filter_upwards [ae_all_iff.mpr h] with z hz
  simp only [macroVelocityProfile, a, show velocityPartIndex 0 = 0 from rfl,
    schwartzVelocityDerivative_zero, hz, phaseMacroProjection, macroProj, velocityMoment,
      macroBasisSchwartz_apply]

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroCoefficientNorm

/-!
# The finite Gaussian synthesis of a macroscopic slice

For almost every `x`, the velocity section of a spatial derivative of `P g` is the finite Gaussian
synthesis `∑ᵢ ∂^α_x mᵢ(x) ψᵢ` with the same coefficient derivatives. This turns collision moments
with macroscopic inputs into finite sums, as in the treatment of `H(11)` and `J¹¹`.

## Main results

* `macroSpatialIndex`, `momentSpatialIndex_macroSpatialIndex`, `order_macroSpatialIndex`: index
  conversions.
* `ae_velocitySlice_spatialMacroPart`: the synthesis.
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "I" => HydroIdx 3
local notation "A" => PhaseDerivativeIndex
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The spatial coordinates of an index in the spatial-only graph. -/
def macroSpatialIndex {N : ℕ} (a : A (derivativeOrders N 0)) : Fin 3 → ℕ :=
  fun j => a.val (.inl j)

/-- The two index conversions are inverse to each other. -/
theorem momentSpatialIndex_macroSpatialIndex {N : ℕ} (a : A (derivativeOrders N 0)) :
    momentSpatialIndex (macroSpatialIndex a) = a.val := by
  funext j
  cases j with
  | inl i => rfl
  | inr i =>
    have h₀ : velocityOrder a.val ≤ 0 := a.property.2
    have h₁ : a.val (.inr i) ≤ velocityOrder a.val :=
      Finset.single_le_sum (f := fun j : Fin 3 => a.val (.inr j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change 0 = a.val (.inr i)
    omega

/-- The index conversion preserves the order. -/
theorem order_macroSpatialIndex {N : ℕ} (a : A (derivativeOrders N 0)) :
    order (macroSpatialIndex a) = ∑ j, a.val j := by
  have he := momentSpatialIndex_macroSpatialIndex a
  rw [← he]
  simp [momentSpatialIndex, order, Fintype.sum_sum_type]

/-- The `L²` coordinate of the velocity graph, as a linear map. -/
private def velocityGraphToL2 {K : CollisionKernel 3} : D K →ₗ[ℝ] Lp ℝ 2 (volume : Measure V) where
  toFun := VelocityDissipationSpace.toL2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `L²` coordinate of a Gaussian synthesis in the velocity graph is the pointwise synthesis. -/
private theorem macroSynthesis_toL2_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (r : I → ℝ) :
    let M := ∑ i : I, r i • hK.schwartzToVelocityDissipation (macroBasisSchwartz i)
    (M.toL2 : V → ℝ) =ᵐ[volume] fun v => ∑ i, r i * macroBasis 0 1 i v := by
  intro M
  let P (i : I) := hK.schwartzToVelocityDissipation (macroBasisSchwartz i)
  have hToL2 : M.toL2 = ∑ i, r i • (P i).toL2 := by
    change velocityGraphToL2 (∑ i, r i • P i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => velocityGraphToL2.map_smul _ _
  rw [hToL2]
  have hcoef (i : I) :
      ((r i • (P i).toL2 : Lp ℝ 2 (volume : Measure V)) : V → ℝ) =ᵐ[volume]
        fun v => r i * macroBasis 0 1 i v := by
    filter_upwards [Lp.coeFn_smul (r i) (P i).toL2,
      (macroBasisSchwartz i).coeFn_toLp 2 (volume : Measure V)] with v hv he
    rw [hv, Pi.smul_apply, smul_eq_mul]
    change r i * ((macroBasisSchwartz i).toLp 2 (volume : Measure V)) v = _
    rw [he, macroBasisSchwartz_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => r i • (P i).toL2),
    ae_all_iff.mpr hcoef] with v hv hv'
  rw [hv]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hv' i

/-- The velocity graph of the macroscopic derivative is the finite
Gaussian synthesis of the same coefficient derivatives. -/
theorem ae_velocitySlice_spatialMacroPart {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) (a : A (derivativeOrders N 0)) :
    let f := ((spatialMacroPart hK u).toEnergy.components a : Phase → ℝ)
    ∀ᵐ x ∂(volume : Measure V), velocitySlice K f x =
      ∑ i : I, spatialMacroCoefficient u i (macroSpatialIndex a) x •
        hK.schwartzToVelocityDissipation (macroBasisSchwartz i) := by
  intro f
  let g := (u.toEnergy.components a : Phase → ℝ)
  have hf := finite_spatialGraphComponent (spatialMacroPart hK u) a
  have hP : ∀ᵐ x ∂(volume : Measure V),
      (fun v => f (x, v)) =ᵐ[volume] macroProj 0 1 (fun v => g (x, v)) :=
    Measure.ae_ae_of_ae_prod (spatialMacroPart_component hK u a)
  have he (i : I) (x : V) :
      spatialMacroCoefficient u i (macroSpatialIndex a) x = ∫ v, g (x, v) * macroBasis 0 1 i v := by
    rw [spatialMacroCoefficient, spatialMomentDerivative, momentSpatialIndex_macroSpatialIndex,
      spatialDerivativeRepresentative_component u a]
    simp only [velocityMoment, macroBasisSchwartz_apply, g]
  filter_upwards [hP, ae_finite_velocity_section hf.1 hf.2.1 hf.2.2] with x hx hfx
  apply velocityDissipation_ext_toL2
  apply Lp.ext
  refine hfx.2.2.trans (hx.trans ?_)
  exact (macroSynthesis_toL2_ae hK (fun i => spatialMacroCoefficient u i (macroSpatialIndex a) x)
    |>.trans (ae_of_all _ fun v => by simp only [he, macroProj])).symm

end KineticTheory.Boltzmann.AMUXY.JFA

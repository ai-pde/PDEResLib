import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # The spatial collision estimate on finite Fourier sums -/

open MeasureTheory PDEResLib
open scoped SchwartzMap NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

variable {m₀ : ℝ≥0}

set_option maxHeartbeats 700000 in
/-- On finite Fourier sums, the three Leibniz terms have the multiplier
of the spatial derivative commutator. The Maxwellian is spatially
constant and therefore contributes no term in this commutator. -/
theorem finiteWeightedSpatialCommutator_eq_symbol {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (S₁ S₂ S₃ : Finset Λ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (F G J : Λ → S) :
    let a : SpatialDerivative := some (.inr ij)
    finiteWeightedSpatialCommutator K w ij S₁ S₂ S₃ F G J =
      ∑ n ∈ S₁, ∑ m ∈ S₂ with n + m ∈ S₃,
        ((a.symbol (n + m) - a.symbol m) * (starRingEnd ℂ) (a.symbol (n + m))) *
          weightedCollisionFourierTest K w (F n) (G m) (J (n + m)) := by
  classical
  let a : SpatialDerivative := some (.inr ij)
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  change finiteWeightedSpatialCommutator K w ij S₁ S₂ S₃ F G J = _
  unfold finiteWeightedSpatialCommutator
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  let u := a.symbol (n + m)
  let v := weightedCollisionFourierTest K w (F n) (G m) (J (n + m))
  change weightedCollisionFourierTest K w (a.symbol n • F n) (G m) (u • J (n + m)) +
    weightedCollisionFourierTest K w (i.symbol n • F n) (j.symbol m • G m) (u • J (n + m)) +
    weightedCollisionFourierTest K w (j.symbol n • F n) (i.symbol m • G m) (u • J (n + m)) =
      ( (a.symbol (n + m) - a.symbol m) * (starRingEnd ℂ) u) * v
  have h₁ := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
    (a.symbol n) 1 u (F n) (G m) (J (n + m))
  have h₂ := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
    (i.symbol n) (j.symbol m) u (F n) (G m) (J (n + m))
  have h₃ := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
    (j.symbol n) (i.symbol m) u (F n) (G m) (J (n + m))
  rw [one_smul, mul_one] at h₁
  rw [h₁, h₂, h₃]
  have hsym : a.symbol (n + m) - a.symbol m =
      a.symbol n + i.symbol n * j.symbol m + j.symbol n * i.symbol m :=
    spatial_second_symbol_commutator ij n m
  rw [hsym]
  ring

end KineticTheory.Boltzmann.AMSY

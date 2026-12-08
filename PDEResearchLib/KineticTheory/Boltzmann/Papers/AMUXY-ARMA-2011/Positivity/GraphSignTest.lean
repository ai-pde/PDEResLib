import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.ExtensionSign
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.NonnegativeUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SpatialEnergyWeight

/-! # The sign of the collision pairing with the projected negative test -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- A positive spatial weight commutes with sign truncation of the pivot. -/
theorem ae_plainNegativePart_of_spatialEnergyWeight {K : CollisionKernel 3}
    (u : PlainCollisionGraph K) {α : ℝ} {g : Phase → ℝ}
    (hu : (plainFieldL2 K u : Phase → ℝ) =ᵐ[volume] fun z => spatialEnergyWeight α z * g z) :
    (plainFieldL2 K (plainNegativePart u) : Phase → ℝ) =ᵐ[volume]
      fun z => spatialEnergyWeight α z * min (g z) 0 := by
  refine (ae_plainNegativePart_min u).trans (hu.mono fun z hz => ?_)
  change min (plainFieldL2 K u z) 0 = _
  rw [hz]
  change min (bracket z.1 ^ (-α) * g z) 0 = bracket z.1 ^ (-α) * min (g z) 0
  rw [mul_min_of_nonneg _ _ (bracket_rpow_nonneg z.1 (-α)), mul_zero]

private theorem eq_smul_of_weighted_representation {s z c : ℝ} (hs : 0 ≤ s)
    {Y H : Hᵣ s z} {g : V → ℝ}
    (hY : (weightedSobolevToL2 hs Y.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ z * g v : ℝ) : ℂ)))
    (hH : (weightedSobolevToL2 hs H.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ z * (c * g v) : ℝ) : ℂ))) :
    H = c • Y := by
  apply weightedSobolevToL2_real_injective hs
  let J := weightedSobolevToL2 (ℓ := z) hs
  have he : (c • Y : Hᵣ s z).1 = (c : ℂ) • Y.1 := rfl
  change J H.1 = J (c • Y : Hᵣ s z).1
  rw [he, map_smul]
  apply Lp.ext
  filter_upwards [hH, hY, Lp.coeFn_smul (c : ℂ) (J Y.1)] with v hH hY hsm
  change (J Y.1 : V → ℂ) v = _ at hY
  change (J H.1 : V → ℂ) v = _ at hH
  rw [hH, hsm, Pi.smul_apply, smul_eq_mul, hY, ← Complex.ofReal_mul]
  congr 1
  ring

/-- Test-side sign splitting with the spatial weight on both copies of the
negative part. The positive-to-negative term can only reduce the source work. -/
theorem modified_extension_test_negativePart_le {s w z W a : ℝ} (hs : 0 ≤ s)
    (hw : w ≤ W) (hz : z ≤ W)
    (A : Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    {g : V → ℝ} {v up un : L²} {G : Hᵣ s w} {H : Hᵣ s z} {P N : Hᵣ s W}
    (hg : (v : V → ℝ) =ᵐ[volume] g)
    (hp : (up : V → ℝ) =ᵐ[volume] fun v => max (g v) 0)
    (hn : (un : V → ℝ) =ᵐ[volume] fun v => min (g v) 0)
    (hG : G.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (hP : P.1.toDistribution = ((LpComplexification.ofRealLp up : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (hN : N.1.toDistribution = ((LpComplexification.ofRealLp un : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (hH : (weightedSobolevToL2 hs H.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ z * (a ^ 2 * min (g v) 0) : ℝ) : ℂ)))
    (hSign : A (velocitySobolevInclusion le_rfl hw P) (velocitySobolevInclusion le_rfl hz N) ≤ 0) :
    A G H ≤ a ^ 2 * A (velocitySobolevInclusion le_rfl hw N)
      (velocitySobolevInclusion le_rfl hz N) := by
  let L := velocitySobolevInclusion (a := s) le_rfl hw
  let Y := velocitySobolevInclusion (a := s) le_rfl hz N
  have hv : v = up + un := by
    apply Lp.ext
    filter_upwards [hg, hp, hn, Lp.coeFn_add up un] with v hv hp hn hsum
    rw [hv, hsum, Pi.add_apply, hp, hn, max_add_min, add_zero]
  have hAdd : G = L P + L N := by
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change G.1.toDistribution = ((L P).1 + (L N).1).toDistribution
    rw [WeightedBesselPotentialSpace.toDistribution_add, toDistribution_velocitySobolevInclusion,
      toDistribution_velocitySobolevInclusion, hG, hP, hN, hv, map_add, coe_lp_add]
  have hY : Y.1.toDistribution = ((LpComplexification.ofRealLp un : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) :=
    (toDistribution_velocitySobolevInclusion le_rfl hz N).trans hN
  have hYm : (weightedSobolevToL2 hs Y.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ z * min (g v) 0 : ℝ) : ℂ)) :=
    (weightedSobolevToL2_ae_of_real_repr hs hY).trans (hn.mono fun v hv => by simp only [hv])
  have hTest := eq_smul_of_weighted_representation hs hYm hH
  change A G H ≤ a ^ 2 * A (L N) Y
  rw [hAdd, hTest]
  simp only [map_add, add_apply, map_smul, smul_eq_mul, mul_add]
  have hp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hSign
  change a ^ 2 * A (L P) Y ≤ 0 at hp
  exact add_le_of_nonpos_left hp

end KineticTheory.Boltzmann.AMUXY.ARMA

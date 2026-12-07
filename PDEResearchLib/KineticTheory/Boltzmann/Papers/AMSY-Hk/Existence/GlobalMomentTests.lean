import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffStability

/-! # Approximation of the hydrodynamic tests by compactly supported velocity tests -/

open Filter MeasureTheory PDEResLib
open scoped ContDiff InnerProductSpace NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- `hydroPoly (0 : V) 1 i` is smooth. -/
theorem contDiff_hydroPoly_standard (i : HydroIdx 3) :
    ContDiff ℝ ∞ (hydroPoly (0 : V) 1 i) := by
  cases i with
  | mass => exact contDiff_const
  | mom j =>
    change ContDiff ℝ ∞ (fun v : V => (v j - (0 : V) j) / Real.sqrt 1)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).div_const _
  | energy =>
    change ContDiff ℝ ∞ (fun v : V => (‖v - 0‖ ^ 2 / 1 - 3) / Real.sqrt (2 * 3))
    have hp : ContDiff ℝ ∞ (fun v : V => v - 0) := contDiff_id.sub contDiff_const
    have hn : ContDiff ℝ ∞ (fun v : V => ‖v - 0‖ ^ 2) :=
      contDiff_norm_sq (𝕜 := ℝ) |>.comp hp
    exact ((hn.div_const 1).sub contDiff_const).div_const _

/-- The compactly supported approximation of a collision invariant used in the
zero spatial mode of the weak formulation. -/
def hydroMomentTest (R : ℕ) (i : HydroIdx 3) : 𝓢(V, ℂ) :=
  let ψ (v : V) := (Landau.cutoff R v : ℂ) * (hydroPoly (0 : V) 1 i v : ℂ)
  have hs : HasCompactSupport ψ :=
    ((Landau.hasCompactSupport_cutoff (d := 3) R).comp_left Complex.ofReal_zero).mul_right
  hs.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp (Landau.contDiff_cutoff R)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_hydroPoly_standard i)))

/-- `hydroMomentTest R i v` equals `(Landau.cutoff R v : ℂ) * (hydroPoly (0 : V) 1 i v : ℂ)`. -/
theorem hydroMomentTest_apply (R : ℕ) (i : HydroIdx 3) (v : V) :
    hydroMomentTest R i v = (Landau.cutoff R v : ℂ) * (hydroPoly (0 : V) 1 i v : ℂ) := rfl

/-- The localized hydrodynamic moment is a duality pairing with the
cutoff of the same vector used for the full moment. -/
theorem toDistribution_hydroMomentTest {k : ℝ} (hk : (3 : ℝ) / 2 + 2 < k)
    (i : HydroIdx 3) (u : WeightedVelocitySpace 3 k) (R : ℕ) :
    u.toDistribution (hydroMomentTest R i) =
      ⟪cutoffL2 R (macroDualL2 hk i), weightedL2Equiv 3 k u⟫_ℂ := by
  rw [toDistribution_apply_eq_integral_velocityRepresentative, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_cutoffL2 R (macroDualL2 hk i), coeFn_macroDualL2 hk i] with v hv hv'
  rw [RCLike.inner_apply, hv, hv', map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    hydroMomentTest_apply, velocityRepresentative, bracketWeight_eq]
  change _ = (weightedL2Equiv 3 k u v) * _
  change (_ * _) * (_ * weightedL2Equiv 3 k u v) = _
  push_cast
  ring

/-- The velocity cutoff can be removed from the moment itself in the local
theorem's weighted order-zero space. -/
theorem tendsto_moment_hydroMomentTest {m₀ : ℝ≥0} {k : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (i : HydroIdx 3) (f : WeightedJet 0 m₀ k) :
    Tendsto (fun R : ℕ => f.moment 0 (hydroMomentTest R i)) atTop
      (𝓝 (weightedPhaseMacroCoeff hk i (f.component none))) := by
  let w := derivativeWeight m₀ k none
  let u := phaseFourierCoeff 0 w 0 (f.component none)
  have hCoeff : u = torusModeCoeff (WeightedVelocitySpace 3 w) 0 (f.component none) := by
    change phaseFourierCoeff 0 w 0 (f.component none) = _
    rw [phaseFourierCoeff_eq, torusModeCoeff_apply]
  have h : Tendsto
      (fun R : ℕ => ⟪cutoffL2 R (macroDualL2 hk i), weightedL2Equiv 3 w u⟫_ℂ)
      atTop (𝓝 ⟪macroDualL2 hk i, weightedL2Equiv 3 w u⟫_ℂ) :=
    (tendsto_cutoffL2 (macroDualL2 hk i)).inner tendsto_const_nhds
  change Tendsto (fun R : ℕ => u.toDistribution (hydroMomentTest R i)) atTop
    (𝓝 (weightedPhaseMacroCoeff hk i (f.component none)))
  simp_rw [toDistribution_hydroMomentTest hk i u]
  change Tendsto _ atTop (𝓝 (weightedMacroCoeff hk i
    (torusModeCoeff (WeightedVelocitySpace 3 w) 0 (f.component none))))
  rw [← hCoeff]
  exact h

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The velocity cutoff error in the moment is bounded by the error of its
dual vector in velocity L² times the polynomial phase norm. -/
theorem norm_moment_hydroMomentTest_sub_le {m₀ : ℝ≥0} {k : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (i : HydroIdx 3) (R : ℕ) (f : WeightedJet 0 m₀ k) :
    ‖f.moment 0 (hydroMomentTest R i) - weightedPhaseMacroCoeff hk i (f.component none)‖ ≤
      ‖cutoffL2 R (macroDualL2 hk i) - macroDualL2 hk i‖ * ‖f‖ := by
  let w := derivativeWeight m₀ k none
  let u := phaseFourierCoeff 0 w 0 (f.component none)
  have hCoeff : torusModeCoeff (WeightedVelocitySpace 3 w) 0 (f.component none) = u := by
    change _ = phaseFourierCoeff 0 w 0 (f.component none)
    rw [phaseFourierCoeff_eq, torusModeCoeff_apply]
  have hU : ‖u‖ ≤ ‖f‖ := by
    rw [← hCoeff]
    exact (norm_torusModeCoeff_apply_le 0 _).trans (PiLp.norm_apply_le f.val none)
  change ‖u.toDistribution (hydroMomentTest R i) -
    weightedMacroCoeff hk i (torusModeCoeff (WeightedVelocitySpace 3 w) 0 (f.component none))‖ ≤ _
  rw [hCoeff, toDistribution_hydroMomentTest hk i u]
  change ‖⟪cutoffL2 R (macroDualL2 hk i), weightedL2Equiv 3 w u⟫_ℂ -
      ⟪macroDualL2 hk i, weightedL2Equiv 3 w u⟫_ℂ‖ ≤ _
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((weightedL2Equiv 3 w).norm_map u |>.le.trans hU) (norm_nonneg _))

end KineticTheory.Boltzmann.AMSY

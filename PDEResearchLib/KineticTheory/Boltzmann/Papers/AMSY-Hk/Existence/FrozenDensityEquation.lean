import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FullDensityWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyEquation

/-! # The energy-space form of the frozen full-density equation -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restoring the Maxwellian background in both jets preserves agreement of their top
coefficients. -/
theorem sameTopCoeffs_add_maxwellian {m₀ : ℝ≥0} {s k l : ℝ}
    (hs : 0 ≤ s) (hl : k ≤ l) {f : WeightedJet 0 m₀ k} {u : WeightedJet s m₀ l}
    (h : f.SameTopCoeffs u) :
    (f + maxwellianState 0 m₀ k).SameTopCoeffs (u + maxwellianState s m₀ l) := by
  intro n
  have hM := (maxwellianState s m₀ l).toDistribution_coeff_inclusion hs hl none n
  rw [inclusion_maxwellianState] at hM
  rw [map_add, map_add, map_add, map_add, WeightedBesselPotentialSpace.toDistribution_add,
    WeightedBesselPotentialSpace.toDistribution_add, h n, hM]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Adding the Maxwellian converts the frozen equation to a homogeneous
equation for the full density in the lower-weight energy pivot. -/
theorem frozenDensityEquation_memW {K : CollisionKernel 3}
    {s γ w k T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < w) (hT : 0 < T)
    (Q : RealWeightedCollisionForm K s γ w)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal)
    (g f : ℝ → WeightedJet 0 m₀ k) (F : ℝ → WeightedJet s m₀ (k + γ / 2)) :
    let ν := volume.restrict (Ioo 0 T)
    let d := w + γ / 2
    let e := d + 2 * s
    let H := phaseSignGelfandBetween μ hs₀ (show w ≤ d by dsimp [d]; linarith)
    let D := (realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith))
      |>.compLpL 2 μ
    let J := lowerPhaseEnergyComponent he
    let G := lowerBackgroundComponent (s := 0) hbg
    let L := phaseTransport m₀ k w htr
    let C := integrateVelocityForm μ Q.pairing
    let M := maxwellianState 0 m₀ k
    let M₁ := maxwellianState s m₀ (k + γ / 2)
    let U (t : ℝ) := D (J (F t + M₁))
    let W (t : ℝ) := C (G (g t + M)) (J (F t + M₁)) - H.j (L (f t + M))
    FrozenWeakEquation K T g f f₀ → MemLp g ⊤ ν → MemLp f 2 ν → MemLp F 2 ν →
    (∀ᵐ t ∂ν, (g t).IsReal ∧ (f t).IsReal ∧ (F t).IsReal ∧ (f t).SameTopCoeffs (F t)) →
    H.MemW 0 T 2 2 U W ∧ H.continuousRep 0 T U 0 = lowerRealPhasePivot hwk (f₀ + M) := by
  intro ν d e H D J G L C M M₁ U W hEq hg hf hF hR
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let g₁ (t : ℝ) := g t + M
  let f₁ (t : ℝ) := f t + M
  let F₁ (t : ℝ) := F t + M₁
  have hg₁ : MemLp g₁ ⊤ ν := hg.add (memLp_const M)
  have hf₁ : MemLp f₁ 2 ν := hf.add (memLp_const M)
  have hF₁ : MemLp F₁ 2 ν := hF.add (memLp_const M₁)
  have hReal : ∀ᵐ t ∂ν, (g₁ t).IsReal ∧ (f₁ t).IsReal ∧ (F₁ t).IsReal ∧
      (f₁ t).SameTopCoeffs (F₁ t) := hR.mono fun _ h =>
    ⟨maxwellianState_add_isReal h.1, maxwellianState_add_isReal h.2.1,
      maxwellianState_add_isReal h.2.2.1,
      sameTopCoeffs_add_maxwellian hs₀ (by linarith) h.2.2.2⟩
  have hfEq := frozenWeakEquation_full_density_tests hK hfwd hk hs₀ hs hγ hγ₁ hkin
    (hw.trans_le hwk) hT (hg.mono_exponent le_top) hf hEq
  exact phaseEnergyEquation_memW hK hk hs₀ hs hγ.le hγ₁ hkin hw Q hT hwk htr
    (f₀ + M) (maxwellianState_add_isReal hf₀) hbg he g₁ f₁ F₁ hg₁ hf₁ hF₁ hReal hfEq

end KineticTheory.Boltzmann.AMSY


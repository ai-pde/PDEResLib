import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.TimeTestEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealPhaseSobolev

/-! # Real combinations of separated Fourier–Schwartz modes -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev ComplexConjugate

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

private theorem ae_mode_derivative_toDistribution {s k : ℝ} {m₀ : ℝ≥0} (n : Λ) (φ : S)
    (a : SpatialDerivative) :
    let f := PhaseSobolev.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
      (WeightedBesselPotentialSpace.ofSchwartz φ)
    ∀ᵐ x : Position ∂volume, (f.derivative a x).toDistribution =
      (UnitAddTorus.mFourier n x * a.symbol n) • (φ : 𝓢'(V, ℂ)) := by
  intro f
  let c : H s (derivativeWeight m₀ k a) 2 := a.symbol n •
    WeightedBesselPotentialSpace.inclusionWeight ℂ (show derivativeWeight m₀ k a ≤
      derivativeWeight m₀ k none by
        simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
        exact sub_le_self _ (mul_nonneg m₀.property (Nat.cast_nonneg _)))
      (WeightedBesselPotentialSpace.ofSchwartz φ)
  let L := ContinuousLinearMap.toSpanSingleton ℂ c
  have h : f.derivative a = L.compLp (UnitAddTorus.mFourierLp 2 n) :=
    UnitAddTorus.mFourierModeLp_apply n c
  filter_upwards [L.coeFn_compLp (UnitAddTorus.mFourierLp 2 n),
    UnitAddTorus.coeFn_mFourierLp 2 n] with x hx hx'
  rw [h, hx, hx']
  change (UnitAddTorus.mFourier n x • c).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_smul]
  dsimp only [c]
  rw [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz, mul_smul]

/-- A spatial mode and its conjugate reflected mode define a real spatial
field, including every weak derivative represented in the phase space. -/
theorem PhaseSobolev.isReal_add_conjugate_mode {s k : ℝ} {m₀ : ℝ≥0} (n : Λ) (φ : S) :
    let f := PhaseSobolev.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
      (WeightedBesselPotentialSpace.ofSchwartz φ)
    let f' := PhaseSobolev.singleSpatialMode (s := s) (m₀ := m₀) (k := k) (-n)
      (WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ))
    (f + f').IsReal := by
  intro f f' a
  rw [map_add]
  filter_upwards [ae_mode_derivative_toDistribution (s := s) (m₀ := m₀) (k := k) n φ a,
    ae_mode_derivative_toDistribution (s := s) (m₀ := m₀) (k := k) (-n)
      (SchwartzMap.conjCLM φ) a, Lp.coeFn_add (f.derivative a) (f'.derivative a)]
    with x hf hf' hx
  change (f.derivative a x).toDistribution = _ at hf
  change (f'.derivative a x).toDistribution = _ at hf'
  rw [hx, Pi.add_apply, WeightedBesselPotentialSpace.toDistribution_add, hf, hf',
    UnitAddTorus.mFourier_neg, SpatialDerivative.symbol_neg, ← map_mul]
  let c := UnitAddTorus.mFourier n x * a.symbol n
  let u := (c • φ) + (conj c • SchwartzMap.conjCLM φ)
  change (c • (φ : 𝓢'(V, ℂ)) + conj c • (SchwartzMap.conjCLM φ : 𝓢'(V, ℂ))).IsReal
  have hU : (u : 𝓢'(V, ℂ)).IsReal :=
    (TemperedDistribution.isReal_toTemperedDistribution_iff u.hasTemperateGrowth).mpr (by
      intro v
      change (c * φ v + conj c * (SchwartzMap.conjCLM φ) v).im = 0
      rw [SchwartzMap.conjCLM_apply, ← map_mul, Complex.add_im, Complex.conj_im, add_neg_cancel])
  simpa only [u, map_add, map_smul] using hU

end KineticTheory.Boltzmann.AMSY

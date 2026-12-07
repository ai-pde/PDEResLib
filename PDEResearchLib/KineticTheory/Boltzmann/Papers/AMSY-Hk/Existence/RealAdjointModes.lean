import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTimeTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealJet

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

/-- `a.symbol (-n)` equals the complex conjugate of `a.symbol n`. -/
theorem spatialDerivative_symbol_neg (a : SpatialDerivative) (n : Λ) :
    a.symbol (-n) = conj (a.symbol n) := by
  have hc (i : Fin 3) :
      2 * (Real.pi : ℂ) * Complex.I * ((-n) i : ℂ) =
        conj (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) := by
    simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast]
    ring
  cases a with
  | none => simp [SpatialDerivative.symbol]
  | some a =>
    cases a with
    | inl i => exact hc i
    | inr ij => simp only [SpatialDerivative.symbol, map_mul, hc]

/-- A single spatial mode has velocity distribution equal almost everywhere to the torus character
times the differentiated Schwartz amplitude. -/
private theorem ae_mode_component_toDistribution {s k : ℝ} {m₀ : ℝ≥0} (n : Λ) (φ : S)
    (a : SpatialDerivative) :
    let f := WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
      (WeightedBesselPotentialSpace.ofSchwartz φ)
    ∀ᵐ x : Position ∂volume, (f.component a x).toDistribution =
      (UnitAddTorus.mFourier n x * a.symbol n) • (φ : 𝓢'(V, ℂ)) := by
  intro f
  let c : H s (derivativeWeight m₀ k a) 2 := a.symbol n •
    WeightedBesselPotentialSpace.inclusionWeight ℂ (show derivativeWeight m₀ k a ≤
      derivativeWeight m₀ k none by
        simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
        exact sub_le_self _ (mul_nonneg m₀.property (Nat.cast_nonneg _)))
      (WeightedBesselPotentialSpace.ofSchwartz φ)
  let L := ContinuousLinearMap.toSpanSingleton ℂ c
  have h : f.component a = L.compLp (UnitAddTorus.mFourierLp 2 n) :=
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

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 850000 in
/-- A spatial mode and its conjugate reflected mode define a real spatial
field, including every weak derivative represented in the phase space. -/
theorem WeightedJet.isReal_add_conjugate_mode {s k : ℝ} {m₀ : ℝ≥0} (n : Λ) (φ : S) :
    let f := WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
      (WeightedBesselPotentialSpace.ofSchwartz φ)
    let f' := WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) (-n)
      (WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ))
    (f + f').IsReal := by
  intro f f' a
  rw [map_add]
  filter_upwards [ae_mode_component_toDistribution (s := s) (m₀ := m₀) (k := k) n φ a,
    ae_mode_component_toDistribution (s := s) (m₀ := m₀) (k := k) (-n)
      (SchwartzMap.conjCLM φ) a, Lp.coeFn_add (f.component a) (f'.component a)]
    with x hf hf' hx
  change (f.component a x).toDistribution = _ at hf
  change (f'.component a x).toDistribution = _ at hf'
  rw [hx, Pi.add_apply, WeightedBesselPotentialSpace.toDistribution_add, hf, hf',
    UnitAddTorus.mFourier_neg, spatialDerivative_symbol_neg, ← map_mul]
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

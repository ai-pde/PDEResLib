import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.MacroProfileLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.LocalMomentPrimitives

/-! # Time primitives in the orthonormal macroscopic basis

The moment equations (6.3) of Section 6.1 (p. 990) give time primitives for polynomial moments of
`g` (`spatialMacroPolynomialCLM`). The tensor representation of `P g` uses the coefficients in an
orthonormal basis of `𝒩` (`macroProfileCoefficient`). This file converts the time primitives of the
first into time primitives of the second. The change of coordinates is a fixed triangular matrix
(`basisCoefficient`).

## Main result

* `SpatialMomentPrimitives.ae_eq_macroProfileCoefficient_primitive`: for `|α| < N`, the coefficient
  `∂^α cᵢ(t)` equals `∂^α cᵢ(0) - ∫₀ᵗ ∂^α (flux divergence)ᵢ`.

## Implementation notes

Only spatial orders `|α| < N` are treated. The primitive involves the divergence of the fluxes,
which costs one more spatial derivative.
-/

open Filter MeasureTheory PDEResLib Set
open scoped SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "I" => HydroIdx 3

/-! ### Change of coordinates -/

/-- The fixed triangular change of coordinates from the polynomial moment coordinates to the
orthonormal coefficients: mass `+ 3 ·` energy, momentum unchanged, and `√6 ·` energy. -/
private def basisCoefficient (f : I → Z) : I → Z
  | .mass => f .mass + 3 • f .energy
  | .mom i => f (.mom i)
  | .energy => Real.sqrt 6 • f .energy

/-- The inverse change of basis, checked coordinatewise. -/
private theorem basisCoefficient_normalization (f : I → Z) (i : I) :
    basisCoefficient (fun j => match j with
      | .mass => f .mass - (3 / Real.sqrt 6) • f .energy
      | .mom k => f (.mom k)
      | .energy => (Real.sqrt 6)⁻¹ • f .energy) i = f i := by
  cases i with
  | mass =>
    change f .mass - (3 / Real.sqrt 6) • f .energy +
      (3 : ℕ) • ((Real.sqrt 6)⁻¹ • f .energy) = _
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, ← div_eq_mul_inv]
    exact sub_add_cancel _ _
  | mom j => rfl
  | energy =>
    change Real.sqrt 6 • ((Real.sqrt 6)⁻¹ • f .energy) = _
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- A fixed linear change of coordinates preserves time-primitive identities. -/
private theorem basisCoefficient_apply_primitive
    {T : ℝ} (_hT : 0 < T) (q₀ : I → Z) (q G : I → ℝ → Z)
    (hG : ∀ i, IntegrableOn (G i) (Ioo 0 T))
    (h : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T), q i t = q₀ i + ∫ r in 0..t, G i r)
    (i : I) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), basisCoefficient (fun j => q j t) i =
      basisCoefficient q₀ i + ∫ r in 0..t, basisCoefficient (fun j => G j r) i := by
  filter_upwards [ae_all_iff.2 h, ae_restrict_mem measurableSet_Ioo] with t ht hI
  have hi (j : I) : IntervalIntegrable (G j) volume 0 t :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hI.1.le |>.2
      ((hG j).mono_set (Ioc_subset_Ioo_right hI.2))
  cases i with
  | mom j => exact ht (.mom j)
  | energy =>
    dsimp only [basisCoefficient]
    rw [ht .energy, smul_add, intervalIntegral.integral_smul]
  | mass =>
    dsimp only [basisCoefficient]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
    have hJ := intervalIntegral.integral_add (hi .mass) ((hi .energy).smul (3 : ℝ))
    simp only [Pi.smul_apply, intervalIntegral.integral_smul] at hJ
    rw [ht .mass, ht .energy, smul_add, hJ]
    abel

/-! ### The coefficient primitives -/

/-- In the differentiated macroscopic field, the orthonormal coefficient is a time primitive of the
corresponding conserved transport flux. It applies `basisCoefficient_apply_primitive` to the time
primitives of the polynomial moments. -/
theorem SpatialMomentPrimitives.ae_eq_macroProfileCoefficient_primitive
    {K : CollisionKernel 3} {s γ : ℝ} {hK : IsPowerLawNonCutoff K s γ} {hsoft : SoftPotential s γ}
    {hγ : max (-3) (-3 / 2 - 2 * s) < γ} {N M : ℕ} {hN : 3 ≤ N} {T : ℝ}
    {u₀ : H N} {u : ℝ → W K N} (hMom : SpatialMomentPrimitives hK hsoft hγ hN T u₀ u)
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (a : Ix (derivativeOrders N M)) (ha : (∑ j, spatialPartIndex a.val j) < N) (i : I) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      macroProfileCoefficient (u t).toEnergy a i = macroProfileCoefficient u₀ a i -
        ∫ r in 0..t, spatialFluxDivergenceCLM (macroBasisSchwartz i) ha (u r) := by
  let j : Ix (derivativeOrders N 0) :=
    ⟨momentSpatialIndex (spatialPartIndex a.val), momentSpatialIndex_mem ha.le⟩
  let q (i : I) := spatialMacroPolynomialCLM j i
  let G (i : I) := spatialMacroPolynomialSource (K := K) ha i
  have hQ (v : H N) (i : I) : basisCoefficient (fun k => q k v) i =
      macroProfileCoefficient v a i :=
    basisCoefficient_normalization (fun k => macroProfileCoefficient v a k) i
  have hG (v : W K N) (i : I) : basisCoefficient (fun k => G k v) i =
      -spatialFluxDivergenceCLM (macroBasisSchwartz i) ha v :=
    basisCoefficient_normalization
      (fun k => -spatialFluxDivergenceCLM (macroBasisSchwartz k) ha v) i
  have hPrim := basisCoefficient_apply_primitive hT (fun k => q k u₀)
    (fun k t => q k (u t).toEnergy) (fun k t => G k (u t))
    (fun k => ((G k).comp_memLp' hu).integrable one_le_two)
    (hMom.polynomial (spatialPartIndex a.val) ha) i
  filter_upwards [hPrim] with t ht
  rw [hQ, hQ] at ht
  simp_rw [hG, intervalIntegral.integral_neg] at ht
  simpa only [sub_eq_add_neg] using ht

end KineticTheory.Boltzmann.AMUXY.JFA

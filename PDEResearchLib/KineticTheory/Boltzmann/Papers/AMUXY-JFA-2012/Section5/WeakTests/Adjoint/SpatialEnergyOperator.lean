import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.InverseSymbol

/-!
# An exact spatial Sobolev lift of compact weak tests

This file defines the spatial energy operator `A φ = ∑_{|α|≤N} (−1)^{|α|} ∂^{2α}_x φ` on Schwartz
phase tests and computes its Fourier symbol `∑_{|α|≤N} ∏ⱼ (2π ξⱼ)^{2αⱼ}`. Composed with the inverse
multiplier of `InverseSymbol`, it gives the right inverse used for the exact test lift.

## Main results

* `spatialAxis`, `fourier_spatialAxis_iterate`: one-dimensional spatial derivatives in Fourier
  variables.
* `spatialSchwartzDerivative`, `fourier_spatialSchwartzDerivative`: multi-index derivatives.
* `signedSpatialTerm`, `signedSpatialSymbol`: one summand of the energy operator.
* `spatialEnergyOperator`, `fourier_spatialEnergyOperator`, `spatialEnergyOperator_inverse`.
-/

open FourierTransform MeasureTheory PDEResLib
open scoped FourierTransform LineDeriv RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => 𝓢(HilbertPhase, ℂ)

/-- A unit spatial direction in the phase Fourier variables. -/
def spatialAxis (j : Fin 3) : HilbertPhase :=
  WithLp.toLp 2 (EuclideanSpace.basisFun (Fin 3) ℝ j, 0)

/-- The inner product of a frequency with the spatial axis `j` is the spatial frequency `ξⱼ`. -/
private theorem inner_spatialAxis (ξ : HilbertPhase) (j : Fin 3) :
    ⟪ξ, spatialAxis j⟫ = spatialFrequency j ξ := by
  simp [spatialAxis, spatialFrequency, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]

/-- Apply, for each spatial coordinate `j` in the list, `α_j` derivatives along that axis. -/
private def spatialDerivList (a : A) (l : List (Fin 3)) (φ : S) : S :=
  l.foldr (fun j ψ => (∂_{spatialAxis j})^[a (Sum.inl j)] ψ) φ

/-- Fourier symbol of repeated differentiation along a spatial axis. -/
theorem fourier_spatialAxis_iterate (j : Fin 3) (n : ℕ) (φ : S) (ξ : HilbertPhase) :
    𝓕 ((∂_{spatialAxis j})^[n] φ) ξ =
      (2 * Real.pi * Complex.I * (spatialFrequency j ξ : ℂ)) ^ n * 𝓕 φ ξ := by
  have hθ : Function.HasTemperateGrowth (fun x : HilbertPhase => ⟪x, spatialAxis j⟫) :=
    ((innerSL ℝ).flip (spatialAxis j)).hasTemperateGrowth
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourier_lineDerivOp_eq]
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hθ, inner_spatialAxis, ih, pow_succ]
    simp only [smul_eq_mul, Complex.real_smul]
    ring

/-- The Fourier symbol of `spatialDerivList` is the product of the one-dimensional symbols. -/
private theorem fourier_spatialDerivList (a : A) (l : List (Fin 3)) (φ : S) (ξ : HilbertPhase) :
    𝓕 (spatialDerivList a l φ) ξ =
      (l.map fun j => (2 * Real.pi * Complex.I * (spatialFrequency j ξ : ℂ)) ^ a (Sum.inl j)).prod *
        𝓕 φ ξ := by
  induction l with
  | nil => simp [spatialDerivList]
  | cons j l ih =>
    simp only [spatialDerivList, List.foldr_cons, List.map_cons, List.prod_cons]
    rw [fourier_spatialAxis_iterate]
    change _ * 𝓕 (spatialDerivList a l φ) ξ = _
    rw [ih]
    ring

/-- Spatial derivatives of a Schwartz phase test in the coordinate convention
of the phase energy graph. -/
def spatialSchwartzDerivative (a : A) (φ : S) : S :=
  spatialDerivList a (List.finRange 3) φ

/-- The Fourier symbol of a spatial multi-index derivative. -/
theorem fourier_spatialSchwartzDerivative (a : A) (φ : S) (ξ : HilbertPhase) :
    𝓕 (spatialSchwartzDerivative a φ) ξ =
      (∏ j : Fin 3, (2 * Real.pi * Complex.I * (spatialFrequency j ξ : ℂ)) ^ a (Sum.inl j)) *
        𝓕 φ ξ := by
  rw [spatialSchwartzDerivative, fourier_spatialDerivList, ← Fin.prod_univ_def]

/-- One signed second derivative from the spatial energy operator. -/
def signedSpatialTerm (a : A) (φ : S) : S :=
  ((-1 : ℂ) ^ (∑ j : Fin 3, a (Sum.inl j))) •
    spatialSchwartzDerivative a (spatialSchwartzDerivative a φ)

/-- Two spatial derivatives and the integration-by-parts sign give the square symbol. -/
theorem signedSpatialSymbol (a : A) (ξ : HilbertPhase) :
    (-1 : ℂ) ^ (∑ j : Fin 3, a (Sum.inl j)) *
      (∏ j : Fin 3, (2 * Real.pi * Complex.I * (spatialFrequency j ξ : ℂ)) ^ a (Sum.inl j)) ^ 2 =
      (spatialMonomial a ξ : ℂ) ^ 2 := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [spatialMonomial, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
    Complex.ofReal_ofNat, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  let z : ℂ := 2 * (Real.pi : ℂ) * (spatialFrequency j ξ : ℂ)
  let k := a (Sum.inl j)
  change (-1 : ℂ) ^ k * ((2 * (Real.pi : ℂ) * Complex.I * (spatialFrequency j ξ : ℂ)) ^ k) ^ 2 =
    (z ^ k) ^ 2
  have h : 2 * (Real.pi : ℂ) * Complex.I * (spatialFrequency j ξ : ℂ) = z * Complex.I := by
    dsimp [z]
    ring
  rw [h, pow_right_comm (z * Complex.I) k 2, pow_right_comm z k 2,
    mul_pow z Complex.I 2, Complex.I_sq, ← mul_pow]
  congr 1
  ring

/-- The positive constant-coefficient operator whose weak pairing is the
sum of the spatial Sobolev energy pairings. -/
def spatialEnergyOperator (N : ℕ) (φ : S) : S :=
  ∑ a : Ix (derivativeOrders N 0), signedSpatialTerm a.val φ

/-- The Fourier transform of the spatial energy operator is multiplication by its symbol. -/
theorem fourier_spatialEnergyOperator (N : ℕ) (φ : S) (ξ : HilbertPhase) :
    𝓕 (spatialEnergyOperator N φ) ξ = (spatialEnergySymbol N ξ : ℂ) * 𝓕 φ ξ := by
  change (fourierCLM ℂ S (∑ a : Ix (derivativeOrders N 0), signedSpatialTerm a.val φ)) ξ = _
  rw [map_sum]
  simp only [sum_apply, spatialEnergySymbol, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (fourierCLM ℂ S (_ • spatialSchwartzDerivative _ _)) ξ = _
  rw [map_smul]
  simp only [smul_apply, smul_eq_mul, fourierCLM_apply,
    fourier_spatialSchwartzDerivative]
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((-1 : ℂ) ^ _), ← pow_two, signedSpatialSymbol]
  simp only [Complex.ofReal_pow]

/-- The Fourier multiplier gives a right inverse on all Schwartz phase tests. -/
theorem spatialEnergyOperator_inverse (N : ℕ) (φ : S) :
    spatialEnergyOperator N (spatialEnergyInverse N φ) = φ := by
  have h : 𝓕 (spatialEnergyOperator N (spatialEnergyInverse N φ)) = 𝓕 φ := by
    ext ξ
    rw [fourier_spatialEnergyOperator, spatialEnergyInverse_fourier]
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg (fun g : S => 𝓕⁻ g) h

end KineticTheory.Boltzmann.AMUXY.JFA

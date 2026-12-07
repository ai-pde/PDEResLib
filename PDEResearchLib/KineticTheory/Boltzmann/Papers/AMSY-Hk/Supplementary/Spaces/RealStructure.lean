import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure

/-! # The real structure of the weighted phase spaces

Complex conjugation of velocity distributions is a conjugate-linear isometric involution on
the weighted velocity spaces (`weightedConjugation`), on `PhaseL2` (`phaseConjugation`) and on
`WeightedJet` (`WeightedJet.conjugation`). Its fixed points are exactly the real elements, and
it reflects the spatial Fourier coefficients:
`phaseFourierCoeff s w n (phaseConjugation s w u) =
  weightedConjugation (Vel 3) s w 2 (phaseFourierCoeff s w (-n) u)`.

Consequently:
* an operator acting mode by mode through a conjugation-symmetric family of velocity maps
  (`IsConjSymmetricFamily`: `A (-n) (conj x) = conj (A n x)`) commutes with the conjugation and
  preserves reality (`WeightedJet.conjugation_commute`, `WeightedJet.IsReal.map`); the Fourier
  projection onto a symmetric finite set of modes is an instance;
* the complex inner product of two real elements is real (`WeightedJet.inner_eq_ofReal_re`).
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap ComplexConjugate InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Conjugate-linear involutions -/

section Abstract

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

end Abstract

/-! ### Conjugation of tempered distributions -/

section Tempered

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

end Tempered

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Conjugation on weighted Bessel potential spaces -/

variable {m ℓ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]


end Euclidean

/-! ### Conjugation on `PhaseL2` -/

section Phase

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (s w : ℝ)

variable {s w}

end Phase

/-! ### Conjugation on `WeightedJet` -/

section Weighted

variable {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/- Instance search through the subspace of `PiLp` of `L²` spaces is slow; the files
defining `WeightedJet` use the same bound. -/
set_option synthInstance.maxHeartbeats 150000


end Weighted

/-! ### Conjugation-symmetric families of velocity maps -/

section Family

variable {ι X Y Z : Type*} [InvolutiveNeg ι]

namespace IsConjSymmetricFamily

variable {σ : X → X} {ρ : Y → Y} {τ : Z → Z}

variable [AddCommGroup Y] [Module ℂ Y] {G : Type*} [FunLike G Y Y]
  [SemilinearMapClass G (starRingEnd ℂ) Y Y] {J : G}

end IsConjSymmetricFamily

end Family

/-! ### Mode-wise operators commute with the conjugation -/

section Commute

/-- An operator on `PhaseL2` acting on each Fourier coefficient through a conjugation-symmetric
family of velocity maps commutes with the conjugation. -/
theorem phaseConjugation_commute {s w t z : ℝ} {T : PhaseL2 s w → PhaseL2 t z}
    {A : (Fin 3 → ℤ) → WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 →
      WeightedBesselPotentialSpace (Vel 3) ℂ t z 2}
    (hT : ∀ u n, phaseFourierCoeff t z n (T u) = A n (phaseFourierCoeff s w n u))
    (hA : IsConjSymmetricFamily (weightedConjugation (Vel 3) s w 2)
      (weightedConjugation (Vel 3) t z 2) A) (u : PhaseL2 s w) :
    T (phaseConjugation s w u) = phaseConjugation t z (T u) := by
  apply phaseFourierCoeff_injective t z
  funext n
  simp only [hT, phaseFourierCoeff_phaseConjugation]
  simpa only [neg_neg] using hA (-n) (phaseFourierCoeff s w (-n) u)

/-- A mode-wise operator on `PhaseL2` built from a conjugation-symmetric family maps fields
with real velocity distributions to such fields. -/
theorem ae_isReal_map_of_isConjSymmetricFamily {s w t z : ℝ} {T : PhaseL2 s w → PhaseL2 t z}
    {A : (Fin 3 → ℤ) → WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 →
      WeightedBesselPotentialSpace (Vel 3) ℂ t z 2}
    (hT : ∀ u n, phaseFourierCoeff t z n (T u) = A n (phaseFourierCoeff s w n u))
    (hA : IsConjSymmetricFamily (weightedConjugation (Vel 3) s w 2)
      (weightedConjugation (Vel 3) t z 2) A) {u : PhaseL2 s w}
    (hu : ∀ᵐ x : Position ∂volume, (u x).toDistribution.IsReal) :
    ∀ᵐ x : Position ∂volume, (T u x).toDistribution.IsReal := by
  rw [← phaseConjugation_eq_self_iff] at hu ⊢
  rw [← phaseConjugation_commute hT hA, hu]

variable {s t k l : ℝ} {m₀ m₁ : ℝ≥0}

/- See the note in the section on `WeightedJet.conjugation`. -/
set_option synthInstance.maxHeartbeats 150000

end Commute

/-! ### Real pairings -/

section Pairing

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V']

/-- `(⟪x, y⟫_ℂ).im` equals `-(⟪x, Complex.I • y⟫_ℂ).re`. -/
private theorem im_inner_eq_neg_re_inner_smul {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (x y : U) : (⟪x, y⟫_ℂ).im = -(⟪x, Complex.I • y⟫_ℂ).re := by
  rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- A conjugate-linear isometry conjugates the inner product. -/
theorem inner_map_map_of_conjugateLinear (J : V →ₗᵢ⋆[ℂ] V') (x y : V) :
    ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hre (x y : V) : (⟪J x, J y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
    change RCLike.re ⟪J x, J y⟫_ℂ = RCLike.re ⟪x, y⟫_ℂ
    rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, ← map_add, ← map_sub,
      J.norm_map, J.norm_map]
  have hI : Complex.I • J y = J (-(Complex.I • y)) := by
    rw [map_neg, map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
  apply Complex.ext
  · rw [Complex.conj_re, hre]
  · rw [Complex.conj_im, im_inner_eq_neg_re_inner_smul (J x), im_inner_eq_neg_re_inner_smul x,
      hI, hre, inner_neg_right, Complex.neg_re, neg_neg]

/-- The inner product of two fixed points of a conjugate-linear isometry is real. -/
theorem im_inner_eq_zero_of_conjugateLinear (J : V →ₗᵢ⋆[ℂ] V) {x y : V} (hx : J x = x)
    (hy : J y = y) : (⟪x, y⟫_ℂ).im = 0 := by
  have h := congrArg Complex.im (inner_map_map_of_conjugateLinear J x y)
  rw [hx, hy, Complex.conj_im] at h
  linarith

/-- The complex inner product of two fields with real velocity distributions is real. -/
theorem inner_eq_ofReal_re_of_ae_isReal {s w : ℝ} {u v : PhaseL2 s w}
    (hu : ∀ᵐ x : Position ∂volume, (u x).toDistribution.IsReal)
    (hv : ∀ᵐ x : Position ∂volume, (v x).toDistribution.IsReal) :
    ⟪u, v⟫_ℂ = ((⟪u, v⟫_ℂ).re : ℂ) :=
  Complex.ext rfl ((im_inner_eq_zero_of_conjugateLinear
    (phaseConjugation s w).toLinearIsometry (phaseConjugation_eq_self_iff.2 hu)
    (phaseConjugation_eq_self_iff.2 hv)).trans (Complex.ofReal_im _).symm)

/- See the note in the section on `WeightedJet.conjugation`. -/
set_option synthInstance.maxHeartbeats 150000 in
/-- The complex inner product of two real weighted fields is real. -/
theorem WeightedJet.inner_eq_ofReal_re {s k : ℝ} {m₀ : ℝ≥0} {f g : WeightedJet s m₀ k}
    (hf : f.IsReal) (hg : g.IsReal) : ⟪f, g⟫_ℂ = ((⟪f, g⟫_ℂ).re : ℂ) :=
  Complex.ext rfl ((im_inner_eq_zero_of_conjugateLinear
    (WeightedJet.conjugation s m₀ k).toLinearIsometry (WeightedJet.conjugation_eq_self_iff.2 hf)
    (WeightedJet.conjugation_eq_self_iff.2 hg)).trans (Complex.ofReal_im _).symm)

end Pairing

end KineticTheory.Boltzmann.AMSY

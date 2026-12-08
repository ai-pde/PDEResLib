import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.TorusParsevalHilbert
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Basic

/-!
# The Gaussian spaces of the spectral part of AMSY

This file serves the spectral part (§4) of Alonso–Morimoto–Sun–Yang (AMSY). AMSY §4.1 writes
`f = µ + µ^{1/2} h` and studies `L(µ)` on `L²_v` in the variable `h`. This is the Gaussian space
`L²(µ^{-1/2} dv)` of `f - µ`, written in the conjugated variable; the isometry is
`h ↦ µ^{1/2} h`. The library's linearized Dirichlet form and macroscopic projection use the same
normalization.

The spectral theory and the enlargement theorem are over `ℂ`, so the spaces are complex. The
`x`-dependent space is `L²(𝕋ᵈ; L²_v)`: position outside, velocity inside, with the normalized
Haar measure on the torus (opened from `PDEResLib.TorusSobolev`). Its Fourier
coefficients reduce `L(µ) - v · ∇ₓ` to the modes `L(µ) - 2πi v · n`, `n ∈ ℤᵈ`.

## Main definitions

* `GaussianVelocitySpace d`: `L²(ℝᵈ_v; ℂ)`, the conjugated Gaussian velocity space;
* `GaussianPhaseSpace d`: `L²(𝕋ᵈ_x; L²(ℝᵈ_v; ℂ))`;
* `torusModeCoeff H n`: the `n`-th Fourier coefficient on `L²(𝕋ᵈ; H)` as a continuous linear
  map.

## Main results

* `hasSum_sq_norm_torusModeCoeff`: Parseval's identity;
* `torusModeCoeff_injective`: a function is determined by its Fourier coefficients.
-/

open MeasureTheory PDEResLib
open scoped ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian velocity space of AMSY §4.1 in the conjugated variable: `h ∈ L²(ℝᵈ; ℂ)`
represents the perturbation `µ^{1/2} h ∈ L²(µ^{-1/2} dv)`. -/
abbrev GaussianVelocitySpace (d : ℕ) := Lp ℂ 2 (volume : Measure (Vel d))

/-- The Gaussian phase space `L²(𝕋ᵈ_x; L²(ℝᵈ_v; ℂ))`, position outside and velocity inside. -/
abbrev GaussianPhaseSpace (d : ℕ) :=
  Lp (GaussianVelocitySpace d) 2 (volume : Measure (UnitAddTorus (Fin d)))

section Modes

variable {ι : Type*} [Fintype ι]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `n`-th Fourier coefficient on `L²(𝕋^ι; H)`, as a continuous linear map of norm at
most one. -/
def torusModeCoeff (n : ι → ℤ) :
    Lp H 2 (volume : Measure (UnitAddTorus ι)) →L[ℂ] H :=
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := ι) (H := H)).linearIsometryEquiv
  LinearMap.mkContinuous
    { toFun := fun f => U f n
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
    1 fun f => by
      change ‖U f n‖ ≤ 1 * ‖f‖
      simpa only [one_mul, U.norm_map] using lp.norm_apply_le_norm (by norm_num) (U f) n

variable {H}

/-- The torus Fourier coefficient has norm at most one. -/
theorem norm_torusModeCoeff_le (n : ι → ℤ) : ‖torusModeCoeff H n‖ ≤ 1 := by
  unfold torusModeCoeff
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem torusModeCoeff_apply (n : ι → ℤ) (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) :
    torusModeCoeff H n f = UnitAddTorus.mFourierCoeff (⇑f) n :=
  UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply f n

/-- Parseval's identity `Σₙ ‖f̂(n)‖² = ‖f‖²`. -/
theorem hasSum_sq_norm_torusModeCoeff (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun n => ‖torusModeCoeff H n f‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [torusModeCoeff_apply] using UnitAddTorus.hasSum_sq_norm_mFourierCoeff f

/-- `fun (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) n => torusModeCoeff H n f` is injective.
-/
theorem torusModeCoeff_injective :
    Function.Injective (fun (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) n =>
      torusModeCoeff H n f) := by
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := ι) (H := H)).linearIsometryEquiv
  intro f g h
  exact U.injective (Subtype.ext h)

end Modes

end KineticTheory.Boltzmann.AMSY

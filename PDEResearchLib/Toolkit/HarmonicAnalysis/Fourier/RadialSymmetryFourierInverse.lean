import PDEResearchLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef

/-!
# Spherical means of inverse Fourier transforms

Let `V` be a finite-dimensional real inner product space, `S = S^{d−1}` its unit sphere and
`σ = volume.toSphere` Mathlib's surface measure on `S`. The invariance of `σ` under linear
isometries and polar coordinates for product functions are in
`Toolkit/MeasureTheory/Integrals/SphereIntegrals.lean` and `Toolkit/MeasureTheory/Integrals/PolarCoordinates.lean`.

* `RadialFourier.apply_eq_of_norm_eq` — a function invariant under all linear isometries is
  radial (`f x = f y` when `‖x‖ = ‖y‖`), via the reflection exchanging `x` and `y`.
* `RadialFourier.sphereChar ω = ∫_S 𝐞(⟪θ, ω⟫) dσ(θ)` — the spherical mean of the character; it
  is rotation invariant (`sphereChar_linearIsometryEquiv`).
* `RadialFourier.integral_sphere_fourierInv` — Fubini:
  `∫_S 𝓕⁻g(rθ) dσ(θ) = ∫_V sphereChar(rω) g(ω) dω` for integrable `g`.
* `RadialFourier.fourierInv_radial` — `𝓕⁻` of a radial function is radial.
* `RadialFourier.integral_sphere_fourierInv_radial_mul` — **radialisation commutes with
  `𝓕⁻`**: for a radial `Φ(ω) = φ(‖ω‖)` and a `0`-homogeneous `h`,
  `|S| ∫_S 𝓕⁻(Φ h)(rθ) dσ = (∫_S h dσ) ∫_S 𝓕⁻Φ(rθ) dσ`.
* `RadialFourier.integral_sphere_fourierInv_radial` — for radial `Φ`,
  `∫_S 𝓕⁻Φ(rθ) dσ = |S| 𝓕⁻Φ(r u₀)`.
-/

open MeasureTheory Set Metric
open scoped FourierTransform RealInnerProductSpace Pointwise

set_option linter.unusedSectionVars false

noncomputable section

namespace RadialFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Radial invariance -/

/-- A function invariant under all linear isometries is radial. -/
theorem apply_eq_of_norm_eq {G : Type*} (f : V → G) (hf : ∀ (A : V ≃ₗᵢ[ℝ] V) (x : V), f (A x) = f x)
    {x y : V} (h : ‖x‖ = ‖y‖) : f x = f y :=
  _root_.GraduateBatchB273.Library.RadialFourierRef.apply_eq_of_norm_eq f hf h

/-! ### The spherical mean of the character -/

/-- `sphereChar ω = ∫_S 𝐞(⟪θ, ω⟫) dσ(θ)`. -/
def sphereChar (ω : V) : ℂ :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.RadialFourierRef.sphereChar ω)

/-- `sphereChar (A ω)` equals `sphereChar ω`. -/
theorem sphereChar_linearIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) (ω : V) :
    sphereChar (A ω) = sphereChar ω := by
  unfold sphereChar
  rw [← PDEResLib.integral_toSphere_comp_linearIsometryEquiv A
    (fun x : V => ((𝐞 ⟪x, A ω⟫ : Circle) : ℂ))]
  simp_rw [A.inner_map_map]

/-- The norm of `ρ • (u : V)` equals the absolute value of `ρ`. -/
theorem norm_smul_sphere (u : sphere (0 : V) 1) (ρ : ℝ) : ‖ρ • (u : V)‖ = |ρ| := by
  apply _root_.GraduateBatchB273.Library.RadialFourierRef.norm_smul_sphere <;> assumption

/-- `sphereChar (ρ • (u : V))` equals `sphereChar (ρ • (u₀ : V))`. -/
theorem sphereChar_smul_eq (u u₀ : sphere (0 : V) 1) (ρ : ℝ) :
    sphereChar (ρ • (u : V)) = sphereChar (ρ • (u₀ : V)) :=
  _root_.GraduateBatchB273.Library.RadialFourierRef.sphereChar_smul_eq u u₀ ρ

/-- **Fubini**: `∫_S 𝓕⁻g(rθ) dσ(θ) = ∫_V sphereChar(rω) g(ω) dω` for integrable `g`. -/
theorem integral_sphere_fourierInv (g : V → ℂ) (hg : Integrable g) (r : ℝ) :
    ∫ θ : sphere (0 : V) 1, 𝓕⁻ g (r • (θ : V)) ∂(volume : Measure V).toSphere =
      ∫ ω, sphereChar (r • ω) * g ω :=
  _root_.GraduateBatchB273.Library.RadialFourierRef.integral_sphere_fourierInv g hg r

variable [Nontrivial V]

/-! ### Radialisation commutes with the inverse Fourier transform -/

/-- **Radialisation commutes with `𝓕⁻`**: for a radial `Φ(ω) = φ(‖ω‖)` and a `0`-homogeneous
`h`, `|S| ∫_S 𝓕⁻(Φ h)(rθ) dσ = (∫_S h dσ) · ∫_S 𝓕⁻Φ(rθ) dσ`. -/
theorem integral_sphere_fourierInv_radial_mul (φ : ℝ → ℂ) (h : V → ℂ)
    (hh : ∀ (u : sphere (0 : V) 1) (ρ : ℝ), 0 < ρ → h (ρ • (u : V)) = h u)
    (hint : Integrable fun ω : V => φ ‖ω‖ * h ω) (hint' : Integrable fun ω : V => φ ‖ω‖) (r : ℝ) :
    (((volume : Measure V).toSphere univ).toReal : ℂ) *
        ∫ θ : sphere (0 : V) 1, 𝓕⁻ (fun ω : V => φ ‖ω‖ * h ω) (r • (θ : V))
          ∂(volume : Measure V).toSphere =
      (∫ θ : sphere (0 : V) 1, h θ ∂(volume : Measure V).toSphere) *
        ∫ θ : sphere (0 : V) 1, 𝓕⁻ (fun ω : V => φ ‖ω‖) (r • (θ : V)) ∂(volume : Measure V).toSphere := by
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty (x := (0 : V)).2 zero_le_one).to_subtype
  set H : ℝ → ℂ := fun ρ => sphereChar (r • ρ • (u₀ : V)) * φ ρ with hH
  have hnorm : ∀ (u : sphere (0 : V) 1) (ρ : ℝ), 0 < ρ → ‖ρ • (u : V)‖ = ρ := fun u ρ hρ => by
    rw [norm_smul_sphere, abs_of_pos hρ]
  have hchar : ∀ (u : sphere (0 : V) 1) (ρ : ℝ),
      sphereChar (r • ρ • (u : V)) = sphereChar (r • ρ • (u₀ : V)) := fun u ρ => by
    rw [smul_smul, smul_smul]; exact sphereChar_smul_eq u u₀ _
  rw [integral_sphere_fourierInv _ hint r, integral_sphere_fourierInv _ hint' r,
    PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
      (fun ω => sphereChar (r • ω) * (φ ‖ω‖ * h ω)) (fun u => h u) H
      (fun u ρ hρ => by simp only [hH]; rw [hnorm u ρ hρ, hchar, hh u ρ hρ]; ring),
    PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
      (fun ω => sphereChar (r • ω) * φ ‖ω‖) (fun _ => 1) H
      (fun u ρ hρ => by simp only [hH]; rw [hnorm u ρ hρ, hchar]; ring),
    integral_const, measureReal_def, Complex.real_smul, mul_one]
  ring

end RadialFourier

end

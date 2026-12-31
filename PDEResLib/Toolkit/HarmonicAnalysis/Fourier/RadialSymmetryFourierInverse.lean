import PDEResLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals
import Mathlib.Analysis.Fourier.Inversion

/-!
# Spherical means of inverse Fourier transforms

Let `V` be a finite-dimensional real inner product space, `S = S^{d−1}` its unit sphere and
`σ = volume.toSphere` Mathlib's surface measure on `S`. The invariance of `σ` under linear
isometries and polar coordinates for product functions are in
`Toolkit/MeasureTheory/Integrals/SphereIntegrals.lean` and
`Toolkit/MeasureTheory/Integrals/PolarCoordinates.lean`.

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


noncomputable section

namespace RadialFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Radial invariance -/

omit [FiniteDimensional ℝ V] [BorelSpace V] [MeasurableSpace V] in
/-- A function invariant under all linear isometries is radial. -/
theorem apply_eq_of_norm_eq {G : Type*} (f : V → G) (hf : ∀ (A : V ≃ₗᵢ[ℝ] V) (x : V), f (A x) = f x)
    {x y : V} (h : ‖x‖ = ‖y‖) : f x = f y := by
  rw [← hf ((ℝ ∙ (x - y))ᗮ.reflection) x, Submodule.reflection_sub h]

/-! ### The spherical mean of the character -/

/-- `sphereChar ω = ∫_S 𝐞(⟪θ, ω⟫) dσ(θ)`. -/
def sphereChar (ω : V) : ℂ :=
  ∫ θ : sphere (0 : V) 1, ((𝐞 ⟪(θ : V), ω⟫ : Circle) : ℂ) ∂(volume : Measure V).toSphere

/-- `sphereChar (A ω)` equals `sphereChar ω`. -/
theorem sphereChar_linearIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) (ω : V) :
    sphereChar (A ω) = sphereChar ω := by
  unfold sphereChar
  rw [← PDEResLib.integral_toSphere_comp_linearIsometryEquiv A
    (fun x : V ↦ ((𝐞 ⟪x, A ω⟫ : Circle) : ℂ))]
  simp_rw [A.inner_map_map]

omit [FiniteDimensional ℝ V] [BorelSpace V] [MeasurableSpace V] [InnerProductSpace ℝ V] in
/-- The norm of `ρ • (u : V)` equals the absolute value of `ρ`. -/
theorem norm_smul_sphere [NormedSpace ℝ V]
    (u : sphere (0 : V) 1) (ρ : ℝ) : ‖ρ • (u : V)‖ = |ρ| := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 u.property, mul_one, Real.norm_eq_abs]

/-- `sphereChar (ρ • (u : V))` equals `sphereChar (ρ • (u₀ : V))`. -/
theorem sphereChar_smul_eq (u u₀ : sphere (0 : V) 1) (ρ : ℝ) :
    sphereChar (ρ • (u : V)) = sphereChar (ρ • (u₀ : V)) :=
  apply_eq_of_norm_eq _ sphereChar_linearIsometryEquiv
    (by rw [norm_smul_sphere, norm_smul_sphere])

/-- **Fubini**: `∫_S 𝓕⁻g(rθ) dσ(θ) = ∫_V sphereChar(rω) g(ω) dω` for integrable `g`. -/
theorem integral_sphere_fourierInv (g : V → ℂ) (hg : Integrable g) (r : ℝ) :
    ∫ θ : sphere (0 : V) 1, 𝓕⁻ g (r • (θ : V)) ∂(volume : Measure V).toSphere =
      ∫ ω, sphereChar (r • ω) * g ω := by
  have h1 : ∀ θ : sphere (0 : V) 1, 𝓕⁻ g (r • (θ : V)) =
      ∫ ω, ((𝐞 ⟪(θ : V), r • ω⟫ : Circle) : ℂ) * g ω := by
    intro θ
    rw [Real.fourierInv_eq]
    congr 1
    funext ω
    rw [Circle.smul_def, smul_eq_mul, inner_smul_right, inner_smul_right, real_inner_comm]
  simp_rw [h1]
  have hcont : Continuous fun p : sphere (0 : V) 1 × V ↦
      ((𝐞 ⟪(p.1 : V), r • p.2⟫ : Circle) : ℂ) := by
    refine continuous_subtypeVal.comp (Real.continuous_fourierChar.comp ?_)
    exact (continuous_subtypeVal.comp continuous_fst).inner (continuous_const.smul continuous_snd)
  have hint : Integrable (Function.uncurry fun (θ : sphere (0 : V) 1) (ω : V) ↦
      ((𝐞 ⟪(θ : V), r • ω⟫ : Circle) : ℂ) * g ω)
      ((volume : Measure V).toSphere.prod volume) := by
    refine Integrable.mono' (hg.norm.comp_snd (volume : Measure V).toSphere)
      (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd) ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    obtain ⟨θ, ω⟩ := p
    rw [Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, one_mul]
  rw [integral_integral_swap hint]
  unfold sphereChar
  congr 1
  funext ω
  rw [← integral_mul_const]

variable [Nontrivial V]

/-! ### Radialisation commutes with the inverse Fourier transform -/

omit [Nontrivial V] in
/-- `𝓕⁻` of a radial function is invariant under linear isometries. -/
theorem fourierInv_radial (φ : ℝ → ℂ) (A : V ≃ₗᵢ[ℝ] V) (x : V) :
    𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (A x) = 𝓕⁻ (fun ω : V ↦ φ ‖ω‖) x := by
  rw [← Real.fourierInv_comp_linearIsometry A]
  have : ((fun ω : V ↦ φ ‖ω‖) ∘ ⇑A) = fun ω : V ↦ φ ‖ω‖ := by
    funext ω; simp [A.norm_map]
  rw [this]

omit [Nontrivial V] in
/-- The inverse Fourier transform of a radial function is radial. -/
theorem fourierInv_radial_smul_eq (φ : ℝ → ℂ) (u u₀ : sphere (0 : V) 1) (ρ : ℝ) :
    𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (ρ • (u : V)) = 𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (ρ • (u₀ : V)) :=
  apply_eq_of_norm_eq _ (fourierInv_radial φ) (by rw [norm_smul_sphere, norm_smul_sphere])

omit [Nontrivial V] in
/-- For `x ≠ 0`, `𝓕⁻Φ(x) = 𝓕⁻Φ(‖x‖ u₀)` for a radial `Φ`. -/
theorem fourierInv_radial_eq_norm_smul (φ : ℝ → ℂ) (u₀ : sphere (0 : V) 1) (x : V) :
    𝓕⁻ (fun ω : V ↦ φ ‖ω‖) x = 𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (‖x‖ • (u₀ : V)) :=
  apply_eq_of_norm_eq _ (fourierInv_radial φ)
    (by rw [norm_smul_sphere, abs_of_nonneg (norm_nonneg x)])

omit [Nontrivial V] in
/-- The spherical mean of `𝓕⁻Φ`, `Φ` radial, is `|S| · 𝓕⁻Φ(r u₀)`. -/
theorem integral_sphere_fourierInv_radial (φ : ℝ → ℂ) (r : ℝ) (u₀ : sphere (0 : V) 1) :
    ∫ θ : sphere (0 : V) 1, 𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (r • (θ : V)) ∂(volume : Measure V).toSphere =
      (((volume : Measure V).toSphere univ).toReal : ℂ) *
      𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (r • (u₀ : V)) := by
  simp_rw [fun θ ↦ fourierInv_radial_smul_eq φ θ u₀ r]
  rw [integral_const, measureReal_def, Complex.real_smul]

/-- **Radialisation commutes with `𝓕⁻`**: for a radial `Φ(ω) = φ(‖ω‖)` and a `0`-homogeneous
`h`, `|S| ∫_S 𝓕⁻(Φ h)(rθ) dσ = (∫_S h dσ) · ∫_S 𝓕⁻Φ(rθ) dσ`. -/
theorem integral_sphere_fourierInv_radial_mul (φ : ℝ → ℂ) (h : V → ℂ)
    (hh : ∀ (u : sphere (0 : V) 1) (ρ : ℝ), 0 < ρ → h (ρ • (u : V)) = h u)
    (hint : Integrable fun ω : V ↦ φ ‖ω‖ * h ω) (hint' : Integrable fun ω : V ↦ φ ‖ω‖) (r : ℝ) :
    (((volume : Measure V).toSphere univ).toReal : ℂ) *
        ∫ θ : sphere (0 : V) 1, 𝓕⁻ (fun ω : V ↦ φ ‖ω‖ * h ω) (r • (θ : V))
          ∂(volume : Measure V).toSphere =
      (∫ θ : sphere (0 : V) 1, h θ ∂(volume : Measure V).toSphere) *
        ∫ θ : sphere (0 : V) 1,
        𝓕⁻ (fun ω : V ↦ φ ‖ω‖) (r • (θ : V)) ∂(volume : Measure V).toSphere := by
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty (x := (0 : V)).2 zero_le_one).to_subtype
  set H : ℝ → ℂ := fun ρ ↦ sphereChar (r • ρ • (u₀ : V)) * φ ρ with hH
  have hnorm : ∀ (u : sphere (0 : V) 1) (ρ : ℝ), 0 < ρ → ‖ρ • (u : V)‖ = ρ := fun u ρ hρ ↦ by
    rw [norm_smul_sphere, abs_of_pos hρ]
  have hchar : ∀ (u : sphere (0 : V) 1) (ρ : ℝ),
      sphereChar (r • ρ • (u : V)) = sphereChar (r • ρ • (u₀ : V)) := fun u ρ ↦ by
    rw [smul_smul, smul_smul]; exact sphereChar_smul_eq u u₀ _
  rw [integral_sphere_fourierInv _ hint r, integral_sphere_fourierInv _ hint' r,
    PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
      (fun ω ↦ sphereChar (r • ω) * (φ ‖ω‖ * h ω)) (fun u ↦ h u) H
      (fun u ρ hρ ↦ by simp only [hH]; rw [hnorm u ρ hρ, hchar, hh u ρ hρ]; ring),
    PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
      (fun ω ↦ sphereChar (r • ω) * φ ‖ω‖) (fun _ ↦ 1) H
      (fun u ρ hρ ↦ by simp only [hH]; rw [hnorm u ρ hρ, hchar]; ring),
    integral_const, measureReal_def, Complex.real_smul, mul_one]
  ring

end RadialFourier

end

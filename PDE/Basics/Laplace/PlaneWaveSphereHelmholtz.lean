import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical superpositions of plane waves solve the Helmholtz equation

For `λ ≥ 0` and `ω ∈ E`, the plane wave `x ↦ e^{i√λ ⟪ω, x⟫}` (`Laplace.planeWave`) satisfies
`Δ e^{i√λ⟪ω,x⟫} = −λ|ω|² e^{i√λ⟪ω,x⟫}` (`Laplace.laplacian_planeWave`). Integrating over the unit
sphere against any finite measure `σ` on `S^{n-1}` (e.g. the surface measure `volume.toSphere`)
gives

  `φ(x) = ∫_{S^{n-1}} e^{i√λ⟪ω,x⟫} dσ(ω)`,  `Δφ = −λ φ`   (`Laplace.laplacian_sphereIntegral_planeWave`),

the Laplacian being Mathlib's `Δ` (`InnerProductSpace.laplacian`) for the ℂ-valued `φ`.
Differentiation under the integral sign is justified by dominated convergence
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`) with the constant bounds `√λ` and `λ` on the
first and second `x`-derivatives of the integrand. Consequently `u(x,t) = e^{−λt} φ(x)` solves the
heat equation `Δu − u_t = 0` on `E × ℝ` (`Laplace.heat_eq_exp_mul_sphereIntegral_planeWave`).

We also record the general formula `Δ f x = Σᵢ f''(eᵢ)(eᵢ)` for a twice Fréchet differentiable `f`
(`Laplace.laplacian_eq_sum_of_hasFDerivAt`).
-/

open InnerProductSpace Laplacian MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Laplace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Δ f x = Σᵢ f''(x)(eᵢ)(eᵢ)` when `f` has derivative `f'` everywhere and `f'` has derivative
`f''` at `x`. -/
theorem laplacian_eq_sum_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F} {f'' : E →L[ℝ] E →L[ℝ] F} {x : E}
    (hf' : ∀ y, HasFDerivAt f (f' y) y) (hf'' : HasFDerivAt f' f'' x) :
    Δ f x = ∑ i, f'' (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have h1 : fderiv ℝ f = f' := funext fun y => (hf' y).fderiv
  rw [h1, hf''.fderiv]
  simp

end General

/-! ### Plane waves -/

section PlaneWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The frequency `c = i√λ`. -/
noncomputable def freq (lam : ℝ) : ℂ := Complex.I * (Real.sqrt lam : ℂ)

/-- The plane wave `x ↦ exp(i√λ ⟪ω, x⟫)`. -/
noncomputable def planeWave (lam : ℝ) (ω x : E) : ℂ :=
  Complex.exp (freq lam * ((⟪ω, x⟫ : ℝ) : ℂ))

lemma planeWave_eq (lam : ℝ) (ω x : E) :
    planeWave lam ω x = Complex.exp (Complex.I * (Real.sqrt lam : ℂ) * ((⟪ω, x⟫ : ℝ) : ℂ)) := rfl

/-- The `x`-derivative of the plane wave: `v ↦ ⟪ω, v⟫ e^{c⟪ω,x⟫} c`. -/
noncomputable def planeWaveDeriv (lam : ℝ) (ω x : E) : E →L[ℝ] ℂ :=
  (innerSL ℝ ω).smulRight (planeWave lam ω x * freq lam)

/-- The second `x`-derivative of the plane wave. -/
noncomputable def planeWaveDeriv2 (lam : ℝ) (ω x : E) : E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRightL ℝ E ℂ (innerSL ℝ ω)).comp (freq lam • planeWaveDeriv lam ω x)

lemma norm_planeWave (lam : ℝ) (ω x : E) : ‖planeWave lam ω x‖ = 1 := by
  unfold planeWave freq
  rw [Complex.norm_exp]
  simp

lemma norm_freq (lam : ℝ) : ‖freq lam‖ = Real.sqrt lam := by
  unfold freq
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

lemma freq_mul_freq {lam : ℝ} (hlam : 0 ≤ lam) : freq lam * freq lam = -lam := by
  unfold freq
  have : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam]
  calc Complex.I * ↑(Real.sqrt lam) * (Complex.I * ↑(Real.sqrt lam))
      = (Complex.I * Complex.I) * (↑(Real.sqrt lam) * ↑(Real.sqrt lam)) := by ring
    _ = -lam := by rw [Complex.I_mul_I, this]; ring

/-- `r ↦ e^{c r}` (as a function of a real variable) has derivative `e^{c r} c`. -/
lemma hasDerivAt_exp_freq (lam : ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (freq lam * (r : ℂ)))
      (Complex.exp (freq lam * (r : ℂ)) * freq lam) r := by
  have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := by
    have := (hasDerivAt_id r).ofReal_comp
    simpa using this
  have h1 := (h0.const_mul (freq lam)).cexp
  refine h1.congr_deriv ?_
  ring

lemma smulRightL_apply' (c : E →L[ℝ] ℝ) (z : ℂ) :
    ContinuousLinearMap.smulRightL ℝ E ℂ c z = c.smulRight z := rfl

/-- First derivative of the plane wave. -/
theorem hasFDerivAt_planeWave (lam : ℝ) (ω x : E) :
    HasFDerivAt (planeWave lam ω) (planeWaveDeriv lam ω x) x := by
  have h := (hasDerivAt_exp_freq lam ⟪ω, x⟫).hasFDerivAt.comp x (innerSL ℝ ω).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    planeWaveDeriv, planeWave, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Complex.real_smul]

/-- Second derivative of the plane wave. -/
theorem hasFDerivAt_planeWaveDeriv (lam : ℝ) (ω x : E) :
    HasFDerivAt (planeWaveDeriv lam ω) (planeWaveDeriv2 lam ω x) x := by
  have hz : HasFDerivAt (fun y => planeWave lam ω y * freq lam) (freq lam • planeWaveDeriv lam ω x)
      x := (hasFDerivAt_planeWave lam ω x).mul_const (freq lam)
  have h := (ContinuousLinearMap.smulRightL ℝ E ℂ (innerSL ℝ ω)).hasFDerivAt.comp x hz
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  rfl

/-- The "diagonal" value of the second derivative: `f''(v)(v) = c² e^{c⟪ω,x⟫} ⟪ω,v⟫²`. -/
lemma planeWaveDeriv2_apply_self (lam : ℝ) (ω x v : E) :
    planeWaveDeriv2 lam ω x v v =
      freq lam * freq lam * planeWave lam ω x * (((⟪ω, v⟫ : ℝ) : ℂ) * ((⟪ω, v⟫ : ℝ) : ℂ)) := by
  simp only [planeWaveDeriv2, planeWaveDeriv, ContinuousLinearMap.comp_apply,
    smulRightL_apply', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply_apply, Complex.real_smul,
    smul_eq_mul]
  ring

/-- `Σᵢ f''(eᵢ)(eᵢ) = c² |ω|² e^{c⟪ω,x⟫}`. -/
lemma sum_planeWaveDeriv2 [FiniteDimensional ℝ E] (lam : ℝ) (ω x : E) :
    ∑ i, planeWaveDeriv2 lam ω x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      freq lam * freq lam * planeWave lam ω x * ((‖ω‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [planeWaveDeriv2_apply_self]
  rw [← Finset.mul_sum]
  congr 1
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left ω]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Pointwise Helmholtz equation** for a plane wave:
`Δ e^{i√λ⟪ω,x⟫} = −λ|ω|² e^{i√λ⟪ω,x⟫}`. -/
theorem laplacian_planeWave [FiniteDimensional ℝ E] {lam : ℝ} (hlam : 0 ≤ lam) (ω x : E) :
    Δ (planeWave lam ω) x = -lam * ((‖ω‖ ^ 2 : ℝ) : ℂ) * planeWave lam ω x := by
  rw [laplacian_eq_sum_of_hasFDerivAt (hasFDerivAt_planeWave lam ω)
    (hasFDerivAt_planeWaveDeriv lam ω x), sum_planeWaveDeriv2, freq_mul_freq hlam]
  ring

/-! ### Norm bounds for the derivatives -/

lemma norm_planeWaveDeriv {lam : ℝ} (hlam : 0 ≤ lam) (ω x : E) :
    ‖planeWaveDeriv lam ω x‖ = Real.sqrt lam * ‖ω‖ := by
  unfold planeWaveDeriv
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_mul, norm_planeWave,
    norm_freq lam]
  ring

lemma norm_planeWaveDeriv2_le {lam : ℝ} (hlam : 0 ≤ lam) (ω x : E) :
    ‖planeWaveDeriv2 lam ω x‖ ≤ lam * ‖ω‖ ^ 2 := by
  unfold planeWaveDeriv2
  calc ‖(ContinuousLinearMap.smulRightL ℝ E ℂ (innerSL ℝ ω)).comp
        (freq lam • planeWaveDeriv lam ω x)‖
      ≤ ‖ContinuousLinearMap.smulRightL ℝ E ℂ (innerSL ℝ ω)‖ * ‖freq lam • planeWaveDeriv lam ω x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ω‖ * (Real.sqrt lam * (Real.sqrt lam * ‖ω‖)) := by
        rw [ContinuousLinearMap.norm_smulRightL, innerSL_apply_norm, norm_smul, norm_freq lam,
          norm_planeWaveDeriv hlam]
    _ = lam * ‖ω‖ ^ 2 := by
        have h2 : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
        calc ‖ω‖ * (Real.sqrt lam * (Real.sqrt lam * ‖ω‖))
            = (Real.sqrt lam * Real.sqrt lam) * ‖ω‖ ^ 2 := by ring
          _ = lam * ‖ω‖ ^ 2 := by rw [h2]

end PlaneWave

/-! ### Integration over the sphere -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The spherical superposition `φ(x) = ∫_{S^{n-1}} e^{i√λ⟪ω,x⟫} dσ(ω)`. -/
noncomputable def sphereIntegralPlaneWave (σ : Measure (Metric.sphere (0 : E) 1)) (lam : ℝ)
    (x : E) : ℂ :=
  ∫ ω : Metric.sphere (0 : E) 1, planeWave lam (ω : E) x ∂σ

lemma norm_sphere (ω : Metric.sphere (0 : E) 1) : ‖(ω : E)‖ = 1 := by
  have := ω.2
  rwa [mem_sphere_zero_iff_norm] at this

lemma continuous_planeWave_sphere (lam : ℝ) (x : E) :
    Continuous (fun ω : Metric.sphere (0 : E) 1 => planeWave lam (ω : E) x) := by
  unfold planeWave
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_subtype_val.inner continuous_const))).cexp

lemma continuous_smulRightL_innerSL_sphere :
    Continuous (fun ω : Metric.sphere (0 : E) 1 =>
      ContinuousLinearMap.smulRightL ℝ E ℂ (innerSL ℝ (ω : E))) :=
  (ContinuousLinearMap.smulRightL ℝ E ℂ).continuous.comp
    ((innerSL ℝ).continuous.comp continuous_subtype_val)

lemma continuous_planeWaveDeriv_sphere (lam : ℝ) (x : E) :
    Continuous (fun ω : Metric.sphere (0 : E) 1 => planeWaveDeriv lam (ω : E) x) := by
  have h : Continuous (fun ω : Metric.sphere (0 : E) 1 =>
      ContinuousLinearMap.smulRightL ℝ E ℂ (innerSL ℝ (ω : E))
        (planeWave lam (ω : E) x * freq lam)) :=
    continuous_smulRightL_innerSL_sphere.clm_apply
      ((continuous_planeWave_sphere lam x).mul continuous_const)
  exact h

lemma continuous_planeWaveDeriv2_sphere (lam : ℝ) (x : E) :
    Continuous (fun ω : Metric.sphere (0 : E) 1 => planeWaveDeriv2 lam (ω : E) x) := by
  unfold planeWaveDeriv2
  exact continuous_smulRightL_innerSL_sphere.clm_comp
    ((continuous_planeWaveDeriv_sphere lam x).const_smul (freq lam))

/-- Instance shortcut: the operator norm on the iterated operator space `E →L[ℝ] E →L[ℝ] ℂ`.
(Typeclass search does not find `ContinuousENorm`/`PseudoMetrizableSpace` for this space on its
own, which are needed for the Bochner integrability of the second-derivative integrand.) -/
noncomputable scoped instance instNormedAddCommGroupCLM2 :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) :=
  inferInstance

variable (σ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure σ] {lam : ℝ}

lemma integrable_planeWave_sphere (lam : ℝ) (x : E) :
    Integrable (fun ω : Metric.sphere (0 : E) 1 => planeWave lam (ω : E) x) σ :=
  (integrable_const (1 : ℝ)).mono' (continuous_planeWave_sphere lam x).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simp [norm_planeWave])

lemma integrable_planeWaveDeriv_sphere (hlam : 0 ≤ lam) (x : E) :
    Integrable (fun ω : Metric.sphere (0 : E) 1 => planeWaveDeriv lam (ω : E) x) σ :=
  (integrable_const (Real.sqrt lam)).mono'
    (continuous_planeWaveDeriv_sphere lam x).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [norm_planeWaveDeriv hlam, norm_sphere, mul_one])

lemma integrable_planeWaveDeriv2_sphere (hlam : 0 ≤ lam) (x : E) :
    Integrable (fun ω : Metric.sphere (0 : E) 1 => planeWaveDeriv2 lam (ω : E) x) σ :=
  (integrable_const lam).mono' (continuous_planeWaveDeriv2_sphere lam x).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      have := norm_planeWaveDeriv2_le hlam (ω : E) x
      rw [norm_sphere, one_pow, mul_one] at this
      exact this)

/-- **Differentiation under the sphere integral** (first derivative). -/
theorem hasFDerivAt_sphereIntegralPlaneWave (hlam : 0 ≤ lam) (x : E) :
    HasFDerivAt (sphereIntegralPlaneWave σ lam)
      (∫ ω : Metric.sphere (0 : E) 1, planeWaveDeriv lam (ω : E) x ∂σ) x := by
  unfold sphereIntegralPlaneWave
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (bound := fun _ => Real.sqrt lam) Filter.univ_mem
    (Eventually.of_forall fun x' => (continuous_planeWave_sphere lam x').aestronglyMeasurable)
    (integrable_planeWave_sphere σ lam x)
    (continuous_planeWaveDeriv_sphere lam x).aestronglyMeasurable
    (Eventually.of_forall fun ω x' _ => ?_) (integrable_const _)
    (Eventually.of_forall fun ω x' _ => hasFDerivAt_planeWave lam (ω : E) x')
  rw [norm_planeWaveDeriv hlam, norm_sphere, mul_one]

/-- **Differentiation under the sphere integral** (second derivative). -/
theorem hasFDerivAt_sphereIntegralPlaneWave_deriv (hlam : 0 ≤ lam) (x : E) :
    HasFDerivAt (fun x' => ∫ ω : Metric.sphere (0 : E) 1, planeWaveDeriv lam (ω : E) x' ∂σ)
      (∫ ω : Metric.sphere (0 : E) 1, planeWaveDeriv2 lam (ω : E) x ∂σ) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := fun _ => lam)
    Filter.univ_mem
    (Eventually.of_forall fun x' => (continuous_planeWaveDeriv_sphere lam x').aestronglyMeasurable)
    (integrable_planeWaveDeriv_sphere σ hlam x)
    (continuous_planeWaveDeriv2_sphere lam x).aestronglyMeasurable
    (Eventually.of_forall fun ω x' _ => ?_) (integrable_const _)
    (Eventually.of_forall fun ω x' _ => hasFDerivAt_planeWaveDeriv lam (ω : E) x')
  have := norm_planeWaveDeriv2_le hlam (ω : E) x'
  rwa [norm_sphere, one_pow, mul_one] at this

/-- **Helmholtz equation for the spherical superposition**: `Δφ = −λφ`. -/
theorem laplacian_sphereIntegral_planeWave (hlam : 0 ≤ lam) (x : E) :
    Δ (sphereIntegralPlaneWave σ lam) x = -lam * sphereIntegralPlaneWave σ lam x := by
  rw [laplacian_eq_sum_of_hasFDerivAt (hasFDerivAt_sphereIntegralPlaneWave σ hlam)
    (hasFDerivAt_sphereIntegralPlaneWave_deriv σ hlam x)]
  have hint := integrable_planeWaveDeriv2_sphere σ hlam x
  have hsum : ∀ i, (∫ ω : Metric.sphere (0 : E) 1, planeWaveDeriv2 lam (ω : E) x ∂σ)
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      ∫ ω : Metric.sphere (0 : E) 1,
        planeWaveDeriv2 lam (ω : E) x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) ∂σ := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint, ContinuousLinearMap.integral_apply
      (hint.apply_continuousLinearMap _)]
  simp_rw [hsum]
  rw [← integral_finset_sum _
    (fun i _ => (hint.apply_continuousLinearMap _).apply_continuousLinearMap _)]
  unfold sphereIntegralPlaneWave
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show ∑ i, _ = _
  rw [sum_planeWaveDeriv2, norm_sphere, freq_mul_freq hlam]
  push_cast
  ring

/-- **Heat equation**: `u(x,t) = e^{−λt} φ(x)` satisfies `Δu − u_t = 0` on `E × ℝ`. -/
theorem heat_eq_exp_mul_sphereIntegral_planeWave (hlam : 0 ≤ lam) (x : E) (t : ℝ) :
    Δ (fun y => Complex.exp (-(lam : ℂ) * (t : ℂ)) * sphereIntegralPlaneWave σ lam y) x -
      deriv (fun τ : ℝ => Complex.exp (-(lam : ℂ) * (τ : ℂ)) * sphereIntegralPlaneWave σ lam x) t
      = 0 := by
  set a : ℂ := Complex.exp (-(lam : ℂ) * (t : ℂ)) with ha
  -- spatial Laplacian of `a • φ`
  have hlap : Δ (fun y => a * sphereIntegralPlaneWave σ lam y) x =
      a * (-lam * sphereIntegralPlaneWave σ lam x) := by
    rw [← laplacian_sphereIntegral_planeWave σ hlam x]
    have h1 := fun y => (hasFDerivAt_sphereIntegralPlaneWave σ hlam y).const_mul a
    have h2 := (hasFDerivAt_sphereIntegralPlaneWave_deriv σ hlam x).const_smul a
    rw [laplacian_eq_sum_of_hasFDerivAt h1 h2,
      laplacian_eq_sum_of_hasFDerivAt (hasFDerivAt_sphereIntegralPlaneWave σ hlam)
        (hasFDerivAt_sphereIntegralPlaneWave_deriv σ hlam x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  -- time derivative
  have hτ : HasDerivAt (fun τ : ℝ => Complex.exp (-(lam : ℂ) * (τ : ℂ)) *
      sphereIntegralPlaneWave σ lam x)
      (Complex.exp (-(lam : ℂ) * (t : ℂ)) * (-(lam : ℂ) * 1) * sphereIntegralPlaneWave σ lam x) t := by
    have h0 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := by
      have := (hasDerivAt_id t).ofReal_comp
      simpa using this
    exact ((h0.const_mul (-(lam : ℂ))).cexp).mul_const _
  rw [hτ.deriv, hlap]
  ring

end Sphere

end Laplace

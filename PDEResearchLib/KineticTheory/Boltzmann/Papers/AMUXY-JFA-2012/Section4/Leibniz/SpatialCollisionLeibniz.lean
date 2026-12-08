import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothPhaseCollision

/-! # The distributional spatial Leibniz rule for the common collision form

The collision operator acts only in the velocity variable, so a spatial derivative obeys the
ordinary product rule `∂^α_x Γ(f, g) = ∑ C Γ(∂^{α₁}_x f, ∂^{α₂}_x g)` (Section 4.1 of [AMUXY12]).
This file proves its tested form for the phase pairing
`phaseBackgroundPairing K m f g h = ∫_x (T(f(x, ·), g(x, ·), m), h(x, ·)) dx` on smooth compactly
supported phase functions: at each fixed collision configuration the `x`-integral of the derivative
of the product `f g h` vanishes, and Fubini sums over the collision variables.

## Main definitions

* `AMUXY.JFA.phaseDirectionalDerivative e f`: the classical derivative `z ↦ Df(z) e` on phase space.

## Main results

* `AMUXY.JFA.phaseBackgroundPairing_spatial_lineDeriv_of_integrable`: integration by parts in `x`
  when the three differentiated integrands are integrable.
* `IsPowerLawNonCutoff.phaseBackgroundPairing_spatial_lineDeriv`: the same identity on the smooth
  compactly supported core for every Maxwellian derivative background.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The classical phase derivative in direction (e): `(∂_e f)(z) = Df(z) e`, where `e = (e_x, e_v)`
is a phase vector. -/
def AMUXY.JFA.phaseDirectionalDerivative (e : Phase) (f : Phase → ℝ) : Phase → ℝ :=
  fun z => fderiv ℝ f z e

/-- A directional derivative of a smooth phase function is smooth. -/
theorem AMUXY.JFA.contDiff_phaseDirectionalDerivative {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (e : Phase) : ContDiff ℝ ∞ (phaseDirectionalDerivative e f) :=
  (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

/-- A directional derivative of a compactly supported phase function is compactly supported. -/
theorem AMUXY.JFA.hasCompactSupport_phaseDirectionalDerivative {f : Phase → ℝ}
    (hc : HasCompactSupport f) (e : Phase) :
    HasCompactSupport (phaseDirectionalDerivative e f) :=
  hc.fderiv_apply ℝ e

/-- Each spatial slice `x ↦ f(x, v)` of a compactly supported phase function is compactly
supported. -/
private theorem AMUXY.JFA.hasCompactSupport_spatialSlice {f : Phase → ℝ} (hc : HasCompactSupport f)
    (v : V) : HasCompactSupport (fun x : V => f (x, v)) := by
  obtain ⟨R, _, hR⟩ := exists_phase_support_radius hc
  apply (isCompact_closedBall (0 : V) R).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact mem_closedBall_zero_iff.mpr (hR (x, v) hx).1

/-- The derivative of a spatial slice is the phase derivative restricted to spatial directions. -/
private theorem AMUXY.JFA.hasFDerivAt_spatialSlice {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (x v : V) :
    HasFDerivAt (fun w : V => f (w, v))
      ((fderiv ℝ f (x, v)).comp (ContinuousLinearMap.inl ℝ V V)) x := by
  let L : V →L[ℝ] Phase := ContinuousLinearMap.inl ℝ V V
  let A (w : V) := L w + (0, v)
  have hA : HasFDerivAt A L x := L.hasFDerivAt.add_const _
  have he (w : V) : A w = (w, v) := by simp [A, L]
  have h := ((hf.differentiable (by simp) (A x)).hasFDerivAt.comp x hA)
  rw [he] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun w => congrArg f (he w).symm)

/-- At a fixed collision configuration `z = ((v, v_*), σ)`, the spatial integral of the sum of the
three integrands with one `x`-derivative on `f`, `g` or `h` vanishes: it is the integral of a
derivative of a compactly supported function of `x`. -/
private theorem AMUXY.JFA.integral_phaseBackground_spatial_derivative_eq_zero
    (m : S) (e : V) {f g h : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (z : Z) :
    (∫ x : V, phaseBackgroundIntegrand m (phaseDirectionalDerivative (e, 0) f) g h (x, z) +
      phaseBackgroundIntegrand m f (phaseDirectionalDerivative (e, 0) g) h (x, z) +
      phaseBackgroundIntegrand m f g (phaseDirectionalDerivative (e, 0) h) (x, z)) = 0 := by
  let p := collisionPair z
  let L (x : V) := f (x, p.2.2) * g (x, p.2.1) - f (x, p.1.2) * g (x, p.1.1)
  let H (x : V) := m p.1.2 * h (x, p.1.1) - m p.2.2 * h (x, p.2.1)
  have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have hH : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have hHc : HasCompactSupport H :=
    ((hasCompactSupport_spatialSlice hhc _).mul_left).sub
      (hasCompactSupport_spatialSlice hhc _).mul_left
  let Λ := hHc.mul_left.toSchwartzMap (hL.mul hH)
  have he (x : V) : phaseBackgroundIntegrand m (phaseDirectionalDerivative (e, 0) f) g h (x, z) +
      phaseBackgroundIntegrand m f (phaseDirectionalDerivative (e, 0) g) h (x, z) +
      phaseBackgroundIntegrand m f g (phaseDirectionalDerivative (e, 0) h) (x, z) = (∂_{e} Λ) x
        := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change _ = fderiv ℝ (fun x => L x * H x) x e
    have hF := (((hasFDerivAt_spatialSlice hf x p.2.2).mul
      (hasFDerivAt_spatialSlice hg x p.2.1)).sub
      ((hasFDerivAt_spatialSlice hf x p.1.2).mul
      (hasFDerivAt_spatialSlice hg x p.1.1)))
    have hG := (((hasFDerivAt_spatialSlice hh x p.1.1).const_mul (m p.1.2)).sub
      ((hasFDerivAt_spatialSlice hh x p.2.1).const_mul (m p.2.2)))
    have hd := (hF.mul hG).fderiv
    change fderiv ℝ (fun x => L x * H x) x = _ at hd
    rw [hd]
    simp only [sub_apply, Pi.sub_apply, Pi.mul_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, phaseDirectionalDerivative, phaseBackgroundIntegrand,
      backgroundCollisionIntegrand, perturbationInputDifference, backgroundTestDifference, p]
    ring
  simp_rw [he]
  have hd := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure V)) (B := ContinuousLinearMap.mul ℝ ℝ) (v := e)
    (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ)) (g := Λ) (g' := (∂_{e} Λ : S))
    (by simp)
    (by simpa using (∂_{e} Λ : S).integrable) (by simpa using Λ.integrable)
    (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt e)
    (fun x _ => (SchwartzMap.hasFDerivAt Λ x).hasLineDerivAt e)
  simpa using hd

/-- Spatial integration by parts for phase collision pairings whose
differentiated integrands are absolutely integrable:
`-P(f, g, ∂_{(e, 0)} h) = P(∂_{(e, 0)} f, g, h) + P(f, ∂_{(e, 0)} g, h)` for
`P = phaseBackgroundPairing K m`. -/
theorem AMUXY.JFA.phaseBackgroundPairing_spatial_lineDeriv_of_integrable {K : CollisionKernel 3}
    (m : S) (e : V) {f g h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h)
    (h₁ : Integrable (phaseBackgroundIntegrand m (phaseDirectionalDerivative (e, 0) f) g h)
      ((volume : Measure V).prod K.collisionMeasure))
    (h₂ : Integrable (phaseBackgroundIntegrand m f (phaseDirectionalDerivative (e, 0) g) h)
      ((volume : Measure V).prod K.collisionMeasure))
    (h₃ : Integrable (phaseBackgroundIntegrand m f g (phaseDirectionalDerivative (e, 0) h))
      ((volume : Measure V).prod K.collisionMeasure)) :
    -phaseBackgroundPairing K m f g (phaseDirectionalDerivative (e, 0) h) =
      phaseBackgroundPairing K m (phaseDirectionalDerivative (e, 0) f) g h +
        phaseBackgroundPairing K m f (phaseDirectionalDerivative (e, 0) g) h := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  let μ := (volume : Measure V).prod K.collisionMeasure
  let d := phaseDirectionalDerivative (e, 0)
  have hz : (∫ z, ((phaseBackgroundIntegrand m (d f) g h +
      phaseBackgroundIntegrand m f (d g) h) + phaseBackgroundIntegrand m f g (d h)) z ∂μ) = 0 := by
    rw [integral_prod_symm _ ((h₁.add h₂).add h₃)]
    change (∫ z : Z, ∫ x : V, phaseBackgroundIntegrand m (phaseDirectionalDerivative (e, 0) f)
      g h (x, z) + phaseBackgroundIntegrand m f (phaseDirectionalDerivative (e, 0) g) h (x, z) +
        phaseBackgroundIntegrand m f g (phaseDirectionalDerivative (e, 0) h) (x, z)
      ∂(volume : Measure V) ∂K.collisionMeasure) = 0
    simp_rw [integral_phaseBackground_spatial_derivative_eq_zero m e hf hg hh hhc, integral_zero]
  rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂] at hz
  have he {F G H : Phase → ℝ} (hi : Integrable (phaseBackgroundIntegrand m F G H) μ) :
      phaseBackgroundPairing K m F G H =
        (1 / 2 : ℝ) * ∫ z, phaseBackgroundIntegrand m F G H z ∂μ := by
    unfold phaseBackgroundPairing backgroundCollisionPairing
    rw [integral_const_mul, integral_prod _ hi]
    rfl
  rw [he h₁, he h₂, he h₃]
  linarith only [hz]

/-- Moving a spatial derivative from the test to the two inputs of the
collision pairing gives the spatial part of (4.4). Integrability of the three integrands on the
smooth core comes from the uniform slice bounds of `SmoothPhaseCollision`. -/
theorem NonCutoff.IsPowerLawNonCutoff.phaseBackgroundPairing_spatial_lineDeriv
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (E : List V) (e : V) {f g h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    -phaseBackgroundPairing K (maxwellianDerivative E) f g
          (phaseDirectionalDerivative (e, 0) h) =
      phaseBackgroundPairing K (maxwellianDerivative E) (phaseDirectionalDerivative (e, 0) f) g h +
        phaseBackgroundPairing K (maxwellianDerivative E) f (phaseDirectionalDerivative (e, 0) g) h
          := by
  have h₁ := hK.integrable_phaseBackgroundIntegrand E
    ((contDiff_phaseDirectionalDerivative hf (e, 0)).of_le (by simp))
      (hg.of_le (by simp)) (hh.of_le (by simp)) (hasCompactSupport_phaseDirectionalDerivative hfc _)
      hgc hhc
  have h₂ := hK.integrable_phaseBackgroundIntegrand E (hf.of_le (by simp))
    ((contDiff_phaseDirectionalDerivative hg (e, 0)).of_le (by simp))
      (hh.of_le (by simp)) hfc (hasCompactSupport_phaseDirectionalDerivative hgc _) hhc
  have h₃ := hK.integrable_phaseBackgroundIntegrand E (hf.of_le (by simp)) (hg.of_le (by simp))
    ((contDiff_phaseDirectionalDerivative hh (e, 0)).of_le (by simp))
      hfc hgc (hasCompactSupport_phaseDirectionalDerivative hhc _)
  exact phaseBackgroundPairing_spatial_lineDeriv_of_integrable
    (maxwellianDerivative E) e hf hg hh hhc h₁ h₂ h₃

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialWeakForm

/-! # Recovering the complex weak tests from the real polynomial transposition -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- If `∀ x, (a x).re = 0` and `∀ x, a (Complex.I • x) = Complex.I * a x`, then for every `x`, `a
x` vanishes. -/
private theorem complex_eq_zero_of_real_tests {X : Type*} [SMul ℂ X]
    (a : X → ℂ) (h : ∀ x, (a x).re = 0) (hI : ∀ x, a (Complex.I • x) = Complex.I * a x) :
    ∀ x, a x = 0 := by
  intro x
  have hIm := h (Complex.I • x)
  rw [hI, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hIm
  exact Complex.ext (h x) (neg_eq_zero.mp hIm)

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `u` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`, then `fun t =>
viscousPhaseTestResidual m₀ lam n φ η t (u t)` is integrable on `Ioo 0 T`. -/
private theorem integrable_viscousPhaseTest {T w m₀ lam : ℝ}
    (u : ℝ → PhaseL2 0 w) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun t => viscousPhaseTestResidual m₀ lam n φ η t (u t)) (Ioo 0 T) := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let L := phaseMomentCLM w n (viscosityTest m₀ lam φ)
  have hη : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have h := ((L.comp_memLp' hu).integrable (by norm_num)).mul_of_top_left hη.ofReal
  refine (h.const_mul (2 : ℂ)).congr (ae_of_all _ fun t => ?_)
  change (2 : ℂ) * (L (u t) * (η t : ℂ)) = (2 * (η t : ℂ)) * L (u t)
  ring

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `s < 1`, `0 ≤ γ`, `γ ≤ 1`, `∀ r ≥
0, K.kin r = r ^ γ`, and `9 / 2 < w`. Then `polynomialPhaseCorrection K R M n (c • φ) u` equals `c
* polynomialPhaseCorrection K R M n φ u`. -/
private theorem polynomialPhaseCorrection_smul_test {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (R : ℕ) (M : ℝ) (n : Modes) (u : PhaseL2 0 w) (φ : S) (c : ℂ) :
    polynomialPhaseCorrection K R M n (c • φ) u = c * polynomialPhaseCorrection K R M n φ u := by
  let C := collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n u (maxwellianPhase w)
  let L (χ : S) := phaseMomentCLM w n χ ((weightedVelocityCutoff R w).compLpL 2 volume u)
  have hC (χ : S) : C χ = collisionMoment K n χ
      (fun x v => (velocityRepresentative (u x) v).re) (fun _ => stdMaxwellian 3) :=
    collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ hγ₁ hkin hw u n χ
  have hS : L (c • φ) = c * L φ := by
    let v := phaseFourierCoeff 0 w n ((weightedVelocityCutoff R w).compLpL 2 volume u)
    let m := v.toDistribution.toLinearMap
    exact m.map_smul c φ
  unfold polynomialPhaseCorrection
  rw [← hC, ← hC]
  change (M : ℂ) * L (c • φ) - C (c • φ) = c * ((M : ℂ) * L φ - C φ)
  rw [hS, map_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pointwise real part of the polynomial weak test, including both linear
corrections and viscosity. -/
theorem polynomial_viscous_test_re {K : CollisionKernel 3} {m₀ : ℝ≥0} {k κ lam M : ℝ}
    (R : ℕ) (g f : WeightedJet 0 m₀ k) (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)) (t : ℝ) :
    let w := derivativeWeight m₀ k none
    let L := frozenPhaseTestResidual K n φ η (fun _ => g.component none) t (f.component none)
    let C := polynomialPhaseCorrection K R M n φ (f.component none)
    let D := viscousPhaseTestResidual (w := w) (m₀ : ℝ) lam n φ η t (f.component none)
    (L + (η t : ℂ) * C + (κ : ℂ) * D).re =
      separatedAdjointResidual K κ lam g f n φ (η t) (deriv η t) +
        η t * polynomialViscousCorrection K R M f n φ := by
  intro w L C D
  have hC : C.re = polynomialViscousCorrection K R M f n φ :=
    polynomialPhaseCorrection_re R M n φ f
  rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, hC]
  dsimp only [L, D, frozenPhaseTestResidual, viscousPhaseTestResidual,
    separatedAdjointResidual, frozenSpatialResidual]
  have hM (χ : S) : phaseMomentCLM (derivativeWeight m₀ k none) n χ (f.component none) =
      f.moment n χ := rfl
  simp only [w, hM, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero]
  have hneg (r : ℝ) (z : ℂ) : (-(r : ℂ) * z).re = -(r * z.re) :=
    calc
      _ = (-((r : ℂ) * z)).re := by rw [neg_mul]
      _ = -(r * z.re) := by rw [Complex.neg_re, Complex.re_ofReal_mul]
  try rw [hneg]
  change -(deriv η t * (f.moment n φ).re) -
      η t * ((f.moment n (transportTest n φ)).re +
        (collisionMoment K n φ g.density f.perturbation).re) +
      η t * polynomialViscousCorrection K R M f n φ +
      κ * (2 * η t * (f.moment n (viscosityTest m₀ lam φ)).re) = _
  ring

set_option maxHeartbeats 625000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The polynomial viscous test residual is homogeneous under real scaling of the velocity test.
-/
private theorem polynomial_viscous_test_smul {K : CollisionKernel 3}
    {s γ k κ lam M : ℝ} {m₀ B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (g f : WeightedJet 0 m₀ k) (n : Modes) (η : 𝓢(ℝ, ℝ))
    (t : ℝ) (φ : S) (a : ℂ) :
    let L (ψ : S) := frozenPhaseTestResidual K n ψ η
      (fun _ => g.component none) t (f.component none) +
      (η t : ℂ) * polynomialPhaseCorrection K R M n ψ (f.component none) +
      (κ : ℂ) * viscousPhaseTestResidual m₀ lam n ψ η t (f.component none)
    L (a • φ) = a * L φ := by
  intro L
  let F := frozenSpatialResidualₗ (κ := κ) (lam := lam) hK hk hs hγ hγ₁ hkin hw g f n
  let P := separatedMomentOnTest f n
  have hL (ψ : S) : L ψ = -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * P ψ - (η t : ℂ) * F ψ +
      (η t : ℂ) * polynomialPhaseCorrection K R M n ψ (f.component none) := by
    have hF : F ψ = frozenSpatialResidual K κ lam g f n ψ :=
      frozenSpatialResidualₗ_apply hK hk hs hγ hγ₁ hkin hw g f n ψ
    rw [hF]
    change (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * f.moment n ψ -
      (η t : ℂ) * (f.moment n (transportTest n ψ) +
        collisionMoment K n ψ g.density f.perturbation)) +
      (η t : ℂ) * polynomialPhaseCorrection K R M n ψ (f.component none) +
      (κ : ℂ) * (2 * (η t : ℂ) * f.moment n (viscosityTest m₀ lam ψ)) = _
    rw [frozenSpatialResidual]
    change _ = -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * f.moment n ψ - _ + _
    ring
  rw [hL, hL, map_smul, map_smul,
    polynomialPhaseCorrection_smul_test hK hk hs hγ hγ₁ hkin hw R M n]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 825000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The transposition identity tested with a Schwartz function and its
imaginary multiple gives the complex equation required by the viscosity limit. -/
theorem polynomial_viscous_complex_test_of_real {K : CollisionKernel 3}
    {s γ k T κ lam M : ℝ} {m₀ B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (g f q : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hq : MemLp q 2 (volume.restrict (Ioo 0 T))) (n : Modes) (η : 𝓢(ℝ, ℝ))
    (hEq : ∀ ψ : S,
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (f t) n ψ (η t) (deriv η t) +
        η t * polynomialViscousCorrection K R M (f t) n ψ) =
      η 0 * (f₀.moment n ψ).re + ∫ t in Ioo 0 T, η t *
        (collisionMoment K n ψ (g t).perturbation (q t).perturbation).re) (φ : S) :
    let L t v := frozenPhaseTestResidual K n φ η (fun r => (g r).component none) t v +
      (η t : ℂ) * polynomialPhaseCorrection K R M n φ v
    let D := viscousPhaseTestResidual (m₀ : ℝ) lam n φ η
    (∫ t in Ioo 0 T, L t ((f t).component none)) +
      (κ : ℂ) * (∫ t in Ioo 0 T, D t ((f t).component none)) =
      (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
        collisionMoment K n φ (g t).perturbation (q t).perturbation := by
  intro Lφ Dφ
  let ν := volume.restrict (Ioo 0 T)
  let g₀ (t : ℝ) := (g t).component none
  let f₁ (t : ℝ) := (f t).component none
  let L (ψ : S) (t : ℝ) := frozenPhaseTestResidual K n ψ η g₀ t (f₁ t) +
    (η t : ℂ) * polynomialPhaseCorrection K R M n ψ (f₁ t)
  let D (ψ : S) (t : ℝ) := viscousPhaseTestResidual (m₀ : ℝ) lam n ψ η t (f₁ t)
  let A (ψ : S) (t : ℝ) := L ψ t + (κ : ℂ) * D ψ t
  let F (ψ : S) (t : ℝ) := (η t : ℂ) * collisionMoment K n ψ (g t).perturbation (q t).perturbation
  let Z (ψ : S) := (∫ t, A ψ t ∂ν) - ((η 0 : ℂ) * f₀.moment n ψ + ∫ t, F ψ t ∂ν)
  have hL (ψ : S) : Integrable (L ψ) ν := by
    obtain ⟨B, hB, he⟩ := exists_polynomial_test_memLp hK hk hs hγ hγ₁ hkin hw R M n ψ η
      (WeightedJet.memLp_top_component hg)
    have h := (ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
      (WeightedJet.memLp_top_component hf) hB
    exact (memLp_one_iff_integrable.mp h).congr (ae_of_all _ fun t => he t (f₁ t))
  have hD (ψ : S) : Integrable (D ψ) ν :=
    integrable_viscousPhaseTest f₁ (WeightedJet.memLp_top_component hf) n ψ η
  have hF (ψ : S) : Integrable (F ψ) ν := by
    obtain ⟨B, hB⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n ψ
    have hb := B.memLp_of_bilin 1 (WeightedJet.memLp_top_component hg)
      (WeightedJet.memLp_top_component hq)
    have hη : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
    have h := (memLp_one_iff_integrable.mp hb).mul_of_top_left hη.ofReal
    refine h.congr (ae_of_all _ fun t => ?_)
    change B (g₀ t) ((q t).component none) * (η t : ℂ) = F ψ t
    exact (mul_comm _ _).trans (congrArg ((η t : ℂ) * ·) (hB (g₀ t) ((q t).component none)).2)
  have hRe (ψ : S) : (Z ψ).re = 0 := by
    have hAi : Integrable (A ψ) ν := (hL ψ).add ((hD ψ).const_mul (κ : ℂ))
    change ((∫ t, A ψ t ∂ν) - ((η 0 : ℂ) * f₀.moment n ψ + ∫ t, F ψ t ∂ν)).re = 0
    have ha : (∫ t, A ψ t ∂ν).re = ∫ t, (A ψ t).re ∂ν := (integral_re hAi).symm
    have hb : (∫ t, F ψ t ∂ν).re = ∫ t, (F ψ t).re ∂ν := (integral_re (hF ψ)).symm
    rw [Complex.sub_re, Complex.add_re, ha, hb, Complex.re_ofReal_mul]
    have hR (t : ℝ) : (A ψ t).re =
        separatedAdjointResidual K κ lam (g t) (f t) n ψ (η t) (deriv η t) +
          η t * polynomialViscousCorrection K R M (f t) n ψ :=
      polynomial_viscous_test_re (κ := κ) (lam := lam) (M := M)
        (K := K) R (g t) (f t) n ψ η t
    simp only [hR, F, Complex.re_ofReal_mul, sub_eq_zero]
    exact hEq ψ
  have hI (ψ : S) : Z (Complex.I • ψ) = Complex.I * Z ψ := by
    have hA (t : ℝ) : A (Complex.I • ψ) t = Complex.I * A ψ t :=
      polynomial_viscous_test_smul (κ := κ) (lam := lam) (M := M)
        hK hk hs hγ hγ₁ hkin hw R (g t) (f t) n η t ψ Complex.I
    have hSource (t : ℝ) : F (Complex.I • ψ) t = Complex.I * F ψ t := by
      let C := collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n (g₀ t) ((q t).component none)
      have he (χ : S) : C χ = collisionMoment K n χ (g t).perturbation (q t).perturbation :=
        collisionMomentPhaseTestₗ_apply hK hk hs hγ hγ₁ hkin hw n (g₀ t) ((q t).component none) χ
      simp only [F, ← he, map_smul, smul_eq_mul]
      ring
    have h₀ (χ : S) : separatedMomentOnTest f₀ n χ = f₀.moment n χ := rfl
    simp only [Z, hA, hSource, integral_const_mul, ← h₀, map_smul, smul_eq_mul]
    ring
  have hz := complex_eq_zero_of_real_tests Z hRe hI φ
  have he := sub_eq_zero.mp hz
  change (∫ t, L φ t + (κ : ℂ) * D φ t ∂ν) = _ at he
  rw [integral_add (hL φ) ((hD φ).const_mul (κ : ℂ)), integral_const_mul] at he
  exact he

end KineticTheory.Boltzmann.AMSY

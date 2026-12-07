import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointData
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalCutoffForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedAdjointTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialIdentification

/-! # Lower-weight tests of the polynomial splitting equation -/

open Filter MeasureTheory Set PDEResLib Topology WeakConv
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The two linear corrections in (S1) as a complex Fourier moment. -/
def polynomialPhaseCorrection {w : ℝ} (K : CollisionKernel 3) (R : ℕ)
    (M : ℝ) (n : Modes) (φ : S) (z : PhaseL2 0 w) : ℂ :=
  (M : ℂ) * phaseMomentCLM w n φ ((weightedVelocityCutoff R w).compLpL 2 volume z) -
    collisionMoment K n φ (fun x v => (velocityRepresentative (z x) v).re)
      (fun _ => stdMaxwellian 3)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The velocity cutoff and the restored Maxwellian term pass to the
inviscid limit by continuity of the separated test on the polynomial pivot. -/
theorem exists_continuous_polynomialPhaseCorrection {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (R : ℕ) (M : ℝ) (n : Modes) (φ : S) :
    ∃ L : PhaseL2 0 w →L[ℝ] ℂ, ∀ z, L z = polynomialPhaseCorrection K R M n φ z := by
  obtain ⟨J, hJ⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  let C := ((phaseMomentCLM w n φ).comp
    ((weightedVelocityCutoff R w).compLpL 2 volume)).restrictScalars ℝ
  refine ⟨M • C - J, fun z => ?_⟩
  rw [polynomialPhaseCorrection, sub_apply, smul_apply, Complex.real_smul, (hJ z).2]
  rfl

/-- Equation (S1) in the separated tests used for the inviscid limit. -/
def PolynomialWeakEquation (K : CollisionKernel 3) (T : ℝ) (R : ℕ) (M : ℝ)
    {m₀ : ℝ≥0} {k : ℝ} (g p q : ℝ → WeightedJet 0 m₀ k)
    (f₀ : WeightedJet 0 m₀ k) : Prop :=
  ∀ (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
    let w := derivativeWeight m₀ k none
    let u (r : ℝ) := (p r).component none
    let F (t : ℝ) := collisionMoment K n φ (g t).perturbation (q t).perturbation
    (∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η (fun r => (g r).component none) t (u t) +
      (η t : ℂ) * polynomialPhaseCorrection (w := w) K R M n φ (u t)) =
      (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) * F t

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Testing a mixed polynomial collision moment against a Schwartz time factor gives an integrable
function on the time interval. -/
private theorem integrable_polynomial_mixed_test {K : CollisionKernel 3} {s γ k T : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    {f q : ℝ → WeightedJet 0 m₀ k} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hq : MemLp q 2 (volume.restrict (Ioo 0 T))) (n : Modes) (φ : S)
    (η : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun t => (η t : ℂ) *
      collisionMoment K n φ (f t).perturbation (q t).perturbation) (Ioo 0 T) := by
  obtain ⟨Q, hQ⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  have h := Q.memLp_of_bilin 1 (WeightedJet.memLp_top_component hf)
    (WeightedJet.memLp_top_component hq)
  have hη : MemLp η ⊤ (volume.restrict (Ioo 0 T)) :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  refine ((memLp_one_iff_integrable.mp h).mul_of_top_left hη.ofReal).congr ?_
  exact ae_of_all _ fun t => (mul_comm _ _).trans (congrArg ((η t : ℂ) * ·)
    (hQ ((f t).component none) ((q t).component none)).2)

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `IsWeakSolution K T f₀ f`, then `fun t => ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n
φ + (η t : ℂ) * ((f t).moment n (transportTest n φ) + collisionMoment K n φ (f t).density (f
t).density)` is integrable on `Ioo 0 T`. -/
private theorem integrable_full_polynomial_test {K : CollisionKernel 3} {k T : ℝ}
    {m₀ : ℝ≥0} {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K T f₀ f) (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun t => ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ +
      (η t : ℂ) * ((f t).moment n (transportTest n φ) +
        collisionMoment K n φ (f t).density (f t).density)) (Ioo 0 T) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have htop := WeightedJet.memLp_top_component
    (hf.1.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top))
  let w := derivativeWeight m₀ k none
  have hm (ψ : S) : Integrable (fun t => (f t).moment n ψ) ν :=
    (phaseMomentCLM w n ψ).integrable_comp (htop.integrable (by norm_num))
  have hη : MemLp η ⊤ ν :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν := by
    let z := SchwartzMap.derivCLM ℝ ℝ η
    exact (memLp_top_of_bound z.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 z) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ z))).ae_eq
      (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  exact ((hm φ).mul_of_top_right hη'.ofReal).add
    (((hm (transportTest n φ)).add (hf.2.2 n φ).2.1).mul_of_top_right hη.ofReal)

/-- Assume `a` is integrable on `Ioo 0 T`, `b` is integrable on `Ioo 0 T`, `c` is integrable on
`Ioo 0 T`, `(∫ t in Ioo 0 T, a t) + v = 0`, `(∫ t in Ioo 0 T, b t) = 0`, and `∀ t, d t = b t - a t
+ c t`. Then `(∫ t in Ioo 0 T, d t)` equals `v + ∫ t in Ioo 0 T, c t`. -/
private theorem split_polynomial_integral {T : ℝ} {a b c d : ℝ → ℂ} {v : ℂ}
    (ha : IntegrableOn a (Ioo 0 T)) (hb : IntegrableOn b (Ioo 0 T))
    (hc : IntegrableOn c (Ioo 0 T))
    (hA : (∫ t in Ioo 0 T, a t) + v = 0) (hB : (∫ t in Ioo 0 T, b t) = 0)
    (hD : ∀ t, d t = b t - a t + c t) :
    (∫ t in Ioo 0 T, d t) = v + ∫ t in Ioo 0 T, c t := by
  have he : d = b - a + c := funext hD
  rw [he, integral_add' (hb.sub ha) hc, integral_sub' hb ha, hB]
  linear_combination -hA

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The difference of the full solution and the Gaussian summand solves
(S1) with the same initial datum. The Gaussian test is the physical form
of (S2), including its localized source. -/
theorem polynomialWeakEquation_of_gaussian_tests {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (M : ℝ) {f q : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K T f₀ f) (hq : MemLp q 2 (volume.restrict (Ioo 0 T))) :
    let w := derivativeWeight m₀ k none
    let p (t : ℝ) := f t - q t
    let Z := (weightedVelocityCutoff R w).compLpL 2 volume
    (∀ (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      let a (t : ℝ) := ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (q t).moment n φ +
        (η t : ℂ) * ((q t).moment n (transportTest n φ) +
          (collisionMoment K n φ (fun _ => stdMaxwellian 3) (q t).perturbation +
            collisionMoment K n φ (q t).perturbation (fun _ => stdMaxwellian 3)) +
          (M : ℂ) * phaseMomentCLM w n φ (Z ((p t).component none)))
      IntegrableOn a (Ioo 0 T) ∧ (∫ t in Ioo 0 T, a t) = 0) →
    PolynomialWeakEquation K T R M f p q f₀ := by
  intro w p Z hGauss n φ η hη hηT
  let a (t : ℝ) := ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ +
    (η t : ℂ) * ((f t).moment n (transportTest n φ) +
      collisionMoment K n φ (f t).density (f t).density)
  let b (t : ℝ) := ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (q t).moment n φ +
    (η t : ℂ) * ((q t).moment n (transportTest n φ) +
      (collisionMoment K n φ (fun _ => stdMaxwellian 3) (q t).perturbation +
        collisionMoment K n φ (q t).perturbation (fun _ => stdMaxwellian 3)) +
      (M : ℂ) * phaseMomentCLM w n φ (Z ((p t).component none)))
  let c (t : ℝ) := (η t : ℂ) * collisionMoment K n φ (f t).perturbation (q t).perturbation
  let d (t : ℝ) := frozenPhaseTestResidual K n φ η (fun r => (f r).component none) t
    ((p t).component none) + (η t : ℂ) * polynomialPhaseCorrection K R M n φ ((p t).component none)
  change (∫ t in Ioo 0 T, d t) = (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, c t
  obtain ⟨hb, hB⟩ := hGauss n φ η hη hηT
  have ha : IntegrableOn a (Ioo 0 T) := integrable_full_polynomial_test hf n φ η
  have hc : IntegrableOn c (Ioo 0 T) :=
    integrable_polynomial_mixed_test hK hk hs hγ.le hγ₁ hkin hw
      (hf.1.mono_exponent le_top) hq n φ η
  refine split_polynomial_integral ha hb hc ((hf.2.2 n φ).2.2 η hη hηT) hB ?_
  intro t
  have hm (ψ : S) : (p t).moment n ψ = (f t).moment n ψ - (q t).moment n ψ := by
    change phaseMomentCLM w n ψ ((f t - q t).component none) = _
    rw [map_sub, map_sub]
    rfl
  have hcol := collisionMoment_polynomial_difference hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
    (f t) (q t) n φ
  dsimp only at hcol
  change -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (p t).moment n φ -
    (η t : ℂ) * ((p t).moment n (transportTest n φ) +
      collisionMoment K n φ (f t).density (p t).perturbation) +
    (η t : ℂ) * ((M : ℂ) * phaseMomentCLM w n φ (Z ((p t).component none)) -
      collisionMoment K n φ (p t).perturbation (fun _ => stdMaxwellian 3)) = b t - a t + c t
  dsimp only [a, b, c]
  rw [hm, hm]
  linear_combination (η t : ℂ) * hcol

/-- If `A` belongs to $L^2$ with respect to `ν`, then `A + (fun t => η t • C)` belongs to $L^2$
with respect to `ν`. -/
private theorem memLp_add_schwartz_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {A : ℝ → E} (hA : MemLp A 2 ν) (η : 𝓢(ℝ, ℝ)) (C : E) :
    MemLp (A + (fun t => η t • C)) 2 ν := by
  have hη : MemLp η ⊤ ν :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hc : MemLp (fun _ : ℝ => C) 2 ν := memLp_const C
  exact hA.add (hc.smul hη)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The separated polynomial test is an `L²` path of continuous velocity
functionals when the frozen background is square integrable in time. -/
theorem exists_polynomial_test_memLp {K : CollisionKernel 3} {s γ w T : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (R : ℕ) (M : ℝ) (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 w} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ L : ℝ → PhaseL2 0 w →L[ℝ] ℂ, MemLp L 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ t u, L t u = frozenPhaseTestResidual K n φ η g t u +
        (η t : ℂ) * polynomialPhaseCorrection K R M n φ u := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨A, hA, ha⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ hγ₁ hkin hw n φ η hg
  obtain ⟨C, hc⟩ := exists_continuous_polynomialPhaseCorrection hK hk hs hγ hγ₁ hkin hw R M n φ
  let L (t : ℝ) := A t + η t • C
  refine ⟨L, memLp_add_schwartz_smul hA η C, fun t u => ?_⟩
  have hEq : L t u = A t u + (η t : ℂ) * C u := rfl
  exact hEq.trans (congrArg₂ (· + ·) (ha t u) (congrArg ((η t : ℂ) * ·) (hc u)))

end KineticTheory.Boltzmann.AMSY

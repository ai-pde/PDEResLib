import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidualSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointSourceModes

/-! # Recovering the separated weak equation from its real residual -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The time integrand in the viscous weak formulation against a separated Fourier-mode test. -/
def viscousWeakIntegrand {K : CollisionKernel 3} {k : ℝ} {m₀ : ℝ≥0} (κ lam : ℝ)
    (g f : ℝ → WeightedJet 0 m₀ k) (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)) (t : ℝ) : ℂ :=
  ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ +
    (η t : ℂ) * (frozenSpatialResidual K κ lam (g t) (f t) n φ +
      collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3))

/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `s < 1`, `0 ≤ γ`, `γ ≤ 1`, `∀ r ≥
0, K.kin r = r ^ γ`, and `9 / 2 < derivativeWeight m₀ k none`. Then `viscousWeakIntegrand (K := K)
κ lam g f n (c • φ) η t` equals `c * viscousWeakIntegrand (K := K) κ lam g f n φ η t`. -/
private theorem viscousWeakIntegrand_smul {K : CollisionKernel 3}
    {s γ k κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : ℝ → WeightedJet 0 m₀ k) (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)) (c : ℂ) (t : ℝ) :
    viscousWeakIntegrand (K := K) κ lam g f n (c • φ) η t =
      c * viscousWeakIntegrand (K := K) κ lam g f n φ η t := by
  let L := collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n
    ((g t).component none) (maxwellianPhase _)
  have hL (ψ : S) : L ψ = collisionMoment K n ψ (g t).perturbation (fun _ => stdMaxwellian 3) :=
    collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ hγ₁ hkin hw ((g t).component none) n ψ
  let M := separatedMomentOnTest (f t) n
  have hM (ψ : S) : M ψ = (f t).moment n ψ := rfl
  simp only [viscousWeakIntegrand, ← hL, ← hM, ← frozenSpatialResidualₗ_apply hK hk hs hγ hγ₁
    hkin hw, map_smul, smul_eq_mul]
  ring

set_option synthInstance.maxHeartbeats 150000 in
/-- The moment, source, and separated viscous weak-test integrands are integrable in time. -/
private theorem integrable_viscousWeakTests {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : ℝ → WeightedJet 0 m₀ k) (n : Λ) (φ : S)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    let ν := volume.restrict (Ioo (0 : ℝ) T)
    let F (t : ℝ) := collisionMoment K n φ (g t).density (f t).perturbation
    let G (t : ℝ) := collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)
    (∀ t, Integrable (fun x : Position => weakCollision K ((g t).density x)
        ((f t).perturbation x) φ) ∧
      Integrable (fun x : Position => weakCollision K ((g t).perturbation x)
        (stdMaxwellian 3) φ)) ∧ Integrable F ν ∧ Integrable G ν ∧
      ∀ η : 𝓢(ℝ, ℝ), Integrable (viscousWeakIntegrand (K := K) κ lam g f n φ η) ν := by
  intro ν F G
  haveI : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨R, hR⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  let a (t : ℝ) := (g t).component none
  let b (t : ℝ) := (f t).component none
  have ha := WeightedJet.memLp_top_component hg
  have hb := WeightedJet.memLp_top_component hf
  have hF : Integrable F ν := by
    have hi := R.memLp_of_bilin 1 (ha.add (memLp_const (maxwellianPhase _))) hb
    exact (memLp_one_iff_integrable.mp hi).congr (ae_of_all _ fun t => (hR (a t) (b t)).2)
  have hG : Integrable G ν := by
    exact (L.integrable_comp (ha.integrable (by norm_num))).congr
      (ae_of_all _ fun t => (hL (a t)).2)
  refine ⟨fun t => ⟨(hR (a t) (b t)).1, (hL (a t)).1⟩, hF, hG, ?_⟩
  intro η
  have hη : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_of_bound (SchwartzMap.derivCLM ℝ ℝ η).continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ η))
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ η)))).ae_eq
        (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  have hp (ψ : S) : Integrable (fun t => (f t).moment n ψ) ν :=
    (phaseMomentCLM (derivativeWeight m₀ k none) n ψ).integrable_comp (hb.integrable (by norm_num))
  have h1 := (hp φ).mul_of_top_right hη'.ofReal
  have h2 := ((((hp (transportTest n φ)).add hF).add hG).sub
    ((hp (viscosityTest m₀ lam φ)).const_mul (2 * (κ : ℂ)))).mul_of_top_right hη.ofReal
  have h := h1.add h2
  apply h.congr
  refine ae_of_all _ fun t => ?_
  dsimp [viscousWeakIntegrand, frozenSpatialResidual, F, G]
  ring

/-- Both real scalar terms of the projected transposition identity are
integrable on the time interval. -/
theorem integrable_separatedAdjointResidual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : ℝ → WeightedJet 0 m₀ k) (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => separatedAdjointResidual K κ lam (g t) (f t) n φ (η t) (deriv η t))
        (Ioo 0 T) ∧
      IntegrableOn (fun t => η t * (collisionMoment K n φ (g t).perturbation
        (fun _ => stdMaxwellian 3)).re) (Ioo 0 T) := by
  obtain ⟨_, _, hG, hi⟩ := integrable_viscousWeakTests (κ := κ) (lam := lam)
    hK hk hs hγ hγ₁ hkin hw g f n φ hg hf
  have hS : IntegrableOn (fun t => η t * (collisionMoment K n φ (g t).perturbation
      (fun _ => stdMaxwellian 3)).re) (Ioo 0 T) :=
    hG.re.bdd_mul η.continuous.aestronglyMeasurable (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  refine ⟨(hS.sub (hi η).re).congr (ae_of_all _ fun t => ?_), hS⟩
  change η t * _ - (viscousWeakIntegrand (K := K) κ lam g f n φ η t).re =
    separatedAdjointResidual K κ lam (g t) (f t) n φ (η t) (deriv η t)
  simp only [viscousWeakIntegrand, separatedAdjointResidual, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- A separated test at a retained spatial mode can use a complex
velocity coefficient by applying the real equation to both `φ` and `Iφ`. -/
theorem viscous_weak_test_of_real_residual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (n : Λ) (η : 𝓢(ℝ, ℝ))
    (heq : ∀ ψ : S,
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (f t) n ψ (η t) (deriv η t)) =
        η 0 * (f₀.moment n ψ).re + ∫ t in Ioo 0 T, η t *
          (collisionMoment K n ψ (g t).perturbation (fun _ => stdMaxwellian 3)).re)
    (φ : S) :
    (∫ t in Ioo 0 T, viscousWeakIntegrand (K := K) κ lam g f n φ η t) +
      (η 0 : ℂ) * f₀.moment n φ = 0 := by
  let val (ψ : S) :=
    (∫ t in Ioo 0 T, viscousWeakIntegrand (K := K) κ lam g f n ψ η t) +
      (η 0 : ℂ) * f₀.moment n ψ
  have hval (ψ : S) : (val ψ).re = 0 := by
    obtain ⟨_, _, hG', hi'⟩ := integrable_viscousWeakTests (κ := κ) (lam := lam)
      hK hk hs hγ hγ₁ hkin hw g f n ψ hg hf
    have hS : Integrable (fun t => η t * (collisionMoment K n ψ
        (g t).perturbation (fun _ => stdMaxwellian 3)).re) (volume.restrict (Ioo 0 T)) :=
      hG'.re.bdd_mul η.continuous.aestronglyMeasurable
        (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
    have hpt (t : ℝ) : (viscousWeakIntegrand (K := K) κ lam g f n ψ η t).re =
        (η t) * (collisionMoment K n ψ (g t).perturbation (fun _ => stdMaxwellian 3)).re -
          separatedAdjointResidual K κ lam (g t) (f t) n ψ (η t) (deriv η t) := by
      simp only [viscousWeakIntegrand, separatedAdjointResidual, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hR : Integrable (fun t => separatedAdjointResidual K κ lam (g t) (f t) n ψ
        (η t) (deriv η t)) (volume.restrict (Ioo 0 T)) :=
            (hS.sub (hi' η).re).congr (ae_of_all _ fun t => by
        change _ - (viscousWeakIntegrand (K := K) κ lam g f n ψ η t).re = _
        rw [hpt]
        ring)
    unfold val
    rw [Complex.add_re]
    have hre : (∫ t in Ioo 0 T, viscousWeakIntegrand (K := K) κ lam g f n ψ η t).re =
        ∫ t in Ioo 0 T, (viscousWeakIntegrand (K := K) κ lam g f n ψ η t).re :=
      (integral_re (hi' η)).symm
    rw [hre]
    simp_rw [hpt]
    rw [integral_sub hS hR, heq ψ]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hI : val (Complex.I • φ) = Complex.I * val φ := by
    have hM (ψ : S) : separatedMomentOnTest f₀ n ψ = f₀.moment n ψ := rfl
    simp only [val, viscousWeakIntegrand_smul hK hk hs hγ hγ₁ hkin hw, integral_const_mul,
      ← hM, map_smul, smul_eq_mul]
    ring
  have hIm : (val φ).im = 0 := by
    have h := hval (Complex.I • φ)
    rw [hI, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    exact neg_eq_zero.mp h
  have hz : val φ = 0 := Complex.ext (by rw [hval]; rfl) (by rw [hIm]; rfl)
  exact hz

/-- Testing the real transposition solution against all complex velocity tests
recovers the full separated complex formulation of (7.4). -/
theorem isViscousFrozenWeakSolution_of_realResidual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (heq : ∀ (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (f t) n φ (η t) (deriv η t)) =
        η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
          (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) :
    IsViscousFrozenWeakSolution K T κ lam g f₀ f := by
  refine ⟨hf, hReal, fun n φ => ?_⟩
  obtain ⟨hvel, hF, hG, hi⟩ := integrable_viscousWeakTests (κ := κ) (lam := lam)
    hK hk hs hγ hγ₁ hkin hw g f n φ hg hf
  refine ⟨ae_of_all _ hvel, hF, hG, ?_⟩
  intro η hη hηT
  have hz := viscous_weak_test_of_real_residual hK hk hs hγ hγ₁ hkin hw g f f₀ hg hf
    n η (fun ψ => heq n ψ η hη hηT) φ
  convert hz using 3
  funext t
  unfold viscousWeakIntegrand frozenSpatialResidual
  ring

end KineticTheory.Boltzmann.AMSY

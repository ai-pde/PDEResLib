import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidCompactness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidual
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousWeakTests

/-! # Passing the separated weak tests to the inviscid frozen equation -/

open MeasureTheory Set PDEResLib Filter Topology WeakConv
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The residual on a separated test of the inviscid frozen equation. -/
def frozenPhaseTestResidual {w : ℝ} (K : CollisionKernel 3) (n : Fin 3 → ℤ)
    (φ : S) (η : 𝓢(ℝ, ℝ)) (g : ℝ → PhaseL2 0 w) (t : ℝ) (f : PhaseL2 0 w) : ℂ :=
  let F (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re;
  -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM w n φ f -
    (η t : ℂ) * (phaseMomentCLM w n (transportTest n φ) f +
      collisionMoment K n φ F (fun x v => (velocityRepresentative (f x) v).re))

/-- The viscosity contribution before multiplication by `κ`. -/
def viscousPhaseTestResidual {w : ℝ} (m₀ lam : ℝ) (n : Fin 3 → ℤ)
    (φ : S) (η : 𝓢(ℝ, ℝ)) (t : ℝ) (f : PhaseL2 0 w) : ℂ :=
  (2 * (η t : ℂ)) * phaseMomentCLM w n (viscosityTest m₀ lam φ) f

/-- `(fun t : ℝ => (2 * η t) • M)` belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_schwartz_smul_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure ℝ} [IsFiniteMeasure ν] (η : 𝓢(ℝ, ℝ)) (M : E) :
    MemLp (fun t : ℝ => (2 * η t) • M) 2 ν := by
  have hη : MemLp η ⊤ ν :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 η)
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hM : MemLp (fun _ : ℝ => M) 2 ν := memLp_const M
  exact hM.smul (hη.const_mul 2)

/-- A square-integrable dual residual gives a continuous functional
on the time-dependent trial space. -/
theorem exists_L2_time_residual_functional_of_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ} {R : ℝ → E → ℂ}
    (hR : ∃ P : ℝ → E →L[ℝ] ℂ, MemLp P 2 ν ∧ ∀ t u, P t u = R t u) :
    ∃ L : Lp E 2 ν →L[ℝ] ℂ, ∀ u, L u = ∫ t, R t (u t) ∂ν := by
  obtain ⟨P, hP, he⟩ := hR
  obtain ⟨L, hL⟩ := exists_L2_time_residual_functional hP
  exact ⟨L, fun u => (hL u).trans (integral_congr_ae (ae_of_all _ fun t => he t (u t)))⟩

/-- The viscosity test, with its coefficient factored out, is a continuous
functional of the time-dependent lower-weight trial field. -/
theorem exists_L2_viscosity_functional {w : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (m₀ lam : ℝ) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    ∃ L : Lp (PhaseL2 0 w) 2 ν →L[ℝ] ℂ, ∀ u,
      L u = ∫ t, viscousPhaseTestResidual m₀ lam n φ η t (u t) ∂ν := by
  let M := (phaseMomentCLM w n (viscosityTest m₀ lam φ)).restrictScalars ℝ
  refine exists_L2_time_residual_functional_of_eq
    ⟨_, memLp_schwartz_smul_const (ν := ν) η M, fun t u => ?_⟩
  simp only [viscousPhaseTestResidual, smul_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, M]
  rfl

/-- Pass the separated weak test to the limit with a vanishing viscosity and
eventual retention of the frequency. The residual can include bounded
linear velocity terms. -/
theorem inviscid_test_eq_of_integral_functionals {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ}
    {R D : ℝ → E → ℂ}
    (hR : ∃ L : Lp E 2 ν →L[ℝ] ℂ, ∀ u, L u = ∫ t, R t (u t) ∂ν)
    (hD : ∃ L : Lp E 2 ν →L[ℝ] ℂ, ∀ u, L u = ∫ t, D t (u t) ∂ν)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    {f : ℕ → Lp E 2 ν} {u : Lp E 2 ν} (hlim : WeakTendsto f u)
    {b : ℂ} (hweak : ∀ᶠ j in atTop,
      (∫ t, R t (f j t) ∂ν) + (κ j : ℂ) * (∫ t, D t (f j t) ∂ν) = b) :
    (∫ t, R t (u t) ∂ν) = b := by
  obtain ⟨L, hL⟩ := hR
  obtain ⟨Lν, hLν⟩ := hD
  have hfix : ∀ᶠ j in atTop, L (f j) + (κ j : ℂ) * Lν (f j) = b := by
    filter_upwards [hweak] with j hj
    rwa [hL (f j), hLν (f j)]
  exact (hL u).symm.trans (inviscid_test_eq_of_weakTendsto hlim L Lν hκ hfix)

/-- The frozen collision and transport terms of (7.4) pass to the weak
limit on each separated test. The datum and Maxwellian source are fixed
throughout the viscous approximation. Each fixed test only needs to
be active eventually in the finite spatial projections. -/
theorem frozen_test_eq_of_viscous_weakTendsto {K : CollisionKernel 3}
    {s γ w T m₀ lam : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 w} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) (b : ℂ) :
    let ν := volume.restrict (Ioo 0 T)
    let R := frozenPhaseTestResidual K n φ η g
    let D := viscousPhaseTestResidual m₀ lam n φ η
    ∀ {f : ℕ → Lp (PhaseL2 0 w) 2 ν} {u : Lp (PhaseL2 0 w) 2 ν},
      WeakTendsto f u →
      (∀ᶠ j in atTop, (∫ t, R t (f j t) ∂ν) + (κ j : ℂ) * (∫ t, D t (f j t) ∂ν) = b) →
      (∫ t, R t (u t) ∂ν) = b := by
  intro ν R D f u hlim hweak
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  exact inviscid_test_eq_of_integral_functionals
    (exists_L2_time_residual_functional_of_eq
      (exists_memLp_frozen_complex_residual hK hk hs hγ hγ₁ hkin hw n φ η hg))
    (exists_L2_viscosity_functional m₀ lam n φ η) hκ hlim hweak


/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- The separated tests of the frozen inviscid equation, including the
Maxwellian source and the initial datum. -/
def FrozenWeakEquation (K : CollisionKernel 3) (T : ℝ) {k : ℝ} {m₀ : ℝ≥0}
    (g u : ℝ → WeightedJet 0 m₀ k) (u₀ : WeightedJet 0 m₀ k) : Prop :=
  ∀ (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
    (∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η (fun r => (g r).component none)
      t ((u t).component none)) =
      (η 0 : ℂ) * u₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
        collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)

/-- Combining the component identities recovers the full viscous weak test, including the
Maxwellian source term. -/
private theorem reassemble_viscous_test {K : CollisionKernel 3} {k T κ lam : ℝ} {m₀ : ℝ≥0}
    (g f : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ))
    (hI : IntegrableOn (fun t => frozenPhaseTestResidual K n φ η
      (fun r => (g r).component none) t ((f t).component none)) (Ioo 0 T))
    (hV : IntegrableOn (fun t => viscousPhaseTestResidual m₀ lam n φ η t
      ((f t).component none)) (Ioo 0 T))
    (hG : IntegrableOn (fun t => (η t : ℂ) *
      collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)) (Ioo 0 T))
    (h : (∫ t in Ioo 0 T, viscousWeakIntegrand (K := K) κ lam g f n φ η t) +
      (η 0 : ℂ) * f₀.moment n φ = 0) :
    (∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η
      (fun r => (g r).component none) t ((f t).component none)) +
      (κ : ℂ) * (∫ t in Ioo 0 T, viscousPhaseTestResidual m₀ lam n φ η t
        ((f t).component none)) =
      (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
        collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3) := by
  let R (t : ℝ) := frozenPhaseTestResidual K n φ η (fun r => (g r).component none)
    t ((f t).component none)
  let D (t : ℝ) := viscousPhaseTestResidual m₀ lam n φ η t ((f t).component none)
  let M (t : ℝ) := (η t : ℂ) * collisionMoment K n φ (g t).perturbation
    (fun _ => stdMaxwellian 3)
  have he : viscousWeakIntegrand (K := K) κ lam g f n φ η =
      fun t => M t - (R t + (κ : ℂ) * D t) := by
    funext t
    have hm (ψ : S) : phaseMomentCLM _ n ψ ((f t).component none) = (f t).moment n ψ := rfl
    have hd : (fun x v => stdMaxwellian 3 v +
        (velocityRepresentative ((g t).component none x) v).re) = (g t).density := rfl
    have hp : (fun x v => (velocityRepresentative ((f t).component none x) v).re) =
        (f t).perturbation := rfl
    simp only [R, D, M, viscousWeakIntegrand, frozenSpatialResidual, frozenPhaseTestResidual,
      viscousPhaseTestResidual, hm, hd, hp]
    ring
  rw [he] at h
  change IntegrableOn R (Ioo 0 T) at hI
  change IntegrableOn D (Ioo 0 T) at hV
  change IntegrableOn M (Ioo 0 T) at hG
  change (∫ t in Ioo 0 T, (M - (R + fun τ => (κ : ℂ) * D τ)) t) + _ = 0 at h
  rw [integral_sub' hG (hI.add (hV.const_mul (κ : ℂ))),
    integral_add' hI (hV.const_mul (κ : ℂ)), integral_const_mul] at h
  change (∫ t in Ioo 0 T, R t) + (κ : ℂ) * (∫ t in Ioo 0 T, D t) =
    (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, M t
  linear_combination -h

set_option maxHeartbeats 1700000 in
/-- Take the joint Galerkin and viscosity limit of the real weak
equation. Every fixed test frequency is retained eventually. -/
theorem frozen_weak_equation_of_projected_weak_limit {K : CollisionKernel 3}
    {s γ k T lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g u : ℝ → WeightedJet 0 m₀ k) (u₀ : WeightedJet 0 m₀ k)
    (f : ℕ → ℝ → WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict (Ioo 0 T)))
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) :
    let fₚ j := (WeightedJet.memLp_top_component (hf j)).toLp _
    let uₚ := (WeightedJet.memLp_top_component hu).toLp _
    WeakTendsto fₚ uₚ →
    (∀ n : Λ, ∀ᶠ j in atTop,
      ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
        (∫ t in Ioo 0 T, separatedAdjointResidual K (κ j) lam (g t) (f j t)
          n φ (η t) (deriv η t)) =
          η 0 * (u₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
            (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) →
    FrozenWeakEquation K T g u u₀ := by
  intro fₚ uₚ hlim heq n φ η hη hηT
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let q (t : ℝ) := (g t).component none
  let w := derivativeWeight m₀ k none
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨P, hP, hPe⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ hγ₁ hkin hw
    n φ η (WeightedJet.memLp_top_component hg)
  let visc := (phaseMomentCLM w n (viscosityTest m₀ lam φ)).restrictScalars ℝ
  have hV := memLp_schwartz_smul_const (ν := ν) η visc
  obtain ⟨source, hS⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  have hS₁ : Integrable (fun t => collisionMoment K n φ (g t).perturbation
      (fun _ => stdMaxwellian 3)) ν :=
    (source.integrable_comp ((WeightedJet.memLp_top_component hg).integrable (by norm_num))).congr
      (ae_of_all _ fun t => (hS (q t)).2)
  have hη_bound : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hS₂ := hS₁.mul_of_top_right hη_bound.ofReal
  have hS₂' : IntegrableOn (fun t => (η t : ℂ) * collisionMoment K n φ
      (g t).perturbation (fun _ => stdMaxwellian 3)) (Ioo 0 T) :=
    hS₂.congr (ae_of_all _ fun _ => rfl)
  let R := frozenPhaseTestResidual K n φ η q
  let D := viscousPhaseTestResidual (w := w) (m₀ : ℝ) lam n φ η
  let b := (η 0 : ℂ) * u₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
    collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)
  have hApprox : ∀ᶠ j in atTop,
      (∫ t, R t (fₚ j t) ∂ν) + (κ j : ℂ) * (∫ t, D t (fₚ j t) ∂ν) = b := by
    filter_upwards [heq n] with j hj
    let a (t : ℝ) := (f j t).component none
    have ha := WeightedJet.memLp_top_component (hf j)
    have hfa : (fₚ j : ℝ → PhaseL2 0 w) =ᵐ[ν] a := ha.coeFn_toLp
    have hR : IntegrableOn (fun t => R t (a t)) (Ioo 0 T) :=
      (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
        ha hP)).congr (ae_of_all _ fun t => hPe t (a t))
    have hD : IntegrableOn (fun t => D t (a t)) (Ioo 0 T) :=
      (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
        ha hV)).congr (ae_of_all _ fun t => by
          simp only [D, viscousPhaseTestResidual, ContinuousLinearMap.apply_apply,
            smul_apply, Complex.real_smul,
            Complex.ofReal_mul, Complex.ofReal_ofNat, visc]
          rfl)
    have h := reassemble_viscous_test g (f j) u₀ n φ η hR hD hS₂'
      (viscous_weak_test_of_real_residual hK hk hs hγ hγ₁ hkin hw g (f j) u₀ hg (hf j) n η
        (fun ψ => hj ψ η hη hηT) φ)
    rwa [integral_congr_ae (hfa.mono fun t ht => congrArg (R t) ht),
      integral_congr_ae (hfa.mono fun t ht => congrArg (D t) ht)]
  have htest := frozen_test_eq_of_viscous_weakTendsto hK hk hs hγ hγ₁ hkin hw n φ η
    (WeightedJet.memLp_top_component hg) hκ b hlim hApprox
  have huₚ : (uₚ : ℝ → PhaseL2 0 w) =ᵐ[ν] fun t => (u t).component none :=
    (WeightedJet.memLp_top_component hu).coeFn_toLp
  have he : (∫ t, R t (uₚ t) ∂ν) =
      ∫ t, R t ((u t).component none) ∂ν :=
    integral_congr_ae (huₚ.mono fun t ht => congrArg (R t) ht)
  exact he.symm.trans htest

end KineticTheory.Boltzmann.AMSY

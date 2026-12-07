import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives

/-! # The viscous adjoint residual on separated tests in §7 -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The real part of the phase moment at the chosen mode and velocity test, as a continuous
real-linear functional. -/
private def adjointModeCLM (w : ℝ) (n : Fin 3 → ℤ) (φ : S) :
    StrongDual ℝ (PhaseL2 0 w) :=
  Complex.reCLM.comp ((phaseMomentCLM w n φ).restrictScalars ℝ)

/-- `η` belongs to $L^\infty$ with respect to `ν`. -/
private theorem memLp_top_schwartz_time (η : 𝓢(ℝ, ℝ)) (ν : Measure ℝ) : MemLp η ⊤ ν :=
  memLp_top_of_bound η.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 η)
    (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))

/-- If `D` belongs to $L^2$ with respect to `ν`, then `fun t => -(deriv (η : ℝ → ℝ) t) • M - η t •
(B + D t)` belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_adjoint_time_factors {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure ℝ} [IsFiniteMeasure ν] (η : 𝓢(ℝ, ℝ))
    (M B : E) {D : ℝ → E} (hD : MemLp D 2 ν) :
    MemLp (fun t => -(deriv (η : ℝ → ℝ) t) • M - η t • (B + D t)) 2 ν := by
  have hη := memLp_top_schwartz_time η ν
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_schwartz_time (SchwartzMap.derivCLM ℝ ℝ η) ν).ae_eq
      (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  have hM : MemLp (fun _ : ℝ => M) 2 ν := memLp_const M
  have hB : MemLp (fun _ : ℝ => B) 2 ν := memLp_const B
  exact (hM.smul hη'.neg).sub ((hB.add hD).smul hη)

/-- The adjoint residual as a continuous real-linear functional on phase space. -/
private def phaseAdjointResidual {w : ℝ} (F : ℝ → PhaseL2 0 w)
    (R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ)
    (m₀ κ lam : ℝ) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ)) (t : ℝ) :
    StrongDual ℝ (PhaseL2 0 w) := by
  let M := adjointModeCLM w n φ
  let B := adjointModeCLM w n (transportTest n φ) -
    (2 * κ) • adjointModeCLM w n (viscosityTest m₀ lam φ)
  let D := ContinuousLinearMap.compL ℝ (PhaseL2 0 w) ℂ ℝ Complex.reCLM ∘L R
  exact -(deriv (η : ℝ → ℝ) t) • M - η t • (B + D (F t))

/-- If `f` belongs to $L^2$ with respect to `ν`, then the map `fun t => D (f t)` belongs to $L^2$
with respect to `ν`. -/
private theorem memLp_map {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ν : Measure ℝ}
    (D : E →L[ℝ] G) {f : ℝ → E} (hf : MemLp f 2 ν) : MemLp (fun t => D (f t)) 2 ν :=
  (D.comp_memLp (hf.toLp _)).ae_eq (hf.coeFn_toLp.fun_comp D)

/-- If `F` belongs to $L^2$ with respect to `ν`, then `phaseAdjointResidual F R m₀ κ lam n φ η`
belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_phaseAdjointResidual {w : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {F : ℝ → PhaseL2 0 w} (hF : MemLp F 2 ν)
    (R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ)
    (m₀ κ lam : ℝ) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    MemLp (phaseAdjointResidual F R m₀ κ lam n φ η) 2 ν := by
  let D := ContinuousLinearMap.compL ℝ (PhaseL2 0 w) ℂ ℝ Complex.reCLM ∘L R
  exact memLp_adjoint_time_factors η _ _ (memLp_map D hF)

/-- `-a * z.re - b * (p.re - (2 * κ) * d.re + q.re)` equals `(-(a : ℂ) * z - (b : ℂ) * (p + q - 2
* (κ : ℂ) * d)).re`. -/
private theorem adjoint_real_part (a b κ : ℝ) (z p q d : ℂ) :
    -a * z.re - b * (p.re - (2 * κ) * d.re + q.re) =
      (-(a : ℂ) * z - (b : ℂ) * (p + q - 2 * (κ : ℂ) * d)).re := by
  simp only [← Complex.ofReal_ofNat (n := 2), Complex.sub_re, Complex.add_re, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.neg_im, neg_zero,
    zero_mul, mul_zero, sub_zero, add_zero]
  ring

/-- `phaseAdjointResidual F R m₀ κ lam n φ η t u` equals `(-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) *
phaseMomentCLM w n φ u - (η t : ℂ) * (phaseMomentCLM w n (transportTest n φ) u + R (F t) u - 2 *
(κ : ℂ) * phaseMomentCLM w n (viscosityTest m₀ lam φ) u)).re`. -/
private theorem phaseAdjointResidual_apply {w : ℝ} (F : ℝ → PhaseL2 0 w)
    (R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ)
    (m₀ κ lam : ℝ) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    (t : ℝ) (u : PhaseL2 0 w) :
    phaseAdjointResidual F R m₀ κ lam n φ η t u =
      (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM w n φ u -
        (η t : ℂ) * (phaseMomentCLM w n (transportTest n φ) u + R (F t) u -
          2 * (κ : ℂ) * phaseMomentCLM w n (viscosityTest m₀ lam φ) u)).re := by
  exact adjoint_real_part (deriv (η : ℝ → ℝ) t) (η t) κ
    (phaseMomentCLM w n φ u) (phaseMomentCLM w n (transportTest n φ) u)
    (R (F t) u) (phaseMomentCLM w n (viscosityTest m₀ lam φ) u)

/-- Square-integrable dual residual on the zeroth spatial component. -/
theorem exists_memLp_viscous_phase_residual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {F : ℝ → PhaseL2 0 (derivativeWeight m₀ k none)}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∃ P : ℝ → StrongDual ℝ (PhaseL2 0 (derivativeWeight m₀ k none)),
      MemLp P 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
        let G (x : Position) (v : V) := (velocityRepresentative (F t x) v).re
        P t u = (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM _ n φ u -
          (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) u +
            collisionMoment K n φ G (fun x v => (velocityRepresentative (u x) v).re) -
            2 * (κ : ℂ) * phaseMomentCLM _ n (viscosityTest m₀ lam φ) u)).re := by
  obtain ⟨R, hR⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  refine ⟨phaseAdjointResidual F R m₀ κ lam n φ η,
    memLp_phaseAdjointResidual (ν := μ) hF R m₀ κ lam n φ η, ?_⟩
  intro t u G
  rw [phaseAdjointResidual_apply, (hR (F t) u).2]

/-- For a separated smooth test in (7.4), the real part of the adjoint
residual is square-integrable in the strong dual of the top phase component.
Composing with the viscous jet projection therefore also gives a
square-integrable residual in the dual of (7.10). -/
theorem exists_memLp_viscous_adjoint_residual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {F : ℝ → PhaseL2 0 (derivativeWeight m₀ k none)}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∃ P : ℝ → StrongDual ℝ (PhaseL2 0 (derivativeWeight m₀ k none)),
      MemLp P 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t (u : WeightedJet 0 m₀ k),
        let G (x : Position) (v : V) := (velocityRepresentative (F t x) v).re
        P t (u.component none) = (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * u.moment n φ -
          (η t : ℂ) * (u.moment n (transportTest n φ) +
            collisionMoment K n φ G u.perturbation -
            2 * (κ : ℂ) * u.moment n (viscosityTest m₀ lam φ))).re := by
  obtain ⟨P, hP, he⟩ := exists_memLp_viscous_phase_residual hK hk hs hγ hγ₁ hkin hw n φ η hF
  exact ⟨P, hP, fun t u => he t (u.component none)⟩

/-- The adjoint residual with the frozen density in (7.4), in terms of
the physical representative of the frozen perturbation. -/
theorem exists_memLp_viscous_frozen_density_residual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 (derivativeWeight m₀ k none)}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ P : ℝ → StrongDual ℝ (PhaseL2 0 (derivativeWeight m₀ k none)),
      MemLp P 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
        let G (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re
        P t u = (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM _ n φ u -
          (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) u +
            collisionMoment K n φ G (fun x v => (velocityRepresentative (u x) v).re) -
            2 * (κ : ℂ) * phaseMomentCLM _ n (viscosityTest m₀ lam φ) u)).re := by
  obtain ⟨R, hR⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  let M := maxwellianPhase (derivativeWeight m₀ k none)
  let F (t : ℝ) := g t + M
  have hF : MemLp F 2 μ := hg.add (memLp_const M)
  refine ⟨phaseAdjointResidual F R m₀ κ lam n φ η,
    memLp_phaseAdjointResidual (ν := μ) hF R m₀ κ lam n φ η, ?_⟩
  intro t u G
  rw [phaseAdjointResidual_apply]
  have he := (hR (g t) u).2
  change R (F t) u = _ at he
  rw [he]

/-- The tested frozen equation, before taking real parts, gives an
L²-in-time dual residual on the weighted order-zero phase space. -/
theorem exists_memLp_frozen_complex_residual {K : CollisionKernel 3}
    {s γ w T : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 w} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ P : ℝ → PhaseL2 0 w →L[ℝ] ℂ,
      MemLp P 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
        let G (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re
        P t u = -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM _ n φ u -
          (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) u +
            collisionMoment K n φ G (fun x v => (velocityRepresentative (u x) v).re)) := by
  obtain ⟨R, hR⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  let M := (phaseMomentCLM w n φ).restrictScalars ℝ
  let B := (phaseMomentCLM w n (transportTest n φ)).restrictScalars ℝ
  let F (t : ℝ) := g t + maxwellianPhase w
  have hF : MemLp F 2 μ := hg.add (memLp_const _)
  refine ⟨_, memLp_adjoint_time_factors (ν := μ) η M B (memLp_map R hF), ?_⟩
  intro t u G
  have he := (hR (g t) u).2
  change R (F t) u = _ at he
  simp only [sub_apply, smul_apply, add_apply, Complex.real_smul, Complex.ofReal_neg, M, B, he]
  rfl

/-- A square-integrable dual residual defines a bounded linear functional
on the time-space of the weak solution. -/
theorem exists_L2_time_residual_functional {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ν : Measure ℝ} {P : ℝ → E →L[ℝ] F} (hP : MemLp P 2 ν) :
    ∃ L : Lp E 2 ν →L[ℝ] F, ∀ u, L u = ∫ t, P t (u t) ∂ν := by
  let A : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  let L := (A.lpPairing ν 2 2).flip (hP.toLp P)
  refine ⟨L, fun u => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hP.coeFn_toLp.mono fun t ht => by simp [A, ht])

end KineticTheory.Boltzmann.AMSY

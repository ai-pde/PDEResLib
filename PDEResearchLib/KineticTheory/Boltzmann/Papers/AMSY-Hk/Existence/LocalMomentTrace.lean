import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedTimeTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalRestriction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives

/-! # Time traces of separated velocity and spatial Fourier moments -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- A scalar moment with an integrable right-hand side has the primitive with
the initial value prescribed in the weak formulation. -/
theorem ae_eq_initial_add_integral_of_separated_time_tests {T x₀ : ℝ} {f g : ℝ → ℝ}
    (hT : 0 < T) (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (h : ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * f t) + (∫ t in Ioo 0 T, η t * g t) = -η 0 * x₀) :
    f =ᵐ[volume.restrict (Ioo 0 T)] fun t => x₀ + ∫ r in (0 : ℝ)..t, g r := by
  have hw := hasWeakLineDeriv_of_separated_time_tests hf hg h
  obtain ⟨u, hU, hEq, hFTC⟩ := hw.exists_continuousOn_Icc hT hg
  have h₀ := initial_trace_of_separated_time_tests hT hf hg hU hEq h
  filter_upwards [hEq, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hsub := hFTC 0 (left_mem_Icc.2 hT.le) t ⟨hmem.1.le, hmem.2.le⟩
  rw [h₀, ht] at hsub
  linarith

/-- A scalar conserved moment retains the prescribed initial value almost everywhere. -/
theorem ae_eq_initial_of_conserved_time_tests {T x₀ : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : IntegrableOn f (Ioo 0 T))
    (h : ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * f t) = -η 0 * x₀) :
    f =ᵐ[volume.restrict (Ioo 0 T)] fun _ => x₀ := by
  have hg : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 T) := integrable_zero _ _ _
  have he := ae_eq_initial_add_integral_of_separated_time_tests (g := fun _ => 0) hT hf hg
    (fun η hη hηT => by simpa using h η hη hηT)
  simpa using he

/-- Projecting the separated time-test identities onto real functionals recovers the real weak
time identity with its initial trace term. -/
private theorem real_projection_separated_time_tests {T : ℝ} {x₀ : ℂ}
    {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (L : ℂ →L[ℝ] ℝ)
    (h : ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t • f t) + (∫ t in Ioo 0 T, η t • g t) = -(η 0) • x₀)
    (η : 𝓢(ℝ, ℝ)) (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T) :
    (∫ t in Ioo 0 T, deriv η t * L (f t)) + (∫ t in Ioo 0 T, η t * L (g t)) =
      -(η 0) * L x₀ := by
  let φ := SchwartzMap.derivCLM ℝ ℝ η
  have hφ : IntegrableOn (fun t => deriv η t • f t) (Ioo 0 T) := by
    refine (hf.bdd_smul (SchwartzMap.seminorm ℝ 0 0 φ) φ.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ φ))).congr ?_
    exact ae_of_all _ fun t =>
      congrArg (fun x : ℝ => x • f t) (SchwartzMap.derivCLM_apply ℝ η t)
  have hηg : IntegrableOn (fun t => η t • g t) (Ioo 0 T) :=
    hg.bdd_smul (SchwartzMap.seminorm ℝ 0 0 η) η.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hEq := congrArg L (h η hη hηT)
  rw [map_add, ← L.integral_comp_comm hφ, ← L.integral_comp_comm hηg, map_smul] at hEq
  simpa only [ContinuousLinearMap.map_smul, smul_eq_mul] using hEq

/-- The complex Fourier moments have the same primitive formula as the real weak
moments. This exposes their traces for restriction and pasting at a restart time. -/
theorem ae_eq_initial_add_integral_of_separated_time_tests_complex {T : ℝ} {x₀ : ℂ}
    {f g : ℝ → ℂ} (hT : 0 < T) (hf : IntegrableOn f (Ioo 0 T))
    (hg : IntegrableOn g (Ioo 0 T))
    (h : ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t • f t) + (∫ t in Ioo 0 T, η t • g t) = -(η 0) • x₀) :
    f =ᵐ[volume.restrict (Ioo 0 T)] fun t => x₀ + ∫ r in (0 : ℝ)..t, g r := by
  have hReal (L : ℂ →L[ℝ] ℝ) : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      L (f t) = L (x₀ + ∫ r in (0 : ℝ)..t, g r) := by
    have he := ae_eq_initial_add_integral_of_separated_time_tests hT
      (L.integrable_comp hf) (L.integrable_comp hg)
      (real_projection_separated_time_tests hf hg L h)
    filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht hm
    have hgₜ : IntervalIntegrable g volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.1.le).2
        (hg.mono_set (Ioo_subset_Ioo_right hm.2.le))
    rw [map_add, ← L.intervalIntegral_comp_comm hgₜ]
    exact ht
  filter_upwards [hReal Complex.reCLM, hReal Complex.imCLM] with t hre him
  exact Complex.ext hre him

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Each separated moment of a local weak solution has an absolutely continuous
representative, given by the integral of its tested transport and collision terms. -/
theorem IsWeakSolution.moment_primitive {K : CollisionKernel 3} {m₀ : ℝ≥0} {k T : ℝ}
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (h : IsWeakSolution K T f₀ f) (hT : 0 < T) (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)) :
    (fun t => (f t).moment n φ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => f₀.moment n φ + ∫ r in (0 : ℝ)..t, (f r).moment n (transportTest n φ) +
        collisionMoment K n φ (f r).density (f r).density := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [ν, Real.volume_Ioo])
  have hf : Integrable f ν := h.1.integrable le_top
  have hm (ψ : 𝓢(Vel 3, ℂ)) : IntegrableOn (fun r => (f r).moment n ψ) (Ioo 0 T) := by
    let M := (phaseMomentCLM (derivativeWeight m₀ k none) n ψ).comp (WeightedJet.component none)
    exact M.integrable_comp hf
  obtain ⟨_, hC, hEq⟩ := h.2.2 n φ
  let g (r : ℝ) := (f r).moment n (transportTest n φ) +
    collisionMoment K n φ (f r).density (f r).density
  have hg : IntegrableOn g (Ioo 0 T) := (hm (transportTest n φ)).add hC
  apply ae_eq_initial_add_integral_of_separated_time_tests_complex hT (hm φ) hg
  intro η hη hηT
  let η' := SchwartzMap.derivCLM ℝ ℝ η
  have h1 : IntegrableOn (fun r => deriv η r • (f r).moment n φ) (Ioo 0 T) := by
    refine ((hm φ).bdd_smul (SchwartzMap.seminorm ℝ 0 0 η') η'.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η'))).congr ?_
    exact ae_of_all _ fun r =>
      congrArg (fun z : ℝ => z • (f r).moment n φ) (SchwartzMap.derivCLM_apply ℝ η r)
  have h2 : IntegrableOn (fun r => η r • g r) (Ioo 0 T) :=
    hg.bdd_smul (SchwartzMap.seminorm ℝ 0 0 η) η.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  rw [← integral_add h1 h2]
  simpa only [g, Complex.real_smul, Complex.ofReal_neg, neg_mul] using
    eq_neg_of_add_eq_zero_left (hEq η hη hηT)

/-- Integration by parts recovers the separated weak equation from its primitive
and its initial value. This form lets adjacent intervals be joined at a trace. -/
theorem separated_time_tests_of_ae_eq_initial_add_integral {T : ℝ} {x₀ : ℂ}
    {f g : ℝ → ℂ} (hT : 0 < T) (hg : IntegrableOn g (Ioo 0 T))
    (h : f =ᵐ[volume.restrict (Ioo 0 T)] fun t => x₀ + ∫ r in (0 : ℝ)..t, g r)
    (η : 𝓢(ℝ, ℝ)) (hηT : tsupport η ⊆ Iio T) :
    (∫ t in Ioo 0 T, deriv η t • f t + η t • g t) = -(η 0) • x₀ := by
  let u (t : ℝ) := x₀ + ∫ r in (0 : ℝ)..t, g r
  have hηzero : η T = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => lt_irrefl T (hηT hx))
  have hη' : Continuous (deriv (η : ℝ → ℝ)) := by
    convert (SchwartzMap.derivCLM ℝ ℝ η).continuous using 1
    exact funext (SchwartzMap.derivCLM_apply ℝ η)
  have hi : IntegrableOn (deriv (η : ℝ → ℝ)) (Ioo 0 T) :=
    (hη'.intervalIntegrable 0 T).1.mono_set Ioo_subset_Ioc_self
  have hηd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      η t - η s = ∫ r in s..t, deriv (η : ℝ → ℝ) r :=
    fun s _ t _ => (intervalIntegral.integral_deriv_eq_sub
      (fun x _ => η.differentiable x) (hη'.intervalIntegrable s t)).symm
  have hgi : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t :=
    fun t ht => (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (hg.mono_set (Ioo_subset_Ioo_right ht.2))
  have hu : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, u t - u s = ∫ r in s..t, g r := by
    intro s hs t ht
    dsimp only [u]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hgi t ht) (hgi s hs)]
  have hp := TimeDependent.integral_eq_sub_of_bilinear (ContinuousLinearMap.lsmul ℝ (E := ℂ) ℝ)
    hi hg hηd hu (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hp
  have he : (∫ t in Ioo 0 T, deriv η t • f t + η t • g t) =
      ∫ t in Ioo 0 T, deriv η t • u t + η t • g t := by
    exact integral_congr_ae (h.mono fun t ht =>
      congrArg (fun z : ℂ => deriv η t • z + η t • g t) ht)
  rw [he]
  simpa [u, hηzero, neg_smul] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The primitive identity is an equivalent formulation of the separated
time tests in the periodic weak equation. -/
theorem IsWeakSolution.of_moment_primitive {K : CollisionKernel 3} {m₀ : ℝ≥0} {k T : ℝ}
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hT : 0 < T) (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (hreal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (h : ∀ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Integrable (fun x : Position => weakCollision K ((f t).density x) ((f t).density x) φ)) ∧
      IntegrableOn (fun t => collisionMoment K n φ (f t).density (f t).density) (Ioo 0 T) ∧
      (fun t => (f t).moment n φ) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t => f₀.moment n φ + ∫ r in (0 : ℝ)..t, (f r).moment n (transportTest n φ) +
          collisionMoment K n φ (f r).density (f r).density) :
    IsWeakSolution K T f₀ f := by
  refine ⟨hf, hreal, fun n φ => ?_⟩
  obtain ⟨hspace, htime, hprim⟩ := h n φ
  refine ⟨hspace, htime, fun η _ hηT => ?_⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let M := (phaseMomentCLM (derivativeWeight m₀ k none) n (transportTest n φ)).comp
    (WeightedJet.component none)
  have htransport : IntegrableOn (fun r => (f r).moment n (transportTest n φ)) (Ioo 0 T) :=
    M.integrable_comp (hf.integrable le_top)
  apply eq_neg_iff_add_eq_zero.mp
  simpa only [Complex.real_smul, Complex.ofReal_neg, neg_mul, Pi.add_apply] using
    separated_time_tests_of_ae_eq_initial_add_integral hT
      (htransport.add htime) hprim η hηT

end KineticTheory.Boltzmann.AMSY

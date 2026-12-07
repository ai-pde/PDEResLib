import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedAdjointTests

/-! # Transposition for the finite spatial Galerkin equation -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap Interval InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 400000 in
/-- A bounded projected adjoint functional admits an $L^2$ transposition solution on the
finite-mode test space. -/
private theorem exists_projected_L2_transposition_solution {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ν : Measure ℝ}
    {A : Finset Λ} (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    {κ : ℝ} {a : AdjointSeparatedTest T → ℝ → H → ℝ}
    {E₀ E₁ : AdjointTestSpace T → ℝ} (ell : AdjointTestSpace T →ₗ[ℝ] ℝ)
    (hL : ProjectedAdjointEstimate (ν := ν) κ A U a E₀ E₁)
    (hbound : ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : AdjointTestSpace T) {ρ : ℝ}, 0 ≤ ρ →
      E₀ F ≤ C * ρ ^ 2 → κ * E₁ F ≤ C * ρ ^ 2 → |ell F| ≤ B * ρ) :
    ∃ u : ℝ → H, MemLp u 2 ν ∧ (∀ t, u t ∈ U) ∧ ∀ F : adjointTestSubmodule T A,
      (∫ t, (∑ i ∈ F.val.support, (2 * F.val i) * a i t (u t)) ∂ν) = ell F.val := by
  obtain ⟨L, C, hC, hrep, hE⟩ := hL
  obtain ⟨B, hB, hb⟩ := hbound C hC
  let b := ell.comp (adjointTestSubmodule T A).subtype
  let P := U.starProjection
  have hP (F : adjointTestSubmodule T A) : ∀ᵐ t ∂ν, ∀ u : H,
      ⟪L F t, u⟫_ℝ = ∑ i ∈ F.val.support, (2 * F.val i) * a i t (P u) := by
    filter_upwards [hrep F] with t ht u
    have he : ⟪L F t, P u⟫_ℝ = ⟪L F t, u⟫_ℝ :=
      (U.inner_starProjection_left_eq_right (L F t) u).symm.trans
        (congrArg (fun v : H => ⟪v, u⟫_ℝ) (U.starProjection_eq_self_iff.mpr ht.1))
    exact he.symm.trans (ht.2 (P u) (U.starProjection_apply_mem u))
  obtain ⟨u, hu, hEq⟩ := exists_L2_transposition_solution L b hB
    (fun F => hb F.val (norm_nonneg (L F)) (hE F).1 (hE F).2) _ hP
  have hu' : MemLp (fun t => P (u t)) 2 ν :=
    (P.comp_memLp (hu.toLp u)).ae_eq (hu.coeFn_toLp.fun_comp P)
  exact ⟨fun t => P (u t), hu', fun t => U.starProjection_apply_mem (u t), hEq⟩

/-- The projected transposition construction with an independent source term,
as needed for the polynomial equation (S1). The initial-value functional is
bounded by the initial energy, and the forcing functional by the time energy. -/
theorem exists_projected_transposition_of_bounded_forcing {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ν : Measure ℝ}
    {A : Finset Λ} (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    {κ : ℝ} (hκ : 0 < κ) {a : AdjointSeparatedTest T → ℝ → H → ℝ}
    {E₀ E₁ : AdjointTestSpace T → ℝ}
    (L₀ L₁ : AdjointTestSpace T →ₗ[ℝ] ℝ)
    (hL : ProjectedAdjointEstimate (ν := ν) κ A U a E₀ E₁)
    {b₀ b₁ : ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (h₀ : ∀ F, |L₀ F| ≤ b₀ * Real.sqrt (E₀ F))
    (h₁ : ∀ F, |L₁ F| ≤ b₁ * Real.sqrt (E₁ F)) :
    ∃ u : ℝ → H, MemLp u 2 ν ∧ (∀ t, u t ∈ U) ∧ ∀ F : adjointTestSubmodule T A,
      (∫ t, (∑ i ∈ F.val.support, (2 * F.val i) * a i t (u t)) ∂ν) = L₀ F.val + L₁ F.val := by
  refine exists_projected_L2_transposition_solution U (L₀ + L₁) hL fun C hC => ?_
  refine ⟨b₀ * Real.sqrt C + b₁ * Real.sqrt (C / κ), by positivity, ?_⟩
  intro F ρ hρ hE₀ hE₁
  have hE₁' : E₁ F ≤ (C / κ) * ρ ^ 2 := by
    calc
      E₁ F ≤ (C * ρ ^ 2) / κ := (le_div_iff₀ hκ).2 ((mul_comm _ _).le.trans hE₁)
      _ = C / κ * ρ ^ 2 := by ring
  have hnorm (E D : ℝ) (h : E ≤ D * ρ ^ 2) :
      Real.sqrt E ≤ Real.sqrt D * ρ := by
    calc
      _ ≤ Real.sqrt (D * ρ ^ 2) := Real.sqrt_le_sqrt h
      _ = _ := by rw [Real.sqrt_mul' D (sq_nonneg ρ), Real.sqrt_sq hρ]
  calc
    |(L₀ + L₁) F| ≤ |L₀ F| + |L₁ F| := abs_add_le _ _
    _ ≤ b₀ * (Real.sqrt C * ρ) + b₁ * (Real.sqrt (C / κ) * ρ) :=
      add_le_add ((h₀ F).trans (mul_le_mul_of_nonneg_left (hnorm _ _ hE₀) hb₀))
        ((h₁ F).trans (mul_le_mul_of_nonneg_left (hnorm _ _ hE₁') hb₁))
    _ = _ := by ring

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real weak viscous solution in the range of a finite spatial
projection, with the initial datum tested in the retained modes. -/
theorem exists_projected_viscous_transposition_solution {K : CollisionKernel 3}
    {s γ k T κ lam δ A₀ : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hm₀ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hA₀ : 0 ≤ A₀)
    (hT : 0 ≤ T) (hκ : 0 < κ)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal) (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) :
    let H := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∃ u : ℝ → H, MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t, u t ∈ realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A) ∧
      ∀ n ∈ A, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
        (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (I (u t).val)
          n φ (η t) (deriv η t)) =
          η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
            (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re := by
  intro H I
  let ν := volume.restrict (Ioo 0 T)
  let U := realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [commonWeight_le m₀ k none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨M, hM, hS⟩ := exists_adjoint_source_integral_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hm₀
    g G hgp hGp (hg.mono fun _ ht => ⟨ht.1, ht.2.1⟩)
  obtain ⟨C, hC, hnorm⟩ :=
    exists_norm_sq_le_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀)
  let ell := adjointDataFunctional K (T := T) f₀ g
  let E₀ (F : AdjointTestSpace T) := (F.realized 0 m₀ k 0).energy
  let E₁ (F : AdjointTestSpace T) := ∫ t in 0..T, (F.realized 1 m₀ (k + 3 * m₀) t).energy
  have hbound (D : ℝ) (hD : 0 ≤ D) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : AdjointTestSpace T) {ρ : ℝ},
      0 ≤ ρ → E₀ F ≤ D * ρ ^ 2 → κ * E₁ F ≤ D * ρ ^ 2 → |ell F| ≤ B * ρ := by
    refine ⟨√D * √f₀.energy + M * √(C * D / κ), by positivity, fun F ρ hρ h₀ h₁ => ?_⟩
    have he := adjointDataFunctional_eq hK hk hs hγ.le hγ₁ hkin hr f₀ hf₀ g hgp F
    change |adjointDataFunctional K f₀ g F| ≤ _
    rw [he]
    exact adjoint_data_le_of_energy_estimates hT hκ (by linarith) hD hD hM hρ
      (fun f => (hnorm f).2) (hS F) h₀ h₁
  have hL := exists_projected_adjoint_estimate hK hk hs hγ.le hγ₁ hkin hr
    hcoll hA₀ hT hκ hLam g G hgp hGp hg A hA
  let innerH := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
  let completeU := realFiniteFourierSpace_complete 1 m₀ (k + 3 * m₀) A
  obtain ⟨u, hu, huU, hEq⟩ := @exists_projected_L2_transposition_solution T H
    H.normedAddCommGroup innerH (WeightedJet.realSubmoduleCompleteSpace 1 m₀ (k + 3 * m₀))
    ν A U (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ H inferInstance
      H.normedAddCommGroup innerH U completeU)
    κ (adjointGeneratorResidual (K := K) κ lam g) E₀ E₁ ell hL hbound
  refine ⟨u, hu, huU, fun n hn φ η hη hηT => ?_⟩
  obtain ⟨p, hp⟩ := exists_weightedAdjointModeTest_eq m₀ k n φ
  let i : AdjointSeparatedTest T := ⟨n, p, η, hη, hηT⟩
  let F : AdjointTestSpace T := Finsupp.single i 1
  have hF : F ∈ adjointTestSubmodule T A :=
    (mem_adjointTestSubmodule F).2 fun j hj => by
      have he : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      subst j
      exact hn
  have hE := hEq ⟨F, hF⟩
  have hR (t : ℝ) : (∑ j ∈ F.support, (2 * F j) *
      adjointGeneratorResidual (K := K) κ lam g j t (u t)) =
        2 * separatedAdjointResidual K κ lam (g t) (I (u t).val) n φ (η t) (deriv η t) := by
    simp [F, i, adjointGeneratorResidual, hp, I]
  change (∫ t in Ioo 0 T, ∑ j ∈ F.support, (2 * F j) *
    adjointGeneratorResidual (K := K) κ lam g j t (u t)) = ell F at hE
  simp_rw [hR] at hE
  rw [integral_const_mul] at hE
  have hell : ell F = 2 * (η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
      (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) := by
    simp [ell, adjointDataFunctional, F, i, hp]
  rw [hell] at hE
  exact (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hE

end KineticTheory.Boltzmann.AMSY

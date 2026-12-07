import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation

/-! # Real Hilbert transposition for the frozen viscous equation -/

open MeasureTheory Set Filter PDEResLib
open scoped NNReal ENNReal InnerProductSpace Interval SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The norm of a square-integrable function. -/
private def l2_norm {H : Type*} [NormedAddCommGroup H] {ν : Measure ℝ} (u : Lp H 2 ν) : ℝ :=
  ‖u‖

/-- `l2_norm u` is nonnegative. -/
private theorem l2_norm_nonneg {H : Type*} [NormedAddCommGroup H] {ν : Measure ℝ}
    (u : Lp H 2 ν) : 0 ≤ l2_norm u := norm_nonneg u

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The viscous transposition problem admits a solution satisfying the weak Fourier-mode moment
identities. -/
private theorem exists_viscous_transposition_solution {K : CollisionKernel 3}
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
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal) :
    let ν := volume.restrict (Ioo (0 : ℝ) T)
    let H := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∃ u : ℝ → H, MemLp u 2 ν ∧ ∀ (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η →
      tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, separatedAdjointResidual K κ lam (g t) (I (u t).val)
        n φ (η t) (deriv η t)) =
        η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
          (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re := by
  intro ν H I
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [commonWeight_le m₀ k none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨L, C₀, C₁, hC₀, hC₁, hL, hE⟩ := exists_adjoint_testSpace_energy_bound
    hK hk hs hγ.le hγ₁ hkin hr hcoll hA₀ hT hκ hLam g G hgp hGp hg
  obtain ⟨M, hM, hS⟩ := exists_adjoint_source_integral_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hm₀
    g G hgp hGp (hg.mono fun _ ht => ⟨ht.1, ht.2.1⟩)
  obtain ⟨C, hC, hnorm⟩ :=
    exists_norm_sq_le_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀)
  let ell := adjointDataFunctional K (T := T) f₀ g
  let ρ (F : AdjointTestSpace T) := @l2_norm H H.normedAddCommGroup ν (L F)
  have hρ (F : AdjointTestSpace T) : 0 ≤ ρ F :=
    @l2_norm_nonneg H H.normedAddCommGroup ν (L F)
  let b₀ := √C₀ * √f₀.energy
  let b₁ := M * √(C * C₁ / κ)
  have hbl (F : AdjointTestSpace T) : |ell F| ≤ (b₀ + b₁) * ρ F := by
    obtain ⟨hF₀, hF₁⟩ := hE F
    have he := adjointDataFunctional_eq hK hk hs hγ.le hγ₁ hkin hr f₀ hf₀ g hgp F
    change |adjointDataFunctional K f₀ g F| ≤ _
    rw [he]
    exact adjoint_data_le_of_energy_estimates hT hκ (by linarith) hC₀ hC₁ hM (hρ F)
      (fun f => (hnorm f).2) (hS F) hF₀ hF₁
  obtain ⟨u, hu, hEq⟩ := @exists_L2_transposition_solution (AdjointTestSpace T) H
    inferInstance inferInstance H.normedAddCommGroup
    (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
    (WeightedJet.realSubmoduleCompleteSpace 1 m₀ (k + 3 * m₀)) ν L ell _
    (by unfold b₀ b₁; positivity) hbl
    (fun F t v => ∑ i ∈ F.support, (2 * F i) *
      adjointGeneratorResidual (K := K) κ lam g i t v) hL
  refine ⟨u, hu, fun n φ η hη hηT => ?_⟩
  obtain ⟨p, hp⟩ := exists_weightedAdjointModeTest_eq m₀ k n φ
  let i : AdjointSeparatedTest T := ⟨n, p, η, hη, hηT⟩
  let F : AdjointTestSpace T := Finsupp.single i 1
  have hE' := hEq F
  have hR (t : ℝ) : (∑ j ∈ F.support, (2 * F j) *
      adjointGeneratorResidual (K := K) κ lam g j t (u t)) =
        2 * separatedAdjointResidual K κ lam (g t) (I (u t).val) n φ (η t) (deriv η t) := by
    simp [F, i, adjointGeneratorResidual, hp, I]
  simp_rw [hR] at hE'
  rw [integral_const_mul] at hE'
  have hell : ell F = 2 * (η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
      (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) := by
    simp [ell, adjointDataFunctional, F, i, hp]
  rw [hell] at hE'
  exact (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hE'

set_option synthInstance.maxHeartbeats 150000 in
/-- The inclusion from the viscous jet space into the energy space preserves reality. -/
private theorem WeightedJet.IsReal.inclusion_of_viscous {k : ℝ} {m₀ : ℝ≥0}
    {u : WeightedJet 1 m₀ (k + 3 * m₀)} (hu : u.IsReal) :
    (WeightedJet.inclusion (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity)) u).IsReal := by
  let I : WeightedJet 1 m₀ (k + 3 * m₀) →L[ℂ] WeightedJet 0 m₀ k :=
    WeightedJet.inclusion (by norm_num) (le_add_of_nonneg_right (by positivity))
  change (I u).IsReal
  have h : (I u).SameTopCoeffs u := fun n =>
    WeightedJet.toDistribution_coeff_inclusion (by norm_num)
      (le_add_of_nonneg_right (by positivity)) u none n
  intro a
  filter_upwards [h.ae_component_toDistribution_eq a, hu a] with x hx hR
  exact hx.symm ▸ hR

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The viscous frozen problem has a transposition solution in (7.10).
The weak equation includes its initial datum through the endpoint term. -/
theorem exists_viscous_frozen_weak_solution {K : CollisionKernel 3}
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
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal) :
    let I : WeightedJet 1 m₀ (k + 3 * m₀) →L[ℂ] WeightedJet 0 m₀ k :=
      WeightedJet.inclusion (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∃ u : ℝ → WeightedJet 1 m₀ (k + 3 * m₀),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      IsViscousFrozenWeakSolution K T κ lam g f₀ (fun t => I (u t)) := by
  intro I
  obtain ⟨u, hu, he⟩ := exists_viscous_transposition_solution hK hfwd hk hkin hs₀ hs hγ hγ₁
    hw hm₀ hcoll hA₀ hT hκ hLam g G hgp hGp hg f₀ hf₀
  let U (t : ℝ) := (u t).val
  have hU : MemLp U 2 (volume.restrict (Ioo 0 T)) :=
    hu.of_le (continuous_subtype_val.comp_aestronglyMeasurable hu.1) (ae_of_all _ fun _ => le_rfl)
  have hp : MemLp (fun t => I (U t)) 2 (volume.restrict (Ioo 0 T)) :=
    (I.comp_memLp (hU.toLp U)).ae_eq (hU.coeFn_toLp.fun_comp I)
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [commonWeight_le m₀ k none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  exact ⟨U, hU, isViscousFrozenWeakSolution_of_realResidual hK hk hs hγ.le hγ₁ hkin hr
    g _ f₀ hgp hp (ae_of_all _ fun t => (u t).property.inclusion_of_viscous) he⟩

end KineticTheory.Boltzmann.AMSY

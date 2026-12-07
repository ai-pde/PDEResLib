import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence

/-! # Projected viscous transposition for the polynomial summand -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option synthInstance.maxHeartbeats 150000 in
/-- Datum and forcing on smooth separated tests of (S1). -/
def polynomialSourceFunctional {T : ℝ}
    (F : ℝ → Modes → S → ℂ) (m₀ : ℝ≥0) (k : ℝ) : AdjointTestSpace T →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i : AdjointSeparatedTest T =>
    2 * ∫ t in Ioo 0 T, i.time t * (F t i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re

set_option synthInstance.maxHeartbeats 150000 in
/-- The real-linear initial-data functional on finite sums of separated adjoint tests. -/
private def polynomialInitialFunctional {T k : ℝ} {m₀ : ℝ≥0} (f₀ : WeightedJet 0 m₀ k) :
    AdjointTestSpace T →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i : AdjointSeparatedTest T =>
    2 * (i.time 0 * (f₀.moment i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The additional linear terms of (S1), expressed in the physical test. -/
def polynomialViscousCorrection (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (M : ℝ) (z : WeightedJet 0 m₀ k) (n : Modes) (φ : S) : ℝ :=
  let w := derivativeWeight m₀ k none
  let cut := (weightedVelocityCutoff R w).compLpL 2 volume
  M * (phaseMomentCLM w n φ (cut (z.component none))).re -
    (collisionMoment K n φ z.perturbation (fun _ => stdMaxwellian 3)).re

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hahn–Banach construction for the polynomial equation (S1) at
fixed viscosity and spatial truncation, for a bounded test forcing. -/
theorem exists_projected_polynomial_viscous_solution
    {K : CollisionKernel 3} {s γ k T κ lam δ α β A : ℝ} {m₀ B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hT : 0 ≤ T) (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hαeq : α = angularCosineLoss K 2 / 32)
    (hcoll : CollisionEnergyDissipationBound K hs₀.le γ k δ α β A m₀)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (R : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (f₀ : WeightedJet 0 m₀ k) (hf₀ : f₀.IsReal) (N : Finset Modes) (hN : ∀ n ∈ N, -n ∈ N)
    (F : ℝ → Modes → S → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hForce : ∀ x : AdjointTestSpace T,
      |polynomialSourceFunctional F m₀ k x| ≤ b *
        √(∫ t in 0..T, (x.realized 1 m₀ (k + 3 * m₀) t).energy)) :
    let H := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∃ u : ℝ → H, MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t, u t ∈ realFiniteFourierSpace 1 m₀ (k + 3 * m₀) N) ∧
      ∀ n ∈ N, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
        (∫ t in Ioo 0 T,
          separatedAdjointResidual K κ lam (g t) (I (u t).val) n φ (η t) (deriv η t) +
            η t * polynomialViscousCorrection K R M (I (u t).val) n φ) =
          η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t * (F t n φ).re := by
  intro H I
  let ν := volume.restrict (Ioo 0 T)
  let U := realFiniteFourierSpace 1 m₀ (k + 3 * m₀) N
  let innerH := WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)
  let completeU := realFiniteFourierSpace_complete 1 m₀ (k + 3 * m₀) N
  let a (i : AdjointSeparatedTest T) (t : ℝ) (u : H) :=
    adjointGeneratorResidual (K := K) κ lam g i t u + polynomialAdjointCorrection K R M i t u
  let E₀ (x : AdjointTestSpace T) := (x.realized 0 m₀ k 0).energy
  let E₁ (x : AdjointTestSpace T) := ∫ t in 0..T, (x.realized 1 m₀ (k + 3 * m₀) t).energy
  have h₀ (x : AdjointTestSpace T) :
      |polynomialInitialFunctional f₀ x| ≤ √f₀.energy * √(E₀ x) := by
    have he : polynomialInitialFunctional f₀ x = x.initialMoment f₀ := by
      rw [x.initialMoment_eq_sum f₀ hf₀]
      simp only [polynomialInitialFunctional, Finsupp.linearCombination_apply, Finsupp.sum,
        smul_eq_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, mul_comm]
    exact x.abs_initialMoment_le f₀
  have hL := exists_projected_polynomialAdjoint_estimate hK hfwd hk hkin hs₀ hs hγ hγ₁
    hw hweight hT hκ hα hβ hA hαeq hcoll hLam g G hgp hGp hg R M hM N hN
  obtain ⟨u, hu, hU, hEq⟩ := @exists_projected_transposition_of_bounded_forcing T H
    H.normedAddCommGroup innerH (WeightedJet.realSubmoduleCompleteSpace 1 m₀ (k + 3 * m₀))
    ν N U (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ H inferInstance
      H.normedAddCommGroup innerH U completeU) κ hκ a E₀ E₁
    (polynomialInitialFunctional f₀) (polynomialSourceFunctional F m₀ k) hL
    (√f₀.energy) b (Real.sqrt_nonneg _) hb h₀ hForce
  refine ⟨u, hu, hU, fun n hn φ η hη hηT => ?_⟩
  obtain ⟨p, hp⟩ := exists_weightedAdjointModeTest_eq m₀ k n φ
  let i : AdjointSeparatedTest T := ⟨n, p, η, hη, hηT⟩
  let x : AdjointTestSpace T := Finsupp.single i 1
  have hx : x ∈ adjointTestSubmodule T N :=
    (mem_adjointTestSubmodule x).2 fun j hj => by
      have he : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      subst j
      exact hn
  have hEqx := hEq ⟨x, hx⟩
  have he (t : ℝ) : (∑ j ∈ x.support, (2 * x j) * a j t (u t)) =
      2 * (separatedAdjointResidual K κ lam (g t) (I (u t).val) n φ (η t) (deriv η t) +
        η t * polynomialViscousCorrection K R M (I (u t).val) n φ) := by
    simp only [x, Finsupp.support_single_ne_zero i (by norm_num : (1 : ℝ) ≠ 0),
      Finset.sum_singleton, Finsupp.single_eq_same, mul_one, a, adjointGeneratorResidual,
      polynomialAdjointCorrection, polynomialViscousCorrection, i, hp, I]
    rfl
  change (∫ t in Ioo 0 T, ∑ j ∈ x.support, (2 * x j) * a j t (u t)) =
    polynomialInitialFunctional f₀ x + polynomialSourceFunctional F m₀ k x at hEqx
  simp_rw [he] at hEqx
  rw [integral_const_mul] at hEqx
  simp only [polynomialInitialFunctional, polynomialSourceFunctional, x,
    Finsupp.linearCombination_single, one_smul, i, hp] at hEqx
  rw [← mul_add] at hEqx
  exact (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hEqx

end KineticTheory.Boltzmann.AMSY

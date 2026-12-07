import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialViscous
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence

/-! # Identifying the projected derivative on the separated tests of (S1) -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The collision moment against the Maxwellian is additive under subtraction of perturbations. -/
private theorem polynomial_maxwellian_moment_sub {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (n : Modes) (φ : S)
    (f g : WeightedJet 0 m₀ k) :
    let q (z : WeightedJet 0 m₀ k) :=
      collisionMoment K n φ z.perturbation (fun _ => stdMaxwellian 3)
    q (f - g) = q f - q g := by
  intro q
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  have he (z : WeightedJet 0 m₀ k) : L (z.component none) = q z :=
    (hL (z.component none)).2
  rw [← he, ← he, ← he, map_sub, map_sub]

/-- `(∑ n ∈ A, (x n + y n)) + (∑ n ∈ A, (z n - y n)) - M * (∑ n ∈ A, d n) + F` equals `(∑ n ∈ A,
(x n - (M * d n - z n))) + F`. -/
private theorem polynomial_residual_sum {ι : Type*} (A : Finset ι) (x y z d : ι → ℝ)
    (M F : ℝ) :
    (∑ n ∈ A, (x n + y n)) + (∑ n ∈ A, (z n - y n)) - M * (∑ n ∈ A, d n) + F =
    (∑ n ∈ A, (x n - (M * d n - z n))) + F := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Expand the polynomial right-hand side on a single projected trial vector. -/
theorem projectedPolynomialRHS_apply_expansion {K : CollisionKernel 3}
    {κ lam M k : ℝ} {m₀ : ℝ≥0} (A : Finset Modes) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (Q : ProjectedVelocityCollision K m₀ k)
    (cut : Trial[m₀, k, A] →L[ℝ] StrongDual ℝ Trial[m₀, k, A])
    (g : WeightedJet 0 m₀ k) (u v : Trial[m₀, k, A]) (source : StrongDual ℝ Trial[m₀, k, A]) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    projectedPolynomialRHS A hr κ lam M Q cut g u source v =
      projectedEvolutionRHS A hr κ lam Q g u v + projectedSource A Q (I u.val.val - g) v.val.val -
      M * cut u v + source v := rfl

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Testing the polynomial derivative yields the frozen residual, the two linear
corrections with the forward signs, and the external force. This is the spatial
identity used to reconstruct the derivative from transposition. -/
theorem projectedPolynomialRHS_eq_moments {K : CollisionKernel 3}
    {s γ k κ lam M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (A : Finset Modes)
    (hA : ∀ n ∈ A, -n ∈ A) (hA₀ : 0 ∈ A)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (R : ℕ) (hk₀ : 0 ≤ k - 2 * m₀)
    (g f : WeightedJet 0 m₀ k) (hg : g.IsReal) (hf : f.IsReal)
    (u v : Trial[m₀, k, A]) (source : StrongDual ℝ Trial[m₀, k, A]) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs v.val.val ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    I u.val.val = f →
    projectedPolynomialRHS A hr κ lam M Q (projectedVelocityDamping A R hk₀) g u source v =
      (∑ n ∈ A, ((frozenSpatialResidual K κ lam g f n
        (weightedAdjointModeTest m₀ k n (ψ n))).re -
        polynomialViscousCorrection K R M f n (weightedAdjointModeTest m₀ k n (ψ n)))) +
      source v := by
  intro I hI
  let w := derivativeWeight m₀ k none
  let φ (n : Modes) := weightedAdjointModeTest m₀ k n (ψ n)
  let X (n : Modes) := (frozenSpatialResidual K κ lam g f n (φ n)).re
  let Y (z : WeightedJet 0 m₀ k) (n : Modes) :=
    collisionMoment K n (φ n) z.perturbation (fun _ => stdMaxwellian 3)
  let D (n : Modes) := (phaseMomentCLM w n (φ n)
    ((weightedVelocityCutoff R w).compLpL 2 volume (f.component none))).re
  have hg' : (f - g).IsReal := (WeightedJet.realSubmodule 0 m₀ k).sub_mem hf hg
  have hE := projectedEvolutionRHS_eq_moments (κ := κ) (lam := lam) hK hfwd hk hkin
    hs₀ hs hγ hγ₁ hw A hA hA₀ hr Q g hg u v ψ hψ
  have hD := projectedVelocityDamping_eq_moments A R hk₀ u v ψ hψ hψ₀
  have hY := projectedMaxwellianSource_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin
    A hA₀ hw Q (f - g) v.val.val ψ hg' hψ
  change projectedEvolutionRHS A hr κ lam Q g u v =
    ∑ n ∈ A, ((frozenSpatialResidual K κ lam g (I u.val.val) n (φ n)).re + (Y g n).re) at hE
  rw [hI] at hE
  change projectedVelocityDamping A R hk₀ u v =
    ∑ n ∈ A, (phaseMomentCLM w n (φ n)
      ((weightedVelocityCutoff R w).compLpL 2 volume ((I u.val.val).component none))).re at hD
  rw [hI] at hD
  change projectedSource A Q (f - g) v.val.val = (∑ n ∈ A, Y (f - g) n).re at hY
  have hsY (n : Modes) : (Y (f - g) n).re = (Y f n).re - (Y g n).re := by
    have h : Y (f - g) n = Y f n - Y g n :=
      polynomial_maxwellian_moment_sub hK hk hs hγ.le hγ₁ hkin
        (hw.trans_le (commonWeight_le m₀ k none)) n (φ n) f g
    rw [h, Complex.sub_re]
  rw [Complex.re_sum] at hY
  simp only [hsY] at hY
  let extra := projectedSource A Q (I u.val.val - g) v.val.val
  have hx : extra = ∑ n ∈ A, ((Y f n).re - (Y g n).re) :=
    (congrArg (fun z => projectedSource A Q (z - g) v.val.val) hI).trans hY
  have hE' : projectedEvolutionRHS A hr κ lam Q g u v = ∑ n ∈ A, (X n + (Y g n).re) := hE
  have hD' : projectedVelocityDamping A R hk₀ u v = ∑ n ∈ A, D n := hD
  have hExp := projectedPolynomialRHS_apply_expansion (κ := κ) (lam := lam) (M := M)
    A hr Q (projectedVelocityDamping A R hk₀) g u v source
  refine hExp.trans ?_
  exact (congrArg₂ (fun a b : ℝ => a - M * b + source v) (congrArg₂ (· + ·) hE' hx) hD').trans
    (polynomial_residual_sum A X (fun n => (Y g n).re) (fun n => (Y f n).re) D M (source v))

end KineticTheory.Boltzmann.AMSY

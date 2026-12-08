import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialTestCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.DualExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialForceForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialMixedTest

/-! # The continuous mixed forcing for the polynomial Galerkin problem -/

open MeasureTheory PDEResLib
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

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real-linear inclusion of a real weighted jet into the larger complex jet space. -/
private def realPolynomialInclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hs : s ≤ t) (hk : k ≤ l) :
    WeightedJet.realSubmodule t m₀ l →L[ℝ] WeightedJet s m₀ k where
  toFun := fun f => WeightedJet.inclusion hs hk f.val
  map_add' := fun f g => (WeightedJet.inclusion hs hk).map_add f.val g.val
  map_smul' := fun r f => (WeightedJet.inclusion hs hk).map_smul (r : ℂ) f.val
  cont := (WeightedJet.inclusion (m₀ := m₀) hs hk).continuous.comp continuous_subtype_val

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real polynomial inclusion preserves reality and the top Fourier coefficients. -/
private theorem realPolynomialInclusion_real_and_coeffs {s t k l : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) (f : WeightedJet.realSubmodule t m₀ l) :
    let g := realPolynomialInclusion hs hk f
    g.IsReal ∧ g.SameTopCoeffs f.val := by
  intro g
  have h : g.SameTopCoeffs f.val := fun n =>
    WeightedJet.toDistribution_coeff_inclusion hs hk f.val none n
  refine ⟨fun a => ?_, h⟩
  have hf : f.val.IsReal := f.property
  filter_upwards [h.ae_component_toDistribution_eq a, hf a] with x hEq hReal
  exact hEq.symm ▸ hReal

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Inclusion of a projected polynomial trial test into the weighted jet space used by the
collision pairing. -/
private def projectedPolynomialTestInclusion {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (hγ : γ / 2 ≤ 3 * (m₀ : ℝ)) (A : Finset Modes) :
    Trial[m₀, k, A] →L[ℝ] WeightedJet s m₀ (k + γ / 2) :=
  let L : Trial[m₀, k, A] →L[ℝ] WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀) :=
    Submodule.subtypeL _
  (realPolynomialInclusion hs (add_le_add (le_refl k) hγ)).comp L

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected polynomial test inclusion yields a real jet with the prescribed Schwartz top
coefficients. -/
private theorem projectedPolynomialTestInclusion_spec {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (hγ : γ / 2 ≤ 3 * (m₀ : ℝ)) (A : Finset Modes)
    (v : Trial[m₀, k, A]) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs v.val.val ψ) :
    let I := projectedPolynomialTestInclusion hs hγ A
    (I v).IsReal ∧ HasSchwartzTopCoeffs (I v) ψ := by
  exact ⟨(realPolynomialInclusion_real_and_coeffs hs (add_le_add (le_refl k) hγ) v.val).1,
    hasSchwartzTopCoeffs_inclusion hs (add_le_add (le_refl k) hγ) hψ⟩

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The family of Schwartz Fourier coefficients stored with a member of the projected polynomial
test core. -/
private def polynomialCoreCoefficients (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes) :
    projectedPolynomialTestCore m₀ k A →ₗ[ℝ] (Modes → S) :=
  (LinearMap.snd ℝ Trial[m₀, k, A] (Modes → S)).comp (projectedPolynomialTestCore m₀ k A).subtype

/-- Precomposition of a polynomial trilinear form in its three argument slots. -/
private def polynomialComposeTrilinear {E F X P Q Y : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Y] [Module ℝ Y]
    (B : P →ₗ[ℝ] Q →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (L : E →ₗ[ℝ] P) (R : F →ₗ[ℝ] Q) (J : X →ₗ[ℝ] Y) :
    E →ₗ[ℝ] F →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  (B.compl₁₂ L R).compr₂ (LinearMap.lcomp ℝ ℝ J)

set_option maxHeartbeats 525000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Projection onto the top phase component of a polynomial jet. -/
private def polynomialTopComponent (m₀ : ℝ≥0) (k : ℝ) :
    WeightedJet 0 m₀ k →ₗ[ℝ] PhaseL2 0 (derivativeWeight m₀ k none) := by
  let A := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  exact { toFun := fun u => A u
          map_add' := fun u v => A.map_add u v
          map_smul' := fun r u => A.map_smul (r : ℂ) u }

set_option maxHeartbeats 775000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial mixed collision moment on the projected core satisfies the two-term mixed norm
bound. -/
private theorem polynomialMixedCore_bound
    {K : CollisionKernel 3} {s γ k e C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hL : k ≤ k + γ / 2) (hH : k + 2 * m₀ ≤ e) (hR : k ≤ e)
    (A : Finset Modes)
    (hBound : ∀ (a : WeightedJet 0 m₀ k) (b : WeightedJet 0 m₀ (k + 2 * m₀))
      (a' : WeightedJet s m₀ (k + γ / 2)) (b' : WeightedJet s m₀ e)
      (u : WeightedJet s m₀ (k + γ / 2)) (ψ : Modes → S),
      a.IsReal → b.IsReal → u.IsReal → a.SameTopCoeffs a' → b.SameTopCoeffs b' →
      HasSchwartzTopCoeffs u ψ → (∀ n ∉ A, ψ n = 0) →
      |∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        a.perturbation b.perturbation).re| ≤
        C * (‖a‖ * ‖b'‖ + ‖a'‖ * ‖b‖) * ‖u‖)
    (a : WeightedJet.realSubmodule s m₀ (k + γ / 2))
    (b : WeightedJet.realSubmodule s m₀ e) (v : Trial[m₀, k, A])
    (ψ : Modes → S) (hψ : HasSchwartzTopCoeffs v.val.val ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    let I := projectedPolynomialTestInclusion hs.le hm A
    let L := realPolynomialInclusion (m₀ := m₀) hs₀ hL
    let H := realPolynomialInclusion (m₀ := m₀) hs₀ hH
    let R := realPolynomialInclusion (m₀ := m₀) hs₀ hR
    |∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      (L a).perturbation (R b).perturbation).re| ≤
      C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖H b‖) * ‖I v‖ := by
  intro I L H R
  have ha : (L a).IsReal ∧ (L a).SameTopCoeffs a.val :=
    realPolynomialInclusion_real_and_coeffs hs₀ hL a
  have hb : (H b).IsReal ∧ (H b).SameTopCoeffs b.val :=
    realPolynomialInclusion_real_and_coeffs hs₀
      hH b
  have hrb : (R b).SameTopCoeffs b.val :=
    (realPolynomialInclusion_real_and_coeffs hs₀ hR b).2
  have hwgt : (R b).SameTopCoeffs (H b) := fun n => (hrb n).trans (hb.2 n).symm
  have hPhys (n : Modes) : collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      (L a).perturbation (R b).perturbation =
    collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      (L a).perturbation (H b).perturbation :=
    collisionMoment_eq_of_polynomial_weights hK hk hkin hs hγ hγ₁ hw
      (L a) (R b) (H b) hwgt n _
  have hi := projectedPolynomialTestInclusion_spec hs.le hm A v ψ hψ
  have h := hBound (L a) (H b) a.val b.val (I v) ψ
    ha.1 hb.1 hi.1 ha.2 hb.2 hi.2 hψ₀
  have he := Finset.sum_congr (rfl : A = A) fun n _ => congrArg Complex.re (hPhys n)
  exact (congrArg abs he).le.trans h

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected polynomial mixed collision pairing extends to a bounded dual-valued bilinear map
agreeing with the Fourier moments. -/
private theorem exists_projected_polynomial_mixed_dual
    {K : CollisionKernel 3} {s γ k e C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hC : 0 ≤ C)
    (hL : k ≤ k + γ / 2) (hH : k + 2 * m₀ ≤ e) (hR : k ≤ e)
    (A : Finset Modes) (hA : ∀ n ∈ A, -n ∈ A)
    (hBound : ∀ (a : WeightedJet 0 m₀ k) (b : WeightedJet 0 m₀ (k + 2 * m₀))
      (a' : WeightedJet s m₀ (k + γ / 2)) (b' : WeightedJet s m₀ e)
      (u : WeightedJet s m₀ (k + γ / 2)) (ψ : Modes → S),
      a.IsReal → b.IsReal → u.IsReal → a.SameTopCoeffs a' → b.SameTopCoeffs b' →
      HasSchwartzTopCoeffs u ψ → (∀ n ∉ A, ψ n = 0) →
      |∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        a.perturbation b.perturbation).re| ≤
        C * (‖a‖ * ‖b'‖ + ‖a'‖ * ‖b‖) * ‖u‖) :
    let L := realPolynomialInclusion (m₀ := m₀) hs₀ hL
    let H := realPolynomialInclusion (m₀ := m₀) hs₀ hH
    let R := realPolynomialInclusion (m₀ := m₀) hs₀ hR
    let I := projectedPolynomialTestInclusion hs.le hm A
    let E := WeightedJet.realSubmodule s m₀ (k + γ / 2)
    let F := WeightedJet.realSubmodule s m₀ e
    ∃ Q : E →L[ℝ] F →L[ℝ] StrongDual ℝ Trial[m₀, k, A],
      (∀ a b (v : Trial[m₀, k, A]) (ψ : Modes → S),
        HasSchwartzTopCoeffs v.val.val ψ → (∀ n ∉ A, ψ n = 0) →
        Q a b v = ∑ n ∈ A,
          (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
            (L a).perturbation (R b).perturbation).re) ∧
      ∀ a b v, |Q a b v| ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖H b‖) * ‖I v‖ := by
  intro L H R I E F
  let w := derivativeWeight m₀ k none
  let P := PhaseL2 0 w
  let c := polynomialTopComponent m₀ k
  let l : E →ₗ[ℝ] P := c.comp L.toLinearMap
  let r : F →ₗ[ℝ] P := c.comp R.toLinearMap
  let X := projectedPolynomialTestCore m₀ k A
  let j := projectedPolynomialTestToTrial m₀ k A
  let p := polynomialCoreCoefficients m₀ k A
  have hCoreForm := @exists_polynomialMixedCoreForm K s γ w k B m₀
    hK hk hs hγ hγ₁ hkin hw A
  obtain ⟨Q₀, hQ₀⟩ := hCoreForm
  let Q : E →ₗ[ℝ] F →ₗ[ℝ] X →ₗ[ℝ] ℝ := polynomialComposeTrilinear Q₀ l r p
  have hQ (a : E) (b : F) (x : X) : Q a b x =
      ∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (p x n))
        (L a).perturbation (R b).perturbation).re := hQ₀ (l a) (r b) (p x)
  have hCore (x : X) : HasSchwartzTopCoeffs (j x).val.val (p x) ∧ ∀ n ∉ A, p x n = 0 :=
    x.property
  have hProfile (a : E) (b : F) (x : X) :
      |Q a b x| ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖H b‖) * ‖I (j x)‖ :=
    (congrArg abs (hQ a b x)).le.trans
      (polynomialMixedCore_bound (e := e) hK hk hs₀ hs hγ hγ₁ hkin hw hm
        hL hH hR A hBound a b (j x) (p x) (hCore x).1 (hCore x).2)
  have hd := denseRange_projectedPolynomialTestToTrial m₀ k A hA
  obtain ⟨U, hU, hNorm⟩ := exists_projectedMixedForce_of_core j hd I L H Q hC hProfile
  refine ⟨U, ?_, hNorm⟩
  intro a b v ψ hψ hψ₀
  let x : X := mkProjectedPolynomialTest m₀ k A v ψ hψ hψ₀
  have hLift : U a b v = Q a b x := hU a b x
  have hPhys : Q a b x =
      ∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        (L a).perturbation (R b).perturbation).re := hQ a b x
  exact hLift.trans hPhys

set_option maxHeartbeats 775000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- For (S1), the physical pairing with the Gaussian summand extends to a
continuous functional on the finite projected viscous class. Its bound uses
the actual dissipation norm, with no viscosity or mode-count factor. -/
theorem PolynomialMixedTrialBound.projected_dual
    {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hTrial : PolynomialMixedTrialBound K s γ m₀ k) :
    let e := k + γ / 2 + 2 * s + 2 * m₀
    let L := realPolynomialInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
    let H := realPolynomialInclusion (m₀ := m₀) hs₀
      (show k + 2 * m₀ ≤ e by dsimp only [e]; linarith)
    let R := realPolynomialInclusion (m₀ := m₀) hs₀
      (show k ≤ e by dsimp only [e]; linarith [NNReal.coe_nonneg m₀])
    ∃ C ≥ (0 : ℝ), ∀ (A : Finset Modes), (∀ n ∈ A, -n ∈ A) →
      let I := projectedPolynomialTestInclusion hs.le hm A
      let E := WeightedJet.realSubmodule s m₀ (k + γ / 2)
      let F := WeightedJet.realSubmodule s m₀ e
      ∃ Q : E →L[ℝ] F →L[ℝ] StrongDual ℝ Trial[m₀, k, A],
        (∀ a b (v : Trial[m₀, k, A]) (ψ : Modes → S),
          HasSchwartzTopCoeffs v.val.val ψ → (∀ n ∉ A, ψ n = 0) →
          Q a b v = ∑ n ∈ A,
            (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
              (L a).perturbation (R b).perturbation).re) ∧
        ∀ a b v, |Q a b v| ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖H b‖) * ‖I v‖ := by
  intro e L H R
  obtain ⟨C, hC, hBound⟩ := hTrial
  refine ⟨C, hC, fun A hA => ?_⟩
  exact exists_projected_polynomial_mixed_dual (e := e) hK hk hs₀ hs hγ hγ₁ hkin hw hm hC
    (by linarith) (by dsimp only [e]; linarith)
    (by dsimp only [e]; linarith [NNReal.coe_nonneg m₀]) A hA (hBound A)

end KineticTheory.Boltzmann.AMSY

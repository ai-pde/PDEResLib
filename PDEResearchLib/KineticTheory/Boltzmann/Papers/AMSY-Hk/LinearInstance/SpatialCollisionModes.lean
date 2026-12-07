import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SpatialCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SpatialWeakForm

/-! # Fourier-Schwartz tests of the forward collision form -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "ofS" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- Integer frequency vectors for spatial Fourier modes on the three-torus. -/
private abbrev Modes := Fin 3 → ℤ
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Zeroth-order energy test of the forward form on finite real Fourier fields. -/
theorem forwardZerothCollision_finite_modes {K : CollisionKernel 3} {s γ l k d : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hd : d ≤ l - 2 * (m₀ : ℝ))
    (Q : R[0, derivativeWeight m₀ l none] →L[ℝ] R[s, d] →L[ℝ]
      R[1, derivativeWeight m₀ (k + 3 * m₀) none] →L[ℝ] ℂ)
    (hQ : ∀ g u φ : S, Q (ofS 0 _ g) (ofS s d u) (ofS 1 _ φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * k)) (cS φ)))
    (g u : WeightedJet.realSubmodule s m₀ l) (v : ForwardTrialSpace m₀ k)
    (A C D : Finset Modes) (F G J : Modes → 𝓢(V, ℂ))
    (hF : HasSchwartzTopCoeffs g.val F) (hF₀ : ∀ n ∉ A, F n = 0)
    (hG : HasSchwartzTopCoeffs u.val G) (hG₀ : ∀ n ∉ C, G n = 0)
    (hJ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val J)
    (hJ₀ : ∀ n ∉ D, J n = 0) :
    forwardZerothCollision hs₀.le hd Q g u v =
      (∑ n ∈ A, ∑ m ∈ C with n + m ∈ D,
        weightedCollisionFourierTest K k (F n) (G m) (J (n + m))).re := by
  let z := forwardTrialToViscous m₀ k v
  have hF' := ae_forwardSquareComponent_ofSchwartz (t := 0) hs₀.le none le_rfl g A hF hF₀
  have hG' := ae_forwardBoundedComponent_ofSchwartz le_rfl hd u C hG hG₀
  have hJ' := ae_forwardSquareComponent_ofSchwartz le_rfl none le_rfl z D hJ hJ₀
  have hreal : ∀ᵐ x ∂μ, (∀ v', (finiteSchwartzField A F x v').im = 0) ∧
      (∀ v', (finiteSchwartzField C G x v').im = 0) ∧
      (∀ v', (finiteSchwartzField D J x v').im = 0) := by
    filter_upwards [g.val.ae_real_finiteSchwartzField g.property none A hF hF₀,
      u.val.ae_real_finiteSchwartzField u.property none C hG hG₀,
      z.val.ae_real_finiteSchwartzField z.property none D hJ hJ₀] with x hg hu hv
    simpa only [SpatialDerivative.symbol, one_smul] using And.intro hg (And.intro hu hv)
  refine integrate_forwardVelocityCollision_flip_finite_modes hK hfwd hs₀ hs hγ hk hkin
    Q hQ _ _ _ A C D F G J ?_ hG' ?_ hreal
  · filter_upwards [hF'] with x hx
    change forwardSquareComponent hs₀.le none le_rfl g x = _
    simpa only [SpatialDerivative.symbol, one_smul] using hx
  · filter_upwards [hJ'] with x hx
    change forwardSquareComponent le_rfl none le_rfl z x = _
    simpa only [SpatialDerivative.symbol, one_smul] using hx

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Second-order forward energy test after the spatial integration by parts. -/
theorem forwardSecondCollision_finite_modes {K : CollisionKernel 3} {s γ l k d : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k - 2 * (m₀ : ℝ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hd : d ≤ l - 2 * (m₀ : ℝ))
    (Q : R[0, l - 2 * m₀] →L[ℝ] R[s, d] →L[ℝ] R[1, k + 3 * m₀ - m₀ * 2] →L[ℝ] ℂ)
    (hQ : ∀ g u φ : S, Q (ofS 0 _ g) (ofS s d u) (ofS 1 _ φ) =
      weakCollision K g u
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * (k - 2 * m₀))) (cS φ)))
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})
    (g u : WeightedJet.realSubmodule s m₀ l) (v : ForwardTrialSpace m₀ k)
    (A C D : Finset Modes) (F G J : Modes → 𝓢(V, ℂ))
    (hF : HasSchwartzTopCoeffs g.val F) (hF₀ : ∀ n ∉ A, F n = 0)
    (hG : HasSchwartzTopCoeffs u.val G) (hG₀ : ∀ n ∉ C, G n = 0)
    (hJ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val J)
    (hJ₀ : ∀ n ∉ D, J n = 0) :
    let a : SpatialDerivative := some (.inr ij)
    forwardSecondCollision hs₀.le hd Q ij g u v =
      (∑ n ∈ A, ∑ m ∈ C with n + m ∈ D, (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
        weightedCollisionFourierTest K (k - 2 * m₀) (F n) (G m) (J (n + m))).re := by
  intro a
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  let J' (n : Modes) := (j.symbol n * a.symbol n) • J n
  have hF' := ae_forwardBoundedComponent_ofSchwartz hs₀.le le_rfl g A hF hF₀
  have hGi := ae_forwardSquareComponent_ofSchwartz le_rfl i
    (hd.trans (commonWeight_le m₀ l i)) u C hG hG₀
  have hG' := ae_forwardBoundedComponent_ofSchwartz le_rfl hd u C hG hG₀
  have hFi := ae_forwardSquareComponent_ofSchwartz hs₀.le i
    (commonWeight_le m₀ l i) g A hF hF₀
  have hJ' := ae_forwardThirdCollisionTest_ofSchwartz v ij ij.val.2 D J hJ hJ₀
  have hJR := hJ'.mono fun _ hx => hx.2
  have hJv := hJ'.mono fun _ hx => hx.1
  have hR₁ := (g.val.ae_real_finiteSchwartzField g.property none A hF hF₀).and
    ((u.val.ae_real_finiteSchwartzField u.property i C hG hG₀).and hJR)
  have hR₂ := (g.val.ae_real_finiteSchwartzField g.property i A hF hF₀).and
    ((u.val.ae_real_finiteSchwartzField u.property none C hG hG₀).and hJR)
  have h₁ := integrate_forwardVelocityCollision_finite_modes hK hfwd hs₀ hs hγ hk hkin Q hQ
    (forwardBoundedComponent hs₀.le le_rfl g)
    (forwardSquareComponent le_rfl i (hd.trans (commonWeight_le m₀ l i)) u)
    (forwardThirdCollisionTest ij ij.val.2 v) A C D F (fun n => i.symbol n • G n) J' hF' hGi hJv
    (by simpa only [J', SpatialDerivative.symbol, one_smul] using hR₁)
  have h₂ := integrate_forwardVelocityCollision_flip_finite_modes hK hfwd hs₀ hs hγ hk hkin Q hQ
    (forwardSquareComponent hs₀.le i (commonWeight_le m₀ l i) g)
    (forwardBoundedComponent le_rfl hd u)
    (forwardThirdCollisionTest ij ij.val.2 v) A C D (fun n => i.symbol n • F n) G J' hFi hG' hJv
    (by simpa only [J', SpatialDerivative.symbol, one_smul] using hR₂)
  have hsum := congrArg Complex.re
    (forwardSpatialCollision_second_mode_sum hK hfwd hs₀ hs hγ hk hkin ij A C D F G J)
  simp only [Complex.neg_re, Complex.add_re] at hsum
  calc
    _ = _ := forwardSecondCollision_apply hs₀.le hd Q ij g u v
    _ = _ := congrArg Neg.neg (congrArg₂ HAdd.hAdd h₁ h₂ |>.trans (add_comm _ _))
    _ = _ := hsum

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Identification of the forward form with the physical energy tests on the smooth core. -/
theorem forwardSpatialCollision_finite_eq_moments {K : CollisionKernel 3}
    {s γ k l d₀ d₂ : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hkl : k ≤ l) (hw : 9 / 2 < k - 2 * (m₀ : ℝ))
    (hd₀ : d₀ ≤ l - 2 * (m₀ : ℝ)) (hd₂ : d₂ ≤ l - 2 * (m₀ : ℝ))
    (Q₀ : R[0, derivativeWeight m₀ l none] →L[ℝ] R[s, d₀] →L[ℝ]
      R[1, derivativeWeight m₀ (k + 3 * m₀) none] →L[ℝ] ℂ)
    (Q₂ : R[0, l - 2 * m₀] →L[ℝ] R[s, d₂] →L[ℝ] R[1, k + 3 * m₀ - m₀ * 2] →L[ℝ] ℂ)
    (hQ₀ : ∀ g u φ : S, Q₀ (ofS 0 _ g) (ofS s d₀ u) (ofS 1 _ φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * k)) (cS φ)))
    (hQ₂ : ∀ g u φ : S, Q₂ (ofS 0 _ g) (ofS s d₂ u) (ofS 1 _ φ) =
      weakCollision K g u
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * (k - 2 * m₀))) (cS φ)))
    (g u : WeightedJet.realSubmodule s m₀ l) (v : ForwardTrialSpace m₀ k)
    (A C D : Finset Modes) (F G J : Modes → 𝓢(V, ℂ))
    (hF : HasSchwartzTopCoeffs g.val F) (hF₀ : ∀ n ∉ A, F n = 0)
    (hG : HasSchwartzTopCoeffs u.val G) (hG₀ : ∀ n ∉ C, G n = 0)
    (hJ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val J)
    (hJ₀ : ∀ n ∉ D, J n = 0) :
    let I := forwardRealInclusion (m₀ := m₀) hs₀.le hkl
    forwardSpatialCollision hs₀.le hd₀ hd₂ Q₀ Q₂ g u v =
      (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (J n))
        (I g).val.perturbation (I u).val.perturbation).re := by
  intro I
  let p := (I g).val.component none
  let q := (I u).val.component none
  have hp : ∀ᵐ x ∂μ, (p x).toDistribution = (finiteSchwartzField A F x : 𝓢'(V, ℂ)) := by
    have hp₀ := g.val.toDistribution_component_inclusion hs₀.le hkl none
    filter_upwards [hp₀, g.val.ae_component_finiteSchwartzField none A hF hF₀] with x hx h
    rw [show (p x).toDistribution = _ from hx, h,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    simp only [SpatialDerivative.symbol, one_smul]
  have hq : ∀ᵐ x ∂μ, (q x).toDistribution = (finiteSchwartzField C G x : 𝓢'(V, ℂ)) := by
    have hq₀ := u.val.toDistribution_component_inclusion hs₀.le hkl none
    filter_upwards [hq₀, u.val.ae_component_finiteSchwartzField none C hG hG₀] with x hx h
    rw [show (q x).toDistribution = _ from hx, h,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    simp only [SpatialDerivative.symbol, one_smul]
  have hr : ∀ᵐ x ∂μ, (∀ v', (finiteSchwartzField A F x v').im = 0) ∧
      (∀ v', (finiteSchwartzField C G x v').im = 0) := by
    simpa only [SpatialDerivative.symbol, one_smul] using
      (g.val.ae_real_finiteSchwartzField g.property none A hF hF₀).and
        (u.val.ae_real_finiteSchwartzField u.property none C hG hG₀)
  let w (a : SpatialDerivative) := derivativeWeight m₀ k a
  have hw₀ : ∀ a, 0 ≤ w a := fun a => (by linarith : 0 ≤ k - 2 * (m₀ : ℝ)).trans
    (commonWeight_le m₀ k a)
  have hw₁ := hw.trans_le (commonWeight_le m₀ k none)
  let M (a : SpatialDerivative) := ∑ n ∈ D, collisionMoment K n
    (adjointComponentTest m₀ k a n (J n)) (I g).val.perturbation (I u).val.perturbation
  have hM (a : SpatialDerivative) : M a =
      ∑ n ∈ A, ∑ m ∈ C with n + m ∈ D, (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
        weightedCollisionFourierTest K (w a) (F n) (G m) (J (n + m)) :=
    sum_adjointComponent_collisionMoment_finite_modes hK hfwd hk hs₀ hs hγ hγ₁ hw₁ a
      (hw₀ a) hkin p q A C D F G J hp hq hr
  have h₀ : forwardZerothCollision hs₀.le hd₀ Q₀ g u v = (M none).re := by
    have hk₀ : 0 ≤ k := (by linarith : 0 ≤ k - 2 * (m₀ : ℝ)).trans
      (sub_le_self _ (by positivity))
    refine (forwardZerothCollision_finite_modes (k := k) hK hfwd hs₀ hs hγ hk₀
      hkin hd₀ Q₀ hQ₀ g u v A C D F G J hF hF₀ hG hG₀ hJ hJ₀).trans ?_
    have hwNone : w none = k := by simp [w, derivativeWeight, SpatialDerivative.order]
    have hM₀ := hM none
    rw [hwNone] at hM₀
    simp only [SpatialDerivative.symbol, norm_one, one_pow, Complex.ofReal_one, one_mul] at hM₀
    exact congrArg Complex.re hM₀.symm
  have h₂ (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) :
      forwardSecondCollision hs₀.le hd₂ Q₂ ij g u v = (M (some (.inr ij))).re := by
    have hk₂ : 0 ≤ k - 2 * (m₀ : ℝ) := by linarith
    have hw₂ : w (some (.inr ij)) = k - 2 * (m₀ : ℝ) := by
      simp only [w, derivativeWeight, SpatialDerivative.order, Nat.cast_ofNat]
      ring
    have hM₂ := hM (some (.inr ij))
    rw [hw₂] at hM₂
    exact (forwardSecondCollision_finite_modes (k := k) hK hfwd hs₀ hs hγ hk₂
      hkin hd₂ Q₂ hQ₂ ij g u v A C D F G J hF hF₀ hG hG₀ hJ hJ₀).trans
      (congrArg Complex.re hM₂.symm)
  have hsum : (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (J n))
      (I g).val.perturbation (I u).val.perturbation) =
      M none + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, M (some (.inr ij)) :=
    sum_collisionMoment_weightedAdjointModeTest hK hk hs hγ.le hγ₁ hkin hw₁ p q D J
  refine (forwardSpatialCollision_apply hs₀.le hd₀ hd₂ Q₀ Q₂ g u v).trans ?_
  refine (congrArg₂ (· + ·) h₀ (Finset.sum_congr rfl fun ij _ => h₂ ij)).trans ?_
  simpa only [Complex.add_re, Complex.re_sum] using congrArg Complex.re hsum.symm

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SpatialFormComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.VelocityBackground
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionComplex

/-! # Bounded forward spatial collision form -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k
/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}

/-- The sum of the two terms from spatial integration by parts. -/
def forwardSubtractBoth {E U X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ) : E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ :=
  letI : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (U →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  Neg.neg (f + g)

/-- Addition of the second-order component contributions to the forward trilinear form. -/
private def forwardAddSecondComponents {E U X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ)
    (g : SecondIndex → E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ) :
    E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ :=
  letI : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (U →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  f + ∑ ij, g ij

/-- `forwardAddSecondComponents f g e u x` equals `f e u x + ∑ ij, g ij e u x`. -/
private theorem forwardAddSecondComponents_apply {E U X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ)
    (g : SecondIndex → E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ) (e : E) (u : U) (x : X) :
    forwardAddSecondComponents f g e u x = f e u x + ∑ ij, g ij e u x := by
  unfold forwardAddSecondComponents
  simp only [add_apply, sum_apply]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The undifferentiated component of the forward collision form. -/
def forwardZerothCollision {s l k d : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hd : d ≤ l - 2 * (m₀ : ℝ))
    (Q : R[0, derivativeWeight m₀ l none] →L[ℝ] R[s, d] →L[ℝ]
      R[1, derivativeWeight m₀ (k + 3 * m₀) none] →L[ℝ] ℂ) :
    Y[s, m₀, l] →L[ℝ] Y[s, m₀, l] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ :=
  (pullbackForwardSpatialForm Q.flip (forwardBoundedComponent le_rfl hd)
    (forwardSquareComponent hs none le_rfl) (forwardTopCollisionTest m₀ k)).flip

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- One second-order component after spatial integration by parts. -/
def forwardSecondCollision {s l k d : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hd : d ≤ l - 2 * (m₀ : ℝ))
    (Q : R[0, l - 2 * m₀] →L[ℝ] R[s, d] →L[ℝ] R[1, k + 3 * m₀ - m₀ * 2] →L[ℝ] ℂ)
    (ij : SecondIndex) :
    Y[s, m₀, l] →L[ℝ] Y[s, m₀, l] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ :=
  let i := some (.inl ij.val.1)
  let J := forwardThirdCollisionTest ij ij.val.2
  let A := forwardBoundedComponent hs (le_rfl : l - 2 * (m₀ : ℝ) ≤ l - 2 * (m₀ : ℝ))
  let B := forwardSquareComponent le_rfl i (hd.trans (commonWeight_le m₀ l i))
  let C := forwardBoundedComponent (s := s) le_rfl hd
  let D := forwardSquareComponent hs i (commonWeight_le m₀ l i)
  forwardSubtractBoth (pullbackForwardSpatialForm Q A B J)
    (pullbackForwardSpatialForm Q.flip C D J).flip

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The second-order forward collision form is the pairing of its bounded and square-integrable
jet components. -/
theorem forwardSecondCollision_apply {s l k d : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hd : d ≤ l - 2 * (m₀ : ℝ))
    (Q : R[0, l - 2 * m₀] →L[ℝ] R[s, d] →L[ℝ] R[1, k + 3 * m₀ - m₀ * 2] →L[ℝ] ℂ)
    (ij : SecondIndex) (g u : Y[s, m₀, l]) (v : ForwardTrialSpace m₀ k) :
    let i : SpatialDerivative := some (.inl ij.val.1)
    let J := forwardThirdCollisionTest ij ij.val.2 v
    forwardSecondCollision hs hd Q ij g u v =
      -(integrateVelocityForm volume Q (forwardBoundedComponent hs le_rfl g)
          (forwardSquareComponent le_rfl i (hd.trans (commonWeight_le m₀ l i)) u) J +
        integrateVelocityForm volume Q.flip (forwardBoundedComponent le_rfl hd u)
          (forwardSquareComponent hs i (commonWeight_le m₀ l i) g) J) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The linearized collision form before adding the Maxwellian specializations.
For the top spatial order, integrate one derivative by parts onto the test. -/
def forwardSpatialCollision {s l k d₀ d₂ : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hd₀ : d₀ ≤ l - 2 * (m₀ : ℝ)) (hd₂ : d₂ ≤ l - 2 * (m₀ : ℝ))
    (Q₀ : R[0, derivativeWeight m₀ l none] →L[ℝ] R[s, d₀] →L[ℝ]
      R[1, derivativeWeight m₀ (k + 3 * m₀) none] →L[ℝ] ℂ)
    (Q₂ : R[0, l - 2 * m₀] →L[ℝ] R[s, d₂] →L[ℝ] R[1, k + 3 * m₀ - m₀ * 2] →L[ℝ] ℂ) :
    Y[s, m₀, l] →L[ℝ] Y[s, m₀, l] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ :=
  forwardAddSecondComponents (forwardZerothCollision hs hd₀ Q₀)
    (forwardSecondCollision hs hd₂ Q₂)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `0 ≤ s`, `d₀ ≤ l - 2 * (m₀ : ℝ)`, and `d₂ ≤ l - 2 * (m₀ : ℝ)`. Then
`forwardSpatialCollision hs hd₀ hd₂ Q₀ Q₂ g u v` equals `forwardZerothCollision hs hd₀ Q₀ g u v +
∑ ij, forwardSecondCollision hs hd₂ Q₂ ij g u v`. -/
theorem forwardSpatialCollision_apply {s l k d₀ d₂ : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (hd₀ : d₀ ≤ l - 2 * (m₀ : ℝ)) (hd₂ : d₂ ≤ l - 2 * (m₀ : ℝ))
    (Q₀ : R[0, derivativeWeight m₀ l none] →L[ℝ] R[s, d₀] →L[ℝ]
      R[1, derivativeWeight m₀ (k + 3 * m₀) none] →L[ℝ] ℂ)
    (Q₂ : R[0, l - 2 * m₀] →L[ℝ] R[s, d₂] →L[ℝ] R[1, k + 3 * m₀ - m₀ * 2] →L[ℝ] ℂ)
    (g u : Y[s, m₀, l]) (v : ForwardTrialSpace m₀ k) :
    forwardSpatialCollision hs hd₀ hd₂ Q₀ Q₂ g u v =
      forwardZerothCollision hs hd₀ Q₀ g u v + ∑ ij, forwardSecondCollision hs hd₂ Q₂ ij g u v :=
  forwardAddSecondComponents_apply _ _ g u v

/-- The one-derivative Leibniz rule and integration by parts on a Fourier mode
give the original second-order energy multiplier. -/
theorem forwardSpatialCollision_second_symbol (ij : SecondIndex) (n m : Fin 3 → ℤ) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    Neg.neg ((i.symbol n + i.symbol m) * star (j.symbol (n + m) * a.symbol (n + m))) =
      (‖a.symbol (n + m)‖ ^ 2 : ℝ) := by
  intro a i j
  have hi : i.symbol n + i.symbol m = i.symbol (n + m) := by
    simp only [i, SpatialDerivative.symbol, Pi.add_apply, Int.cast_add, mul_add]
  have hj : star (j.symbol (n + m)) = -j.symbol (n + m) := by
    simp only [j, SpatialDerivative.symbol, star_mul, Complex.star_def, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, map_intCast, mul_neg, neg_mul]
    ring
  have ha : a.symbol (n + m) = i.symbol (n + m) * j.symbol (n + m) := rfl
  have hn : a.symbol (n + m) * star (a.symbol (n + m)) =
      (‖a.symbol (n + m)‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hi, star_mul, hj, ← hn]
  rw [ha]
  ring

set_option maxHeartbeats 600000 in
/-- The two differentiated collision inputs and the third derivative on the test
give the original second-order energy pairing at an interacting triple of modes. -/
theorem forwardSpatialCollision_second_mode {K : CollisionKernel 3} {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (ij : SecondIndex) (n m : Fin 3 → ℤ)
    (F G J : 𝓢(V, ℂ)) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    let ψ := (j.symbol (n + m) * a.symbol (n + m)) • J
    Neg.neg (weightedCollisionFourierTest K w (i.symbol n • F) G ψ +
      weightedCollisionFourierTest K w F (i.symbol m • G) ψ) =
      (‖a.symbol (n + m)‖ ^ 2 : ℝ) * weightedCollisionFourierTest K w F G J := by
  intro a i j ψ
  let z := j.symbol (n + m) * a.symbol (n + m)
  have h := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
  have hF := h (i.symbol n) 1 z F G J
  have hG := h 1 (i.symbol m) z F G J
  simp only [one_smul, one_mul, mul_one] at hF hG
  change -(weightedCollisionFourierTest K w (i.symbol n • F) G (z • J) +
    weightedCollisionFourierTest K w F (i.symbol m • G) (z • J)) = _
  rw [hF, hG, ← forwardSpatialCollision_second_symbol ij n m]
  change _ = -((i.symbol n + i.symbol m) * star z) * _
  rw [Complex.star_def]
  ring

/-- Sum the forward integration-by-parts identity over finite Fourier supports. -/
theorem forwardSpatialCollision_second_mode_sum {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (ij : SecondIndex)
    (A C D : Finset (Fin 3 → ℤ)) (F G J : (Fin 3 → ℤ) → 𝓢(V, ℂ)) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    let ψ n := (j.symbol n * a.symbol n) • J n
    Neg.neg ((∑ n ∈ A, ∑ m ∈ C with n + m ∈ D,
        weightedCollisionFourierTest K w (i.symbol n • F n) (G m) (ψ (n + m))) +
      (∑ n ∈ A, ∑ m ∈ C with n + m ∈ D,
        weightedCollisionFourierTest K w (F n) (i.symbol m • G m) (ψ (n + m)))) =
      ∑ n ∈ A, ∑ m ∈ C with n + m ∈ D,
        (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
          weightedCollisionFourierTest K w (F n) (G m) (J (n + m)) := by
  classical
  intro a i j ψ
  simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun m _ =>
      forwardSpatialCollision_second_mode hK hfwd hs₀ hs hγ hw hkin ij n m (F n) (G m) (J (n + m))

/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "ofS" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Proposition 2.2 supplies the forward velocity forms at both energy weights. -/
theorem exists_forward_velocity_energy_forms {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ))
    (hk : 5 ≤ k - 2 * (m₀ : ℝ)) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (j : ℝ) (hj : j = 0 ∨ j = 2) :
    let w := k - j * (m₀ : ℝ)
    let b := k + γ / 2 - j * (m₀ : ℝ)
    let m := max (w - 3 * (m₀ : ℝ) + γ / 2) 0
    let d := γ / 2 + 2 * s + m
    d ≤ k + γ / 2 - 2 * (m₀ : ℝ) ∧
      ∃ Q : R[0, b] →L[ℝ] R[s, d] →L[ℝ] R[1, w + 3 * (m₀ : ℝ)] →L[ℝ] ℂ,
        ∀ g u φ : S, Q (ofS 0 b g) (ofS s d u) (ofS 1 (w + 3 * (m₀ : ℝ)) φ) =
          weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)) := by
  intro w b m d
  obtain ⟨hm, hp, hd, hb⟩ := forward_collision_weight_allocation hs₁.le hγ.le hγ₁ hm₁ hms hk j hj
  change max (m - γ / 2) 0 + γ + 2 * s + 3 / 2 < b at hb
  have hb₀ : 0 ≤ b := by
    have h := le_max_right (m - γ / 2) (0 : ℝ)
    linarith
  exact ⟨hd, exists_forwardVelocityCollision hK hfwd hs hs₁ hγ hm hkin hp hb hb₀⟩

end KineticTheory.Boltzmann.AMSY

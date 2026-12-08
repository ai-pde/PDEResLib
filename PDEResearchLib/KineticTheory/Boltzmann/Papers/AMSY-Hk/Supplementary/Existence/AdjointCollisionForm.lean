import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.SmoothTestCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # Identifying continuous collision forms on the smooth adjoint tests -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "Jᵣ" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "N[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- Diagonal coercivity for the actual weak collision term tested with a
smooth velocity slice, with the background in the admissible closure. -/
theorem exists_adjoint_weak_collision_diagonal_le {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let d := k + γ / 2
    let M := Jᵣ s d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ δ α β A L : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < A ∧ 0 ≤ L ∧
      ∀ {M₀ M₁ : ℝ} {g : Hᵣ s d} (f : S),
        g ∈ closure (Jᵣ s d '' {g : S | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
          N[3 + γ + 2 * s,1,g] ≤ δ ∧ N[k,2,g] ≤ M₀ ∧ N[d,2,g] ≤ M₁}) →
        let F (v : V) := (velocityRepresentative
          (WeightedBesselPotentialSpace.inclusion ℂ hs₀.le ((M + g : Hᵣ s d) : H s d 2)) v).re
        let ψ := cS (weightedSchwartzCLM k (weightedSchwartzCLM k f))
        (weakCollision K F f ψ).re + α * ‖Jᵣ 0 d f‖ ^ 2 + β * ‖Jᵣ s d f‖ ^ 2 ≤
          (partnerAngularMoment K γ k).toReal * L * M₁ * ‖Jᵣ 0 k f‖ * ‖Jᵣ 0 d f‖ +
            A * (1 + L * M₀) * ‖Jᵣ 0 k f‖ ^ 2 := by
  intro d M
  obtain ⟨δ, α, β, A, L, hδ, hα, hβ, hA, hL, Q, hQ, hD⟩ :=
    exists_continuous_collision_coercive hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hw
  refine ⟨δ, α, β, A, L, hδ, hα, hβ, hA, hL, ?_⟩
  intro M₀ M₁ g f hg F ψ
  let e := d + 2 * s
  let u := Jᵣ s e f
  let R : H s d 2 →L[ℝ] ℂ := ((Q.flip u).flip (Jᵣ s d f))
  have hd : 9 / 2 < d := by
    dsimp [d]
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hR (g : S) : R (Jᵣ s d g) = weakCollision K g f ψ := hQ g f f
  have hpair := continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hs₀.le hd f ψ R hR (M + g)
  change R (M + g) = weakCollision K F f ψ at hpair
  rw [← hpair]
  have hY {t v : ℝ} (ht : t ≤ s) (hv : v ≤ e) :
      spatialCollisionWeakInclusion ht hv (u : H s e 2) = (Jᵣ t v f : Hᵣ t v) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [toDistribution_spatialCollisionWeakInclusion]
    change ((WeightedBesselPotentialSpace.ofSchwartz (cS f)) : H s e 2).toDistribution =
      ((WeightedBesselPotentialSpace.ofSchwartz (cS f)) : H t v 2).toDistribution
    rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  have hU := hD u hg
  simp only [hY] at hU
  exact hU

/-- Complex Schwartz functions on `V`. -/
local notation "Sℂ" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- The second-derivative adjoint pairing splits into the diagonal collision
pairing and the three derivatives of the frozen background in (6.9). -/
theorem finite_adjoint_collision_split {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (A B D : Finset Λ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (F G P : Λ → Sℂ) :
    let a : SpatialDerivative := some (.inr ij)
    (∑ n ∈ A, ∑ m ∈ B with n + m ∈ D,
      (‖a.symbol (n + m)‖ ^ 2 : ℝ) * weightedCollisionFourierTest K w (F n) (G m) (P (n + m))) =
      (∑ n ∈ A, ∑ m ∈ B with n + m ∈ D,
        weightedCollisionFourierTest K w (F n) (a.symbol m • G m)
          (a.symbol (n + m) • P (n + m))) +
        finiteWeightedSpatialCommutator K w ij A B D F G P := by
  classical
  intro a
  rw [finiteWeightedSpatialCommutator_eq_symbol hK hfwd hs₀ hs hγ hw hkin]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have h := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
    1 (a.symbol m) (a.symbol (n + m)) (F n) (G m) (P (n + m))
  simp only [one_smul, one_mul] at h
  rw [h, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- The integrated second-derivative pairing is the diagonal form
plus the commutator used in the adjoint estimate. -/
theorem integral_finite_adjoint_collision_split {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (A B D : Finset Λ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (F G P : Λ → Sℂ) :
    let a : SpatialDerivative := some (.inr ij)
    let J (n : Λ) := ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n
    (∫ x : Position, weightedCollisionFourierTest K w (finiteSchwartzField A F x)
      (finiteSchwartzField B G x) (finiteSchwartzField D J x)) =
      (∫ x : Position, weightedCollisionFourierTest K w (finiteSchwartzField A F x)
        (finiteSchwartzField B (fun n => a.symbol n • G n) x)
        (finiteSchwartzField D (fun n => a.symbol n • P n) x)) +
      finiteWeightedSpatialCommutator K w ij A B D F G P := by
  classical
  intro a J
  rw [integral_weightedCollisionFourierTest_finiteSchwartzField hK hfwd hs₀ hs hγ hw hkin,
    integral_weightedCollisionFourierTest_finiteSchwartzField hK hfwd hs₀ hs hγ hw hkin,
    ← finite_adjoint_collision_split hK hfwd hs₀ hs hγ hw hkin]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have h : weightedCollisionFourierTest K w (F n) (G m) (J (n + m)) =
      (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
        weightedCollisionFourierTest K w (F n) (G m) (P (n + m)) := by
    dsimp only [J]
    have hS := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
      1 1 (↑(‖a.symbol (n + m)‖ ^ 2) : ℂ) (F n) (G m) (P (n + m))
    simpa only [one_smul, one_mul, Complex.conj_ofReal] using hS
  exact h

/-- The estimate (6.9) on the finite smooth test core of the adjoint.
The same coefficient bounds all the spatial Leibniz terms together. -/
theorem exists_sum_finite_adjoint_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g h : WeightedJet 0 m₀ k)
      (G U : WeightedJet s m₀ (k + γ / 2)), g.SameTopCoeffs G → h.SameTopCoeffs U →
      ∀ (B D : Finset Λ) (F P : Λ → Sℂ), (∀ n ∉ B, F n = 0) → (∀ n ∉ D, P n = 0) →
        HasSchwartzTopCoeffs G F → HasSchwartzTopCoeffs U P →
      ∀ ε > 0, ‖∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        finiteWeightedSpatialCommutator K (k - 2 * (m₀ : ℝ)) ij B D D F P P‖ ≤
          (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
  obtain ⟨Q, hQ, A, hA, hbound⟩ :=
    exists_sum_adjoint_commutator_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨A, hA, fun g h G U hg hh B D F P hF hP hG hU ε hε => ?_⟩
  have he (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) :=
    tsum_spatialCollisionCommutator_eq_finite hm₀ hs₀ Q hQ ij B D D hF hP hP hG hU hU
  have hb := (hbound g h G U hg hh).2 ε hε
  simp only [he] at hb
  exact hb

end KineticTheory.Boltzmann.AMSY

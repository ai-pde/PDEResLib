import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.SpatialAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalWeightedEnergy

/-! # The energy test of the projected polynomial equation -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The diagonal of the projected polynomial operator, before discarding
transport and viscosity or applying cutoff absorption. -/
theorem projectedPolynomialRHS_apply_diagonal {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k κ lam M : ℝ} (A : Finset Modes)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (Q : ProjectedVelocityCollision K m₀ k)
    (cut : Trial[m₀, k, A] →L[ℝ] StrongDual ℝ Trial[m₀, k, A])
    (g : WeightedJet 0 m₀ k) (u : Trial[m₀, k, A])
    (source : StrongDual ℝ Trial[m₀, k, A]) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let f := u.val.val
    projectedPolynomialRHS A hr κ lam M Q cut g u source u =
      projectedTransport (m₀ := m₀) (k := k) A hr f f +
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f +
      projectedSource A Q g f - (2 * κ) *
        projectedViscosity (m₀ := m₀) (k := k) A lam f f +
      projectedSource A Q (I f - g) f - M * cut u u + source u := by
  intro I f
  rfl

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cutoff pairing in the trial energy is the same summed pairing as
in the velocity cutoff absorption estimate. -/
theorem projectedVelocityDamping_diagonal {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset Modes) (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : Trial[m₀, k, A]) :
    let z := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity)) u.val.val
    let Z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk z)
    projectedVelocityDamping A R hk u u =
      (⟪z.component none, Z.component none⟫_ℂ +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪z.component (some (.inr ij)), Z.component (some (.inr ij))⟫_ℂ).re := by
  intro z Z
  change ⟪weightedEnergyToRange 0 m₀ k Z, weightedEnergyToRange 0 m₀ k z⟫_ℝ = _
  rw [real_inner_comm, inner_weightedEnergyToRange]

/-- The scalar forward energy inequality bounding the rate-weighted energy, right-hand side, and
dissipation by growth times energy plus forcing. -/
irreducible_def polynomialForwardComparison
    (rate energy rhs dissipation growth forcing : ℝ) : Prop :=
  rate * energy + rhs + dissipation ≤ growth * energy + forcing

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The pointwise inequality used in (E1), kept opaque while applying the
background and trial hypotheses of the projected estimate. -/
def projectedPolynomialDiagonalAt {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {s γ k : ℝ} (A : Finset Modes)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hk₀ : 0 ≤ k - 2 * (m₀ : ℝ))
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (R : ℕ) (M κ lam rate α β C : ℝ) (Q : ProjectedVelocityCollision K m₀ k)
    (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (u : Trial[m₀, k, A]) (source : StrongDual ℝ Trial[m₀, k, A]) : Prop :=
  let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
  let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
    (l := k + 3 * m₀) hs (add_le_add (le_refl k) hm)
  let f := u.val.val
  let u₀ := projectedPolynomialInput m₀ k A u
  let W := projectedPolynomialRHS A hr κ lam M Q (projectedVelocityDamping A R hk₀)
    g u source
  polynomialForwardComparison rate u₀.energy (W u) (α / 8 * (E (J f)).energy + β * (J f).energy)
    (2 * C * ‖G.val‖ ^ 2) (source u)

set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The uniform diagonal inequality of (E1) on the finite modes. The
velocity cutoff is chosen before viscosity and before the decay rate. -/
def ProjectedPolynomialForwardBound
    (K : CollisionKernel 3) (s γ k α β δ C : ℝ) (m₀ : ℝ≥0)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hk₀ : 0 ≤ k - 2 * (m₀ : ℝ))
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) : Prop :=
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∀ (A : Finset Modes), (∀ n ∈ A, -n ∈ A) → 0 ∈ A →
      ∀ (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (κ lam rate : ℝ), 0 ≤ κ → rate ≤ 1 →
      ∀ (Q : ProjectedVelocityCollision K m₀ k)
        (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
        (u : Trial[m₀, k, A]),
        g.SameTopCoeffs G → g.IsReal → G.IsReal → g.HasNonnegativeDensity → ‖g.val‖ ≤ δ →
        let f := u.val.val
        0 ≤ projectedViscosity (m₀ := m₀) (k := k) A lam f f →
        projectedPolynomialDiagonalAt A hm hk₀ hs₀ hs hr R M κ lam rate α β C Q g G u 0

/-- `polynomialForwardComparison rate energy (rhs + F) d b F` if and only if
`polynomialForwardComparison rate energy rhs d b 0`. -/
private theorem polynomialForwardComparison_add_source (rate energy rhs d b F : ℝ) :
    polynomialForwardComparison rate energy (rhs + F) d b F ↔
      polynomialForwardComparison rate energy rhs d b 0 := by
  simp only [polynomialForwardComparison_def, add_zero]
  constructor <;> intro h <;> linarith only [h]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The external source only adds the same linear value to the two sides
of the diagonal inequality. The uniform estimate can therefore use zero source. -/
theorem projectedPolynomialDiagonalAt_add_source {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {s γ k : ℝ} (A : Finset Modes)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hk₀ : 0 ≤ k - 2 * (m₀ : ℝ))
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (R : ℕ) (M κ lam rate α β C : ℝ) (Q : ProjectedVelocityCollision K m₀ k)
    (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (u : Trial[m₀, k, A]) (source : StrongDual ℝ Trial[m₀, k, A]) :
    projectedPolynomialDiagonalAt A hm hk₀ hs₀ hs hr R M κ lam rate α β C Q g G u source ↔
      projectedPolynomialDiagonalAt A hm hk₀ hs₀ hs hr R M κ lam rate α β C Q g G u 0 := by
  let cut := projectedVelocityDamping A R hk₀
  let A₀ := projectedPolynomialRHS A hr κ lam M Q cut g u 0
  have h₀ := projectedPolynomialRHS_apply_expansion (κ := κ) (lam := lam) (M := M)
    A hr Q cut g u u 0
  have h₁ := projectedPolynomialRHS_apply_expansion (κ := κ) (lam := lam) (M := M)
    A hr Q cut g u u source
  dsimp only at h₀ h₁
  simp only [ContinuousLinearMap.zero_apply, add_zero] at h₀
  have he : projectedPolynomialRHS A hr κ lam M Q cut g u source u = A₀ u + source u :=
    h₁.trans (congrArg (· + source u) h₀.symm)
  let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
  let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
    (l := k + 3 * m₀) hs (add_le_add (le_refl k) hm)
  let D := α / 8 * (E (J u.val.val)).energy + β * (J u.val.val).energy
  let B := 2 * C * ‖G.val‖ ^ 2
  let e := (projectedPolynomialInput m₀ k A u).energy
  let U := projectedPolynomialRHS A hr κ lam M Q cut g u source u
  let T (x : ℝ) := polynomialForwardComparison rate e x D B (source u)
  have hEq : T U = T (A₀ u + source u) := congrArg T he
  change T U ↔ polynomialForwardComparison rate e (A₀ u) D B 0
  exact (Iff.of_eq hEq).trans (polynomialForwardComparison_add_source rate e _ D B _)

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Use a uniform projected diagonal estimate under the Gelfand energy
identity. This step keeps the cutoff and viscosity out of the time bound. -/
theorem projected_polynomial_energy_of_diagonal {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T rate E₀ N : ℝ} (hT : 0 < T)
    {u : ℝ → V} {W : ℝ → StrongDual ℝ V} (hu : G.MemW 0 T 2 2 u W)
    (hInit : ‖G.continuousRep 0 T u 0‖ ^ 2 ≤ E₀)
    {D F b : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T)
    (hF : IntervalIntegrable F volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hD₀ : ∀ t ∈ Set.Icc 0 T, 0 ≤ D t) (hF₀ : ∀ t ∈ Set.Icc 0 T, 0 ≤ F t)
    (hb₀ : ∀ t ∈ Set.Icc 0 T, 0 ≤ b t) (hbN : (∫ t in 0..T, 2 * b t) ≤ N)
    (hDiag : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      rate * ‖G.ι (u t)‖ ^ 2 + W t (u t) + D t ≤ b t * ‖G.ι (u t)‖ ^ 2 + F t) :
    let w (t : ℝ) := Real.exp (2 * rate * t)
    ∀ t ∈ Set.Icc 0 T, w t * ‖G.continuousRep 0 T u t‖ ^ 2 +
        (∫ r in 0..t, (2 * w r) * D r) ≤
      Real.exp N * (E₀ + ∫ r in 0..T, (2 * w r) * F r) := by
  intro w t ht
  have he := weighted_forward_energy_bound_of_background G hT hu hD hF hb
    hD₀ hF₀ hb₀ hDiag t ht
  have hI : 0 ≤ ∫ r in 0..T, (2 * w r) * F r :=
    intervalIntegral.integral_nonneg hT.le
      (fun r hr => mul_nonneg (by dsimp [w]; positivity) (hF₀ r hr))
  refine he.trans ?_
  have hExp := Real.exp_le_exp.mpr hbN
  change Real.exp (∫ r in 0..T, 2 * b r) * (w 0 * ‖G.continuousRep 0 T u 0‖ ^ 2 +
      ∫ r in 0..T, (2 * w r) * F r) ≤ _
  rw [show w 0 = 1 by simp [w], one_mul]
  exact mul_le_mul hExp (add_le_add hInit le_rfl)
    (add_nonneg (sq_nonneg _) hI) (Real.exp_nonneg _)

end KineticTheory.Boltzmann.AMSY

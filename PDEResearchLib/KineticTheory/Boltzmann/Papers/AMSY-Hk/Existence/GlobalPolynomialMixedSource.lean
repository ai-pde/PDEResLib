import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationPhaseCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LowerWeightCollisionForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionJetExtension

/-! # The mixed collision term in the lower-weight iteration -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

/-- Four absolutely summable mode contributions have an absolutely summable sum, bounded by the
sum of their constants times the common bound. -/
private theorem sum_four_mixed_terms {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {ι : Type*} {f g h j : ι → X} {A B C D R : ℝ}
    (hf : Summable (fun p : ι => ‖f p‖)) (hg : Summable (fun p : ι => ‖g p‖))
    (hh : Summable (fun p : ι => ‖h p‖)) (hj : Summable (fun p : ι => ‖j p‖))
    (hA : ‖∑' p : ι, f p‖ ≤ A * R) (hB : ‖∑' p : ι, g p‖ ≤ B * R)
    (hC : ‖∑' p : ι, h p‖ ≤ C * R) (hD : ‖∑' p : ι, j p‖ ≤ D * R) :
    Summable (fun p : ι => ‖f p + g p + h p + j p‖) ∧
      ‖tsum (fun p : ι => f p + g p + h p + j p)‖ ≤ (A + B + C + D) * R := by
  have hs := ((hf.add hg).add hh).add hj
  refine ⟨hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p : ι => ?_), ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  · have hsum := ((hf.of_norm.hasSum.add hg.of_norm.hasSum).add hh.of_norm.hasSum).add
      hj.of_norm.hasSum
    rw [hsum.tsum_eq]
    calc
      _ ≤ (((A * R + B * R) + C * R) + D * R) :=
        (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <|
          add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC) hD
      _ = _ := by ring

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The four spatial Leibniz terms for the mixed collision in (E1).
The second summand in the bound uses only the lower norm of the Gaussian
input. The high velocity weight in the first summand stays on that input. -/
theorem exists_polynomialSource_second_fourier_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∀ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ∃ C ≥ (0 : ℝ), ∀ (f g : WeightedJet 0 m₀ k)
          (F : WeightedJet s m₀ (k + γ / 2))
          (G : WeightedJet s m₀ (k + γ / 2 + 2 * s))
          (h : WeightedJet s m₀ (k + γ / 2)),
          f.SameTopCoeffs F → g.SameTopCoeffs G →
          let a : SpatialDerivative := some (.inr ij)
          let i : SpatialDerivative := some (.inl ij.val.1)
          let j : SpatialDerivative := some (.inl ij.val.2)
          let L b c := secondIterationCollisionTerm Q b c a F G h
          let P p := L a none p + L i j p + L j i p + L none a p
          Summable (fun p => ‖P p‖) ∧ ‖∑' p, P p‖ ≤ C * ((‖f‖ * ‖G‖ + ‖F‖ * ‖g‖) * ‖h‖) := by
  intro w d e
  obtain ⟨Q, hCore, hBound⟩ :=
    exists_secondIterationCollisionTerm_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨Q, hCore, fun ij => ?_⟩
  let a : SpatialDerivative := some (.inr ij)
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  obtain ⟨A, hA, h₁⟩ := hBound a none a rfl rfl
  obtain ⟨B, hB, h₂⟩ := hBound i j a rfl rfl
  obtain ⟨C, hC, h₃⟩ := hBound j i a rfl rfl
  obtain ⟨D, hD, h₄⟩ := hBound none a a rfl rfl
  refine ⟨A + B + C + D, by positivity, ?_⟩
  intro f g F G h hf hg a₀ i₀ j₀ L P
  obtain ⟨hs₁, hb₁⟩ := h₁ f g F G h hf hg
  obtain ⟨hs₂, hb₂⟩ := h₂ f g F G h hf hg
  obtain ⟨hs₃, hb₃⟩ := h₃ f g F G h hf hg
  obtain ⟨hs₄, hb₄⟩ := h₄ f g F G h hf hg
  have assoc_bound (x y r t : ℝ) (hxy : x ≤ y * r * t) : x ≤ y * (r * t) :=
    hxy.trans_eq (mul_assoc _ _ _)
  exact sum_four_mixed_terms hs₁ hs₂ hs₃ hs₄ (assoc_bound _ _ _ _ hb₁)
    (assoc_bound _ _ _ _ hb₂) (assoc_bound _ _ _ _ hb₃) (assoc_bound _ _ _ _ hb₄)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- At interpolation parameter zero the differentiated collision coefficient represents the
Schwartz amplitude multiplied by its Fourier differentiation symbol. -/
private theorem interpolated_collision_coeff_distribution {s k : ℝ} {m₀ : ℝ≥0}
    {z : WeightedJet s m₀ k} {Z : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (hz : HasSchwartzTopCoeffs z Z) (a : SpatialDerivative) (n : Fin 3 → ℤ) :
    (z.interpolatedDerivativeCoeff (θ := 0) (by norm_num) a n).toDistribution =
      (a.symbol n • Z n : 𝓢(V, ℂ)) := by
  simp only [WeightedJet.interpolatedDerivativeCoeff,
    WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight, hz n, map_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed Fourier bound uses the physical weighted collision on every
Schwartz velocity mode, with the derivatives assigned by their Fourier symbols. -/
theorem polynomialSource_mode_eq_schwartz {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ : ℝ≥0}
    (Q : let w := k - 2 * (m₀ : ℝ)
      H s (w + γ / 2) 2 →L[ℝ] H s (w + γ / 2 + 2 * s) 2 →L[ℝ] H s (w + γ / 2) 2 →L[ℝ] ℂ)
    (hQ : ∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K (k - 2 * (m₀ : ℝ)) f g h)
    (a b c : SpatialDerivative) (F : WeightedJet s m₀ (k + γ / 2))
    (G : WeightedJet s m₀ (k + γ / 2 + 2 * s)) (h : WeightedJet s m₀ (k + γ / 2))
    {f g j : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (hf : HasSchwartzTopCoeffs F f) (hg : HasSchwartzTopCoeffs G g)
    (hh : HasSchwartzTopCoeffs h j) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    secondIterationCollisionTerm Q a b c F G h p =
      weightedCollisionFourierTest K (k - 2 * (m₀ : ℝ)) (a.symbol p.1 • f p.1)
        (b.symbol p.2 • g p.2) (c.symbol (p.1 + p.2) • j (p.1 + p.2)) := by
  unfold secondIterationCollisionTerm
  dsimp only
  rw [← hQ]
  congr 3
  all_goals
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change (spatialCollisionWeakInclusion le_rfl _ _).toDistribution = _
    rw [toDistribution_spatialCollisionWeakInclusion,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    first
    | exact interpolated_collision_coeff_distribution hf _ _
    | exact interpolated_collision_coeff_distribution hg _ _
    | exact interpolated_collision_coeff_distribution hh _ _

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Decompose the physical pairing of two perturbations into the zeroth
and second spatial derivative tests in the polynomial energy. -/
theorem sum_polynomialMixedTest_eq_components {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (A : Finset (Fin 3 → ℤ))
    (f g : WeightedJet 0 m₀ k) (ψ : (Fin 3 → ℤ) → 𝓢(V, ℂ)) :
    let L (a : SpatialDerivative) :=
      ∑ n ∈ A, (collisionMoment K n (adjointComponentTest m₀ k a n (ψ n))
        f.perturbation g.perturbation).re
    (∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      f.perturbation g.perturbation).re) =
      L none + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, L (some (.inr ij)) := by
  intro L
  have h := sum_collisionMoment_weightedAdjointModeTest (m₀ := m₀) (k := k)
    hK hk hs hγ hγ₁ hkin hw (f.component none) (g.component none) A ψ
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_sum] at he
  exact he

set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed source in (E1), evaluated on the physical projected energy
test of §3 of the splitting note. The two norms of each input appear in
the same combinations as in the phase and Fourier bounds. The Gaussian
input also supplies the spatial regularity at the zeroth-component
velocity weight, using the extra polynomial weight from its embedding. -/
def PolynomialMixedTrialBound (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ),
    ∀ (A : Finset (Fin 3 → ℤ)) (f : WeightedJet 0 m₀ k)
      (g : WeightedJet 0 m₀ (k + 2 * m₀))
      (F : WeightedJet s m₀ (k + γ / 2))
      (G : WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀))
      (h : WeightedJet s m₀ (k + γ / 2)) (ψ : (Fin 3 → ℤ) → 𝓢(V, ℂ)),
      f.IsReal → g.IsReal → h.IsReal → f.SameTopCoeffs F → g.SameTopCoeffs G →
      HasSchwartzTopCoeffs h ψ → (∀ n ∉ A, ψ n = 0) →
      |∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        f.perturbation g.perturbation).re| ≤ C * (‖f‖ * ‖G‖ + ‖F‖ * ‖g‖) * ‖h‖

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Apply the mixed trial estimate with the Gaussian comparison from the
splitting. The small factor on the partner dissipation comes from `f₁`. -/
theorem PolynomialMixedTrialBound.forward_absorption
    {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0} {k B ρ : ℝ}
    (hTrial : PolynomialMixedTrialBound K s γ m₀ k) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ C ≥ (0 : ℝ),
      ∀ (A : Finset (Fin 3 → ℤ)) (f p : WeightedJet 0 m₀ k)
        (g : WeightedJet 0 m₀ (k + 2 * m₀))
        (F : WeightedJet s m₀ (k + γ / 2))
        (G : WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀))
        (h : WeightedJet s m₀ (k + γ / 2)) (ψ : (Fin 3 → ℤ) → 𝓢(V, ℂ)),
        f.IsReal → g.IsReal → h.IsReal → f.SameTopCoeffs F → g.SameTopCoeffs G →
        HasSchwartzTopCoeffs h ψ → (∀ n ∉ A, ψ n = 0) →
        ‖f‖ ≤ ρ → ‖p‖ ≤ ρ → ‖g‖ ≤ B * ‖p‖ →
        |∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          f.perturbation g.perturbation).re| ≤ C * ρ * (‖h‖ ^ 2 + (‖F‖ ^ 2 + ‖G‖ ^ 2) / 2) := by
  obtain ⟨C, hC, hc⟩ := hTrial
  refine ⟨C * max 1 B, by positivity, ?_⟩
  intro A f p g F G h ψ hf hg hr hF hG hcoeff hψ hsmall hp hcompare
  have hsource := hc A f g F G h ψ hf hg hr hF hG hcoeff hψ
  refine splitting_mixed_source_le_of_gaussian_comparison hρ (sq_nonneg ‖h‖)
    (sq_nonneg ‖F‖) (sq_nonneg ‖G‖) hC hB hp hsmall hcompare ?_
  rw [Real.sqrt_sq (norm_nonneg F), Real.sqrt_sq (norm_nonneg G), Real.sqrt_sq (norm_nonneg h),
    mul_comm ‖g‖]
  exact hsource

end KineticTheory.Boltzmann.AMSY

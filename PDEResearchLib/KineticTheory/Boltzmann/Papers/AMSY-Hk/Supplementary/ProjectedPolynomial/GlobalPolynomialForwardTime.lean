import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialForward

/-! # The uniform weighted forward estimate on a fixed projection -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal estimate on projected polynomial trial vectors descends to their energy-space
representatives. -/
private theorem projected_polynomial_diagonal_to_pivot {K : CollisionKernel 3}
    {s γ k α β C : ℝ} {m₀ : ℝ≥0} {hm : γ / 2 ≤ 3 * (m₀ : ℝ)}
    {hk₀ : 0 ≤ k - 2 * (m₀ : ℝ)} {hs₀ : 0 ≤ s} {hs : s ≤ 1}
    (A : Finset Modes) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (R : ℕ) (M κ lam rate : ℝ) (Q : ProjectedVelocityCollision K m₀ k)
    (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (u : Trial[m₀, k, A]) (source : StrongDual ℝ Trial[m₀, k, A]) (F : ℝ)
    (hDiag : projectedPolynomialDiagonalAt A hm hk₀ hs₀ hs hr R M κ lam rate
      α β C Q g G u 0) (hF : source u ≤ F) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs (add_le_add (le_refl k) hm)
    let P := projectedEnergyInjection m₀ k A
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
    let V := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
    let W := projectedPolynomialRHS A hr κ lam M Q (projectedVelocityDamping A R hk₀)
      g u source
    rate * ‖V.ι u‖ ^ 2 + W u + (α / 8 * (E (J u.val.val)).energy + β * (J u.val.val).energy) ≤
      2 * C * ‖G.val‖ ^ 2 * ‖V.ι u‖ ^ 2 + F := by
  intro E J P V W
  have h := (projectedPolynomialDiagonalAt_add_source A hm hk₀ hs₀ hs hr R
    M κ lam rate α β C Q g G u source).2 hDiag
  change polynomialForwardComparison rate (projectedPolynomialInput m₀ k A u).energy
    (W u) (α / 8 * (E (J u.val.val)).energy + β * (J u.val.val).energy)
    (2 * C * ‖G.val‖ ^ 2) (source u) at h
  rw [polynomialForwardComparison_def] at h
  have hi : ‖V.ι u‖ ^ 2 = (projectedPolynomialInput m₀ k A u).energy :=
    norm_sq_weightedEnergyToRange _
  rw [hi]
  exact h.trans (add_le_add_right hF _)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The almost-everywhere diagonal estimate on projected polynomial trial vectors descends to the
pivot space. -/
private theorem ae_projected_polynomial_diagonal_to_pivot {K : CollisionKernel 3}
    {s γ k α β C δ : ℝ} {m₀ : ℝ≥0} {hm : γ / 2 ≤ 3 * (m₀ : ℝ)}
    {hk₀ : 0 ≤ k - 2 * (m₀ : ℝ)} {hs₀ : 0 ≤ s} {hs : s ≤ 1} {ν : Measure ℝ}
    (A : Finset Modes) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (R : ℕ) (M κ lam rate : ℝ) (Q : ProjectedVelocityCollision K m₀ k)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (u : ℝ → Trial[m₀, k, A]) (source : ℝ → StrongDual ℝ Trial[m₀, k, A]) (F : ℝ → ℝ)
    (hDiag : ∀ (a : WeightedJet 0 m₀ k) (b : WeightedJet s m₀ (k + γ / 2))
      (v : Trial[m₀, k, A]), a.SameTopCoeffs b → a.IsReal → b.IsReal →
      a.HasNonnegativeDensity → ‖a.val‖ ≤ δ →
      let f := v.val.val
      0 ≤ projectedViscosity (m₀ := m₀) (k := k) A lam f f →
        projectedPolynomialDiagonalAt A hm hk₀ hs₀ hs hr R M κ lam rate α β C Q a b v 0)
    (hg : ∀ᵐ t ∂ν, (g t).SameTopCoeffs (G t) ∧ (g t).IsReal ∧ (G t).IsReal ∧
      (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ ∧
      0 ≤ projectedViscosity (m₀ := m₀) (k := k) A lam (u t).val.val (u t).val.val)
    (hS : ∀ᵐ t ∂ν, source t (u t) ≤ F t) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs (add_le_add (le_refl k) hm)
    let P := projectedEnergyInjection m₀ k A
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
    let V := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
    let W (t : ℝ) := projectedPolynomialRHS A hr κ lam M Q
      (projectedVelocityDamping A R hk₀) (g t) (u t) (source t)
    let d (t : ℝ) := α / 8 * (E (J (u t).val.val)).energy + β * (J (u t).val.val).energy
    let b (t : ℝ) := 2 * C * ‖(G t).val‖ ^ 2
    ∀ᵐ t ∂ν, rate * ‖V.ι (u t)‖ ^ 2 + W t (u t) + d t ≤ b t * ‖V.ι (u t)‖ ^ 2 + F t := by
  intro E J P V W d b
  filter_upwards [hg, hS] with t ht htF
  obtain ⟨hSame, hReal, hReal', hDensity, hBound, hVisc⟩ := ht
  have h₀ := hDiag (g t) (G t) (u t) hSame hReal hReal' hDensity hBound hVisc
  have h := projected_polynomial_diagonal_to_pivot (hm := hm) (hk₀ := hk₀)
    (hs₀ := hs₀) (hs := hs) (α := α) (β := β) (C := C) A hr R M κ lam rate Q
    (g t) (G t) (u t) (source t) (F t) h₀ htF
  exact h

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Integrate the projected diagonal inequality with the exponential
weight. The bound for the forcing is an input to this forward estimate. -/
theorem ProjectedPolynomialForwardBound.time_estimate
    {K : CollisionKernel 3} {s γ k α β δ C : ℝ} {m₀ : ℝ≥0}
    {hm : γ / 2 ≤ 3 * (m₀ : ℝ)} {hk₀ : 0 ≤ k - 2 * (m₀ : ℝ)}
    {hs₀ : 0 ≤ s} {hs : s ≤ 1}
    (hBound : ProjectedPolynomialForwardBound K s γ k α β δ C m₀ hm hk₀ hs₀ hs)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs (add_le_add (le_refl k) hm)
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∀ (A : Finset Modes), (∀ n ∈ A, -n ∈ A) → 0 ∈ A →
      ∀ (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (κ lam rate T : ℝ), 0 ≤ κ → rate ≤ 1 → 0 < T →
      ∀ (Q : ProjectedVelocityCollision K m₀ k)
        (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
        (u : ℝ → Trial[m₀, k, A]) (source : ℝ → StrongDual ℝ Trial[m₀, k, A]),
        let ν := volume.restrict (Ioo 0 T)
        let P := projectedEnergyInjection m₀ k A
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
        let V := projectedEnergyGelfand P (projectedEnergyInjection_injective m₀ k A)
        let W (t : ℝ) := projectedPolynomialRHS A hr κ lam M Q
          (projectedVelocityDamping A R hk₀) (g t) (u t) (source t)
        V.MemW 0 T 2 2 u W → MemLp G 2 ν →
        (∀ᵐ t ∂ν, (g t).SameTopCoeffs (G t) ∧ (g t).IsReal ∧ (G t).IsReal ∧
          (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ ∧
          0 ≤ projectedViscosity (m₀ := m₀) (k := k) A lam (u t).val.val (u t).val.val) →
        ∀ (F : ℝ → ℝ), IntervalIntegrable F volume 0 T → (∀ t ∈ Icc 0 T, 0 ≤ F t) →
          (∀ᵐ t ∂ν, source t (u t) ≤ F t) →
          let d (t : ℝ) := α / 8 * (E (J (u t).val.val)).energy + β * (J (u t).val.val).energy
          let w (t : ℝ) := Real.exp (2 * rate * t)
          ∀ t ∈ Icc 0 T, w t * ‖V.continuousRep 0 T u t‖ ^ 2 +
              (∫ r in 0..t, (2 * w r) * d r) ≤
            Real.exp (∫ r in 0..T, 4 * C * ‖(G r).val‖ ^ 2) *
              (‖V.continuousRep 0 T u 0‖ ^ 2 + ∫ r in 0..T, (2 * w r) * F r) := by
  trace "time estimate stage 1"
  intro E J
  trace "time estimate stage 2"
  obtain ⟨R, M, hM, hDiag⟩ := hBound
  trace "time estimate stage 3"
  refine ⟨R, M, hM, ?_⟩
  trace "time estimate stage 4"
  intro A hA hA₀ hr κ lam rate T hκ hrate hT Q g G u source ν P V W hu hG hg F hF hF₀ hS d w
  letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
  let b (t : ℝ) := 2 * C * ‖(G t).val‖ ^ 2
  trace "time estimate stage 6"
  have hJ : MemLp (fun t => J (u t).val.val) 2 ν :=
    (J.comp_memLp' ((projectedViscousVal m₀ k A).comp_memLp' hu.memLp))
  trace "time estimate stage 7"
  have hd : Integrable d ν :=
    ((WeightedJet.integrable_energy (E.comp_memLp' hJ)).const_mul (α / 8)).add
      ((WeightedJet.integrable_energy hJ).const_mul β)
  trace "time estimate stage 8"
  have hb : Integrable b ν := by
    have hi := hG.integrable_norm_rpow (by norm_num) (by norm_num)
    change Integrable (fun t => 2 * C * ‖G t‖ ^ 2) ν
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hi.const_mul (2 * C)
  trace "time estimate stage 9"
  have hOnModes := hDiag A hA hA₀ hr κ lam rate hκ hrate Q
  trace "time estimate stage 10"
  have hDiag' :=
    @ae_projected_polynomial_diagonal_to_pivot K s γ k α β C δ m₀ hm hk₀ hs₀ hs ν
      A hr R M κ lam rate Q g G u source F hOnModes hg hS
  trace "time estimate stage 11"
  have hd₀ (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ d t :=
    add_nonneg (mul_nonneg (by positivity) (adjoint_energy_nonneg _))
      (mul_nonneg hβ (adjoint_energy_nonneg _))
  have hb₀ (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ b t := by unfold b; positivity
  have hdi : IntervalIntegrable d volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hd
  trace "time estimate stage 12"
  have hbi : IntervalIntegrable b volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hb
  trace "time estimate stage 13"
  have h := @weighted_forward_energy_bound_of_background
    Trial[m₀, k, A] (projectedEnergyRange P) _ _ _ _ _ _
    V T rate hT u W hu d F b hdi hF hbi hd₀ hF₀ hb₀ hDiag'
  trace "time estimate stage 14"
  intro t ht
  have he : (∫ r in 0..T, 2 * b r) = ∫ r in 0..T, 4 * C * ‖(G r).val‖ ^ 2 :=
    intervalIntegral.integral_congr (fun r _ => by dsimp [b]; ring)
  trace "time estimate stage 15"
  simpa only [he, mul_zero, Real.exp_zero, one_mul] using h t ht

end KineticTheory.Boltzmann.AMSY

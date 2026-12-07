import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTimeTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointHilbertEstimate

/-! # The differential energy bound on the smooth time test space -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Interval SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The time-dependent Schwartz coefficient obtained by summing all test terms of frequency `j`.
-/
def adjointTimeCoeffs {ι : Type*} (A : Finset ι) (n : ι → Λ)
    (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) (j : Λ) : S :=
  ∑ i ∈ A with n i = j, (η i t : ℂ) • φ i

/-- If `j` lies outside `A.image n`, then `adjointTimeCoeffs A n η φ t j` vanishes. -/
theorem adjointTimeCoeffs_eq_zero {ι : Type*} (A : Finset ι) (n : ι → Λ)
    (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) (j : Λ) (hj : j ∉ A.image n) :
    adjointTimeCoeffs A n η φ t j = 0 := by
  have hfilter : A.filter (fun i => n i = j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hj (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
  rw [adjointTimeCoeffs, hfilter, Finset.sum_empty]

/-- `adjointTimeCoeffs A n η φ t` represents the top spatial Fourier coefficients of
`adjointTimeTestJet s m₀ k A n η φ t` by Schwartz functions. -/
theorem hasSchwartzTopCoeffs_adjointTimeTest {ι : Type*}
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset ι) (n : ι → Λ)
    (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) :
    HasSchwartzTopCoeffs (adjointTimeTestJet s m₀ k A n η φ t) (adjointTimeCoeffs A n η φ t) := by
  intro j
  rw [phaseFourierCoeff_adjointTimeTestJet, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  rfl

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- If `∀ i ∈ A, ContDiff ℝ 1 (η i)`, then the map `fun t => (adjointTimeTestJet s m₀ k A n η φ
t).energy` is continuously differentiable. -/
theorem contDiff_adjointTime_energy {ι : Type*} {s k : ℝ} {m₀ : ℝ≥0}
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S)
    (hη : ∀ i ∈ A, ContDiff ℝ 1 (η i)) :
    ContDiff ℝ 1 (fun t => (adjointTimeTestJet s m₀ k A n η φ t).energy) := by
  let u (i : ι) : WeightedJet s m₀ k := WeightedJet.singleSpatialMode (n i)
    (WeightedBesselPotentialSpace.ofSchwartz (φ i))
  have hcomp (a : SpatialDerivative) :
      ContDiff ℝ 1 (fun t => (adjointTimeTestJet s m₀ k A n η φ t).component a) := by
    simp only [adjointTimeTestJet, map_sum, map_smul]
    change ContDiff ℝ 1 (fun t => ∑ i ∈ A, η i t • (u i).component a)
    exact ContDiff.sum fun i hi => (hη i hi).smul contDiff_const
  exact ((hcomp none).norm_sq ℂ).add (ContDiff.sum fun i _ => (hcomp (some (.inr i))).norm_sq ℂ)

/-- The diagonal evaluation of the adjoint residual on a finite smooth
time test, expressed in terms of its current velocity coefficients. -/
def adjointTimeResidualEnergy (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ}
    (κ lam : ℝ) (g h : WeightedJet 0 m₀ k) (D : Finset Λ) (P P' : Λ → S) : ℝ :=
  let M (n : Λ) := weightedAdjointModeTest m₀ k n (P n)
  ∑ n ∈ D, (-(h.moment n (weightedAdjointModeTest m₀ k n (P' n))).re -
    (h.moment n (transportTest n (M n))).re -
    (collisionMoment K n (M n) g.density h.perturbation).re +
    (2 * κ) * (h.moment n (viscosityTest m₀ lam (M n))).re)

/-- Pointwise differential estimate for finite smooth real adjoint tests
with weak frozen coefficients, prior to time integration in (7.6). -/
theorem adjointTime_energy_derivative_le {K : CollisionKernel 3} {ι : Type*}
    {s γ k t κ lam δ A₀ : ℝ} {m₀ : ℝ≥0}
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hκ : 0 ≤ κ)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) (hpos : g.HasNonnegativeDensity)
    (hgn : ‖g.val‖ ≤ δ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (η' : ι → ℝ) (φ : ι → S)
    (hη : ∀ i ∈ A, HasDerivAt (η i) (η' i) t) :
    let h (τ : ℝ) := adjointTimeTestJet 0 m₀ k A n η φ τ
    let U := adjointTimeTestJet s m₀ (k + γ / 2) A n η φ t
    let u := adjointTimeTestJet 1 m₀ (k + 3 * m₀) A n η φ t
    let P := adjointTimeCoeffs A n η φ t
    let P' := adjointTimeCoeffs A n (fun i _ => η' i) φ t
    U.IsReal →
    -deriv (fun τ => (h τ).energy) t / 2 + (2 * κ) * u.energy ≤
      A₀ * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * (h t).energy +
        adjointTimeResidualEnergy K κ lam g (h t) (A.image n) P P' := by
  intro h U u P P' hU
  have hp := hasSchwartzTopCoeffs_adjointTimeTest s m₀ (k + γ / 2) A n η φ t
  have hhp := hasSchwartzTopCoeffs_adjointTimeTest 0 m₀ k A n η φ t
  have hh : (h t).SameTopCoeffs U := fun j => (hhp j).trans (hp j).symm
  let D := A.image n
  have hD := adjointTimeCoeffs_eq_zero A n η φ t
  have hD' := adjointTimeCoeffs_eq_zero A n (fun i _ => η' i) φ t
  have hb := hcoll g (h t) G U hg hh hG hU hpos hgn D P hp hD
  have hder := hasDerivAt_component_adjointTimeTestJet (s := 0) (k := k) (m₀ := m₀) A n η η' φ hη
  exact adjoint_energy_derivative_le hκ h
    (adjointTimeTestJet 0 m₀ k A n (fun i _ => η' i) φ t) u D P P'
    (phaseFourierCoeff_adjointTimeTestJet 0 m₀ k A n η φ t)
    (phaseFourierCoeff_adjointTimeTestJet 0 m₀ k A n (fun i _ => η' i) φ t)
    (phaseFourierCoeff_adjointTimeTestJet 1 m₀ (k + 3 * m₀) A n η φ t)
    hD hD' (hder none) (fun ij => hder (some (.inr ij))) hLam
    (fun j => collisionMoment K j (weightedAdjointModeTest m₀ k j (P j)) g.density
      (h t).perturbation) hb

set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `0 ≤ T`, `g` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`, and `G`
belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. Then the map `fun t => (2 * A) * (1
+ ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)` is integrable between `0` and `T` with respect to
`volume`. -/
theorem intervalIntegrable_adjoint_loss {s γ k T A : ℝ} {m₀ : ℝ≥0}
    (hT : 0 ≤ T) {g : ℝ → WeightedJet 0 m₀ k} {G : ℝ → WeightedJet s m₀ (k + γ / 2)}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun t => (2 * A) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2))
      volume 0 T := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  have hg₁ := hg.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have hG' : MemLp (fun t => 1 + ‖G t‖) 2 μ := hOne.add hG.norm
  have hG₂ := (memLp_two_iff_integrable_sq hG'.aestronglyMeasurable).mp hG'
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2
  exact (((integrable_const (1 : ℝ)).add hg₁).add hG₂).const_mul _

set_option synthInstance.maxHeartbeats 150000 in
/-- If `∀ i ∈ A, η i t = 0`, then `(adjointTimeTestJet s m₀ k A n η φ t).energy` vanishes. -/
theorem adjointTime_energy_zero_of_coefficients {ι : Type*} {s k t : ℝ} {m₀ : ℝ≥0}
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S)
    (hη : ∀ i ∈ A, η i t = 0) :
    (adjointTimeTestJet s m₀ k A n η φ t).energy = 0 := by
  have h : adjointTimeTestJet s m₀ k A n η φ t = 0 := by
    unfold adjointTimeTestJet
    exact Finset.sum_eq_zero fun i hi => by rw [hη i hi, Complex.ofReal_zero, zero_smul]
  rw [h]
  have h₀ (a : SpatialDerivative) : ‖(0 : WeightedJet s m₀ k).component a‖ ^ 2 = 0 := by
    rw [(WeightedJet.component a).map_zero, norm_zero]
    exact zero_pow (by decide)
  unfold WeightedJet.energy
  rw [h₀, Finset.sum_eq_zero (fun i _ => h₀ (some (.inr i))), zero_add]

set_option synthInstance.maxHeartbeats 150000 in
/-- `u.energy` is nonnegative. -/
theorem adjoint_energy_nonneg {s k : ℝ} {m₀ : ℝ≥0} (u : WeightedJet s m₀ k) :
    0 ≤ u.energy :=
  add_nonneg (sq_nonneg ‖u.component none‖)
    (Finset.sum_nonneg fun ij _ => sq_nonneg ‖u.component (some (.inr ij))‖)

set_option synthInstance.maxHeartbeats 150000 in
/-- The backward estimate for (S1) when the added terms contribute an
order-zero upper bound to the diagonal adjoint energy. -/
theorem adjointTime_hilbert_estimate_of_diagonal_loss {K : CollisionKernel 3} {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s γ k T κ lam δ A₀ C : ℝ} {m₀ : ℝ≥0}
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hA₀ : 0 ≤ A₀)
    (hT : 0 ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S)
    (hη : ∀ i ∈ A, ContDiff ℝ 1 (η i)) (hηT : ∀ i ∈ A, η i T = 0)
    (V R : ℝ → H) (hR : MemLp R 2 (volume.restrict (Ioo 0 T)))
    {D : ℝ} (hD₀ : 0 ≤ D) :
    let h (t : ℝ) := adjointTimeTestJet 0 m₀ k A n η φ t
    let U (t : ℝ) := adjointTimeTestJet s m₀ (k + γ / 2) A n η φ t
    let u (t : ℝ) := adjointTimeTestJet 1 m₀ (k + 3 * m₀) A n η φ t
    let a (t : ℝ) := (2 * A₀) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2) + 2 * D
    (∀ t, (U t).IsReal) →
    (∀ t ∈ Icc 0 T, ‖V t‖ ^ 2 ≤ C * (u t).energy) →
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      adjointTimeResidualEnergy K κ lam (g t) (h t) (A.image n)
        (adjointTimeCoeffs A n η φ t) (adjointTimeCoeffs A n (fun i τ => deriv (η i) τ) φ t) ≤
        ⟪R t, V t⟫_ℝ + D * (h t).energy) →
    ∀ t ∈ Icc 0 T, (h t).energy + 2 * κ * (∫ τ in t..T, (u τ).energy) ≤
      ((2 * Real.exp (∫ τ in 0..T, a τ)) ^ 2 / (8 * κ)) * C *
        (eLpNorm R 2 (volume.restrict (Ioo 0 T))).toReal ^ 2 := by
  intro h U u a hU hV hR'
  have hE := (contDiff_adjointTime_energy (s := 0) (k := k) (m₀ := m₀) A n η φ hη)
    |>.absolutelyContinuousOnInterval 0 T
  have hET : (h T).energy = 0 := adjointTime_energy_zero_of_coefficients A n η φ hηT
  have hD := (contDiff_adjointTime_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀) A n η φ hη)
    |>.continuous.continuousOn (s := Icc 0 T)
  have hE₀ (t : ℝ) : 0 ≤ (h t).energy := adjoint_energy_nonneg _
  have hu₀ (t : ℝ) : 0 ≤ (u t).energy := adjoint_energy_nonneg _
  have ha₀ (t : ℝ) : 0 ≤ a t := by unfold a; positivity
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      -deriv (fun τ => (h τ).energy) t + (4 * κ) * (u t).energy ≤
        a t * (h t).energy + 2 * ⟪R t, V t⟫_ℝ := by
    filter_upwards [hg, hR'] with t ⟨he, hre, hp, hn⟩ hRt
    have hd (i : ι) (hi : i ∈ A) : HasDerivAt (η i) (deriv (η i) t) t :=
      ((hη i hi).differentiable (by norm_num) t).hasDerivAt
    have hb := adjointTime_energy_derivative_le hcoll hκ.le hLam (g t) (G t) he hre hp hn
      A n η (fun i => deriv (η i) t) φ hd (hU t)
    change -deriv (fun τ => (h τ).energy) t / 2 + (2 * κ) * (u t).energy ≤
      A₀ * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2) * (h t).energy +
        adjointTimeResidualEnergy K κ lam (g t) (h t) (A.image n)
          (adjointTimeCoeffs A n η φ t) (adjointTimeCoeffs A n (fun i τ => deriv (η i) τ) φ t)
      at hb
    have hh := hb.trans (add_le_add (le_refl _) hRt)
    dsimp only [a]
    linarith only [hh]
  have hr : IntervalIntegrable a volume 0 T :=
    (intervalIntegrable_adjoint_loss (A := A₀) hT hgp hGp).add intervalIntegrable_const
  have h := backward_viscous_energy_le_hilbert hT (show 0 < 4 * κ by positivity) hC
    hR hE hET hr hD (fun t _ => hE₀ t) (fun t _ => ha₀ t) (fun t _ => hu₀ t) hV hdiff
  intro t ht
  simpa only [show 4 * κ / 2 = 2 * κ by ring, show 2 * (4 * κ) = 8 * κ by ring] using h t ht

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The finite smooth test satisfies the backward estimate (7.9) in the dual
of the viscous phase space, once its residual is represented in that space. -/
theorem adjointTime_hilbert_estimate {K : CollisionKernel 3} {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s γ k T κ lam δ A₀ C : ℝ} {m₀ : ℝ≥0}
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hA₀ : 0 ≤ A₀)
    (hT : 0 ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S)
    (hη : ∀ i ∈ A, ContDiff ℝ 1 (η i)) (hηT : ∀ i ∈ A, η i T = 0)
    (V R : ℝ → H) (hR : MemLp R 2 (volume.restrict (Ioo 0 T))) :
    let h (t : ℝ) := adjointTimeTestJet 0 m₀ k A n η φ t
    let U (t : ℝ) := adjointTimeTestJet s m₀ (k + γ / 2) A n η φ t
    let u (t : ℝ) := adjointTimeTestJet 1 m₀ (k + 3 * m₀) A n η φ t
    let a (t : ℝ) := (2 * A₀) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
    (∀ t, (U t).IsReal) →
    (∀ t ∈ Icc 0 T, ‖V t‖ ^ 2 ≤ C * (u t).energy) →
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      adjointTimeResidualEnergy K κ lam (g t) (h t) (A.image n)
        (adjointTimeCoeffs A n η φ t) (adjointTimeCoeffs A n (fun i τ => deriv (η i) τ) φ t) =
        ⟪R t, V t⟫_ℝ) →
    ∀ t ∈ Icc 0 T, (h t).energy + 2 * κ * (∫ τ in t..T, (u τ).energy) ≤
      ((2 * Real.exp (∫ τ in 0..T, a τ)) ^ 2 / (8 * κ)) * C *
        (eLpNorm R 2 (volume.restrict (Ioo 0 T))).toReal ^ 2 := by
  intro h U u a hU hV hR'
  have hh := adjointTime_hilbert_estimate_of_diagonal_loss hcoll hA₀ hT hκ hC hLam g G
    hgp hGp hg A n η φ hη hηT V R hR (D := 0) le_rfl hU hV (hR'.mono fun _ ht => by
      simpa only [zero_mul, add_zero] using ht.le)
  simpa only [mul_zero, add_zero] using hh

end KineticTheory.Boltzmann.AMSY

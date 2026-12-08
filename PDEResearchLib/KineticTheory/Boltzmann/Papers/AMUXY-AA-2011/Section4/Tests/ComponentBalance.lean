import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentEquation
/-! # The fixed-weight component balance on the weak solution domain -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "W" => FixedDissipation
local notation "P₀" => PlainCollisionGraph
local notation "N" => phaseCollisionNorm
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "X" => smoothCollisionCore
local notation "J" => plainFieldL2
/-- The quadratic source belongs to time (L^2) of the dual of the plain graph, using the
one-sided estimate with the energy factor in time (L^∞). -/
theorem fixedDerivativeSource_memLp {K : CollisionKernel 3} {n : ℕ} {ℓ : ℝ}
    {u : ℝ → W K n ℓ} {μ : Measure ℝ} (hu : MemLp u 2 μ) {M : ℝ}
    (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M)
    (Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P₀ K →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ u v w, ‖Q u v w‖ ≤ C * ‖u.toEnergy‖ * N v * N w) :
    MemLp (fun t => Q (u t) (u t)) 2 μ := by
  refine hu.of_le_mul (c := C * M)
    (Q.continuous₂.comp_aestronglyMeasurable (hu.1.prodMk hu.1)) ?_
  filter_upwards [hM] with t ht
  have hCM := mul_nonneg hC ((norm_nonneg _).trans ht)
  apply (Q (u t) (u t)).opNorm_le_bound (mul_nonneg hCM (norm_nonneg _))
  intro w
  exact (hQ (u t) (u t) w).trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left ht hC)
      (WithLp.norm_snd_le _ (u t).coordinates) (norm_nonneg _) hCM)
    (WithLp.norm_snd_le _ w.coordinates) (norm_nonneg _) (by positivity))
/-- The continuous sources in a component equation supply its tested energy balance on the
time-(L^2) collision graph. The scalar weak equation uses independent compact phase tests. -/
theorem fixedComponentEnergyBalance {K : CollisionKernel 3} {s γ r ℓ T : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hT : 0 < T) (hr : r ≤ ℓ)
    (a : Ix (I n n)) (u₀ : PhaseL2 3 3) {u : ℝ → W K n ℓ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (B₁ B₂ : W K n ℓ →L[ℝ] P₀ K →L[ℝ] ℝ)
    (Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P₀ K →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ u v w, ‖Q u v w‖ ≤ C * ‖u.toEnergy‖ * N v * N w) :
    let R := restrictFixedDissipation (n := n) hK hr
    let y (t : ℝ) := (R (u t)).plainComponent a
    let F (t : ℝ) := Q (u t) (u t) - B₁ (u t) - B₂ (u t) -
      fixedTransportCommutator a (R (u t))
    (∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪J K (y t), J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪J K (y t), J K (L (phaseTransportCore φ))⟫) * η t) →
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (y t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (y τ) := by
  intro R y F hEq
  have hR : MemLp (fun t => R (u t)) 2 (volume.restrict (Ioo 0 T)) := R.comp_memLp' hu
  have hy : MemLp y 2 (volume.restrict (Ioo 0 T)) :=
    (PhaseDissipationSpace.plainComponentCLM a).comp_memLp' hR
  have hF : MemLp F 2 (volume.restrict (Ioo 0 T)) :=
    (((fixedDerivativeSource_memLp hu hM Q hC hQ).sub (B₁.comp_memLp' hu)).sub
      (B₂.comp_memLp' hu)).sub ((fixedTransportCommutator a).comp_memLp' hR)
  exact hardComponentEnergy_eq hK hT u₀ hy hF hEq
end KineticTheory.Boltzmann.AMUXY.AA

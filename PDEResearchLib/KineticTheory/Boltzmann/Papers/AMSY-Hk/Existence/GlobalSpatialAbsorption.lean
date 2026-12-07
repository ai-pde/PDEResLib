import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalCutoffForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.JetEnergy

/-! # Spatial energy absorption by a velocity cutoff -/

open MeasureTheory PDEResLib
open scoped InnerProductSpace NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assume `0 < γ`, `r = w + γ / 2`, and `∀ᵐ x : Position ∂volume, (u x).toDistribution = (z
x).toDistribution`. Then `C * ‖z‖ ^ 2` is bounded above by `c * ‖u‖ ^ 2 + M * (⟪z,
(weightedVelocityCutoff R w).compLpL 2 volume z⟫_ℂ).re`. -/
private theorem phaseEnergy_le_of_distributions {γ c C w r M : ℝ} {R : ℕ}
    (hγ : 0 < γ) (he : r = w + γ / 2) (u : PhaseL2 0 r) (z : PhaseL2 0 w)
    (hz : ∀ᵐ x : Position ∂volume, (u x).toDistribution = (z x).toDistribution)
    (hB : ∀ u : PhaseL2 0 (w + γ / 2),
      let J := WeightedBesselPotentialSpace.inclusionWeight ℂ
        (show w ≤ w + γ / 2 by linarith)
      let p := J.compLpL 2 volume u
      C * ‖p‖ ^ 2 ≤ c * ‖u‖ ^ 2 +
        M * (⟪p, (weightedVelocityCutoff R w).compLpL 2 volume p⟫_ℂ).re) :
    C * ‖z‖ ^ 2 ≤ c * ‖u‖ ^ 2 +
      M * (⟪z, (weightedVelocityCutoff R w).compLpL 2 volume z⟫_ℂ).re := by
  subst r
  let hW : w ≤ w + γ / 2 := by linarith
  let J : WeightedVelocitySpace 3 (w + γ / 2) →L[ℂ] WeightedVelocitySpace 3 w :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ hW
  let p := J.compLpL 2 volume u
  have hp : p = z := by
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL u, hz] with x hu hx
    change p x = J (u x) at hu
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [hu]
    exact (WeightedBesselPotentialSpace.toDistribution_inclusionWeight hW (u x)).trans hx
  exact hp ▸ hB u

/-- If `C * e₁ ≤ c * d₁ + M * b₁` and `C * e₂ ≤ c * d₂ + M * b₂`, then `C * (e₁ + e₂)` is bounded
above by `c * (d₁ + d₂) + M * (b₁ + b₂)`. -/
private theorem add_spatial_absorption {C c M e₁ e₂ d₁ d₂ b₁ b₂ : ℝ}
    (h₁ : C * e₁ ≤ c * d₁ + M * b₁) (h₂ : C * e₂ ≤ c * d₂ + M * b₂) :
    C * (e₁ + e₂) ≤ c * (d₁ + d₂) + M * (b₁ + b₂) := by
  linarith only [h₁, h₂]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single velocity cutoff absorbs the polynomial growth simultaneously
at the derivative weights appearing in (E1). -/
theorem exists_weightedSpatialCutoff_absorption {γ c C k : ℝ} {m₀ : ℝ≥0}
    (hγ : 0 < γ) (hc : 0 < c) (hk : 0 ≤ k - 2 * m₀) :
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∀ u : WeightedJet 0 m₀ (k + γ / 2),
      let z := WeightedJet.inclusion (s := 0) (t := 0) le_rfl
        (show k ≤ k + γ / 2 by linarith) u
      let Z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk z)
      C * z.energy ≤ c * u.energy + M * (⟪z.component none, Z.component none⟫_ℂ +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪z.component (some (.inr ij)), Z.component (some (.inr ij))⟫_ℂ).re := by
  let hW : k ≤ k + γ / 2 := by linarith
  obtain ⟨R, M, hM, hB⟩ := exists_phaseVelocityCutoff_absorption (C := C) hγ hc
  refine ⟨R, M, hM, fun u => ?_⟩
  intro z Z
  have he (a : SpatialDerivative) :
      C * ‖z.component a‖ ^ 2 ≤
        c * ‖u.component a‖ ^ 2 + M * (⟪z.component a, Z.component a⟫_ℂ).re := by
    let w := derivativeWeight m₀ k a
    have hw : derivativeWeight m₀ (k + γ / 2) a = w + γ / 2 := by
      dsimp only [w, derivativeWeight]
      ring
    have hz := (WeightedJet.toDistribution_component_inclusion le_rfl hW u a).mono
      fun _ h => h.symm
    have h := phaseEnergy_le_of_distributions hγ hw (u.component a) (z.component a) hz
      (fun g => hB g)
    have hZ := gaussianSpatialEmbedding_cutoff_component R hk z a
    exact h.trans_eq (congrArg (fun v : PhaseL2 0 w =>
      c * ‖u.component a‖ ^ 2 + M * (⟪z.component a, v⟫_ℂ).re) hZ.symm)
  rw [WeightedJet.energy, WeightedJet.energy, Complex.add_re, Complex.re_sum]
  have hsum := Finset.sum_le_sum
    (s := (Finset.univ : Finset {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}))
    fun ij _ => he (some (.inr ij))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact add_spatial_absorption (he none) hsum

end KineticTheory.Boltzmann.AMSY

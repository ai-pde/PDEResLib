import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.CutoffForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.PhaseSobolevEnergy

/-! # Spatial energy absorption by a velocity cutoff -/

open MeasureTheory PDEResLib
open scoped InnerProductSpace NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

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

/-- A single velocity cutoff absorbs the polynomial growth simultaneously
at the derivative weights appearing in (E1). -/
theorem exists_weightedSpatialCutoff_absorption {γ c C k : ℝ} {m₀ : ℝ≥0}
    (hγ : 0 < γ) (hc : 0 < c) (hk : 0 ≤ k - 2 * m₀) :
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∀ u : PhaseSobolev 0 m₀ (k + γ / 2),
      let z := PhaseSobolev.inclusion (s := 0) (t := 0) le_rfl
        (show k ≤ k + γ / 2 by linarith) u
      let Z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk z)
      C * z.energy ≤ c * u.energy + M * (⟪z.derivative none, Z.derivative none⟫_ℂ +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪z.derivative (some (.inr ij)), Z.derivative (some (.inr ij))⟫_ℂ).re := by
  let hW : k ≤ k + γ / 2 := by linarith
  have hB₀ := exists_phaseVelocityCutoff_absorption (C := C) hγ hc
  obtain ⟨R, M, hM, hB⟩ := hB₀
  refine ⟨R, M, hM, fun u => ?_⟩
  intro z Z
  have he (a : SpatialDerivative) :
      C * ‖z.derivative a‖ ^ 2 ≤
        c * ‖u.derivative a‖ ^ 2 + M * (⟪z.derivative a, Z.derivative a⟫_ℂ).re := by
    let w := derivativeWeight m₀ k a
    have hw : derivativeWeight m₀ (k + γ / 2) a = w + γ / 2 := by
      dsimp only [w, derivativeWeight]
      ring
    have hz := (PhaseSobolev.toDistribution_derivative_inclusion le_rfl hW u a).mono
      fun _ h => h.symm
    have h := phaseEnergy_le_of_distributions hγ hw (u.derivative a) (z.derivative a) hz
      (fun g => hB g)
    have hZ := gaussianSpatialEmbedding_cutoff_derivative R hk z a
    exact h.trans_eq (congrArg (fun v : PhaseL2 0 w =>
      c * ‖u.derivative a‖ ^ 2 + M * (⟪z.derivative a, v⟫_ℂ).re) hZ.symm)
  have hsum := Finset.sum_le_sum
    (s := (Finset.univ : Finset {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}))
    fun ij _ => he (some (.inr ij))
  have hsum' := (Finset.mul_sum _ _ _).trans_le (hsum.trans_eq (Finset.sum_add_distrib.trans
    (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)))
  exact (add_spatial_absorption (he none) hsum').trans_eq
    (congrArg (fun x => c * u.energy + M * x)
      ((Complex.add_re _ _).trans (congrArg (_ + ·) (Complex.re_sum _ _))).symm)

end KineticTheory.Boltzmann.AMSY

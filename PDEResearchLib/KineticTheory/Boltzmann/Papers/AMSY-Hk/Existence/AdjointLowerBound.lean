import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointEnergy

/-! # Energy lower bound from the smooth adjoint collision estimate -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- If `0 < α`, then `A * g * y * z` is bounded above by `α * z ^ 2 + A ^ 2 / (4 * α) * g ^ 2 * y
^ 2`. -/
private theorem mul_le_diagonal_dissipation {α A g y z : ℝ} (hα : 0 < α) :
    A * g * y * z ≤ α * z ^ 2 + A ^ 2 / (4 * α) * g ^ 2 * y ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * α by positivity)
  field_simp [hα.ne']
  nlinarith only [sq_nonneg (2 * α * z - A * g * y)]

/-- The velocity dissipation absorbs the product of the weighted
background and the two diagonal velocity norms. -/
theorem adjoint_diagonal_le_of_error_profiles {Q α β A B g G y z X : ℝ}
    (hα : 0 < α)
    (h : Q + α * z ^ 2 + β * X ≤ A * G * y * z + B * (1 + g) * y ^ 2) :
    Q + β * X ≤ (B * (1 + g) + A ^ 2 / (4 * α) * G ^ 2) * y ^ 2 := by
  linarith only [h, mul_le_diagonal_dissipation (A := A) (g := G) (y := y) (z := z) hα]

/-- A positive diagonal fractional dissipation absorbs the spatial
commutator in (7.6) when the frozen energy norm is small. -/
theorem exists_adjoint_smallness_of_diagonal_commutator {A β C : ℝ}
    (hA : 0 ≤ A) (hβ : 0 < β) (hC : 1 ≤ C) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ {z g G d U y I P : ℝ}, 0 ≤ U → 0 ≤ g → g ≤ δ → U ≤ C * d →
        P + β * d ≤ I →
        z ≤ P + (A * g + ε) * U + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 →
        z ≤ I + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 := by
  let ε := β / (4 * C)
  let δ := ε / (1 + A)
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, ε, hδ, hε, fun {z g G d U y I P} hU hg hgs hd hp hz => ?_⟩
  have hAg : A * g ≤ ε := by
    have h₁ := mul_le_mul_of_nonneg_left hgs hA
    have h₂ : (1 + A) * δ = ε := by
      dsimp only [δ]
      field_simp
    linarith only [h₁, h₂, hδ.le]
  have heq : 2 * ε * C = β / 2 := by
    dsimp only [ε]
    field_simp
    ring
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_right (hU.trans hd) (by linarith)
  have hE : (A * g + ε) * U ≤ β * d := calc
    _ ≤ (2 * ε) * U := mul_le_mul_of_nonneg_right (by linarith) hU
    _ ≤ (2 * ε) * (C * d) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = β / 2 * d := by rw [← mul_assoc, heq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd₀
  linarith only [hp, hz, hE]

/-- The real part of the smooth adjoint pairing controls the time derivative
of the energy and the viscous jet term in (7.6). -/
theorem adjoint_energy_derivative_le {k t κ lam A : ℝ} {m₀ : ℝ≥0}
    (hκ : 0 ≤ κ) (f : ℝ → WeightedJet 0 m₀ k)
    (g : WeightedJet 0 m₀ k) (u : WeightedJet 1 m₀ (k + 3 * m₀))
    (D : Finset Λ) (φ ψ : Λ → S)
    (hf : ∀ n, phaseFourierCoeff 0 (derivativeWeight m₀ k none) n ((f t).component none) =
      WeightedBesselPotentialSpace.ofSchwartz (φ n))
    (hg : ∀ n, phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (g.component none) =
      WeightedBesselPotentialSpace.ofSchwartz (ψ n))
    (hu : ∀ n, phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n (u.component none) =
      WeightedBesselPotentialSpace.ofSchwartz (φ n))
    (hφ : ∀ n ∉ D, φ n = 0) (hψ : ∀ n ∉ D, ψ n = 0)
    (h₀ : HasDerivAt (fun τ => (f τ).component none) (g.component none) t)
    (h₂ : ∀ ij : Second,
      HasDerivAt (fun τ => (f τ).component (some (.inr ij)))
        (g.component (some (.inr ij))) t)
    (hLambda : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (Q : Λ → ℂ) (hQ : (∑ n ∈ D, (Q n).re) ≤ A * (f t).energy) :
    let M (n : Λ) := weightedAdjointModeTest m₀ k n (φ n)
    let R (n : Λ) := -((f t).moment n (weightedAdjointModeTest m₀ k n (ψ n))).re -
      ((f t).moment n (transportTest n (M n))).re - (Q n).re +
      (2 * κ) * ((f t).moment n (viscosityTest m₀ lam (M n))).re;
    -deriv (fun τ => (f τ).energy) t / 2 + (2 * κ) * u.energy ≤
      A * (f t).energy + ∑ n ∈ D, R n := by
  intro M R
  have ht := hasDerivAt_half_energy_eq_sum_adjoint_moment f g D ψ hg hψ h₀ h₂
  have ht' := ht.const_mul 2
  rw [show (fun τ => 2 * ((f τ).energy / 2)) = (fun τ => (f τ).energy) from
    funext fun τ => by ring] at ht'
  have ht'' := ht'.deriv
  have hv : u.energy ≤ ∑ n ∈ D, ((f t).moment n (viscosityTest m₀ lam (M n))).re := by
    rw [u.energy_eq_sum_modeViscousEnergy D φ hu hφ]
    exact Finset.sum_le_sum fun n _ => (f t).modeViscousEnergy_le_re_moment n (φ n) (hf n) hLambda
  have htr (n : Λ) : ((f t).moment n (transportTest n (M n))).re = 0 :=
    (f t).re_moment_transport_weightedAdjointModeTest n (φ n) (hf n)
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * κ by positivity)
  simp only [R, htr, sub_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  linarith only [ht'', hv', hQ]

end KineticTheory.Boltzmann.AMSY

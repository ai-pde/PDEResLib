import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointData
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ViscousWeakTests
import PDEResearchLib.Toolkit.FunctionalAnalysis.DualityExistence

/-! # Real Hilbert transposition for the frozen viscous equation -/

open MeasureTheory Set Filter PDEResLib
open scoped NNReal ENNReal InnerProductSpace Interval SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `0 ≤ T`, `0 ≤ C`, and `∀ (f : WeightedJet 1 m₀ (k + 3 * m₀)), ‖f‖ ^ 2 ≤ C * f.energy`.
Then `(∫ t in Ioo 0 T, ‖(F.realized 1 m₀ (k + 3 * m₀) t).val‖ ^ 2)` is bounded above by `C * ∫ t
in 0..T, (F.realized 1 m₀ (k + 3 * m₀) t).energy`. -/
theorem AdjointTestSpace.integral_viscous_norm_sq_le {T k : ℝ} {m₀ : ℝ≥0} (hT : 0 ≤ T)
    (F : AdjointTestSpace T) {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ (f : WeightedJet 1 m₀ (k + 3 * m₀)), ‖f‖ ^ 2 ≤ C * f.energy) :
    (∫ t in Ioo 0 T, ‖(F.realized 1 m₀ (k + 3 * m₀) t).val‖ ^ 2) ≤
      C * ∫ t in 0..T, (F.realized 1 m₀ (k + 3 * m₀) t).energy := by
  let f := F.realized 1 m₀ (k + 3 * m₀)
  have hc := F.continuous_realized 1 m₀ (k + 3 * m₀)
  have hE : Continuous (fun t => (f t).energy) := by
    unfold WeightedJet.energy
    exact (((WeightedJet.component none).continuous.comp hc).norm.pow 2).add
      (continuous_finsetSum _ fun i _ =>
        (((WeightedJet.component (some (.inr i))).continuous.comp hc).norm.pow 2))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo]
  apply integral_mono_ae _ _ (Filter.Eventually.of_forall fun t => h (f t))
  · rw [restrict_Ioo_eq_restrict_Icc]
    exact memLp_one_iff_integrable.1
      (memLp_restrict_of_continuousOn isCompact_Icc (hc.norm.pow 2).continuousOn)
  · rw [restrict_Ioo_eq_restrict_Icc]
    exact memLp_one_iff_integrable.1
      (memLp_restrict_of_continuousOn isCompact_Icc (hE.const_mul C).continuousOn)

/-- Pairing a represented residual against the Hilbert solution gives the weak equation. -/
theorem exists_L2_transposition_solution {X H : Type*}
    [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ν : Measure ℝ} (L : X →ₗ[ℝ] Lp H 2 ν) (ell : X →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ F, |ell F| ≤ C * ‖L F‖)
    (R : X → ℝ → H → ℝ)
    (hR : ∀ F : X, ∀ᵐ t ∂ν, ∀ u : H, ⟪L F t, u⟫_ℝ = R F t u) :
    ∃ u : ℝ → H, MemLp u 2 ν ∧ ∀ F : X, (∫ t, R F t (u t) ∂ν) = ell F := by
  obtain ⟨u, hu, -⟩ := LinearMap.exists_inner_eq_of_norm_le L ell hC hb
  refine ⟨u, Lp.memLp u, fun F => ?_⟩
  have he := hu F
  rw [real_inner_comm, L2.inner_def, integral_congr_ae ((hR F).mono fun t ht => ht (u t))] at he
  exact he

set_option synthInstance.maxHeartbeats 150000 in
/-- Initial and integrated adjoint bounds control the data functional. -/
theorem adjoint_data_le_of_energy_estimates {T κ C C₀ C₁ M ρ k v : ℝ} {m₀ : ℝ≥0}
    {F : AdjointTestSpace T} {f₀ : WeightedJet 0 m₀ k}
    (hT : 0 ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hnorm : ∀ f : WeightedJet 1 m₀ (k + 3 * m₀), ‖f‖ ^ 2 ≤ C * f.energy)
    (hS : |v| ≤ M * √(∫ t in Ioo 0 T, ‖(F.realized 1 m₀ (k + 3 * m₀) t).val‖ ^ 2))
    (hF₀ : (F.realized 0 m₀ k 0).energy ≤ C₀ * ρ ^ 2)
    (hF₁ : κ * (∫ t in 0..T, (F.realized 1 m₀ (k + 3 * m₀) t).energy) ≤ C₁ * ρ ^ 2) :
    |F.initialMoment f₀ + v| ≤ (√C₀ * √f₀.energy + M * √(C * C₁ / κ)) * ρ := by
  have hu := F.integral_viscous_norm_sq_le hT hC hnorm
  have hF₁' : (∫ τ in 0..T, (F.realized 1 m₀ (k + 3 * m₀) τ).energy) ≤
      (C₁ / κ) * ρ ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hκ).2 (by simpa only [mul_comm κ] using hF₁)
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hF₁' hC)
  have he₀ : √(F.realized 0 m₀ k 0).energy ≤ √C₀ * ρ := by
    simpa only [Real.sqrt_mul hC₀, Real.sqrt_sq (hρ)]
      using Real.sqrt_le_sqrt hF₀
  have he₁ : √(∫ τ in Ioo 0 T, ‖(F.realized 1 m₀ (k + 3 * m₀) τ).val‖ ^ 2) ≤
      √(C * C₁ / κ) * ρ := by
    have h := Real.sqrt_le_sqrt hu'
    rw [show C * (C₁ / κ * ρ ^ 2) = (C * C₁ / κ) * ρ ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ C * C₁ / κ),
      Real.sqrt_sq (hρ)] at h
    exact h
  exact (abs_add_le _ _).trans
    ((add_le_add ((F.abs_initialMoment_le f₀).trans (mul_le_mul_of_nonneg_right he₀
      (Real.sqrt_nonneg _))) (hS.trans (mul_le_mul_of_nonneg_left he₁ hM))).trans_eq
        (by ring))

end KineticTheory.Boltzmann.AMSY

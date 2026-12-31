import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.WeightedCoercivity.WeightedCoercivity

/-! # Absorption of the weighted error on the microscopic subspace -/

open MeasureTheory Set PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

/-- Convert the angular lower bound in AMUXY's polar normalization to
the joint grazing lower bound of Mouhot–Strain. -/
theorem exists_joint_kernel_lower_of_angular_lower {K : CollisionKernel 3}
    {γ s a c : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ * K.ang (Real.cos θ)) :
    ∃ k : ℝ, 0 < k ∧ ∀ z σ : Vel 3, 0 < ‖z‖ → ‖σ‖ = 1 →
      deviationAngle z σ ∈ Ioc 0 a →
      k * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((3 : ℝ) - 1 + 2 * s)) ≤
        K.B z σ := by
  let p := (-2 - 2 * s)
  have hp : p ≤ 0 := by dsimp [p]; linarith
  refine ⟨c * Real.pi ^ p, by positivity, fun z σ hz hσ hθ ↦ ?_⟩
  let θ := deviationAngle z σ
  have ht : 0 < θ := hθ.1
  have htπ : θ ≤ Real.pi := hθ.2.trans haπ
  have hcos : Real.cos θ = ⟪z, σ⟫ / ‖z‖ :=
    Real.cos_arccos (abs_le.mp (abs_inner_div_norm_le_one z hσ)).1
      (abs_le.mp (abs_inner_div_norm_le_one z hσ)).2
  have hb : c * θ ^ p ≤ K.ang (Real.cos θ) := by
    have hl := (hlow θ hθ).trans
      (mul_le_mul_of_nonneg_right (Real.sin_lt ht).le (K.ang_nonneg _))
    apply le_of_mul_le_mul_left (a := θ) _ ht
    calc
      θ * (c * θ ^ p) = c * θ ^ (-1 - 2 * s) := by
        rw [mul_left_comm]
        conv_lhs => arg 2; arg 1; rw [← Real.rpow_one θ]
        rw [← Real.rpow_add ht]
        congr 2
        dsimp [p]
        ring
      _ ≤ _ := hl
  have hsin : θ ≤ Real.pi * Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (x := θ / 2) (by positivity) (by linarith)
    rw [mul_comm Real.pi]
    apply (div_le_iff₀ Real.pi_pos).mp
    calc
      θ / Real.pi = (2 / Real.pi) * (θ / 2) := by ring
      _ ≤ _ := h
  have hpow : Real.pi ^ p * Real.sin (θ / 2) ^ p ≤ θ ^ p := by
    have hnon : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith⟩
    rw [← Real.mul_rpow Real.pi_pos.le hnon]
    exact Real.rpow_le_rpow_of_nonpos ht hsin hp
  have hB : K.B z σ = ‖z‖ ^ γ * K.ang (Real.cos θ) := by
    simp only [CollisionKernel.B, hk _ hz, hcos]
  change c * Real.pi ^ p * ‖z‖ ^ γ * Real.sin (θ / 2) ^ (-((3 : ℝ) - 1 + 2 * s)) ≤ _
  rw [show -((3 : ℝ) - 1 + 2 * s) = p by dsimp [p]; ring, hB]
  calc
    _ = ‖z‖ ^ γ * (c * (Real.pi ^ p * Real.sin (θ / 2) ^ p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hpow hc.le).trans hb) (Real.rpow_nonneg hz.le _)

/-- The B2 weighted estimate in the angular normalization of B3. -/
theorem exists_weightedVelocityEnergy_sub_macroProj_le_dirichletForm
    {K : CollisionKernel 3} {γ s a c : ℝ} (hγ : -3 < γ) (hs : 0 ≤ s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel 3 → ℝ}, Measurable g → MemLp g 2 volume →
      MemLp (fun v ↦ bracket v ^ ((γ + 2 * s) / 2) * (g v - macroProj 0 1 g v))
        2 volume →
      weightedVelocityEnergy (γ + 2 * s) (fun v ↦ g v - macroProj 0 1 g v) ≤
        D * linearizedDirichletForm K g := by
  obtain ⟨k, hk₀, hjoint⟩ := exists_joint_kernel_lower_of_angular_lower hs ha haπ hc hk hlow
  obtain ⟨δ, hδ, hgap⟩ := exists_weighted_coercivity_sub_macroProj
    (d := 3) (by decide) (by simpa using hγ) (α := 2 * s) (by positivity)
    ha hk₀ hjoint
  let A := ENNReal.ofReal δ
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨A⁻¹, ENNReal.inv_ne_top.mpr hA, fun {g} hg hg₂ hgW ↦ ?_⟩
  have h := mul_le_mul_right (hgap hg hg₂ hgW) A⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hA ENNReal.ofReal_ne_top, one_mul] at h
  exact h

/-- Absorb a defect by an independent lower estimate. The statement also
covers inputs of infinite dissipation energy. -/
theorem le_mul_of_le_mul_add_mul_of_le_mul {N E W A B C : ℝ≥0∞}
    (h : N ≤ A * E + B * W) (hW : W ≤ C * E) : N ≤ (A + B * C) * E := by
  calc
    N ≤ A * E + B * W := h
    _ ≤ A * E + B * (C * E) := add_le_add_right (mul_le_mul_right hW _) _
    _ = _ := by rw [← mul_assoc B, ← add_mul]

end KineticTheory.Boltzmann

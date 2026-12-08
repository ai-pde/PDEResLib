import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorEstimate
/-! # Velocity estimates for AA 2011, Propositions 2.1, 2.3 and 2.5 -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
/-- Proposition 2.1 on the form domain. On the microscopic subspace the
projection term vanishes, giving the printed lower bound. -/
theorem exists_linearized_form_comparisons {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧
      ∀ {g : V → ℝ}, Measurable g → MemLp g 2 volume → nonIsotropicEnergy K g ≠ ⊤ →
        nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤
          A * linearizedDirichletForm K g ∧
        linearizedDirichletForm K g ≤ 2 * particleDirichletForm K g ∧
        particleDirichletForm K g ≤ nonIsotropicEnergy K g := by
  obtain ⟨A, hA, hAfin, h⟩ := exists_microscopic_energy_bounds_on_formDomain hK
  obtain ⟨_, _, _, hP⟩ := hK.exists_particle_energy_comparisons
  exact ⟨A, hA, hAfin, fun hg hg₂ hgE =>
    ⟨(h _ hg hg₂ hgE).1, (hP hg).1, (hP hg).2.1⟩⟩
/-- With a nonnegative polynomial exponent the weighted (L^2) norm
dominates the unweighted norm. -/
private theorem eLpNorm_two_le_weighted {p : ℝ} (hp : 0 ≤ p) (f : V → ℝ) :
    eLpNorm f 2 volume ≤ eLpNorm (fun v => bracket v ^ p * f v) 2 volume := by
  apply eLpNorm_mono_ae
  refine ae_of_all _ fun v => ?_
  simp only [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by
    simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v) hp)
/-- Proposition 2.3 on measurable finite form-energy inputs. The hard range
allows the minimum in the shared trilinear estimate to be absorbed. -/
theorem exists_hardCollisionForm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K h ≠ ⊤ →
      IsCollisionFormLimit K f g h (collisionForm K f g h) ∧
      ‖collisionForm K f g h‖ₑ ≤ C * (N f * J g + N g * J f) * J h := by
  intro N J
  obtain ⟨A, hA, hW⟩ := hK.exists_weightedVelocityEnergy_le
  obtain ⟨D, hD, hForm⟩ := hK.exists_collisionForm_le (hhard.trilinear_range hK)
  let B := A ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
  have hN (f : V → ℝ) (hf : Measurable f) : N f ≤ B * J f := by
    have h := hW hf
    rw [weightedVelocityEnergy_eq_eLpNorm_sq,
      show (γ + 2 * s) / 2 = s + γ / 2 by ring] at h
    change N f ^ 2 ≤ A * nonIsotropicEnergy K f at h
    have hb := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hb
  refine ⟨D * (1 + B), by finiteness, fun {f g h} hf hg hh hfE hgE hhE => ?_⟩
  have hL (f : V → ℝ) : eLpNorm f 2 volume ≤ N f :=
    eLpNorm_two_le_weighted hhard.weight_pos.le f
  have hNF {f : V → ℝ} (hf : Measurable f) (hfE : nonIsotropicEnergy K f ≠ ⊤) : N f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfE))
      (hN f hf)
  have hmin : min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top (hNF hf hfE) (hL f)) (hNF hg hgE))
      (min_le_left _ _)
  obtain ⟨hl, hb⟩ := hForm hf hg hh hfE hgE hhE hmin
  refine ⟨hl, hb.trans ?_⟩
  rw [mul_assoc D (1 + B)]
  gcongr
  rw [add_mul, one_mul]
  gcongr
  calc
    _ ≤ eLpNorm f 2 volume * N g := min_le_left _ _
    _ ≤ (B * J f) * N g := mul_le_mul' ((hL f).trans (hN f hf)) le_rfl
    _ ≤ B * (N f * J g + N g * J f) := by
      rw [mul_assoc, mul_comm (J f) (N g)]
      exact mul_le_mul_right le_add_self _
/-- A larger power of the velocity bracket increases the squared norm. -/
private theorem weightedVelocityEnergy_mono {a b : ℝ} (hab : a ≤ b) (f : V → ℝ) :
    weightedVelocityEnergy a f ≤ weightedVelocityEnergy b f := by
  unfold weightedVelocityEnergy
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (bracket_rpow_mono hab) (sq_nonneg _))
/-- Proposition 2.5 on the smooth velocity core. The first of the paper's
two products suffices in the hard range. -/
theorem exists_hardWeightCommutator_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let N (p : ℝ) (f : V → ℝ) := weightedVelocityEnergy (2 * p) f ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ₑ ≤
        C * (N (s + γ / 2) f * N (ℓ + γ / 2) g) * nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro N
  have hβ : 0 < γ + 2 * s := hhard
  obtain ⟨D, hD, h⟩ := hK.exists_enorm_collisionWeightCommutator_le_sharp
    (by linarith : -(3 / 2 : ℝ) < γ + 2 * s) ℓ hℓ
  refine ⟨2 * D, by finiteness, fun f g u => ?_⟩
  have hf : weightedVelocityEnergy 0 f ^ (1 / 2 : ℝ) ≤
      weightedVelocityEnergy (γ + 2 * s) f ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (weightedVelocityEnergy_mono hβ.le f) (by norm_num)
  have he : 2 * (ℓ - s) + (γ + 2 * s) = 2 * (ℓ + γ / 2) := by ring
  have hdouble : 2 * (s + γ / 2) = γ + 2 * s := by ring
  dsimp only at h
  rw [he] at h
  let x := weightedVelocityEnergy (γ + 2 * s) f ^ (1 / 2 : ℝ) *
    weightedVelocityEnergy (2 * (ℓ + γ / 2)) g ^ (1 / 2 : ℝ)
  have hMin : min (weightedVelocityEnergy 0 f ^ (1 / 2 : ℝ) *
      weightedVelocityEnergy (2 * (ℓ + γ / 2)) g ^ (1 / 2 : ℝ))
      (weightedVelocityEnergy (γ + 2 * s) f ^ (1 / 2 : ℝ) *
        weightedVelocityEnergy (2 * (ℓ - s)) g ^ (1 / 2 : ℝ)) ≤ x :=
    (min_le_left _ _).trans (mul_le_mul' hf le_rfl)
  simp only [N, hdouble]
  apply (h f g u).trans
  calc
    _ ≤ D * (x + x) * nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
      gcongr
    _ = 2 * D * x * nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by ring
end KineticTheory.Boltzmann.AMUXY.AA

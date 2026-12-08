import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.DiagonalCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.ParticleLower

/-! # The particle form with the lower-order remainder of Proposition 2.16 -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- Local notation for `(V × V) × (V × V)`. -/
local notation "P" => (V × V) × (V × V)
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (M v)

/-- The pre- and post-collisional square terms satisfy the particle-form inequality. -/
private theorem particleSquare_difference_le {m n v w : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    v ^ 2 * (n - m) ^ 2 + w ^ 2 * (m - n) ^ 2 ≤
      2 * (n * w - m * v) ^ 2 + ((n ^ 2 - m ^ 2) * v ^ 2 + (m ^ 2 - n ^ 2) * w ^ 2) := by
  nlinarith only [mul_nonneg (mul_nonneg hm hn) (sq_nonneg (v - w))]

private theorem cutoff_maxwellianDifferenceEnergy_le
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hε : 0 < ε) {g : V → ℝ} (hg : Measurable g) (hW : weightedVelocityEnergy γ g ≠ ⊤)
    {D : ℝ≥0∞} (hc : ‖∫ x : Z, (M (postVel x.1.1 x.1.2 x.2) - M x.1.1) * g x.1.2 ^ 2
        ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤ D * weightedVelocityEnergy γ g) :
    maxwellianDifferenceEnergy (K.angularTruncation ε) g ≤
      2 * particleDirichletForm (K.angularTruncation ε) g + D * weightedVelocityEnergy γ g := by
  let J := K.angularTruncation ε
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  let X (p : P) := M p.1.1 * g p.1.2 ^ 2
  let Y (p : P) := M p.2.1 * g p.1.2 ^ 2
  let A (p : P) := (q p.2.1 * g p.2.2 - q p.1.1 * g p.1.2) ^ 2
  let B (p : P) := g p.1.2 ^ 2 * (q p.2.1 - q p.1.1) ^ 2
  let C (p : P) := (M p.2.1 - M p.1.1) * g p.1.2 ^ 2
  have hq : Continuous q := continuous_maxwellian.sqrt
  have hm : Continuous M := continuous_maxwellian
  have hXm : Measurable X := by dsimp [X]; fun_prop
  have hYm : Measurable Y := by dsimp [Y]; fun_prop
  have hAm : Measurable A := by dsimp [A]; fun_prop
  have hBm : Measurable B := by dsimp [B]; fun_prop
  have hCm : Measurable C := by dsimp [C]; fun_prop
  have hX : Integrable (fun x => X (collisionPair x)) J.collisionMeasure := by
    simpa [X, J, collisionPair] using
      hK.integrable_cutoff_gaussian_partner_sq hk hε hg hW 0 (by simp)
  have hY : Integrable (fun x => Y (collisionPair x)) J.collisionMeasure := by
    simpa [Y, J, collisionPair] using
      hK.integrable_cutoff_gaussian_partner_sq hk hε hg hW 1 (by simp)
  have hXs := (integrable_comp_collisionPair_iff J hk hb hXm.stronglyMeasurable).mp hX
  have hq₂ (v : V) : q v ^ 2 = M v := Real.sq_sqrt (stdMaxwellian_pos v).le
  have hA : Integrable (fun x => A (collisionPair x)) J.collisionMeasure := by
    refine ((hX.add hXs).const_mul 2).mono'
      (hAm.comp continuous_collisionPair.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    let p := collisionPair x
    change ‖A p‖ ≤ 2 * (X p + X p.swap)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 2 * ((q p.1.1 * g p.1.2) ^ 2 + (q p.2.1 * g p.2.2) ^ 2) := by
        dsimp only [A]
        nlinarith [sq_nonneg (q p.1.1 * g p.1.2 + q p.2.1 * g p.2.2)]
      _ = _ := by simp only [mul_pow, hq₂, X, Prod.fst_swap]
  have hB : Integrable (fun x => B (collisionPair x)) J.collisionMeasure := by
    refine ((hX.add hY).const_mul 2).mono'
      (hBm.comp continuous_collisionPair.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    let p := collisionPair x
    change ‖B p‖ ≤ 2 * (X p + Y p)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      _ ≤ g p.1.2 ^ 2 * (2 * (q p.1.1 ^ 2 + q p.2.1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q p.1.1 + q p.2.1)]) (sq_nonneg _)
      _ = _ := by simp only [hq₂, X, Y]; ring
  have hC : Integrable (fun x => C (collisionPair x)) J.collisionMeasure := by
    refine (hY.sub hX).congr (Eventually.of_forall fun x => ?_)
    dsimp [X, Y, C]
    ring
  have hBs := (integrable_comp_collisionPair_iff J hk hb hBm.stronglyMeasurable).mp hB
  have hCs := (integrable_comp_collisionPair_iff J hk hb hCm.stronglyMeasurable).mp hC
  have hpt (p : P) : B p + B p.swap ≤ 2 * A p + (C p + C p.swap) := by
    have ht := particleSquare_difference_le (v := g p.1.2) (w := g p.2.2)
      (Real.sqrt_nonneg (M p.1.1)) (Real.sqrt_nonneg (M p.2.1))
    rw [hq₂, hq₂] at ht
    exact ht
  have hI := integral_mono (hB.add hBs) ((hA.const_mul 2).add (hC.add hCs))
    (fun x => hpt (collisionPair x))
  change (∫ x, B (collisionPair x) + B (collisionPair x).swap ∂J.collisionMeasure) ≤
    (∫ x, 2 * A (collisionPair x) +
      (C (collisionPair x) + C (collisionPair x).swap) ∂J.collisionMeasure) at hI
  have hCC : Integrable (fun x : Z => C (collisionPair x) + C (collisionPair x).swap)
      J.collisionMeasure := hC.add hCs
  rw [integral_add hB hBs, integral_add (hA.const_mul 2) hCC,
    integral_const_mul, integral_add hC hCs,
    ← integral_comp_collisionPair_eq J hk hb hBm.stronglyMeasurable,
    ← integral_comp_collisionPair_eq J hk hb hCm.stronglyMeasurable] at hI
  have hreal : (∫ x, B (collisionPair x) ∂J.collisionMeasure) ≤
      (∫ x, A (collisionPair x) ∂J.collisionMeasure) +
        |∫ x, C (collisionPair x) ∂J.collisionMeasure| := by
    linarith only [hI, le_abs_self (∫ x, C (collisionPair x) ∂J.collisionMeasure)]
  have hnnA : 0 ≤ ∫ x, A (collisionPair x) ∂J.collisionMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add hnnA (abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hA (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hB
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← Real.norm_eq_abs, ofReal_norm] at h
  have hAeq : (∫⁻ x, ENNReal.ofReal (A (collisionPair x)) ∂J.collisionMeasure) =
      2 * particleDirichletForm J g := by
    have hL : Measurable (fun p : P => ENNReal.ofReal (A p)) := hAm.ennreal_ofReal
    rw [lintegral_collisionPair_swap_labels J hk hb hL, particleDirichletForm, ← mul_assoc,
      show (2 : ℝ≥0∞) * (1 / 2) = 1 by
        rw [one_div, ENNReal.mul_inv_cancel] <;> norm_num, one_mul]
    rfl
  rw [hAeq] at h
  exact h.trans (add_le_add_right hc _)

/-- Proposition 2.16 with the paper's lower-order weight, together with the
linearized-to-particle comparison in Lemma 2.14. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_particle_energy_comparisons
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      linearizedDirichletForm K g ≤ 2 * particleDirichletForm K g ∧
      particleDirichletForm K g ≤ nonIsotropicEnergy K g ∧
      nonIsotropicEnergy K g ≤ 10 * particleDirichletForm K g + C * weightedVelocityEnergy γ g := by
  obtain ⟨J, hJ, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  suffices ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      linearizedDirichletForm J g ≤ 2 * particleDirichletForm J g ∧
      particleDirichletForm J g ≤ nonIsotropicEnergy J g ∧
      nonIsotropicEnergy J g ≤ 10 * particleDirichletForm J g + C * weightedVelocityEnergy γ g by
    simpa only [linearizedDirichletForm, particleDirichletForm, nonIsotropicEnergy, he]
      using this
  obtain ⟨D, hD, hcan⟩ := hJ.exists_cutoff_diagonal_cancellation_bound hk hkin
  refine ⟨3 * D + 1, by positivity, by finiteness, fun {g} hg => ⟨
    linearizedDirichletForm_le_two_mul_particleDirichletForm J hk hJ.measurable_angular hg,
    particleDirichletForm_le_nonIsotropicEnergy J hk hJ.measurable_angular hg, ?_⟩⟩
  by_cases hW : weightedVelocityEnergy γ g = ⊤
  · simp only [hW, ENNReal.mul_top (by positivity : (3 * D + 1 : ℝ≥0∞) ≠ 0), add_top, le_top]
  let U (p : P) := ENNReal.ofReal (g p.1.2 ^ 2 * (q p.2.1 - q p.1.1) ^ 2)
  have hq : Continuous q := continuous_maxwellian.sqrt
  have hU : Measurable U := by
    have hB : Measurable (fun p : P => g p.1.2 ^ 2 * (q p.2.1 - q p.1.1) ^ 2) := by
      exact ((hg.comp measurable_fst.snd).pow_const _).mul
        (((hq.measurable.comp measurable_snd.fst).sub
          (hq.measurable.comp measurable_fst.fst)).pow_const _)
    exact hB.ennreal_ofReal
  have hU₀ (p : V × V) : U (p, p) = 0 := by simp [U]
  have hcut (ε : ℝ) (hε : 0 < ε) := cutoff_maxwellianDifferenceEnergy_le
    hJ hk hε hg hW (hcan hε hg hW)
  have hpass : maxwellianDifferenceEnergy J g ≤
      2 * particleDirichletForm J g + D * weightedVelocityEnergy γ g := by
    apply lintegral_collisionPair_le_of_angularTruncation_le J hk hJ.measurable_angular hU hU₀
    intro ε hε
    have hmono : particleDirichletForm (J.angularTruncation ε) g ≤ particleDirichletForm J g := by
      unfold particleDirichletForm
      exact mul_le_mul_right (lintegral_mono' (collisionMeasure_angularTruncation_le J ε)
        (fun _ => le_rfl)) _
    exact (hcut ε hε).trans (add_le_add_left (mul_le_mul_right hmono _) _)
  refine (nonIsotropicEnergy_le_particleDirichletForm_add_maxwellianDifferenceEnergy
    J hk hJ.measurable_angular hg).trans ?_
  calc
    _ ≤ 4 * particleDirichletForm J g +
        3 * (2 * particleDirichletForm J g + D * weightedVelocityEnergy γ g) :=
      add_le_add_right (mul_le_mul_right hpass _) _
    _ = 10 * particleDirichletForm J g + 3 * D * weightedVelocityEnergy γ g := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_left le_self_add _) _

end KineticTheory.Boltzmann.AMUXY.JFA

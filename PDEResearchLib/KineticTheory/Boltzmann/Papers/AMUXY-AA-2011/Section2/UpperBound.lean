import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.GaussianPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.GaussianCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.GaussianCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundUpperBounds
/-! # The hard-potential velocity upper bound, AA Proposition 2.4 -/
open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "cS" => fun f : S => SchwartzMap.postcompCLM Complex.ofRealCLM f
local notation "N" => fun (p : ℝ) (f : V → ℝ) =>
  eLpNorm (fun v => bracket v ^ p * f v) 2 volume
local notation "H" "[" a "," w "," f "]" =>
  ‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) :
    WeightedBesselPotentialSpace V ℂ a w 2)‖ₑ
/-- The weighted Bessel space of order zero has the weighted square norm. -/
private theorem enorm_ofRealSchwartz_zero (w : ℝ) (f : S) : H[0, w, f] = N w f := by
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.enorm_ofSchwartz_zero]
  apply eLpNorm_congr_norm_ae
  refine ae_of_all _ fun v => ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
  simp only [bracketWeight_eq, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    norm_smul, Complex.norm_real, norm_mul]
/-- A higher exponent gives a larger weighted square norm. -/
private theorem weightedNorm_mono {w z : ℝ} (hwz : w ≤ z) (f : V → ℝ) :
    N w f ≤ N z f := by
  refine eLpNorm_mono_ae (ae_of_all _ fun v => ?_)
  simp only [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hwz) (norm_nonneg _)
/-- Monotonicity in the Sobolev order of the weighted velocity norm. -/
private theorem enorm_ofRealSchwartz_order_le {a b : ℝ} (hab : a ≤ b) (w : ℝ) (f : S) :
    H[a, w, f] ≤ H[b, w, f] := by
  simp only [WeightedBesselPotentialSpace.enorm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  apply BesselPotentialSpace.enorm_le_enorm_of_le hab
  simp only [BesselPotentialSpace.toDistribution_ofSchwartz]
/-- The square root of the weighted velocity energy is the weighted square norm. -/
private theorem weightedVelocityEnergy_rpow_half (β : ℝ) (f : V → ℝ) :
    weightedVelocityEnergy β f ^ (1 / 2 : ℝ) = N (β / 2) f := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
/-- The hard-background estimate needed for the high first-input orders
in Proposition 3.2. The argument of Proposition 2.4 uses order (2s). -/
theorem exists_hardBackgroundPairing_upper {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {η : ℝ} (hη : 3 / 2 < η)
    (dirs : List V) :
    let β := γ + 2 * s
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g u : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative dirs) f g u‖ₑ ≤
        C * N (β + η) f * H[2 * s, β / 2, g] * nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  intro β
  obtain ⟨J, hJ, hk, hkin, hμ, _⟩ := hK.exists_kinetic_representative_eq_ang
  let m := maxwellianDerivative dirs
  obtain ⟨A, hA, hQ⟩ := exists_backgroundWeakCollision_le hJ hhard m
  obtain ⟨B, hB, hD₁⟩ := exists_backgroundDifferenceMoment_le hJ hhard hk dirs
  obtain ⟨D, hD, hD₂⟩ := exists_cancellationPairing_le hJ hhard hk η hη (cS m)
  obtain ⟨T, hT, hTest⟩ := hJ.exists_weightedVelocityEnergy_le
  obtain ⟨T', hT', hS⟩ := hJ.exists_schwartz_energy_le_weightedSobolev
  let R := T ^ (1 / 2 : ℝ)
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT
  have hβ : 0 < β := hhard
  have hF : β / 2 ≤ β + η := by linarith
  have hW : s + γ / 2 = β / 2 := by dsimp only [β]; ring
  refine ⟨A * R + B + D * R, by finiteness, fun f g u => ?_⟩
  let F := N (β + η) f
  let G := H[2 * s, β / 2, g]
  let U := nonIsotropicEnergy J u ^ (1 / 2 : ℝ)
  have hN (p : ℝ) (z : S) : N p z ≠ ⊤ := by
    rw [← enorm_ofRealSchwartz_zero]
    exact enorm_ne_top
  have hG : N (β / 2) g ≤ G :=
    (enorm_ofRealSchwartz_zero _ _).ge.trans
      (enorm_ofRealSchwartz_order_le (by linarith [hK.s_pos]) _ _)
  have hUE : nonIsotropicEnergy J u ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hS u)
  have hU : N (β / 2) u ≤ R * U := by
    have ht := ENNReal.rpow_le_rpow (hTest u.continuous.measurable) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [weightedVelocityEnergy_rpow_half, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at ht
  have hf₀ : eLpNorm (f : V → ℝ) 2 volume ≤ F := by
    simpa only [Real.rpow_zero, one_mul] using
      weightedNorm_mono (show 0 ≤ β + η by linarith) (f : V → ℝ)
  have hq₁ := hQ f g u
  rw [hW, enorm_ofRealSchwartz_zero] at hq₁
  have hb₁ : ‖weakCollision J (fun v => m v * f v) g (cS u)‖ₑ ≤ A * R * F * G * U := by
    calc
      _ ≤ A * eLpNorm (f : V → ℝ) 2 volume * (G * N (β / 2) u) := hq₁
      _ ≤ A * F * (G * (R * U)) :=
        mul_le_mul' (mul_le_mul' le_rfl hf₀) (mul_le_mul' le_rfl hU)
      _ = A * R * F * G * U := by ring
  have hd₁ := hD₁ f.continuous.measurable g.continuous.measurable u.continuous.measurable hUE
  simp only [weightedVelocityEnergy_rpow_half] at hd₁
  have hbD : (∫⁻ x : Z, ‖backgroundDifferenceIntegrand m f g u (collisionPair x)‖ₑ
      ∂J.collisionMeasure) ≤ B * F * G * U :=
    hd₁.trans (by gcongr; exact weightedNorm_mono hF (f : V → ℝ))
  have hInt : Integrable (fun x : Z => backgroundDifferenceIntegrand m f g u (collisionPair x))
      J.collisionMeasure := by
    refine ⟨Measurable.aestronglyMeasurable ?_,
      hasFiniteIntegral_iff_enorm.2 (hbD.trans_lt (lt_top_iff_ne_top.2 ?_))⟩
    · unfold backgroundDifferenceIntegrand
      fun_prop
    · dsimp only [F, G, U]
      have hf := hN (β + η) f
      finiteness
  have hb₂ : ‖Complex.ofReal (∫ x : Z, backgroundDifferenceIntegrand m f g u (collisionPair x)
      ∂J.collisionMeasure)‖ₑ ≤ B * F * G * U := by
    simp only [← ofReal_norm, Complex.norm_real]
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans hbD
  have hd₂ := hD₂ f.continuous.measurable g.continuous.measurable u.continuous.measurable
    (hN _ f) (hN _ g) (hN _ u)
  have hb₃ : ‖weakCollision J (fun v => g v * u v) f (cS m)‖ₑ ≤
      D * R * F * G * U :=
    calc
      _ ≤ D * F * (N (β / 2) g * N (β / 2) u) := hd₂
      _ ≤ D * F * (G * (R * U)) := mul_le_mul' le_rfl (mul_le_mul' hG hU)
      _ = D * R * F * G * U := by ring
  have he : backgroundCollisionPairing K m f g u = backgroundCollisionPairing J m f g u := by
    simp only [backgroundCollisionPairing, hμ]
  rw [he]
  have hEq := backgroundPairing_eq_collision_terms hJ hhard hk hkin dirs f g u hInt
  calc
    _ = ‖(backgroundCollisionPairing J m f g u : ℂ)‖ₑ := by
      simp only [← ofReal_norm, Complex.norm_real]
    _ ≤ A * R * F * G * U + B * F * G * U + D * R * F * G * U := by
      rw [hEq]
      exact (enorm_add_le _ _).trans (add_le_add
        ((enorm_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃)
    _ = _ := by
      change _ = (A * R + B + D * R) * F * G * nonIsotropicEnergy K u ^ (1 / 2 : ℝ)
      have heU : nonIsotropicEnergy K u = nonIsotropicEnergy J u := by
        simp only [nonIsotropicEnergy, hμ]
      rw [heU]
      change _ = (A * R + B + D * R) * F * G * U
      ring
/-- Proposition 2.4 with order (2s) and only the first product. -/
theorem exists_hardCollisionForm_upper {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {η : ℝ} (hη : 3 / 2 < η) :
    let β := γ + 2 * s
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g u : S,
      ‖collisionForm K f g u‖ₑ ≤
        C * N (β + η) f * H[2 * s, β / 2, g] * nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  simpa only [hK.backgroundCollisionPairing_nil_eq_collisionForm] using
    exists_hardBackgroundPairing_upper hK hhard hη []
/-- The velocity bound of Proposition 2.4 in the paper's norms. -/
theorem exists_hardCollisionForm_prop24 {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {η : ℝ} (hη : 3 / 2 < η) :
    let β := γ + 2 * s
    let D (u : V → ℝ) := nonIsotropicEnergy K u ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g u : S,
      ‖collisionForm K f g u‖ₑ ≤
        C * (N (β + η) f * H[max (2 * s) 1, β / 2, g] +
          D f * eLpNorm (g : V → ℝ) ⊤ volume) * D u := by
  intro β D
  obtain ⟨C, hC, h⟩ := exists_hardCollisionForm_upper hK hhard hη
  refine ⟨C, hC, fun f g u => (h f g u).trans ?_⟩
  rw [mul_assoc C]
  gcongr
  exact (mul_le_mul' le_rfl (enorm_ofRealSchwartz_order_le (le_max_left _ _) _ g) :
    _ ≤ _).trans le_self_add
end KineticTheory.Boltzmann.AMUXY.AA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.HighPhaseTerm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.LowPhaseTerm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.ParticleForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.PhaseProfiles
/-! # The Leibniz terms of AA Proposition 3.2 on the fixed-weight core -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal ContDiff
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "orders" => derivativeOrders
local notation "D" => smoothPhaseDerivatives
local notation "size" => fun (a : Idx) => ∑ i, a i
local notation "J" => fun K (f : Phase → ℝ) => sliceDissipation K f ^ (1 / 2 : ℝ)
local notation "G" => fixedDissipationCore
private theorem rpow_half_sq (r : ℝ≥0∞) : (r ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = r := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
/-- The root of the slice dissipation of a weighted derivative is bounded by
the collision part of the phase graph norm. -/
theorem fixedDissipationCore_slice_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (f : S) (a : I (orders n n)) :
    J K (phaseBracketMul ℓ (D f a.val)) ≤ ‖(G hK n ℓ f).coordinates.snd‖ₑ := by
  change sliceDissipation K (phaseBracketMul ℓ (D f a.val)) ^ (1 / 2 : ℝ) ≤ _
  rw [← fixedDissipationCore_component_eq hK f a, rpow_half_sq]
  simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
    (PiLp.norm_apply_le (G hK n ℓ f).coordinates.snd a)
/-- The positive hard-potential velocity gain controls the weighted L²
components used in the high-first branch. -/
theorem exists_fixedDissipationCore_weightedLp_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : S) (a : I (orders n n)),
      eLpNorm (phaseBracketMul (ℓ + (γ + 2 * s) / 2) (D f a.val)) 2 volume ≤
        C * ‖(G hK n ℓ f).coordinates.snd‖ₑ := by
  obtain ⟨C, hC, hBound⟩ := exists_phaseWeightedSq_le_sliceDissipation hK
  refine ⟨C ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC, fun f a => ?_⟩
  let F := phaseBracketMul ℓ (D f a.val)
  have hF := (contDiff_phaseBracketMul ℓ
    (contDiff_smoothPhaseDerivatives f.property.1 a.val)).continuous.measurable
  have h := hBound hF
  have hEq : eLpNorm (phaseBracketMul (ℓ + (γ + 2 * s) / 2) (D f a.val)) 2 volume ^ 2 =
      ∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * F z ^ 2) := by
    rw [eLpNorm_two_sq]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    simp only [F, phaseBracketMul, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le,
      ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
    ring_nf
  rw [← hEq] at h
  have hr := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq] at hr
  exact hr.trans (mul_le_mul' le_rfl (fixedDissipationCore_slice_le hK f a))
private theorem exists_coreProfiles_le (p : ℝ) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ {M : ℝ≥0∞}, (∀ a : I (orders (r + 2) (r + 2)),
          eLpNorm (phaseBracketMul p (D f a.val)) 2 volume ≤ M) →
        ∀ x : V, phaseCoreSliceSum r (phaseBracketMul p f) 0 x ≤ C * M := by
  obtain ⟨C, hC, hBound⟩ := exists_weightedSpatialProfiles_le p r
  let c : ℝ≥0∞ := Fintype.card (I (orders r r))
  refine ⟨c * C, by unfold c; finiteness, fun {f} hf hfc {M} hM x => ?_⟩
  unfold phaseCoreSliceSum
  simp only [zero_add]
  calc
    _ ≤ ∑ _ : I (orders r r), C * M := Finset.sum_le_sum fun a _ => hBound hf hfc hM a x
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, mul_assoc]
/-- A single Leibniz term is bounded by the first fixed-weight product
of Proposition 3.2. The test carries the unweighted dissipation norm. -/
theorem exists_hardCollisionCoreTerm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ)
    {a b : Idx} (hab : size a + size b ≤ n) (dirs : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f g : S) {h : Phase → ℝ}, ContDiff ℝ ∞ h →
      HasCompactSupport h →
      let u := G hK n ℓ f
      let v := G hK n ℓ g
      ‖phaseBackgroundPairing K (maxwellianDerivative dirs) (D f a) (D g b)
          (phaseBracketMul ℓ h)‖ₑ ≤
        C * ‖u.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ * J K h := by
  let β := γ + 2 * s
  have hℓ₀ : 0 ≤ ℓ := by linarith [show 0 < β from hhard]
  have hp : β / 2 ≤ ℓ := by linarith [show 0 < β from hhard]
  let η := ℓ - β
  have hη : 3 / 2 < η := by dsimp only [η, β]; linarith
  let a₀ : I (orders n n) := ⟨a, phaseIndex_mem_of_size (by omega)⟩
  let b₀ : I (orders n n) := ⟨b, phaseIndex_mem_of_size (by omega)⟩
  by_cases ha : size a + 3 ≤ n
  · obtain ⟨A, hA, hLow⟩ := exists_hardPhasePairing_le_lowFirst hK hhard hℓ₀ dirs
    obtain ⟨B, hB, hPro⟩ := exists_coreProfiles_le (s + γ / 2) 1
    refine ⟨A * (4 * B), by finiteness, fun f g {h} hh hhc => ?_⟩
    let u := G hK n ℓ f
    let v := G hK n ℓ g
    let F := D f a
    have hF := contDiff_smoothPhaseDerivatives f.property.1 a
    have hFc := hasCompactSupport_smoothPhaseDerivatives f.property.2 a
    have hp' : s + γ / 2 ≤ ℓ := by linarith only [hp]
    have hM (j : I (orders 3 3)) :
        eLpNorm (phaseBracketMul (s + γ / 2) (D F j.val)) 2 volume ≤ ‖u.toEnergy‖ₑ := by
      dsimp only [F]
      rw [smoothPhaseDerivatives_comp f.property.1]
      have hj : size (a + j.val) ≤ n := by
        rw [phaseIndex_size_add]
        exact (Nat.add_le_add_left j.property.1 _).trans ha
      unfold u
      rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
      exact weightedDerivative_eLpNorm_le hp' f ⟨_, phaseIndex_mem_of_size hj⟩
    have hSup (x : V) : velocityH1ProfileBound (phaseBracketMul (s + γ / 2) F) x ≤
        (4 * B) * ‖u.toEnergy‖ₑ := by
      have he := velocityH1ProfileBound_le_coreSliceSum
        (contDiff_phaseBracketMul (s + γ / 2) hF) 0 x
      rw [smoothPhaseDerivatives_zero] at he
      exact he.trans ((mul_le_mul' le_rfl (hPro hF hFc hM x)).trans_eq (mul_assoc ..).symm)
    refine (hLow hF (contDiff_smoothPhaseDerivatives g.property.1 b) hh hFc
      (hasCompactSupport_smoothPhaseDerivatives g.property.2 b) hhc (by finiteness)
      (ae_of_all _ hSup)).trans ?_
    exact (mul_le_mul' (mul_le_mul' le_rfl (fixedDissipationCore_slice_le hK g b₀))
      le_rfl).trans_eq (by simp only [u, mul_assoc])
  · have hb : size b + 4 ≤ n := by omega
    obtain ⟨A, hA, hHigh⟩ := exists_hardPhasePairing_le_highFirst hK hhard hη hℓ₀ dirs
    obtain ⟨B, hB, hPro⟩ := exists_coreProfiles_le (ℓ + β / 2) 2
    obtain ⟨R, hR, hGraph⟩ := exists_fixedDissipationCore_weightedLp_le
      hK (n := n) (ℓ := ℓ)
    refine ⟨A * (4 * B * R), by finiteness, fun f g {h} hh hhc => ?_⟩
    let u := G hK n ℓ f
    let v := G hK n ℓ g
    let F := D g b
    have hF := contDiff_smoothPhaseDerivatives g.property.1 b
    have hFc := hasCompactSupport_smoothPhaseDerivatives g.property.2 b
    have hM (j : I (orders 4 4)) :
        eLpNorm (phaseBracketMul (ℓ + β / 2) (D F j.val)) 2 volume ≤ R * ‖v.coordinates.snd‖ₑ := by
      dsimp only [F]
      rw [smoothPhaseDerivatives_comp g.property.1]
      have hj : size (b + j.val) ≤ n := by
        rw [phaseIndex_size_add]
        exact (Nat.add_le_add_left j.property.1 _).trans hb
      exact hGraph g ⟨_, phaseIndex_mem_of_size hj⟩
    have hSup (x : V) : velocityH2ProfileBound (phaseBracketMul (ℓ + β / 2) F) x ≤
        (4 * B * R) * ‖v.coordinates.snd‖ₑ := by
      have he := velocityH2ProfileBound_le_coreSliceSum
        (contDiff_phaseBracketMul (ℓ + β / 2) hF) 0 x
      rw [smoothPhaseDerivatives_zero] at he
      exact he.trans ((mul_le_mul' le_rfl (hPro hF hFc hM x)).trans_eq (by simp only [mul_assoc]))
    have hf : eLpNorm (phaseBracketMul (β + η) (D f a)) 2 volume ≤ ‖u.toEnergy‖ₑ := by
      rw [show β + η = ℓ by dsimp only [η]; ring]
      unfold u
      rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
      exact weightedDerivative_eLpNorm_le le_rfl f a₀
    refine (hHigh (contDiff_smoothPhaseDerivatives f.property.1 a) hF hh
      (hasCompactSupport_smoothPhaseDerivatives f.property.2 a) hFc hhc
      (by finiteness) (ae_of_all _ hSup)).trans ?_
    exact (mul_le_mul' (mul_le_mul' le_rfl hf) le_rfl).trans_eq (by ac_rfl)
end KineticTheory.Boltzmann.AMUXY.AA

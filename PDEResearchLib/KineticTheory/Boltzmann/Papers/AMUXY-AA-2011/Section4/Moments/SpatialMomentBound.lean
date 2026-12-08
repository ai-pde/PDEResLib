import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.VelocityMomentBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.CollisionMomentComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.QuadraticMacroMoment
/-! # Spatial (L^2) bounds for the hard-potential collision moments -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => fun K n => PhaseDissipationSpace K (I n 0)
  (fun _ => ContinuousWeight.bracketRpow V 0)
local notation "A" => PhaseMultiIndex 3 3
local notation "ord" => fun a : A => ∑ j, a j
/-- The ordinary spatial Sobolev embedding controls the velocity (L^2) slices of a derivative
with at least two spare spatial derivatives. -/
theorem exists_spatialVelocityL2_component_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {n : ℕ} {K : CollisionKernel 3}
      (u : W K n) (a : Ix (I n 0)), ord a.val + 2 ≤ n →
      ∀ᵐ x ∂(volume : Measure V),
        eLpNorm (fun v => u.toEnergy.components a (x, v)) 2 volume ≤ C * ‖u.toEnergy‖ₑ := by
  obtain ⟨D, hD, hEmb⟩ := exists_velocityL2_slice_le_spatialPartials
  let m : ℝ≥0∞ := Fintype.card (Ix (I 2 0))
  let C := (D * m) ^ (1 / 2 : ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hD (ENNReal.natCast_ne_top _))
  refine ⟨C, hC, fun {n K} u a ha => ?_⟩
  let wt (_ : A) := ContinuousWeight.bracketRpow V 0
  let R := phaseComponentRepresentative wt u.toEnergy.components
  let F (b : A) := R (a.val + b)
  have hIndex (b : A) (hb : b ∈ (I 2 0).indices) : a.val + b ∈ (I n 0).indices := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact (Nat.add_le_add_left hb.1 _).trans ha
    · simpa only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib] using
        Nat.add_le_add a.property.2 hb.2
  let J (b : Ix (I 2 0)) : Ix (I n 0) := ⟨a.val + b.val, hIndex b.val b.property⟩
  have hF : HasPhaseWeakDerivatives (I 2 0) F := by
    have h := (mem_phaseSobolevGraph_iff _ u.toEnergy.components).1 u.toEnergy.ofGraph.property
    intro b i hb
    have hab := hIndex _ hb
    rw [← add_assoc] at hab
    simpa only [F, R, add_assoc] using h (a.val + b) i hab
  have hR (b : Ix (I n 0)) : R b.val = u.toEnergy.components b := by
    rw [show R = phaseComponentRepresentative wt u.toEnergy.components by rfl,
      phaseComponentRepresentative_apply]
    funext z
    simp only [unweightPhase, wt, ContinuousWeight.bracketRpow_apply_eq_bracket,
      Real.rpow_zero, inv_one, one_mul]
  have hMeas (b : A) : Measurable (R b) := by
    by_cases hb : b ∈ (I n 0).indices
    · rw [show b = (⟨b, hb⟩ : Ix (I n 0)).val by rfl, hR]
      exact (Lp.stronglyMeasurable _).measurable
    · simp only [R, phaseComponentRepresentative, dif_neg hb]
      exact measurable_zero
  have hJ (b : Ix (I 2 0)) : F b.val = u.toEnergy.components (J b) := hR (J b)
  have hLp (b : Ix (I 2 0)) : MemLp (F b.val) 2 volume := by
    rw [hJ]
    exact Lp.memLp _
  have hE (b : Ix (I 2 0)) : eLpNorm (F b.val) 2 volume ≤ ‖u.toEnergy‖ₑ := by
    rw [hJ, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.toEnergy.components (J b))
  have hSum : (∑ b : Ix (I 2 0), eLpNorm (F b.val) 2 volume ^ 2) ≤ m * ‖u.toEnergy‖ₑ ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m] using
      (Finset.sum_le_sum (s := Finset.univ) fun b _ =>
        pow_le_pow_left' (hE b) 2)
  filter_upwards [hEmb hF (fun b => hMeas (a.val + b)) hLp] with x hx
  have h₀ : F 0 = u.toEnergy.components a := by
    change R (a.val + 0) = _
    rw [add_zero, hR]
  rw [h₀, ← eLpNorm_two_sq] at hx
  have h := ENNReal.rpow_le_rpow (hx.trans (mul_le_mul' le_rfl hSum))
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using h
/-- A single Leibniz term in a macroscopic collision moment is the product of two ordinary
spatial energy norms. One factor uses the spare spatial derivatives and the other stays in
(L^2_x). The test is any of the Gaussian polynomial moment functions. -/
theorem exists_hardSpatialMomentComponent_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {n : ℕ}, 3 ≤ n → ∀ (u v : W K n) (a b : Ix (I n 0)),
      ord (a.val + b.val) ≤ n → ∀ i : MacroMomentIdx,
      let B := hK.fixedTestCollisionBilin (hhard.trilinear_range hK) (macroMomentSchwartz i)
      let Q := testedSpatialComponents B u v a b
      MemLp Q 2 volume ∧ eLpNorm Q 2 volume ≤ C * (‖u.toEnergy‖ₑ * ‖v.toEnergy‖ₑ) := by
  obtain ⟨C, hC, hMoment⟩ := exists_hardVelocityMoment_le hK hhard
  obtain ⟨D, hD, hEmb⟩ := exists_spatialVelocityL2_component_le
  refine ⟨C * D, ENNReal.mul_ne_top hC hD, ?_⟩
  intro n hn u v a b hab i B Q
  have hγ := hhard.trilinear_range hK
  let f := u.toEnergy.components a
  let g := v.toEnergy.components b
  let L (h : Phase → ℝ) (x : V) := eLpNorm (fun w => h (x, w)) 2 volume
  obtain ⟨hf, hf₂, hfD⟩ := finite_spatialGraphComponent u a
  obtain ⟨hg, hg₂, hgD⟩ := finite_spatialGraphComponent v b
  have hQ := hK.fixedTestCollisionBilin_spatialVelocitySection_ae hγ (macroMomentSchwartz i) u v a b
  have hB : ∀ᵐ x ∂(volume : Measure V), ‖Q x‖ₑ ≤ C * (L f x * L g x) := by
    filter_upwards [hQ, ae_finite_velocity_section hf hf₂ hfD,
      ae_finite_velocity_section hg hg₂ hgD] with x hx hfx hgx
    change Q x = _ at hx
    rw [hx]
    exact hMoment i (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
      hfx.1 hgx.1 hfx.2.1 hgx.2.1
  have hNorm {h : Phase → ℝ} (hm : Measurable h) (h₂ : MemLp h 2 volume)
      (hD : sliceDissipation K h ≠ ⊤) {M : ℝ≥0∞} (hM : M ≠ ⊤)
      (hBound : ∀ᵐ x ∂(volume : Measure V), ‖Q x‖ₑ ≤ M * L h x) :
      eLpNorm Q 2 volume ≤ M * eLpNorm h 2 volume := by
    have he : L h =ᵐ[volume] velocitySliceL2 K h := by
      filter_upwards [ae_velocitySliceL2_sq hm h₂ hD] with x hx
      rw [← eLpNorm_two_sq] at hx
      have hs := congrArg (· ^ (1 / 2 : ℝ)) hx
      simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using hs.symm
    have hp := eLpNorm_le_of_enorm_le hM (by
      filter_upwards [hBound, he] with x hx hEq
      exact hx.trans_eq (congrArg (M * ·) hEq))
    have hInt := lintegral_velocitySliceL2_sq hm h₂ hD
    simp only [ENNReal.rpow_two] at hInt
    rw [hInt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hp
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hp
    exact hp
  have hfE : eLpNorm f 2 volume ≤ ‖u.toEnergy‖ₑ := by
    rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.toEnergy.components a)
  have hgE : eLpNorm g 2 volume ≤ ‖v.toEnergy‖ₑ := by
    rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v.toEnergy.components b)
  have hLow : ord a.val + 2 ≤ n ∨ ord b.val + 2 ≤ n := by
    change (∑ j, a.val j) + 2 ≤ n ∨ (∑ j, b.val j) + 2 ≤ n
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hab
    omega
  have hBound : eLpNorm Q 2 volume ≤ (C * D) * (‖u.toEnergy‖ₑ * ‖v.toEnergy‖ₑ) := by
    rcases hLow with ha | hb
    · refine (hNorm hg hg₂ hgD (M := C * D * ‖u.toEnergy‖ₑ) (by finiteness) ?_).trans ?_
      · filter_upwards [hB, hEmb u a ha] with x hx h
        exact hx.trans ((mul_le_mul' le_rfl (mul_le_mul' h le_rfl)).trans_eq (by ac_rfl))
      · exact (mul_le_mul' le_rfl hgE).trans_eq (by ac_rfl)
    · refine (hNorm hf hf₂ hfD (M := C * D * ‖v.toEnergy‖ₑ) (by finiteness) ?_).trans ?_
      · filter_upwards [hB, hEmb v b hb] with x hx h
        exact hx.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl h)).trans_eq (by ac_rfl))
      · exact (mul_le_mul' le_rfl hfE).trans_eq (by ac_rfl)
  let U := spatialVelocitySectionCLM a u
  let V' := spatialVelocitySectionCLM b v
  have he : (fun x => B (U x) (V' x)) =ᵐ[volume] Q := by
    filter_upwards [spatialVelocitySectionCLM_ae u a, spatialVelocitySectionCLM_ae v b]
      with x hx hy
    exact congrArg₂ (fun f g : VelocityDissipationSpace K => B f g) hx hy
  have hMeas := (B.continuous₂.comp_aestronglyMeasurable
    ((Lp.stronglyMeasurable U).aestronglyMeasurable.prodMk
      (Lp.stronglyMeasurable V').aestronglyMeasurable)).congr he
  exact ⟨⟨hMeas, hBound.trans_lt (lt_top_iff_ne_top.mpr (by finiteness))⟩, hBound⟩
end KineticTheory.Boltzmann.AMUXY.AA

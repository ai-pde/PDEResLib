import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.WeightedParticle
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.SpatialLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentVelocityAbsorption
/-! # Absorbing the lower velocity weight in the fixed-weight hierarchy -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "G" => fixedDissipationCore
local notation "X" => smoothCollisionCore
local notation "D" => phaseCollisionNorm
/-- The lower velocity weight on a plain graph test has the norm of the weighted
representative. -/
theorem plainWeightedL2_norm_sq {K : CollisionKernel 3} {q : ℝ}
    (M : P K →L[ℝ] PhaseL2 3 3)
    (hM : ∀ u, ⇑(M u) =ᵐ[volume] phaseBracketMul (q / 2) u.toEnergy.representative)
    (u : P K) {f : Phase → ℝ} (hf : Measurable f) (hu : u.toEnergy.representative =ᵐ[volume] f) :
    ‖M u‖ ^ 2 = (phaseVelocityEnergy q f).toReal := by
  rw [phaseVelocityEnergy_eq_eLpNorm_sq q hf, ENNReal.toReal_pow, Lp.norm_def]
  exact congrArg (fun x : ℝ≥0∞ => x.toReal ^ 2)
    (eLpNorm_congr_ae ((hM u).trans (EventuallyEq.rfl.mul hu)))
private theorem toReal_absorption {a b c C : ℝ≥0∞} (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hC : C ≠ ⊤)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : a ≤ C * b + ENNReal.ofReal δ * c) :
    a.toReal ≤ C.toReal * b.toReal + δ * c.toReal := by
  have hb' := ENNReal.mul_ne_top hC hb
  have hc' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := δ)) hc
  simpa only [ENNReal.toReal_add hb' hc', ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb', hc'⟩) h
private theorem fixedCore_sliceDissipation_eq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (ℓ : ℝ) (a : Ix (I n n)) (f : X) :
    D ((G hK n ℓ f).plainComponent a) ^ 2 =
      (sliceDissipation K (phaseBracketMul ℓ (smoothPhaseDerivatives f a.val))).toReal := by
  rw [phaseCollisionNorm_plainComponent, ← fixedDissipationCore_component_eq hK f a,
    ENNReal.toReal_pow, toReal_enorm]
private theorem fixedCore_sliceDissipation_finite {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (ℓ : ℝ) (a : Ix (I n n)) (f : X) :
    sliceDissipation K (phaseBracketMul ℓ (smoothPhaseDerivatives f a.val)) ≠ ⊤ := by
  rw [← fixedDissipationCore_component_eq hK f a]
  finiteness
/-- In a pure spatial derivative the lower velocity error is absorbed by the unweighted component.
For positive velocity order, a predecessor carries the remainder instead. -/
theorem exists_fixedVelocityRemainder_absorb {K : CollisionKernel 3} {s γ ℓ δ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (hδ : 0 < δ) (a : Ix (I n n))
    (M : P K →L[ℝ] PhaseL2 3 3)
    (hM : ∀ u, ⇑(M u) =ᵐ[volume] phaseBracketMul (γ / 2) u.toEnergy.representative) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      let z := u.plainComponent a
      let R := if velocityOrder a.val = 0 then
        D ((restrictFixedDissipation hK hℓ u).plainComponent a) else
        fixedLowerCollisionNorm (velocityOrder a.val) u
      ‖M z‖ ^ 2 ≤ δ * D z ^ 2 + C * R ^ 2 := by
  let L := G hK n ℓ
  let A := (PhaseDissipationSpace.plainComponentCLM a : W K n ℓ →L[ℝ] P K)
  let U := (PhaseDissipationSpace.plainComponentCLM a).comp (restrictFixedDissipation hK hℓ)
  let F (u : W K n ℓ) := ‖M (A u)‖ ^ 2
  let R (u : W K n ℓ) := if velocityOrder a.val = 0 then D (U u) else
    fixedLowerCollisionNorm (velocityOrder a.val) u
  have hF : Continuous F := ((M.continuous.comp A.continuous).norm.pow 2)
  have hR : Continuous R := by
    unfold R
    split_ifs
    · exact continuous_phaseCollisionNorm.comp U.continuous
    · exact continuous_fixedLowerCollisionNorm _
  have hd := continuous_phaseCollisionNorm.comp A.continuous
  have hClosed (C : ℝ) : IsClosed {u : W K n ℓ | F u ≤ δ * D (A u) ^ 2 + C * R u ^ 2} :=
    isClosed_le hF (((hd.pow 2).const_mul δ).add ((hR.pow 2).const_mul C))
  have hNorm (f : X) : F (L f) =
      (phaseVelocityEnergy γ (phaseBracketMul ℓ (smoothPhaseDerivatives f a.val))).toReal := by
    let z := smoothCollisionCoreWeight ℓ (smoothCollisionCoreDerivative a.val f)
    change ‖M ((L f).plainComponent a)‖ ^ 2 = _
    rw [fixedCore_plainComponent hK ℓ a f]
    exact plainWeightedL2_norm_sq M hM _ z.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec 0 0 0 z).1
  by_cases ha : velocityOrder a.val = 0
  · obtain ⟨C, hC, hAbs⟩ := hK.exists_phaseVelocityEnergy_absorb hℓ hδ
    refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
    change F u ≤ δ * D (A u) ^ 2 + C.toReal * R u ^ 2
    refine (denseRange_fixedDissipationCore hK n ℓ).induction_on
      (p := fun u => F u ≤ δ * D (A u) ^ 2 + C.toReal * R u ^ 2) u (hClosed _) fun f => ?_
    let g := smoothCollisionCoreDerivative a.val f
    have h := hAbs g.property.1 g.property.2
    have hFin := (hK.exists_smoothSliceEnergy_le (g.property.1.of_le (by simp)) g.property.2).1
    have he := toReal_absorption hFin (fixedCore_sliceDissipation_finite hK ℓ a f) hC hδ.le h
    have hUnweighted : D (U (L f)) ^ 2 = (sliceDissipation K g).toReal := by
      change D ((restrictFixedDissipation hK hℓ (L f)).plainComponent a) ^ 2 = _
      rw [restrictFixedDissipation_plainComponent_core hK hℓ a]
      exact plainCollisionNorm_sq_of_representative _ g.property.1.continuous.measurable
        (hK.smoothGraphLinear_spec 0 0 0 g).1
    rw [hNorm, show D (A (L f)) ^ 2 = _ from fixedCore_sliceDissipation_eq hK ℓ a f,
      show R (L f) = D (U (L f)) by simp only [R, if_pos ha], hUnweighted]
    exact he.trans_eq (add_comm _ _)
  · obtain ⟨b, i, he, hb⟩ := exists_velocityPredecessor a (Nat.pos_of_ne_zero ha)
    obtain ⟨C, hC, hAbs⟩ := hK.exists_phaseVelocityDerivativeEnergy_absorb
      (le_rfl : ℓ ≤ ℓ) (EuclideanSpace.single i 1) hδ
    refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
    change F u ≤ δ * D (A u) ^ 2 + C.toReal * R u ^ 2
    refine (denseRange_fixedDissipationCore hK n ℓ).induction_on
      (p := fun u => F u ≤ δ * D (A u) ^ 2 + C.toReal * R u ^ 2) u (hClosed _) fun f => ?_
    let g := smoothCollisionCoreDerivative b.val f
    have hDeriv : phaseDirectionalDerivative (0, EuclideanSpace.single i 1) g =
        smoothPhaseDerivatives f a.val := by
      funext z
      have hd := fderiv_smoothPhaseDerivatives f.property.1 b.val (.inr i) z
      rw [he]
      exact hd
    have h := hAbs g.property.1 g.property.2
    dsimp only at h
    rw [hDeriv] at h
    have h₁ := toReal_absorption (fixedCore_sliceDissipation_finite hK ℓ b f)
      (fixedCore_sliceDissipation_finite hK ℓ a f) hC hδ.le h
    rw [← fixedCore_sliceDissipation_eq hK ℓ a f, ← fixedCore_sliceDissipation_eq hK ℓ b f] at h₁
    have h₂ : D ((L f).plainComponent b) ≤ R (L f) := by
      simp only [R, if_neg ha, fixedLowerCollisionNorm]
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun k : Ix (I n n) => if velocityOrder k.val < velocityOrder a.val then
          D ((L f).plainComponent k) else 0)
        (fun k _ => by split_ifs <;> first | exact norm_nonneg _ | exact le_rfl)
        (Finset.mem_univ b)
      rwa [if_pos hb] at hs
    rw [hNorm]
    refine h₁.trans ((add_le_add ?_ le_rfl).trans_eq (add_comm _ _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) ENNReal.toReal_nonneg
end KineticTheory.Boltzmann.AMUXY.AA

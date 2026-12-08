import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialCollisionPairing

/-! # The spatial integration in Proposition 4.3

The proof of Proposition 4.3 in [AMUXY12] applies Theorem 1.2 at each `x`,

  `|(Γ(f, g), h)_{L²_v}| ≲ (‖f‖_{L²_v} |||g||| + |||f||| ‖g‖_{L²_v}) |||h|||`,

and then integrates in `x`, placing a supremum in `x` on the factor with few derivatives (bounded
through Lemma 4.2 and the Sobolev embedding) and Cauchy–Schwarz on the two others. This file
carries out the spatial integration for one Leibniz term.

## Main results

* `AMUXY.JFA.lintegral_velocitySliceL2_sq`, `AMUXY.JFA.lintegral_velocitySliceDissipation_sq`:
  `∫ ‖f(x, ·)‖² dx = ‖f‖²_{L²}` and `∫ |||f(x, ·)|||² dx = sliceDissipation K f`.
* `AMUXY.JFA.lintegral_three_mul_le`: `∫ a b c ≤ A ‖b‖_{L²} ‖c‖_{L²}` when `a ≤ A` a.e.
* `IsPowerLawNonCutoff.exists_spatialCollisionIntegrand_bound`: if the section norms of the input
  in slot `i` are bounded by `A` (`L²_v`) and `B` (`|||·|||`) for almost every `x`, then
  `∫ |(Γ(u₀, u₁), u₂)(x)| dx ≤ C (A ‖u_j‖_{X⁰} + B ‖u_j‖_{L²}) ‖u₂‖_{X⁰}` for the other input `j`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "L" => velocitySliceL2
local notation "J" => velocitySliceDissipation

/-- Fubini identifies the squared spatial norm of the ordinary velocity sections. -/
theorem AMUXY.JFA.lintegral_velocitySliceL2_sq {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    (∫⁻ x : V, L K f x ^ (2 : ℝ)) = eLpNorm f 2 volume ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl]
  simp_rw [ENNReal.rpow_natCast]
  rw [lintegral_congr_ae (ae_velocitySliceL2_sq hf hf₂ hfD), eLpNorm_two_sq]
  exact (lintegral_prod _ (hf.enorm.pow_const (2 : ℕ)).aemeasurable).symm

/-- Fubini identifies the squared spatial norm of the collision increments. -/
theorem AMUXY.JFA.lintegral_velocitySliceDissipation_sq {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    (∫⁻ x : V, J K f x ^ (2 : ℝ)) = sliceDissipation K f := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl]
  simp_rw [ENNReal.rpow_natCast]
  exact lintegral_congr_ae (ae_velocitySliceDissipation_sq hf hf₂ hfD)

/-- Ordinary section norms are measurable almost everywhere in position. -/
theorem AMUXY.JFA.aemeasurable_velocitySliceL2 {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    AEMeasurable (L K f) (volume : Measure V) := by
  have hc : Continuous (fun u : VelocityDissipationSpace K => u.toL2) :=
    (WithLp.continuous_fst 2 _ _).comp continuous_subtype_val
  have hm := hc.comp_aestronglyMeasurable (aestronglyMeasurable_phaseVelocitySlice hf hf₂ hfD)
  exact hm.enorm

/-- Collision increment norms are measurable almost everywhere in position. -/
theorem AMUXY.JFA.aemeasurable_velocitySliceDissipation {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    AEMeasurable (J K f) (volume : Measure V) := by
  have hc : Continuous (fun u : VelocityDissipationSpace K => u.val.snd) :=
    (WithLp.continuous_snd 2 _ _).comp continuous_subtype_val
  have hm := hc.comp_aestronglyMeasurable (aestronglyMeasurable_phaseVelocitySlice hf hf₂ hfD)
  exact hm.enorm

/-- The spatial product estimate with one pointwise square-integrable
velocity norm and the other two norms square-integrable in space:
`∫ a b c ≤ A (∫ b²)^{1/2} (∫ c²)^{1/2}` when `a ≤ A` almost everywhere. -/
theorem AMUXY.JFA.lintegral_three_mul_le {a b c : V → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (ha : ∀ᵐ x ∂(volume : Measure V), a x ≤ A)
    (hb : AEMeasurable b volume) (hc : AEMeasurable c volume) :
    (∫⁻ x : V, (a x * b x) * c x) ≤
      A * (∫⁻ x : V, b x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x : V, c x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  calc
    _ ≤ ∫⁻ x : V, A * (b x * c x) := by
      refine lintegral_mono_ae (ha.mono fun x hx => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_left hx _) _
    _ = A * ∫⁻ x : V, (b * c) x := lintegral_const_mul' _ _ hA
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hb
        hc) _

/-- Spatial Cauchy–Schwarz bound for a single Leibniz term in Proposition 4.3.
The pointwise bounds can be supplied on either slot, according to which
derivative leaves two spatial derivatives available. Here `‖·‖_{X⁰}` is
`(sliceDissipation K ·)^{1/2}`, and the constant comes from Theorem 1.2 in the soft range with
`γ > max(-3, -3/2 - 2s)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialCollisionIntegrand_bound
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : Fin 3 → Phase → ℝ),
      (∀ i, Measurable (u i)) → (∀ i, MemLp (u i) 2 volume) →
      (∀ i, sliceDissipation K (u i) ≠ ⊤) →
      ∀ (i j : Fin 3), ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      ∀ {A B : ℝ≥0∞}, A ≠ ⊤ → B ≠ ⊤ →
      (∀ᵐ x ∂(volume : Measure V), L K (u i) x ≤ A ∧ J K (u i) x ≤ B) →
        (∫⁻ x : V, ‖spatialCollisionIntegrand hK hγ (u 0) (u 1) (u 2) x‖ₑ) ≤
          C * (A * (sliceDissipation K (u j)) ^ (1 / 2 : ℝ) +
            B * eLpNorm (u j) 2 volume) * (sliceDissipation K (u 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := hK.exists_enorm_globalCollisionForm_le_unweighted hsoft hγ
  refine ⟨C, hC, fun u hm h₂ hD i j hij {A B} hA hB hab => ?_⟩
  let X (x : V) := L K (u i) x * J K (u j) x * J K (u 2) x
  let Y (x : V) := J K (u i) x * L K (u j) x * J K (u 2) x
  have hL (k : Fin 3) := aemeasurable_velocitySliceL2 (K := K) (hm k) (h₂ k) (hD k)
  have hJ (k : Fin 3) := aemeasurable_velocitySliceDissipation (hm k) (h₂ k) (hD k)
  have hX : AEMeasurable X volume := ((hL i).mul (hJ j)).mul (hJ 2)
  have hpoint (x : V) :
      ‖spatialCollisionIntegrand hK hγ (u 0) (u 1) (u 2) x‖ₑ ≤ C * (X x + Y x) := by
    refine (h ![velocitySlice K (u 0) x, velocitySlice K (u 1) x,
      velocitySlice K (u 2) x]).trans_eq ?_
    change C * (L K (u 0) x * J K (u 1) x + J K (u 0) x * L K (u 1) x) *
      J K (u 2) x = _
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [X, Y, add_mul, mul_assoc]
    · rw [mul_assoc C, add_mul]
      simp only [X, Y]
      ac_rfl
  have hX' := lintegral_three_mul_le hA (hab.mono fun _ hx => hx.1) (hJ j) (hJ 2)
  have hY' := lintegral_three_mul_le hB (hab.mono fun _ hx => hx.2) (hL j) (hJ 2)
  rw [lintegral_velocitySliceDissipation_sq (hm j) (h₂ j) (hD j),
    lintegral_velocitySliceDissipation_sq (hm 2) (h₂ 2) (hD 2)] at hX'
  rw [lintegral_velocitySliceL2_sq (hm j) (h₂ j) (hD j),
    lintegral_velocitySliceDissipation_sq (hm 2) (h₂ 2) (hD 2),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hY'
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hY'
  calc
    _ ≤ ∫⁻ x : V, C * (X x + Y x) := lintegral_mono hpoint
    _ = C * ((∫⁻ x : V, X x) + ∫⁻ x : V, Y x) := by
      rw [lintegral_const_mul' _ _ hC, lintegral_add_left' hX]
    _ ≤ _ := by
      rw [mul_assoc, add_mul]
      exact mul_le_mul_right (add_le_add hX' hY') _

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.FixedPairingCore

/-! # Density extension of the two linearized phase pairings

The linearized phase pairings of Section 4 of [AMUXY12] are first defined on the smooth compactly
supported core and bounded there in the two Hilbert norms that appear in Propositions 4.4–4.5 and
4.8. This file contains the abstract extension step: a bilinear form on a common core `U`, bounded
by `C ‖i f‖ ‖j g‖` for linear maps `i : U → X`, `j : U → Y` with dense range, extends uniquely to a
continuous bilinear form on `X × Y` with the same bound.

## Main results

* `exists_extend_phaseCoreBilinear`: the continuous extension, with the bound and the agreement
  `L (i f) (j g) = F f g`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Extend a phase-core bilinear form bounded in the two ambient Hilbert
norms, preserving the estimate and its values on test functions. If `‖F f g‖ ≤ C ‖i f‖ ‖j g‖`
and `i`, `j` have dense range, there is a continuous bilinear `L : X → Y → ℝ` with
`‖L x y‖ ≤ C ‖x‖ ‖y‖` and `L (i f) (j g) = F f g`. -/
theorem exists_extend_phaseCoreBilinear {U X Y : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : U →ₗ[ℝ] X) (j : U →ₗ[ℝ] Y)
    (hi : DenseRange i) (hj : DenseRange j)
    (F : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f g, ‖F f g‖ ≤ C * ‖i f‖ * ‖j g‖) :
    ∃ L : X →L[ℝ] Y →L[ℝ] ℝ,
      (∀ x y, ‖L x y‖ ≤ C * ‖x‖ * ‖y‖) ∧ ∀ f g, L (i f) (j g) = F f g := by
  let G (f : U) := (F f).extendOfNorm j
  have hG (f g : U) : G f (j g) = F f g :=
    LinearMap.extendOfNorm_eq hj ⟨C * ‖i f‖, hb f⟩ g
  let H : U →ₗ[ℝ] Y →L[ℝ] ℝ :=
    { toFun := G
      map_add' := fun f f' => ContinuousLinearMap.ext fun y =>
        congrFun (hj.equalizer (G (f + f')).continuous (G f + G f').continuous
          (funext fun g => by simp only [Function.comp_apply, hG, map_add,
            LinearMap.add_apply, add_apply])) y
      map_smul' := fun c f => ContinuousLinearMap.ext fun y =>
        congrFun (hj.equalizer (G (c • f)).continuous (c • G f).continuous
          (funext fun g => by simp only [Function.comp_apply, hG, map_smul,
            LinearMap.smul_apply, smul_apply])) y }
  have hH (f : U) : ‖H f‖ ≤ C * ‖i f‖ :=
    LinearMap.opNorm_extendOfNorm_le hj (by positivity) (hb f)
  let L := H.extendOfNorm i
  have hL (x : X) : ‖L x‖ ≤ C * ‖x‖ :=
    LinearMap.norm_extendOfNorm_apply_le (f := H) hi C hH x
  refine ⟨L, fun x y => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg y)), fun f g => ?_⟩
  change H.extendOfNorm i (i f) (j g) = _
  rw [LinearMap.extendOfNorm_eq hi ⟨C, hH⟩]
  exact hG f g

end KineticTheory.Boltzmann.AMUXY.JFA

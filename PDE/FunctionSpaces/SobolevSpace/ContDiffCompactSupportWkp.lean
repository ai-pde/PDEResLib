import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp

/-!
# `C¹_c(ℝᵈ)` functions as elements of `W^{1,p}(ℝᵈ)`

A continuously differentiable function `φ` with compact support on `ℝᵈ = Fin d → ℝ` defines an
element `Sobolev.contDiffElem p hφ hφc` of `W^{1,p}(ℝᵈ)` for every `p`, whose weak partial
derivatives are the classical ones (`Sobolev.weakDeriv_contDiffElem_ae`). The only input is the
compact-support integration by parts formula `∫ φ ∂ᵢψ = −∫ ∂ᵢφ ψ` for `ψ ∈ C_c^∞`
(`Sobolev.integral_mul_fderiv_eq_neg_of_contDiff`), which only needs `φ ∈ C¹_c`.

This complements `Sobolev.testElem` (`C_c^∞` test functions, any open `U`) and is used to feed
inequalities assumed on `W^{1,p}(ℝᵈ)` with `C¹_c` functions such as `|u|^γ`
(`pde_latex/PDE/FunctionSpaces/SobolevSpace/SobolevInequalities.tex`).
-/

open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-- **Integration by parts for `C¹_c` functions** on `ℝᵈ`: `∫ φ ∂_vψ = −∫ ∂_vφ ψ`. -/
theorem integral_mul_fderiv_eq_neg_of_contDiff {φ ψ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (v : Fin d → ℝ) :
    ∫ x, φ x * fderiv ℝ ψ x v = - ∫ x, fderiv ℝ φ x v * ψ x := by
  have hφdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hψdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hDφcont : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDψcont : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmulint : ∀ a b : (Fin d → ℝ) → ℝ, Continuous a → Continuous b →
      HasCompactSupport b → Integrable (fun x => a x * b x) volume := by
    intro a b ha hb hbs
    exact (ha.mul hb).integrable_of_hasCompactSupport hbs.mul_left
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact hmulint _ _ hDφcont hψ.continuous hψc
  · exact (hmulint _ _ hDψcont hφ.continuous hφc).congr
      (Filter.Eventually.of_forall fun x => by dsimp only; ring)
  · exact hmulint _ _ hφ.continuous hψ.continuous hψc
  · exact fun x _ => hφdiff.differentiableAt
  · exact fun x _ => hψdiff.differentiableAt

/-- **The weak derivative of a `C¹_c` class is classical**: if `f =ᵐ φ ∈ C¹_c(ℝᵈ)` and
`Df =ᵐ ∂ₛφ`, then `Df` is the order-one weak `s`-derivative of `f` on `ℝᵈ`. -/
theorem isWeakMultiDerivU_one_of_contDiff {f Df : Lp_locU d 1 Set.univ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (s : Fin 1 → Fin d)
    (hrep : ((f : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d Set.univ] φ)
    (hDrep : ((Df : (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d Set.univ] fun x => fderiv ℝ φ x (unitSeq s 0)) :
    IsWeakMultiDerivU Set.univ s f Df := by
  intro ψ hψ
  obtain ⟨hψcomp, -, hψsmooth⟩ := id hψ
  have hψc1 : ContDiff ℝ 1 ψ := hψsmooth.of_le (by exact_mod_cast le_top)
  have hμ : μU d Set.univ = volume := Measure.restrict_univ
  have hIBP := integral_mul_fderiv_eq_neg_of_contDiff hφ hφc hψc1 hψcomp (unitSeq s 0)
  calc ∫ x, (f : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d Set.univ
      = ∫ x, φ x * fderiv ℝ ψ x (unitSeq s 0) ∂μU d Set.univ := by
        refine integral_congr_ae (hrep.mono fun x hx => ?_)
        dsimp only
        rw [hx, iteratedFDeriv_one_apply, smul_eq_mul]
    _ = ∫ x, φ x * fderiv ℝ ψ x (unitSeq s 0) := by rw [hμ]
    _ = - ∫ x, fderiv ℝ φ x (unitSeq s 0) * ψ x := hIBP
    _ = - ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂μU d Set.univ := by
        have e : ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂μU d Set.univ
            = ∫ x, ψ x • fderiv ℝ φ x (unitSeq s 0) ∂μU d Set.univ :=
          integral_congr_ae (hDrep.mono fun x hx => by dsimp only; rw [hx])
        rw [e, hμ]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [smul_eq_mul, mul_comm]
    _ = (-1 : ℝ) ^ 1 • ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂μU d Set.univ := by
        rw [pow_one, neg_smul, one_smul]

/-- The class of `φ ∈ C¹_c(ℝᵈ)` lies in `W^{1,p}(ℝᵈ)` for every `p`. -/
theorem contDiffClass_mem_WkpU {p : ℝ≥0∞} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    testClass (U := Set.univ) hφ.continuous hφc ∈ WkpU d 1 p Set.univ isOpen_univ := by
  refine ⟨testClass_memLp hφ.continuous hφc, ?_⟩
  intro n hn s
  have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
  subst h1
  set j : Fin ((1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).pos⟩ with hj
  have hDc : Continuous fun x => fderiv ℝ φ x (unitSeq s j) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDcs : HasCompactSupport fun x => fderiv ℝ φ x (unitSeq s j) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (unitSeq s j)) rfl
  have hIs : IsWeakMultiDerivU Set.univ s (testClass (U := Set.univ) hφ.continuous hφc)
      (testClass (U := Set.univ) hDc hDcs) :=
    isWeakMultiDerivU_one_of_contDiff hφ hφc s (testClass_coe hφ.continuous hφc)
      (testClass_coe hDc hDcs)
  refine ⟨⟨testClass (U := Set.univ) hDc hDcs, hIs⟩, ?_⟩
  have huniq := WeakmultiderivU_unique isOpen_univ s (testClass (U := Set.univ) hφ.continuous hφc)
    ⟨testClass (U := Set.univ) hDc hDcs, hIs⟩ (testClass (U := Set.univ) hDc hDcs) hIs
  exact (memLp_congr_ae huniq).mpr (testClass_memLp hDc hDcs)

/-- A `C¹_c(ℝᵈ)` function as an element of `W^{1,p}(ℝᵈ)`. -/
noncomputable def contDiffElem (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : WkpU d 1 p Set.univ isOpen_univ :=
  ⟨testClass (U := Set.univ) hφ.continuous hφc, contDiffClass_mem_WkpU hφ hφc⟩

theorem contDiffElem_coe (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    (((contDiffElem p hφ hφc : WkpU d 1 p Set.univ isOpen_univ) : Lp_locU d 1 Set.univ) :
      (Fin d → ℝ) →ₘ[μU d Set.univ] ℝ) =ᵐ[μU d Set.univ] φ :=
  testClass_coe hφ.continuous hφc

/-- The weak partial derivatives of `contDiffElem` are the classical ones. -/
theorem weakDeriv_contDiffElem_ae (p : ℝ≥0∞) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (i : Fin d) :
    (WkpU.weakDeriv (contDiffElem p hφ hφc) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d Set.univ] fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hDc : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDcs : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) rfl
  have hIs : IsWeakMultiDerivU Set.univ (fun _ : Fin 1 => i) (contDiffElem p hφ hφc).val
      (testClass (U := Set.univ) hDc hDcs) :=
    isWeakMultiDerivU_one_of_contDiff hφ hφc (fun _ => i) (contDiffElem_coe p hφ hφc)
      (testClass_coe hDc hDcs)
  have huniq := WeakmultiderivU_unique isOpen_univ (fun _ : Fin 1 => i) (contDiffElem p hφ hφc).val
    (WkpU.hasWeakDeriv (contDiffElem p hφ hφc) 1 le_rfl (fun _ => i))
    (testClass (U := Set.univ) hDc hDcs) hIs
  exact huniq.trans (testClass_coe hDc hDcs)

end Sobolev

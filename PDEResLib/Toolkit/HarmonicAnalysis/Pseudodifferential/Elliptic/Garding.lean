import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Duality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Interpolation
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Boundedness.Sobolev
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.AsymptoticSum
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.SquareRoot

/-!
# Gårding's inequality

Let `a` be a symbol of order `m` whose values are operators on a finite-dimensional Hilbert space,
with

`Re ⟪a(x, ξ) u, u⟫ ≥ c ⟨ξ⟩^m ‖u‖²` for `‖ξ‖ ≥ R`.

Then for every `c' < c` and every `s ≤ m/2` there is a constant `C` with

`Re ⟨Op(a) u, u⟩ ≥ c' ‖u‖²_{H^{m/2}} − C ‖u‖²_{H^s}` for `u ∈ H^{m/2}`.

## Main results

* `IsSymbol.exists_garding_schwartz`: **Gårding's inequality** for Schwartz functions, with the
  pairing `∫ ⟪Op(a) f, f⟫ dx`.
* `IsSymbol.exists_garding`: **Gårding's inequality** for `u ∈ H^{m/2}`, with the pairing of
  `Op(a) u ∈ H^{−m/2}` and `u`.

## Implementation notes

The constants `c` and `c'` may be any real numbers. Let `c' < d < c`. The symbol
`(a + a^*)/2 − d ⟨ξ⟩^m`, changed for small `ξ`, has the principal part `b* b` for a symbol `b` of
order `m/2`, and the operator with the symbol `b^* # b` is nonnegative. The remaining terms have
order `m − 1` and are bounded by `‖u‖_{H^{m/2−1}} ‖u‖_{H^{m/2}}`. Interpolation absorbs them into
`(d − c') ‖u‖²_{H^{m/2}}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II.
-/

open MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap InnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  {m : ℝ} {a : E × E → F →L[ℂ] F}

/-! ### The square root of the symbol -/

/-- The symbol `⟨ξ⟩^m` times the identity. -/
private def weightSymbol (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (m : ℝ) :
    E × E → F →L[ℂ] F :=
  scalarSymbol F fun z ↦ ((bracket z.2 ^ m : ℝ) : ℂ)

omit [CompleteSpace F] [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] in
/-- The symbol `⟨ξ⟩^m` has order `m`. -/
private theorem isSymbol_weightSymbol (m : ℝ) :
    IsSymbol 1 0 m (weightSymbol F m : E × E → F →L[ℂ] F) :=
  ((isSymbol_bracket_rpow m).clm_comp Complex.ofRealCLM).scalarSymbol

omit [CompleteSpace F] [FiniteDimensional ℂ F] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ E] in
/-- The value of the symbol `⟨ξ⟩^m`. -/
private theorem weightSymbol_eq (m : ℝ) (z : E × E) :
    (weightSymbol F m z : F →L[ℂ] F) = bracket z.2 ^ m • 1 := by
  ext u
  exact Complex.coe_smul _ _

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- A symbol with `Re a ≥ c ⟨ξ⟩^m` for large `ξ` satisfies this bound for all `ξ` after the addition
of a smoothing symbol. -/
private theorem IsSymbol.exists_add_smoothing (ha : IsSymbol 1 0 m a) {c R : ℝ}
    (h : ∀ z : E × E, R ≤ ‖z.2‖ → ∀ u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (⟪a z u, u⟫_ℂ).re) :
    ∃ k : E × E → F →L[ℂ] F, IsSmoothingSymbol k ∧
      ∀ z u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (⟪(a z + k z) u, u⟫_ℂ).re := by
  obtain ⟨K, hK0, hK⟩ := ha.norm_le
  let ε : ℝ := (max R 1)⁻¹
  have hR : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hε : 0 < ε := inv_pos.2 hR
  let l : ℝ := K + |c|
  have hl : 0 ≤ l := add_nonneg hK0 (abs_nonneg c)
  let k : E × E → F →L[ℂ] F := fun z ↦
    l • (weightSymbol F m z - highFreqCutoff ε z.2 • weightSymbol F m z)
  have hk (z) (u : F) : (⟪k z u, u⟫_ℂ).re
      = l * (1 - highFreqCutoff ε z.2) * bracket z.2 ^ m * ‖u‖ ^ 2 := by
    have h1 : k z u = ((l * (1 - highFreqCutoff ε z.2) * bracket z.2 ^ m : ℝ) : ℂ) • u := by
      rw [Complex.coe_smul]
      simp only [k, weightSymbol_eq, smul_apply, sub_apply, one_apply_eq_self]
      module
    rw [h1, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) u)
  refine ⟨k, fun r ↦ ((isSymbol_weightSymbol m).sub_highFreqCutoff le_rfl le_rfl hε r).clm_comp
    (l • ContinuousLinearMap.id ℝ (F →L[ℂ] F)), fun z u ↦ ?_⟩
  have hb := bracket_rpow_nonneg z.2 m
  rw [add_apply, inner_add_left, Complex.add_re, hk]
  rcases le_or_gt R ‖z.2‖ with hz | hz
  · have h1 := h z hz u
    have h2 : 0 ≤ 1 - highFreqCutoff ε z.2 := sub_nonneg.2 (highFreqCutoff_le_one _ _)
    have h3 : 0 ≤ l * (1 - highFreqCutoff ε z.2) * bracket z.2 ^ m * ‖u‖ ^ 2 := by positivity
    linarith
  · rw [highFreqCutoff_eq_zero, sub_zero, mul_one]
    · have h1 : |(⟪a z u, u⟫_ℂ).re| ≤ K * bracket z.2 ^ m * ‖u‖ ^ 2 := by
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((a z).le_of_opNorm_le (hK z) u) (norm_nonneg u)
      have h2 : c * (bracket z.2 ^ m * ‖u‖ ^ 2) ≤ |c| * (bracket z.2 ^ m * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have h3 := neg_le_of_abs_le h1
      have h4 : l * bracket z.2 ^ m * ‖u‖ ^ 2 = K * bracket z.2 ^ m * ‖u‖ ^ 2
          + |c| * (bracket z.2 ^ m * ‖u‖ ^ 2) := by simp only [l]; ring
      linarith
    · rw [norm_smul, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hR, mul_one]
      exact hz.le.trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
/-- If `Re a ≥ c ⟨ξ⟩^m` everywhere and `d < c`, then `a + a* − 2 d ⟨ξ⟩^m = 2 b* b` for a symbol
`b` of order `m/2`. -/
private theorem IsSymbol.exists_adjoint_comp_self (ha : IsSymbol 1 0 m a) {c d : ℝ} (hd : d < c)
    (h : ∀ z u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (⟪a z u, u⟫_ℂ).re) :
    ∃ b : E × E → F →L[ℂ] F, IsSymbol 1 0 (m / 2) b ∧ ∀ z,
      (2 : ℝ) • (ContinuousLinearMap.adjoint (b z) ∘L b z)
        = a z + ContinuousLinearMap.adjoint (a z) - (2 * d) • weightSymbol F m z := by
  let H : E × E → F →L[ℂ] F := fun z ↦ a z + ContinuousLinearMap.adjoint (a z)
  have hH : IsSymbol 1 0 m H := ha.add ha.adjoint
  let T : E × E → F →L[ℂ] F := fun z ↦ (2⁻¹ : ℝ) • (bracket z.2 ^ (-m) • H z) - d • 1
  have hT : IsSymbol 1 0 0 T := by
    have h1 := (isSymbol_bracket_rpow (-m)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hH
    rw [neg_add_cancel] at h1
    exact (h1.clm_comp ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (F →L[ℂ] F))).sub (isSymbol_const _)
  have hsa (z) : IsSelfAdjoint (T z) := by
    refine IsSelfAdjoint.sub ?_ ((IsSelfAdjoint.all d).smul (.one _))
    exact (IsSelfAdjoint.all _).smul
      ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.add_star_self (a z)))
  have hpos (z) (u : F) : (c - d) * ‖u‖ ^ 2 ≤ (⟪T z u, u⟫_ℂ).re := by
    have h1 : (⟪H z u, u⟫_ℂ).re = 2 * (⟪a z u, u⟫_ℂ).re := by
      rw [add_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ← inner_conj_symm u (a z u), Complex.add_re, Complex.conj_re, two_mul]
    have h2 : T z u = ((2⁻¹ * bracket z.2 ^ (-m) : ℝ) : ℂ) • H z u - (d : ℂ) • u := by
      rw [Complex.coe_smul, Complex.coe_smul, mul_smul]
      rfl
    have h3 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    rw [h2, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1, h3]
    have h4 := mul_le_mul_of_nonneg_left (h z u) (bracket_rpow_nonneg z.2 (-m))
    have h5 : bracket z.2 ^ (-m) * bracket z.2 ^ m = 1 := by
      rw [← Real.rpow_add (bracket_pos _), neg_add_cancel, Real.rpow_zero]
    have h6 : bracket z.2 ^ (-m) * (c * bracket z.2 ^ m * ‖u‖ ^ 2) = c * ‖u‖ ^ 2 := by
      linear_combination c * ‖u‖ ^ 2 * h5
    linarith
  obtain ⟨b, hb, hbs, hbT⟩ := hT.exists_sqrt hsa (sub_pos.2 hd) hpos
  refine ⟨fun z ↦ bracket z.2 ^ (m / 2) • b z, ?_, fun z ↦ ?_⟩
  · simpa using (isSymbol_bracket_rpow (m / 2)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hb
  · have h1 : ContinuousLinearMap.adjoint (bracket z.2 ^ (m / 2) • b z)
        = bracket z.2 ^ (m / 2) • b z := ((IsSelfAdjoint.all _).smul (hbs z)).star_eq
    have h2 : (bracket z.2 ^ (m / 2) • b z) ∘L (bracket z.2 ^ (m / 2) • b z)
        = bracket z.2 ^ m • T z := by
      rw [← hbT z]
      refine (smul_mul_smul_comm _ (b z) _ (b z)).trans ?_
      rw [← Real.rpow_add (bracket_pos _), add_halves]
      rfl
    have h5 : bracket z.2 ^ m * bracket z.2 ^ (-m) = 1 := by
      rw [← Real.rpow_add (bracket_pos _), add_neg_cancel, Real.rpow_zero]
    rw [h1, h2, weightSymbol_eq]
    simp only [T, smul_sub, smul_smul]
    congr 1
    · rw [show 2 * (bracket z.2 ^ m * (2⁻¹ * bracket z.2 ^ (-m))) = (1 : ℝ) by
        linear_combination h5, one_smul]
    · congr 1
      ring

/-! ### The inequality for Schwartz functions -/

variable [MeasurableSpace E] [BorelSpace E]

/-- `Op(a) f` for a Schwartz function `f`, as an element of the Sobolev spaces: the estimate
`‖Op(a) f‖_{H^t} ≤ C ‖f‖_{H^s}` for `t ≤ s − m`. -/
theorem IsSymbol.exists_norm_ofSchwartz_pseudodiffOp_le (ha : IsSymbol 1 0 m a) {s t : ℝ}
    (hst : t ≤ s - m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, F),
      ‖(BesselPotentialSpace.ofSchwartz (pseudodiffOp a f) : BesselPotentialSpace E F t 2)‖
        ≤ C * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖ := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_pseudodiffOpDistrib_le hst
  refine ⟨C, hC0, fun f ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC (f : 𝓢'(E, F)) (f.memSobolev)
  refine le_of_eq_of_le (congrArg norm (BesselPotentialSpace.ext ?_)) h2
  rw [BesselPotentialSpace.toDistribution_ofSchwartz,
    BesselPotentialSpace.toDistribution_ofMemSobolev, pseudodiffOpDistrib_coe ha]

/-- `∫ ⟪Op(⟨ξ⟩^m) f, f⟫ dx = ‖f‖²_{H^{m/2}}`. -/
private theorem integral_inner_weightSymbol (m : ℝ) (f : 𝓢(E, F)) :
    ∫ x, ⟪pseudodiffOp (weightSymbol F m) f x, f x⟫_ℂ
      = ((‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2)‖ ^ 2 : ℝ)
        : ℂ) := by
  have h1 : BesselPotentialSpace.besselLp (BesselPotentialSpace.ofSchwartz
      (pseudodiffOp (weightSymbol F m) f) : BesselPotentialSpace E F (-(m / 2)) 2)
      = BesselPotentialSpace.besselLp
        (BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2) := by
    rw [BesselPotentialSpace.besselLp_eq_iff, BesselPotentialSpace.toDistribution_ofSchwartz,
      ← pseudodiffOpDistrib_coe (isSymbol_weightSymbol m), weightSymbol,
      pseudodiffOpDistrib_bracket_rpow, besselPotential_besselPotential_apply,
      ← BesselPotentialSpace.besselPotential_toDistribution,
      BesselPotentialSpace.toDistribution_ofSchwartz]
    congr 2
    ring
  rw [← BesselPotentialSpace.dualPairing_ofSchwartz (neg_add_cancel (m / 2)),
    BesselPotentialSpace.dualPairing, h1, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The quadratic form `f ↦ Re ∫ ⟪Op(a) f, f⟫ dx`. -/
private def quadForm (a : E × E → F →L[ℂ] F) (f : 𝓢(E, F)) : ℝ :=
  (∫ x, ⟪pseudodiffOp a f x, f x⟫_ℂ).re

omit [FiniteDimensional ℂ F] in
/-- The quadratic form as an inner product in `L²`. -/
private theorem quadForm_eq (a : E × E → F →L[ℂ] F) (f : 𝓢(E, F)) :
    quadForm a f = (⟪(pseudodiffOp a f).toLp 2 (volume : Measure E), f.toLp 2⟫_ℂ).re := by
  rw [quadForm, SchwartzMap.inner_toL2_toL2_eq (μ := volume)]

omit [FiniteDimensional ℂ F] in
/-- The quadratic form is additive in the symbol. -/
private theorem quadForm_add {b : E × E → F →L[ℂ] F} (ha : IsSymbol 1 0 m a)
    (hb : IsSymbol 1 0 m b) (f : 𝓢(E, F)) :
    quadForm (fun z ↦ a z + b z) f = quadForm a f + quadForm b f := by
  have h (g : 𝓢(E, F)) : g.toLp 2 = SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E) g := rfl
  simp only [quadForm_eq, pseudodiffOp_add ha hb, add_apply, h, map_add, inner_add_left,
    Complex.add_re]

omit [FiniteDimensional ℂ F] in
/-- The quadratic form is homogeneous in the symbol. -/
private theorem quadForm_smul (ha : IsSymbol 1 0 m a) (r : ℝ) (f : 𝓢(E, F)) :
    quadForm (fun z ↦ r • a z) f = r * quadForm a f := by
  have h1 : pseudodiffOp (fun z ↦ r • a z) f = (r : ℂ) • pseudodiffOp a f := by
    ext x
    refine Eq.trans ?_ (pseudodiffOp_clm_comp_apply ((r : ℂ) • ContinuousLinearMap.id ℂ F) ha f x)
    congr 3
  have h (g : 𝓢(E, F)) : g.toLp 2 = SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E) g := rfl
  rw [quadForm_eq, quadForm_eq, h1, h, map_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rfl

omit [FiniteDimensional ℂ F] in
/-- The operators with the symbols `a` and `a^*` have the same quadratic form. -/
private theorem quadForm_symbolAdjoint (ha : IsSymbol 1 0 m a) (f : 𝓢(E, F)) :
    quadForm (symbolAdjoint a) f = quadForm a f := by
  rw [quadForm, ← integral_inner_pseudodiffOp ha, quadForm, ← Complex.conj_re, ← integral_conj]
  simp only [inner_conj_symm]

/-- The quadratic form of a symbol of order `m − 1` is bounded by
`C ‖f‖_{H^{m/2−1}} ‖f‖_{H^{m/2}}`. -/
private theorem IsSymbol.exists_abs_quadForm_le (ha : IsSymbol 1 0 (m - 1) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, F), |quadForm a f|
      ≤ C * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2 - 1) 2)‖
        * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2)‖ := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_ofSchwartz_pseudodiffOp_le (s := m / 2 - 1)
    (t := -(m / 2)) (by linarith)
  refine ⟨C, hC0, fun f ↦ ?_⟩
  rw [quadForm, ← BesselPotentialSpace.dualPairing_ofSchwartz (neg_add_cancel (m / 2))]
  refine (Complex.abs_re_le_norm _).trans
    ((BesselPotentialSpace.norm_dualPairing_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (hC f) (norm_nonneg _)

omit [FiniteDimensional ℂ F] in
/-- The quadratic form of `b^* # b` is nonnegative. -/
private theorem IsSymbol.quadForm_symbolComp_nonneg {b : E × E → F →L[ℂ] F}
    (hb : IsSymbol 1 0 m b) (f : 𝓢(E, F)) :
    0 ≤ quadForm (PDEResLib.symbolComp (PDEResLib.symbolAdjoint b) b) f := by
  rw [quadForm, ← hb.norm_pseudodiffOp_sq f, Complex.ofReal_re]
  exact sq_nonneg _

/-- Gårding's inequality with an error of lower order. -/
private theorem IsSymbol.exists_quadForm_ge (ha : IsSymbol 1 0 m a) {c d R : ℝ} (hd : d < c)
    (h : ∀ z : E × E, R ≤ ‖z.2‖ → ∀ u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (⟪a z u, u⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, F),
      d * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2)‖ ^ 2
        ≤ quadForm a f
          + C * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2 - 1) 2)‖
            * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2)‖ := by
  obtain ⟨k, hk, hak⟩ := ha.exists_add_smoothing h
  obtain ⟨b, hb, hab⟩ := (ha.add (hk m)).exists_adjoint_comp_self hd hak
  let B := PDEResLib.symbolComp (PDEResLib.symbolAdjoint b) b
  have hB : IsSymbol 1 0 m B := by simpa using hb.symbolAdjoint.symbolComp hb
  let W : E × E → F →L[ℂ] F := weightSymbol F m
  have hW : IsSymbol 1 0 m W := isSymbol_weightSymbol m
  have smul {n r : ℝ} {p : E × E → F →L[ℂ] F} (hp : IsSymbol 1 0 n p) :
      IsSymbol 1 0 n fun z ↦ r • p z :=
    hp.clm_comp (r • ContinuousLinearMap.id ℝ (F →L[ℂ] F))
  -- The error of lower order.
  let r : E × E → F →L[ℂ] F := fun z ↦
    (2 : ℝ) • (B z - ContinuousLinearMap.adjoint (b z) ∘L b z)
      + (k z + ContinuousLinearMap.adjoint (k z))
      - (PDEResLib.symbolAdjoint a z - ContinuousLinearMap.adjoint (a z))
  have hr : IsSymbol 1 0 (m - 1) r := by
    have h1 := hb.symbolComp_symbolAdjoint_sub
    rw [add_halves] at h1
    exact ((smul h1).add ((hk _).add (hk _).adjoint)).sub ha.symbolAdjoint_sub
  have hr' : IsSymbol 1 0 m r := hr.mono (sub_one_lt m).le
  -- The identity `2 b^* # b + 2 d ⟨ξ⟩^m = a + a^* + r`.
  have hid : (fun z ↦ (2 : ℝ) • B z + (2 * d) • W z)
      = fun z ↦ a z + PDEResLib.symbolAdjoint a z + r z := by
    ext z : 1
    have h1 := hab z
    simp only [r, W, smul_sub, h1, map_add]
    abel
  obtain ⟨C, hC0, hC⟩ := hr.exists_abs_quadForm_le
  refine ⟨C, hC0, fun f ↦ ?_⟩
  have h1 : quadForm _ f = quadForm _ f := congrArg (fun p ↦ quadForm p f) hid
  rw [quadForm_add (smul hB) (smul hW), quadForm_smul hB, quadForm_smul hW,
    quadForm_add (ha.add ha.symbolAdjoint) hr', quadForm_add ha ha.symbolAdjoint,
    quadForm_symbolAdjoint ha] at h1
  have h2 : quadForm W f = ‖(BesselPotentialSpace.ofSchwartz f :
      BesselPotentialSpace E F (m / 2) 2)‖ ^ 2 := by
    rw [quadForm, integral_inner_weightSymbol, Complex.ofReal_re]
  have h3 : 0 ≤ quadForm B f := hb.quadForm_symbolComp_nonneg f
  have h4 := (le_abs_self _).trans (hC f)
  have h5 := (abs_nonneg _).trans (hC f)
  rw [h2] at h1
  linarith

/-- **Gårding's inequality** for Schwartz functions: let `a` be a symbol of order `m` with
`Re ⟪a(x, ξ) u, u⟫ ≥ c ⟨ξ⟩^m ‖u‖²` for `‖ξ‖ ≥ R`. Then for `c' < c` and `s ≤ m/2` there is a
constant `C` with `c' ‖f‖²_{H^{m/2}} ≤ Re ∫ ⟪Op(a) f, f⟫ dx + C ‖f‖²_{H^s}`. -/
theorem IsSymbol.exists_garding_schwartz (ha : IsSymbol 1 0 m a) {c c' R s : ℝ}
    (h : ∀ z : E × E, R ≤ ‖z.2‖ → ∀ u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (⟪a z u, u⟫_ℂ).re)
    (hc : c' < c) (hs : s ≤ m / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, F),
      c' * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2)‖ ^ 2
        ≤ (∫ x, ⟪pseudodiffOp a f x, f x⟫_ℂ).re
          + C * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖ ^ 2 := by
  obtain ⟨d, hd', hd⟩ := exists_between hc
  obtain ⟨C, hC0, hC⟩ := ha.exists_quadForm_ge hd h
  -- The lower order term is absorbed: `C ε = (d − c')/2`.
  let η : ℝ := (d - c') / 2
  have hη : 0 < η := half_pos (sub_pos.2 hd')
  let ε : ℝ := η / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hε : 0 < ε := div_pos hη hC1
  have hCε : C * ε ≤ η := by
    have h1 : (C + 1) * ε = η := mul_div_cancel₀ _ hC1.ne'
    linarith
  obtain ⟨D, hD0, hD⟩ := BesselPotentialSpace.exists_norm_inclusion_le_add (E := E) (F := F)
    (sub_one_lt (m / 2)) hs hε
  refine ⟨(C * D) ^ 2 / (4 * η), by positivity, fun f ↦ ?_⟩
  have h1 := hD (BesselPotentialSpace.ofSchwartz f)
  rw [BesselPotentialSpace.inclusion_ofSchwartz, BesselPotentialSpace.inclusion_ofSchwartz] at h1
  have h2 := hC f
  rw [quadForm] at h2
  set X := ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (m / 2) 2)‖
  set Y := ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖
  have hX : 0 ≤ X := norm_nonneg _
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) hX
  have h4 := mul_le_mul_of_nonneg_right hCε (sq_nonneg X)
  have h5 : C * D * Y * X ≤ η * X ^ 2 + (C * D) ^ 2 / (4 * η) * Y ^ 2 := by
    have h6 : 0 ≤ (2 * η * X - C * D * Y) ^ 2 / (4 * η) := by positivity
    have h7 : (2 * η * X - C * D * Y) ^ 2 / (4 * η)
        = η * X ^ 2 - C * D * Y * X + (C * D) ^ 2 / (4 * η) * Y ^ 2 := by
      field_simp
      ring
    linarith
  have h8 : d = c' + 2 * η := by simp only [η]; ring
  rw [h8] at h2
  linarith

/-! ### The inequality in `H^{m/2}` -/

/-- **Gårding's inequality**: let `a` be a symbol of order `m` with
`Re ⟪a(x, ξ) u, u⟫ ≥ c ⟨ξ⟩^m ‖u‖²` for `‖ξ‖ ≥ R`. Then for `c' < c` and `s ≤ m/2` there is a
constant `C` with `c' ‖u‖²_{H^{m/2}} ≤ Re ⟨Op(a) u, u⟩ + C ‖u‖²_{H^s}` for `u ∈ H^{m/2}`. Here
`⟨Op(a) u, u⟩` is the pairing of `H^{−m/2}` and `H^{m/2}`. -/
theorem IsSymbol.exists_garding (ha : IsSymbol 1 0 m a) {c c' R s : ℝ}
    (h : ∀ z : E × E, R ≤ ‖z.2‖ → ∀ u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (⟪a z u, u⟫_ℂ).re)
    (hc : c' < c) (hs : s ≤ m / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BesselPotentialSpace E F (m / 2) 2,
      c' * ‖u‖ ^ 2 ≤ (BesselPotentialSpace.dualPairing (ha.sobolevCLM (m / 2) u) u).re
        + C * ‖BesselPotentialSpace.inclusion F hs u‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_garding_schwartz h hc hs
  refine ⟨C, hC0, fun u ↦ ?_⟩
  refine (BesselPotentialSpace.denseRange_ofSchwartz (E := E) (F := F) (s := m / 2) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun u ↦ c' * ‖u‖ ^ 2
      ≤ (BesselPotentialSpace.dualPairing (ha.sobolevCLM (m / 2) u) u).re
        + C * ‖BesselPotentialSpace.inclusion F hs u‖ ^ 2) u (isClosed_le ?_ ?_) fun f ↦ ?_
  · exact continuous_const.mul (continuous_norm.pow 2)
  · refine (Complex.continuous_re.comp (BesselPotentialSpace.continuous_dualPairing.comp
      ((ha.sobolevCLM (m / 2)).continuous.prodMk continuous_id))).add ?_
    exact continuous_const.mul ((BesselPotentialSpace.inclusion F hs).continuous.norm.pow 2)
  · have h1 : ha.sobolevCLM (m / 2) (BesselPotentialSpace.ofSchwartz f)
        = BesselPotentialSpace.ofSchwartz (pseudodiffOp a f) := by
      refine BesselPotentialSpace.ext ?_
      rw [ha.toDistribution_sobolevCLM, BesselPotentialSpace.toDistribution_ofSchwartz,
        BesselPotentialSpace.toDistribution_ofSchwartz, pseudodiffOpDistrib_coe ha]
    rw [h1, BesselPotentialSpace.dualPairing_ofSchwartz (by ring),
      BesselPotentialSpace.inclusion_ofSchwartz]
    exact hC f

end PDEResLib

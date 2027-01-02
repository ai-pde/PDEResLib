import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Boundedness.L2Negative

/-!
# Boundedness of pseudodifferential operators on `L²`

A pseudodifferential operator with a symbol of type `(1, 0)` and order `0` satisfies
`‖Op(a) f‖_{L²} ≤ C ‖f‖_{L²}` for Schwartz functions `f`, and extends to a bounded operator on `L²`.

## Main definitions

* `IsL2Bounded.toL2`: the extension to `L²` of an operator with an `L²` bound.

## Main results

* `IsSymbol.isL2Bounded`: **the `L²` bound for symbols of order `0`**.
* `IsL2Bounded.toL2_toLp`: the extension agrees with the operator on Schwartz functions.

## Implementation notes

For scalar symbols the proof is Hörmander's square root argument. If `|a| < M`, then
`c = √(M² − |a|²)` is a symbol of order `0`, and `M² − a^* # a − c^* # c` has order `−1`. Since
symbols of negative order define bounded operators, `‖Op(a) f‖² + ‖Op(c) f‖² ≤ C ‖f‖²`. Symbols
with values in a finite-dimensional space of operators are sums of scalar symbols times constant
operators.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.11.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Real ENNReal

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### Scalar symbols -/

section Scalar

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {m : ℝ} {a : E × E → F →L[ℂ] G}

/-- The leading term of `a^* # a` is `a(x, ξ)* a(x, ξ)`. -/
theorem IsSymbol.symbolComp_symbolAdjoint_sub (ha : IsSymbol 1 0 m a) :
    IsSymbol 1 0 (m + m - 1) fun z ↦ PDEResLib.symbolComp (PDEResLib.symbolAdjoint a) a z
      - ContinuousLinearMap.adjoint (a z) ∘L a z := by
  have h1 := ha.symbolAdjoint.symbolComp_sub_mul ha
  have h2 := ha.symbolAdjoint_sub.bilinear (compBilin F G F) ha
  have h3 : m - 1 + m = m + m - 1 := by ring
  rw [h3] at h2
  have h4 := h1.add h2
  simp only [compBilin_apply, ContinuousLinearMap.sub_comp, sub_add_sub_cancel] at h4
  exact h4

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `√(M² − |a|²)` is a symbol of order `0`, if `|a| ≤ K < M`. -/
private theorem IsSymbol.sqrt_sub_sq {a : E × E → ℂ} (ha : IsSymbol 1 0 0 a) {K M : ℝ}
    (hK : ∀ z, ‖a z‖ ≤ K) (hKM : K < M) :
    IsSymbol 1 0 0 fun z ↦ ((√(M ^ 2 - ‖a z‖ ^ 2) : ℝ) : ℂ) := by
  have hφ : ContDiffOn ℝ ∞ (fun w : ℂ ↦ ((√(M ^ 2 - ‖w‖ ^ 2) : ℝ) : ℂ)) (Metric.ball 0 M) := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.sqrt ?_ fun w hw ↦ ?_)
    · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
    · rw [mem_ball_zero_iff] at hw
      have := norm_nonneg w
      nlinarith
  exact ha.comp_contDiffOn (φ := fun w : ℂ ↦ ((√(M ^ 2 - ‖w‖ ^ 2) : ℝ) : ℂ)) Metric.isOpen_ball
    (isCompact_closedBall 0 K) (Metric.closedBall_subset_ball hKM) hφ
    fun z ↦ mem_closedBall_zero_iff.2 (hK z)

/-- If `a` and `b` are scalar symbols of order zero with `|a|² + |b|² = M²`, then
`‖Op(a)f‖² + ‖Op(b)f‖² ≤ (M² + C) ‖f‖²` in `L²`. -/
private theorem IsSymbol.exists_norm_sq_add_norm_sq_le {a b : E × E → ℂ} (ha : IsSymbol 1 0 0 a)
    (hb : IsSymbol 1 0 0 b) {M : ℝ} (h : ∀ z, ‖a z‖ ^ 2 + ‖b z‖ ^ 2 = M ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, F), ‖(pseudodiffOp (PDEResLib.scalarSymbol F a) f).toLp 2‖ ^ 2
      + ‖(pseudodiffOp (PDEResLib.scalarSymbol F b) f).toLp 2‖ ^ 2
        ≤ (M ^ 2 + C) * ‖f.toLp 2‖ ^ 2 := by
  let A := PDEResLib.scalarSymbol F a
  let S := PDEResLib.scalarSymbol F b
  have hA : IsSymbol 1 0 0 A := ha.scalarSymbol
  have hS : IsSymbol 1 0 0 S := hb.scalarSymbol
  let A₂ := PDEResLib.symbolComp (PDEResLib.symbolAdjoint A) A
  let S₂ := PDEResLib.symbolComp (PDEResLib.symbolAdjoint S) S
  have hA₂ : IsSymbol 1 0 (0 + 0) A₂ := hA.symbolAdjoint.symbolComp hA
  have hS₂ : IsSymbol 1 0 (0 + 0) S₂ := hS.symbolAdjoint.symbolComp hS
  let k : ℂ := ((M ^ 2 : ℝ) : ℂ)
  let I : F →L[ℂ] F := ContinuousLinearMap.id ℂ F
  let R : E × E → F →L[ℂ] F := fun z ↦ A₂ z + S₂ z - k • I
  have hR : IsSymbol 1 0 (-1) R := by
    have h1 := hA.symbolComp_symbolAdjoint_sub.add hS.symbolComp_symbolAdjoint_sub
    rw [show (0 : ℝ) + 0 - 1 = -1 by norm_num] at h1
    convert h1 using 2 with z
    have h2 (w : ℂ) : ContinuousLinearMap.adjoint (w • I) ∘L (w • I)
        = ((‖w‖ ^ 2 : ℝ) : ℂ) • I := by
      simp [I, map_smulₛₗ, smul_smul, Complex.mul_conj']
    rw [sub_add_sub_comm]
    refine congrArg (A₂ z + S₂ z - ·) (Eq.trans ?_ (congrArg₂ (· + ·) (h2 (a z)) (h2 (b z))).symm)
    rw [← add_smul, ← Complex.ofReal_add, h]
  obtain ⟨C, hC0, hC⟩ := hR.isL2Bounded_of_neg (by norm_num)
  refine ⟨C, hC0, fun f ↦ ?_⟩
  -- The identity for the quadratic forms.
  have hop : pseudodiffOp R f = pseudodiffOp A₂ f + pseudodiffOp S₂ f - k • f := by
    have h1 : pseudodiffOp (fun _ : E × E ↦ k • I) f = k • f := by
      ext x
      have h2 := pseudodiffOp_clm_comp_apply (k • I)
        (isSymbol_const (ρ := 1) (δ := 0) (E := E) I) f x
      rwa [pseudodiffOp_id] at h2
    refine (congrArg (fun T ↦ T f) (pseudodiffOp_sub (hA₂.add hS₂)
      (by simpa using isSymbol_const (k • I)))).trans ?_
    rw [sub_apply, h1, pseudodiffOp_add hA₂ hS₂, add_apply]
  let L := SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)
  have hin (g : 𝓢(E, F)) : ∫ x, ⟪g x, f x⟫_ℂ = ⟪L g, L f⟫_ℂ :=
    (SchwartzMap.inner_toL2_toL2_eq g f volume).symm
  have h3 : ⟪L (pseudodiffOp R f), L f⟫_ℂ = ((‖(pseudodiffOp A f).toLp 2‖ ^ 2
      + ‖(pseudodiffOp S f).toLp 2‖ ^ 2 - M ^ 2 * ‖f.toLp 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [hop, map_sub, map_add, map_smul, inner_sub_left, inner_add_left,
      ← (hA.norm_pseudodiffOp_sq f).trans (hin _), ← (hS.norm_pseudodiffOp_sq f).trans (hin _),
      inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp only [k, Complex.conj_ofReal]
    push_cast
    rfl
  have h4 : ‖⟪L (pseudodiffOp R f), L f⟫_ℂ‖ ≤ C * ‖f.toLp 2‖ * ‖f.toLp 2‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC f) (norm_nonneg _))
  rw [h3, Complex.norm_real] at h4
  linarith [(le_abs_self _).trans h4]

/-- **The `L²` bound for scalar symbols of order `0`**, acting on functions with values in a Hilbert
space. -/
theorem IsSymbol.isL2Bounded_scalarSymbol {a : E × E → ℂ} (ha : IsSymbol 1 0 0 a) :
    IsL2Bounded (pseudodiffOp (PDEResLib.scalarSymbol F a)) := by
  obtain ⟨K, hK0, hK⟩ := ha.norm_le
  simp only [Real.rpow_zero, mul_one] at hK
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_sq_add_norm_sq_le (F := F)
    (ha.sqrt_sub_sq hK (lt_add_one K)) (M := K + 1) fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt
        (by nlinarith [norm_nonneg (a z), hK z]), add_sub_cancel]
  refine ⟨√((K + 1) ^ 2 + C), Real.sqrt_nonneg _, fun f ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (f.toLp 2 volume)), ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hC f))

end Scalar

/-! ### Symbols with values in operators -/

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace F] [CompleteSpace G] in
/-- Composition with a constant operator on the values preserves the `L²` bound. -/
theorem IsL2Bounded.clm_comp {T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)} (hT : IsL2Bounded T) (L : F →L[ℂ] G)
    {S : 𝓢(E, F) →L[ℂ] 𝓢(E, G)} (hS : ∀ f x, S f x = L (T f x)) : IsL2Bounded S := by
  obtain ⟨C, hC0, hC⟩ := hT
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC0, fun f ↦ ?_⟩
  rw [mul_assoc]
  refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_) (mul_le_mul_of_nonneg_left (hC f)
    (norm_nonneg L))
  filter_upwards [(S f).coeFn_toLp two_ne_zero, (T f).coeFn_toLp two_ne_zero] with x h1 h2
  rw [h1, h2, hS]
  exact L.le_opNorm _

/-- **The `L²` bound for symbols of order `0`** with values in the operators between
finite-dimensional spaces. -/
theorem IsSymbol.isL2Bounded [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    {a : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 0 a) : IsL2Bounded (pseudodiffOp a) := by
  let b := Module.finBasis ℂ (F →L[ℂ] G)
  -- The coordinates of `a` are scalar symbols.
  let a₀ (j) (z : E × E) : ℂ := LinearMap.toContinuousLinearMap (b.coord j) (a z)
  have ha₀ (j) : IsSymbol 1 0 0 (a₀ j) :=
    ha.clm_comp ((LinearMap.toContinuousLinearMap (b.coord j)).restrictScalars ℝ)
  have hcomp (j) : IsSymbol 1 0 0 fun z ↦ b j ∘L PDEResLib.scalarSymbol F (a₀ j) z := by
    have h := (isSymbol_const (E := E) (b j)).bilinear (compBilin F F G) (ha₀ j).scalarSymbol
    rw [add_zero] at h
    exact h
  have h1 : a = fun z ↦ ∑ j, b j ∘L PDEResLib.scalarSymbol F (a₀ j) z := by
    ext z : 1
    refine (b.sum_repr (a z)).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    ext v
    simp [PDEResLib.scalarSymbol, a₀]
  rw [h1, pseudodiffOp_sum fun j _ ↦ hcomp j]
  exact IsL2Bounded.sum fun j _ ↦ (ha₀ j).isL2Bounded_scalarSymbol.clm_comp (b j)
    fun f x ↦ pseudodiffOp_clm_comp_apply (b j) (ha₀ j).scalarSymbol f x

/-- Symbols of nonpositive order define operators that are bounded on `L²`. -/
theorem IsSymbol.isL2Bounded_of_nonpos [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] {m : ℝ}
    {a : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 m a) (hm : m ≤ 0) : IsL2Bounded (pseudodiffOp a) :=
  (ha.mono hm).isL2Bounded

/-! ### The extension to `L²` -/

/-- **The extension to `L²`** of an operator on Schwartz functions with an `L²` bound. -/
def IsL2Bounded.toL2 {T : 𝓢(E, F) →L[ℂ] 𝓢(E, G)} (_hT : IsL2Bounded T) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp G 2 (volume : Measure E) :=
  ((SchwartzMap.toLpCLM ℂ G 2 volume ∘L T).toLinearMap).extendOfNorm
    (SchwartzMap.toLpCLM ℂ F 2 volume).toLinearMap

omit [CompleteSpace F] in
/-- The extension agrees with the operator on Schwartz functions. -/
theorem IsL2Bounded.toL2_toLp {T : 𝓢(E, F) →L[ℂ] 𝓢(E, G)} (hT : IsL2Bounded T) (f : 𝓢(E, F)) :
    hT.toL2 (f.toLp 2) = (T f).toLp 2 := by
  obtain ⟨C, hC0, hC⟩ := id hT
  exact LinearMap.extendOfNorm_eq
    (f := (SchwartzMap.toLpCLM ℂ G 2 (volume : Measure E) ∘L T).toLinearMap)
    (e := (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top) ⟨C, hC⟩ f

end PDEResLib

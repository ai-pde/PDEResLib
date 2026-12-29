import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Boundedness.L2Negative
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Pseudolocality

/-!
# Kernels of pseudodifferential operators

An operator with a smoothing symbol `r` has the kernel `k(x, x − y)`,

`Op(r) f(x) = ∫ k(x, x − y) f(y) dy`, `k(x, w) = ∫ e^{2πi w·ξ} r(x, ξ) dξ`,

where `k` is smooth, and all derivatives of `k` decay faster than every power of `⟨w⟩`. With
pseudolocality it follows that the kernel of a pseudodifferential operator is smooth away from the
diagonal: if `ψ` vanishes near the support of `φ`, then `φ Op(a) ψ` has a kernel of this kind.

## Main definitions

* `symbolKernel r`: the function `k(x, w) = ∫ e^{2πi w·ξ} r(x, ξ) dξ`.

## Main results

* `IsSmoothingSymbol.pseudodiffOp_eq_integral`: the integral representation.
* `IsSmoothingSymbol.contDiff_symbolKernel`, `IsSmoothingSymbol.exists_norm_iteratedFDeriv_le`:
  smoothness and rapid decay of the kernel.
* `IsSymbol.exists_kernel_localized`: **the kernel is smooth off the diagonal**.

## Implementation notes

The decay follows from `(1 + |w|²) k_r(x, w) = k_{r'}(x, w)` with `r' = r − (4π²)⁻¹ Δ_ξ r`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.6 and Theorem 18.1.16.
-/

open MeasureTheory Filter
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace Real Topology

noncomputable section

namespace PDEResLib

variable {E F G V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {r : E × E → V}

/-- The function `k(x, w) = ∫ e^{2πi w·ξ} r(x, ξ) dξ`. -/
def symbolKernel (r : E × E → V) (p : E × E) : V := ∫ ξ, (𝐞 ⟪p.2, ξ⟫ : ℂ) • r (p.1, ξ)

/-! ### Boundedness of the derivatives -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The functions `⟨ξ⟩^t r(x, ξ)` of `(x, w)`, with the parameter `ξ`, have bounded derivatives. -/
private theorem IsSmoothingSymbol.hasSymbolBounds_param (hr : IsSmoothingSymbol r) (t : ℝ) :
    HasSymbolBounds (fun _ : E × E ↦ 1) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (ξ : E) (p : E × E) ↦ bracket ξ ^ t • r (p.1, ξ) := by
  have h1 : IsSymbol 1 0 0 fun z : E × E ↦ bracket z.2 ^ t • r z := by
    simpa using (isSymbol_bracket_rpow t).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hr (-t))
  have h2 := (isSymbol_iff_family.1 h1).reindex fun _ : E ↦ ()
  have h3 := h2.comp_add_clm (w' := fun _ : E × E ↦ 1) (q := fun _ ↦ normSeminorm ℝ (E × E))
    (fun z ↦ bracket_rpow_nonneg _ _) (fun ξ ↦ (0, ξ))
    (fun _ ↦ (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E)) (A := 1)
    (B := 1) (fun ξ p ↦ by simp) zero_le_one fun ξ p v ↦ by
      rw [symbolSeminorm_one_zero]
      simpa using norm_fst_le v
  simpa using h3

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The functions `⟨ξ⟩^t e^{2πi w·ξ} r(x, ξ)` of `(x, w)` have bounded derivatives, uniformly in
`ξ`. -/
private theorem IsSmoothingSymbol.hasSymbolBounds_phase (hr : IsSmoothingSymbol r) (t : ℝ) :
    HasSymbolBounds (fun _ : E × E ↦ 1) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (ξ : E) (p : E × E) ↦ (𝐞 ⟪p.2, ξ⟫ : ℂ) • bracket ξ ^ t • r (p.1, ξ) := by
  have hph (ξ : E) : ContDiff ℝ ∞ fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ) :=
    contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const)
  have hph' (ξ : E) : ContDiff ℝ ∞ fun p : E × E ↦ (𝐞 ⟪p.2, ξ⟫ : ℂ) := (hph ξ).comp contDiff_snd
  let B : ℂ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℂ
  refine ⟨fun ξ ↦ (hph' ξ).smul ((hr.hasSymbolBounds_param t).contDiff ξ), fun n ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_fourierChar_inner_le (E := E) n
  obtain ⟨D, hD1, hD⟩ := (hr.hasSymbolBounds_param (t + n)).exists_bound (fun _ ↦ zero_le_one) n
  refine ⟨‖B‖ * (2 * n) ^ n * C * D, fun ξ p v ↦ ?_⟩
  have hξ := bracket_pos ξ
  let q : Seminorm ℝ (E × E) := ‖bracket ξ‖₊ • normSeminorm ℝ (E × E)
  have hq (v : E × E) : q v = bracket ξ * ‖v‖ := by
    change ‖bracket ξ‖ * ‖v‖ = _
    rw [Real.norm_of_nonneg hξ.le]
  -- The second factor gains the powers of `⟨ξ⟩` that the first factor loses.
  have h1 : (fun p : E × E ↦ bracket ξ ^ t • r (p.1, ξ))
      = fun p ↦ bracket ξ ^ (-(n : ℝ)) • bracket ξ ^ (t + n) • r (p.1, ξ) := by
    ext p
    rw [smul_smul, ← Real.rpow_add hξ, neg_add_cancel_comm_assoc]
  have h2 := norm_iteratedFDeriv_bilinear_apply_le B (hph' ξ)
    ((hr.hasSymbolBounds_param t).contDiff ξ) (x := p) (p := q) (n := n) (C := C)
    (D := D * bracket ξ ^ (-(n : ℝ))) hC0 (by positivity) (fun k hk v ↦ ?_) (fun k hk v ↦ ?_) v
  · refine h2.trans_eq ?_
    simp only [hq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      coe_normSeminorm, mul_one]
    rw [Real.rpow_neg hξ.le, Real.rpow_natCast]
    field_simp
  · have h3 := (ContinuousLinearMap.snd ℝ E E).iteratedFDeriv_comp_right (hph ξ) p (i := k)
      (by exact_mod_cast le_top)
    refine (congrArg (fun T ↦ ‖T v‖) h3).trans_le ((hC k hk ξ p.2 _).trans ?_)
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _)
      fun i _ ↦ ?_) hC0
    exact mul_le_mul_of_nonneg_left (norm_snd_le (v i)) (norm_nonneg _)
  · have h3 := (hr.hasSymbolBounds_param (t + n)).contDiff ξ
    rw [h1, iteratedFDeriv_const_smul_apply' (h3.contDiffAt.of_le (by exact_mod_cast le_top)),
      smul_apply, norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    have h4 := hD k hk ξ p v
    rw [mul_one] at h4
    have h5 : ∏ i, normSeminorm ℝ (E × E) (v i) ≤ ∏ i, q (v i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ by
        rw [hq, coe_normSeminorm]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket ξ)
    calc _ ≤ bracket ξ ^ (-(n : ℝ)) * (D * ∏ i, q (v i)) := by gcongr; exact h4.trans (by gcongr)
      _ = _ := by ring

/-- The integrand of the kernel is integrable. -/
private theorem IsSmoothingSymbol.integrable_symbolKernel (hr : IsSmoothingSymbol r) (p : E × E) :
    Integrable fun ξ ↦ (𝐞 ⟪p.2, ξ⟫ : ℂ) • r (p.1, ξ) := by
  let t : ℝ := -((Module.finrank ℝ E : ℝ) + 1)
  obtain ⟨C, hC0, hC⟩ := (hr t).norm_le
  refine ((integrable_bracket_rpow (E := E) (r := t) (by simp [t])).const_mul C).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun ξ ↦ ?_)
  · exact (contDiff_fourierChar.continuous.comp (continuous_const.inner continuous_id)).smul
      ((hr 0).contDiff.continuous.comp (Continuous.prodMk_right p.1))
  · rw [norm_smul, Circle.norm_coe, one_mul]
    exact hC (p.1, ξ)

variable [CompleteSpace V]

/-- The kernel of a smoothing symbol is smooth with bounded derivatives. -/
private theorem IsSmoothingSymbol.hasSymbolBounds_symbolKernel_zero (hr : IsSmoothingSymbol r) :
    HasSymbolBounds (fun _ : E × E ↦ 1) (fun _ ↦ normSeminorm ℝ (E × E))
      fun _ : Unit ↦ symbolKernel r := by
  let t : ℝ := (Module.finrank ℝ E : ℝ) + 1
  have h1 := (hr.hasSymbolBounds_phase t).reindex fun q : Unit × E ↦ q.2
  have hsm : ContDiff ℝ ∞ fun q : (E × E) × E ↦
      (𝐞 ⟪q.1.2, q.2⟫ : ℂ) • bracket q.2 ^ t • r (q.1.1, q.2) := by
    have h3 : ContDiff ℝ ∞ fun q : (E × E) × E ↦ ⟪q.1.2, q.2⟫ :=
      ContDiff.inner ℝ (by fun_prop) (by fun_prop)
    have h4 : ContDiff ℝ ∞ fun q : (E × E) × E ↦ bracket q.2 ^ t :=
      ContDiff.comp (g := fun ξ : E ↦ bracket ξ ^ t) (contDiff_bracket_rpow t) contDiff_snd
    have h6 : ContDiff ℝ ∞ fun q : (E × E) × E ↦ (q.1.1, q.2) := by fun_prop
    have h5 : ContDiff ℝ ∞ fun q : (E × E) × E ↦ r (q.1.1, q.2) := (hr 0).contDiff.comp h6
    exact (contDiff_fourierChar.comp h3).smul (h4.smul h5)
  have h2 := HasSymbolBounds.integral (ι := Unit) (μ := volume) h1 (fun _ ↦ zero_le_one)
    continuous_const (r := fun _ ↦ 1) continuous_const (fun _ v ↦ by simp)
    (h := fun ξ : E ↦ bracket ξ ^ (-t)) (integrable_bracket_rpow (by simp [t]))
    fun _ n p ↦ ((continuous_iteratedFDeriv_prodMk hsm n).comp
      (Continuous.prodMk_right p)).aestronglyMeasurable
  convert h2 using 1
  ext _ p
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only
  rw [smul_comm (𝐞 ⟪p.2, ξ⟫ : ℂ), smul_smul, ← Real.rpow_add (bracket_pos ξ), neg_add_cancel,
    Real.rpow_zero, one_smul]

/-! ### Decay -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace V] in
/-- Derivatives in `ξ` of smoothing symbols are smoothing. -/
private theorem IsSmoothingSymbol.fderiv_snd (hr : IsSmoothingSymbol r) (v : E) :
    IsSmoothingSymbol fun z ↦ fderiv ℝ r z (0, v) := fun t ↦ by
  simpa using (hr (t + 1)).fderiv_snd v

omit [CompleteSpace V] in
/-- Integration by parts: `k_{∂_v r}(x, w) = −2πi ⟪w, v⟫ k_r(x, w)`. -/
private theorem IsSmoothingSymbol.symbolKernel_fderiv_snd (hr : IsSmoothingSymbol r) (v : E)
    (p : E × E) : symbolKernel (fun z ↦ fderiv ℝ r z (0, v)) p
      = -(2 * π * Complex.I * ⟪p.2, v⟫ : ℂ) • symbolKernel r p := by
  have hsm := (hr 0).contDiff
  let g : E → V := fun ξ ↦ r (p.1, ξ)
  have hg (ξ : E) : HasFDerivAt g (fderiv ℝ r (p.1, ξ) ∘L ContinuousLinearMap.inr ℝ E E) ξ :=
    (hsm.differentiable (by simp) (p.1, ξ)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right p.1 ξ)
  have hg' (ξ : E) : fderiv ℝ g ξ v = fderiv ℝ r (p.1, ξ) (0, v) :=
    congrArg (fun T ↦ T v) (hg ξ).fderiv
  let θ : E → ℝ := fun ξ ↦ ⟪p.2, ξ⟫
  have hθ (ξ : E) : HasFDerivAt θ (innerSL ℝ p.2) ξ := (innerSL ℝ p.2).hasFDerivAt
  have hθ' (ξ : E) : fderiv ℝ θ ξ v = ⟪p.2, v⟫ := congrArg (fun T ↦ T v) (hθ ξ).fderiv
  have h1 := hr.integrable_symbolKernel p
  have h2 := (hr.fderiv_snd v).integrable_symbolKernel p
  have h3 := integral_fourierChar_smul_fderiv (μ := volume) (θ := θ) (g := g) (v := v)
    (fun ξ ↦ (hθ ξ).differentiableAt) (fun ξ ↦ (hg ξ).differentiableAt) h1
    (by simpa only [hg'] using h2) (by
      simp only [hθ']
      exact h1.smul (2 * π * Complex.I * ⟪p.2, v⟫ : ℂ))
  simp only [hg', hθ'] at h3
  rw [integral_smul, ← neg_smul] at h3
  exact h3

/-- The symbol `r' = r − (4π²)⁻¹ Δ_ξ r`. -/
private def kernelStep (r : E × E → V) (z : E × E) : V :=
  r z - ((4 * π ^ 2)⁻¹ : ℝ) • ∑ i,
    fderiv ℝ (fun z ↦ fderiv ℝ r z (0, stdOrthonormalBasis ℝ E i)) z
      (0, stdOrthonormalBasis ℝ E i)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace V] in
/-- The symbol `r'` is smoothing. -/
private theorem IsSmoothingSymbol.kernelStep (hr : IsSmoothingSymbol r) :
    IsSmoothingSymbol (kernelStep r) := fun t ↦ by
  let e := stdOrthonormalBasis ℝ E
  have h : IsSymbol 1 0 t fun z ↦ ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ r z (0, e i)) z (0, e i) :=
    IsSymbol.sum fun i _ ↦ (hr.fderiv_snd (e i)).fderiv_snd (e i) t
  exact (hr t).sub (h.clm_comp ((4 * π ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V))

omit [CompleteSpace V] in
/-- The identity `k_r(x, w) = ⟨w⟩⁻² k_{r'}(x, w)`. -/
private theorem IsSmoothingSymbol.symbolKernel_eq_smul (hr : IsSmoothingSymbol r) (p : E × E) :
    symbolKernel r p = bracket p.2 ^ (-2 : ℝ) • symbolKernel (PDEResLib.kernelStep r) p := by
  let e := stdOrthonormalBasis ℝ E
  have h1 (i) : symbolKernel (fun z ↦ fderiv ℝ (fun z ↦ fderiv ℝ r z (0, e i)) z (0, e i)) p
      = -((4 * π ^ 2 * ⟪p.2, e i⟫ ^ 2 : ℝ) : ℂ) • symbolKernel r p := by
    rw [(hr.fderiv_snd (e i)).symbolKernel_fderiv_snd, hr.symbolKernel_fderiv_snd, smul_smul]
    congr 1
    push_cast
    linear_combination (4 * π ^ 2 * (⟪p.2, e i⟫ : ℂ) ^ 2) * Complex.I_sq
  have hint (i) := ((hr.fderiv_snd (e i)).fderiv_snd (e i)).integrable_symbolKernel p
  have h2 : symbolKernel (PDEResLib.kernelStep r) p = symbolKernel r p
      - ((4 * π ^ 2)⁻¹ : ℝ) • ∑ i,
        symbolKernel (fun z ↦ fderiv ℝ (fun z ↦ fderiv ℝ r z (0, e i)) z (0, e i)) p := by
    simp only [symbolKernel]
    have hint' : Integrable fun ξ ↦ ((4 * π ^ 2)⁻¹ : ℝ) • ∑ i, (𝐞 ⟪p.2, ξ⟫ : ℂ)
        • fderiv ℝ (fun z ↦ fderiv ℝ r z (0, e i)) (p.1, ξ) (0, e i) :=
      (integrable_finsetSum _ fun i _ ↦ hint i).smul ((4 * π ^ 2)⁻¹ : ℝ)
    rw [← integral_finsetSum _ fun i _ ↦ hint i, ← integral_smul]
    refine Eq.trans ?_ (integral_sub (hr.integrable_symbolKernel p) hint')
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [PDEResLib.kernelStep, smul_sub, Finset.smul_sum, e]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have h3 : ∑ i, ⟪p.2, e i⟫ ^ 2 = ‖p.2‖ ^ 2 := e.sum_sq_inner_left p.2
  have h4 : symbolKernel (PDEResLib.kernelStep r) p
      = (bracket p.2 ^ (2 : ℝ)) • symbolKernel r p := by
    rw [h2]
    simp only [h1]
    rw [← Finset.sum_smul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum, h3,
      neg_smul, smul_neg, sub_neg_eq_add, Complex.coe_smul, smul_smul,
      inv_mul_cancel_left₀ (by positivity), Real.rpow_two, bracket_sq, add_smul, one_smul]
  rw [h4, smul_smul, ← Real.rpow_add (bracket_pos _), neg_add_cancel, Real.rpow_zero, one_smul]

/-- **The kernel of a smoothing symbol** is smooth, and its derivatives decay faster than every
power of `⟨w⟩`. -/
theorem IsSmoothingSymbol.hasSymbolBounds_symbolKernel (hr : IsSmoothingSymbol r) (t : ℝ) :
    HasSymbolBounds (fun p : E × E ↦ bracket p.2 ^ t) (fun _ ↦ normSeminorm ℝ (E × E))
      fun _ : Unit ↦ symbolKernel r := by
  have hw (t : ℝ) (p : E × E) : 0 ≤ bracket p.2 ^ t := bracket_rpow_nonneg _ _
  have hN (N : ℕ) : HasSymbolBounds (fun p : E × E ↦ bracket p.2 ^ (-2 * N : ℝ))
      (fun _ ↦ normSeminorm ℝ (E × E)) fun _ : Unit ↦ symbolKernel r := by
    induction N generalizing r with
    | zero => simpa using hr.hasSymbolBounds_symbolKernel_zero
    | succ N ih =>
      have h1 : HasSymbolBounds (fun p : E × E ↦ bracket p.2 ^ (-2 : ℝ))
          (fun _ ↦ normSeminorm ℝ (E × E))
          fun (_ : Unit) (p : E × E) ↦ bracket p.2 ^ (-2 : ℝ) :=
        (hasSymbolBounds_bracket_rpow (-2)).comp_clm (fun ξ ↦ bracket_rpow_nonneg _ _)
          (fun _ ↦ ContinuousLinearMap.snd ℝ E E) (A := 1) (fun _ p ↦ by simp) zero_le_one
          fun _ p v ↦ by
            rw [bracketSeminorm_apply, one_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
              (one_le_bracket _))).trans (norm_snd_le v)
      have h3 (p : E × E) : bracket p.2 ^ (-2 : ℝ) * bracket p.2 ^ (-2 * N : ℝ)
          = bracket p.2 ^ (-2 * (N + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_add (bracket_pos _)]
        push_cast
        ring_nf
      have h2 := h1.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (ih hr.kernelStep) (hw _) (hw _)
      simp only [h3] at h2
      convert h2 using 1
      ext _ p
      exact hr.symbolKernel_eq_smul p
  obtain ⟨N, hN'⟩ := exists_nat_ge (-t / 2)
  exact (hN N).mono_weight (hw _) (A := 1) fun p ↦ by
    rw [one_mul]
    exact bracket_rpow_mono (by linarith)

/-- The kernel of a smoothing symbol is smooth. -/
theorem IsSmoothingSymbol.contDiff_symbolKernel (hr : IsSmoothingSymbol r) :
    ContDiff ℝ ∞ (symbolKernel r) :=
  (hr.hasSymbolBounds_symbolKernel 0).contDiff ()

/-- All derivatives of the kernel of a smoothing symbol decay faster than every power of `⟨w⟩`. -/
theorem IsSmoothingSymbol.exists_norm_iteratedFDeriv_le (hr : IsSmoothingSymbol r) (n : ℕ)
    (t : ℝ) : ∃ C : ℝ, ∀ p : E × E,
      ‖iteratedFDeriv ℝ n (symbolKernel r) p‖ ≤ C * bracket p.2 ^ t := by
  obtain ⟨C, hC1, hC⟩ := (hr.hasSymbolBounds_symbolKernel t).exists_bound
    (fun p ↦ bracket_rpow_nonneg _ _) n
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  exact ⟨C, fun p ↦ ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg hC0 (bracket_rpow_nonneg _ _)) fun v ↦ hC n le_rfl () p v⟩

/-! ### The integral representation -/

section Representation

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace F] [CompleteSpace G]

/-- **The integral representation**: `Op(r) f(x) = ∫ k(x, x − y) f(y) dy` for a smoothing symbol
`r`. -/
theorem IsSmoothingSymbol.pseudodiffOp_eq_integral {r : E × E → F →L[ℂ] G}
    (hr : IsSmoothingSymbol r) (f : 𝓢(E, F)) (x : E) :
    pseudodiffOp r f x = ∫ y, symbolKernel r (x, x - y) (f y) := by
  rw [(hr (-(Module.finrank ℝ E : ℝ) - 1)).pseudodiffOp_eq_integral_kernel (by linarith)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  refine congrArg (fun T : F →L[ℂ] G ↦ T (f y)) ?_
  rw [symbolKernel, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h : -⟪ξ, y - x⟫ = ⟪x - y, ξ⟫ := by rw [real_inner_comm, ← inner_neg_left, neg_sub]
  simp only [h]
  rfl

/-- **The kernel is smooth off the diagonal**: if `ψ` vanishes near every point where `φ ≠ 0`, then
the operator `φ Op(a) ψ` has a smooth kernel `k(x, x − y)`, and all derivatives of `k(x, w)` decay
faster than every power of `⟨w⟩`. -/
theorem IsSymbol.exists_kernel_localized {m : ℝ} {a : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 m a)
    {φ ψ : E → ℂ} (hφ : HasBoundedDerivatives φ) (hψ : HasBoundedDerivatives ψ)
    (h : ∀ x, φ x = 0 ∨ ψ =ᶠ[𝓝 x] fun _ ↦ 0) :
    ∃ k : E × E → F →L[ℂ] G, ContDiff ℝ ∞ k ∧
      (∀ (n : ℕ) (t : ℝ), ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n k p‖ ≤ C * bracket p.2 ^ t) ∧
      ∀ (f : 𝓢(E, F)) (x : E),
        φ x • pseudodiffOp a (SchwartzMap.smulLeftCLM F ψ f) x = ∫ y, k (x, x - y) (f y) := by
  have hr := ha.isSmoothingSymbol_localized hφ hψ h
  refine ⟨_, hr.contDiff_symbolKernel, hr.exists_norm_iteratedFDeriv_le, fun f x ↦ ?_⟩
  have h1 : IsSymbol 1 0 0 (PDEResLib.scalarSymbol F fun z : E × E ↦ ψ z.1) :=
    hψ.isSymbol.scalarSymbol
  rw [← hr.pseudodiffOp_eq_integral, pseudodiffOp_fst_smul_apply (ha.symbolComp h1) hφ,
    ← pseudodiffOp_comp ha h1]
  have h2 : SchwartzMap.smulLeftCLM F ψ f
      = pseudodiffOp (PDEResLib.scalarSymbol F fun z : E × E ↦ ψ z.1) f := by
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply hψ.hasTemperateGrowth]
    have h3 := pseudodiffOp_fst_smul_apply (isSymbol_const (ContinuousLinearMap.id ℂ F)) hψ f y
    rw [pseudodiffOp_id] at h3
    exact h3.symm
  rw [h2]
  rfl

end Representation

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Variation
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Duality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule

/-!
# The variation of a weakly differentiable function

Let `u` have a weak differential `Du` on `Ω`. Then its total variation is the `L¹` norm of `Du`,

  `|Du|(Ω) = ∫_Ω |Du| ∂μ`   (in `[0, ∞]`, Frobenius norm),

`PDEResLib.HasWeakFDeriv.variation_eq`. Consequently `W^{1,1}(Ω; F) ⊆ BV(Ω; F)`
(`PDEResLib.MemWkp.memBV`), and a weakly differentiable function in `L¹(Ω)` is of bounded variation
iff its weak differential is integrable (`PDEResLib.HasWeakFDeriv.memBV_iff`).

## Main results

* `PDEResLib.HasWeakLineDeriv.setIntegral_inner_fderiv_eq_neg`: integration by parts
  `∫_Ω ⟪u, ∂_v ψ⟫ = -∫_Ω ⟪g, ψ⟫` against vector-valued test functions `ψ`.
* `PDEResLib.HasWeakFDeriv.setIntegral_inner_fieldDiv_eq_neg`:
  `∫_Ω ⟪u, div Φ⟫ = -∫_Ω ⟪Du, Φ⟫` for test fields `Φ`.
* `PDEResLib.HasWeakFDeriv.variation_eq`, `PDEResLib.variation_eq_of_contDiffOn`: the variation of a
  weakly differentiable function, and of a `C¹` function.
* `PDEResLib.variation_const`: constants have variation `0`.
* `PDEResLib.variation_add_const`: adding a constant does not change the variation.
-/

open MeasureTheory TopologicalSpace Distributions Module Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {u g : E → F} {v : E} {Du : E → E →L[ℝ] F}

/-! ### Integration by parts against vector-valued test functions -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Integration by parts** of a weak derivative against an `F`-valued test function:
`∫_Ω ⟪u, ∂_v ψ⟫ = -∫_Ω ⟪g, ψ⟫`. -/
theorem HasWeakLineDeriv.setIntegral_inner_fderiv_eq_neg [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : HasWeakLineDeriv μ Ω u v g)
    (ψ : 𝓓(Ω, F)) : ∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ = -∫ x in Ω, ⟪g x, ψ x⟫ ∂μ := by
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset ψ.hasCompactSupport Ω.isOpen ψ.tsupport_subset
  have hψ : ContDiffOn ℝ 1 ψ Ω := (ψ.contDiff.of_le (by simp)).contDiffOn
  have key : ∫ x in Ω, fderiv ℝ χ x v • ⟪ψ x, u x⟫ ∂μ =
      -∫ x in Ω, χ x • (⟪ψ x, g x⟫ + ⟪fderiv ℝ ψ x v, u x⟫) ∂μ :=
    (h.bilin_of_contDiffOn (innerSL ℝ) hψ).2.2 ⟨χ, hχ, hχc, hχs⟩
  have hL : ∀ x, fderiv ℝ χ x v • ⟪ψ x, u x⟫ = 0 := fun x ↦ by
    by_cases hx : ψ x = 0
    · simp [hx]
    · have : χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [ψ.continuous.isOpen_support.mem_nhds hx] with y hy
        exact hχ1 (subset_tsupport _ hy)
      rw [this.fderiv_eq]
      simp
  have hR : ∀ x, χ x • (⟪ψ x, g x⟫ + ⟪fderiv ℝ ψ x v, u x⟫) =
      ⟪g x, ψ x⟫ + ⟪u x, fderiv ℝ ψ x v⟫ := fun x ↦ by
    rw [real_inner_comm (g x), real_inner_comm (u x)]
    by_cases hx : x ∈ tsupport ψ
    · rw [hχ1 hx, Pi.one_apply, one_smul]
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h1 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [h0, h1]
  simp only [hL, hR, integral_zero] at key
  have hi1 := (integrable_inner_testFunction h.locallyIntegrableOn_deriv ψ).integrableOn
    (s := (Ω : Set E))
  have hi2 : IntegrableOn (fun x ↦ ⟪u x, fderiv ℝ ψ x v⟫) Ω μ := by
    simpa only [testFunction_lineDerivOp_apply] using
      (integrable_inner_testFunction h.locallyIntegrableOn (LineDeriv.lineDerivOp v ψ)).integrableOn
  rw [integral_add hi1 hi2] at key
  linarith

omit [μ.IsAddHaarMeasure] in
/-- **Integration by parts** of a weak differential against a test field:
`∫_Ω ⟪u, div Φ⟫ = -∫_Ω ⟪Du, Φ⟫`, with the Frobenius inner product on the right. -/
theorem HasWeakFDeriv.setIntegral_inner_fieldDiv_eq_neg (h : HasWeakFDeriv μ Ω u Du)
    (Φ : 𝓓(Ω, HSHom E F)) :
    ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ = -∫ x in Ω, ⟪HSHom.ofCLM E F (Du x), Φ x⟫ ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  let col : Fin (finrank ℝ E) → 𝓓(Ω, F) := fun i ↦ TestFunction.postcompCLM (HSHom.eval (b i)) Φ
  have hcol : ∀ i x, col i x = HSHom.eval (b i) (Φ x) := fun _ _ ↦ rfl
  have e1 : ∀ x, ⟪u x, fieldDiv Φ x⟫ = ∑ i, ⟪u x, fderiv ℝ (col i) x (b i)⟫ := fun x ↦ by
    rw [fieldDiv_eq_sum_fderiv b (Φ.contDiff.differentiable (by simp) x), inner_sum]
    rfl
  have e2 : ∀ x, ⟪HSHom.ofCLM E F (Du x), Φ x⟫ = ∑ i, ⟪Du x (b i), col i x⟫ := fun x ↦ by
    simp only [HSHom.inner_eq_sum b, HSHom.eval_ofCLM, hcol]
  simp only [e1, e2]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ ↦ (h.2 (b i)).setIntegral_inner_fderiv_eq_neg (col i)
  · exact fun i _ ↦
      (integrable_inner_testFunction (h.2 (b i)).locallyIntegrableOn_deriv (col i)).integrableOn
  · intro i _
    have := integrable_inner_testFunction h.locallyIntegrableOn
      (LineDeriv.lineDerivOp (b i) (col i))
    simp only [testFunction_lineDerivOp_apply] at this
    exact this.integrableOn

/-! ### The variation is the `L¹` norm of the weak differential -/

/-- **The variation of a weakly differentiable function**: `|Du|(Ω) = ∫_Ω |Du| ∂μ`, where `|·|` is
the Frobenius norm. Both sides may be infinite. -/
theorem HasWeakFDeriv.variation_eq (h : HasWeakFDeriv μ Ω u Du) :
    variation μ Ω u = ∫⁻ x in Ω, ‖HSHom.ofCLM E F (Du x)‖ₑ ∂μ := by
  have hD : LocallyIntegrableOn (fun x ↦ HSHom.ofCLM E F (Du x)) Ω μ := fun x hx ↦ by
    obtain ⟨s, hs, hi⟩ := h.locallyIntegrableOn_deriv x hx
    exact ⟨s, hs, (HSHom.ofCLM E F : (E →L[ℝ] F) →L[ℝ] HSHom E F).integrable_comp hi⟩
  refine le_antisymm (variation_le_iff.2 fun Φ hΦ ↦ ?_)
    (lintegral_eNorm_le_of_forall_testFunction hD fun Φ hΦ ↦ ?_)
  · rw [h.setIntegral_inner_fieldDiv_eq_neg, ← integral_neg]
    simp only [← inner_neg_right]
    exact ofReal_integral_inner_le_lintegral_eNorm (ψ := fun x ↦ -Φ x) fun x ↦ by
      rw [norm_neg]
      exact hΦ x
  · have e := h.setIntegral_inner_fieldDiv_eq_neg Φ
    rw [← neg_eq_iff_eq_neg.2 e]
    exact (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans
      (ofReal_abs_integral_inner_fieldDiv_le_variation Φ hΦ)

/-- The variation of a real-valued weakly differentiable function: `|Du|(Ω) = ∫_Ω ‖Du‖ ∂μ` with the
operator norm, that is the Euclidean norm of the gradient. -/
theorem HasWeakFDeriv.variation_eq_real {w : E → ℝ} {Dw : E → E →L[ℝ] ℝ}
    (h : HasWeakFDeriv μ Ω w Dw) : variation μ Ω w = ∫⁻ x in Ω, ‖Dw x‖ₑ ∂μ := by
  rw [h.variation_eq]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, HSHom.norm_ofCLM_real]

/-- The variation of a `C¹` function is the integral of the norm of its differential. -/
theorem variation_eq_of_contDiffOn (hu : ContDiffOn ℝ 1 u Ω) :
    variation μ Ω u = ∫⁻ x in Ω, ‖HSHom.ofCLM E F (fderiv ℝ u x)‖ₑ ∂μ :=
  (hasWeakFDeriv_of_contDiffOn hu).variation_eq

/-- A weakly differentiable function in `L¹(Ω)` is of bounded variation iff its weak differential
is in `L¹(Ω)`. -/
theorem HasWeakFDeriv.memBV_iff (h : HasWeakFDeriv μ Ω u Du) (hu : MemLp u 1 (μ.restrict Ω)) :
    MemBV μ Ω u ↔ MemLp Du 1 (μ.restrict Ω) := by
  have hm : AEStronglyMeasurable Du (μ.restrict Ω) :=
    h.locallyIntegrableOn_deriv.aestronglyMeasurable
  have e : MemLp Du 1 (μ.restrict Ω) ↔
      MemLp (fun x ↦ HSHom.ofCLM E F (Du x)) 1 (μ.restrict Ω) := by
    refine ⟨fun H ↦ (HSHom.ofCLM E F : (E →L[ℝ] F) →L[ℝ] HSHom E F).comp_memLp' H, fun H ↦ ?_⟩
    exact (((HSHom.ofCLM E F).symm : HSHom E F →L[ℝ] E →L[ℝ] F).comp_memLp' H).ae_eq
      (.of_forall fun x ↦ (HSHom.ofCLM E F).symm_apply_apply (Du x))
  have hm' : AEStronglyMeasurable (fun x ↦ HSHom.ofCLM E F (Du x)) (μ.restrict Ω) :=
    (HSHom.ofCLM E F).continuous.comp_aestronglyMeasurable hm
  rw [e, MemBV, h.variation_eq, memLp_one_iff_integrable (f := fun x ↦ HSHom.ofCLM E F (Du x))]
  exact ⟨fun H ↦ ⟨hm', H.2⟩, fun H ↦ ⟨hu, H.2⟩⟩

/-- **`W^{1,1}(Ω; F) ⊆ BV(Ω; F)`**. -/
theorem MemWkp.memBV (h : MemWkp μ Ω 1 1 u) : MemBV μ Ω u := by
  obtain ⟨hu, Du, hD, hDu⟩ := memWkp_one_iff.1 h
  exact (hD.memBV_iff hu).2 hDu

/-! ### Constants -/

/-- Constant functions have variation `0`. -/
@[simp]
theorem variation_const (c : F) : variation μ Ω (fun _ ↦ c) = 0 := by
  rw [variation_eq_of_contDiffOn contDiffOn_const]
  simp

/-- Adding a constant does not change the variation. -/
theorem variation_add_const (hu : LocallyIntegrableOn u Ω μ) (c : F) :
    variation μ Ω (fun x ↦ u x + c) = variation μ Ω u := by
  have hc : ∀ c : F, LocallyIntegrableOn (fun _ : E ↦ c) Ω μ := fun c ↦
    (locallyIntegrable_const c).locallyIntegrableOn _
  have key : ∀ (w : E → F) (c : F), LocallyIntegrableOn w Ω μ →
      variation μ Ω (fun x ↦ w x + c) ≤ variation μ Ω w := fun w c hw ↦ by
    have := variation_add_le hw (hc c)
    rw [variation_const, add_zero] at this
    exact this
  refine (key u c hu).antisymm ?_
  simpa using key (fun x ↦ u x + c) (-c) (hu.add (hc c))

end PDEResLib

import PDE.FunctionSpaces.SobolevSpace.WeakDerivativeProductRule
import PDE.FunctionSpaces.SobolevSpace.ChainRuleLipschitz

/-!
# Multiplication of `W^{1,p}(U)` functions by smooth cut-offs

For `ζ ∈ C_c^∞(U)` and `u ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`), the product `ζu` lies in `W^{1,p}(U)` and
`∂ᵢ(ζu) = ζ ∂ᵢu + (∂ᵢζ) u` a.e. (the first-order Leibniz formula). The weak-derivative identity is
`Sobolev.isWeakMultiDerivU_smooth_mul` (`WeakDerivativeProductRule.lean`); here we add the `Lᵖ`
bookkeeping (`ζ` is bounded) and package the result as an element of `WkpU d 1 p U hU`.

* `smoothMulClass_mem_WkpU` — `ζu ∈ W^{1,p}(U)`;
* `smoothMulClass_coe` — its underlying function is `ζ · u` a.e.;
* `weakDeriv_smoothMulClass_ae` — `∂ᵢ(ζu) = ζ ∂ᵢu + (∂ᵢζ) u` a.e. on `U`.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- A bounded continuous multiplier preserves `Lᵖ(U)`. -/
theorem memLp_contMul_of_bounded {p : ℝ≥0∞} {c f : (Fin d → ℝ) → ℝ}
    (hc : AEStronglyMeasurable c (μU d U)) {C : ℝ} (hC : ∀ x, |c x| ≤ C)
    (hf : MemLp f p (μU d U)) : MemLp (fun x ↦ c x * f x) p (μU d U) := by
  refine MemLp.mono' (hf.norm.const_mul C) (hc.mul hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x ↦ by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

/-- A continuous compactly supported function is bounded. -/
theorem exists_abs_le_of_hasCompactSupport {c : (Fin d → ℝ) → ℝ} (hc : Continuous c)
    (hcc : HasCompactSupport c) : ∃ C : ℝ, ∀ x, |c x| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hcc.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C₀ 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport c
  · exact le_trans (hC₀ x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

/-- The product `ζ · u` of a test function `ζ ∈ C_c^∞(U)` with an `L¹_loc(U)` class. -/
noncomputable def smoothMulClass {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  contMul (U := U) hζ.2.2.continuous u

theorem smoothMulClass_coe {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : Lp_locU d 1 U) :
    ((smoothMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  contMul_coe _ u

/-- The candidate derivative class `ζ ∂ᵢu + (∂ᵢζ) u`. -/
noncomputable def smoothMulDerivClass {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u g : Lp_locU d 1 U) (i : Fin d) : Lp_locU d 1 U :=
  contMul (U := U) hζ.2.2.continuous g + contMul (U := U) (continuous_partial hζ.2.2 i) u

theorem smoothMulDerivClass_coe {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u g : Lp_locU d 1 U) (i : Fin d) :
    ((smoothMulDerivClass hζ u g i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ ζ x * (g : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x := by
  filter_upwards [AEEqFun.coeFn_add (contMul (U := U) hζ.2.2.continuous g).1
      (contMul (U := U) (continuous_partial hζ.2.2 i) u).1,
    contMul_coe (U := U) hζ.2.2.continuous g,
    contMul_coe (U := U) (continuous_partial hζ.2.2 i) u] with x hadd hcg hcu
  change ((contMul (U := U) hζ.2.2.continuous g).1 +
      (contMul (U := U) (continuous_partial hζ.2.2 i) u).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [hadd, Pi.add_apply, hcg, hcu]

/-- **Leibniz rule (class form)**: `∂ᵢ(ζu) = ζ ∂ᵢu + (∂ᵢζ) u` weakly on `U`. -/
theorem isWeakMultiDerivU_smoothMulClass {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (smoothMulClass hζ u.val)
      (smoothMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ s 0)) (s 0)) := by
  have hs : (fun _ : Fin 1 ↦ s 0) = s := funext fun j ↦ by rw [Subsingleton.elim j 0]
  have h := isWeakMultiDerivU_smooth_mul hU (s 0)
    (WeakmultiderivU_spec U u.val (fun _ ↦ s 0) (WkpU.hasWeakDeriv u 1 le_rfl (fun _ ↦ s 0)))
    hζ.2.2
  rw [← hs]
  exact h

/-- `ζu ∈ Lᵖ(U)`. -/
theorem memLp_smoothMulClass {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((smoothMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.2.2.continuous hζ.1
  exact (memLp_congr_ae (smoothMulClass_coe hζ u)).mpr
    (memLp_contMul_of_bounded hζ.2.2.continuous.aestronglyMeasurable hC hu)

/-- `ζ ∂ᵢu + (∂ᵢζ) u ∈ Lᵖ(U)`. -/
theorem memLp_smoothMulDerivClass {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u g : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U))
    (hg : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U)) (i : Fin d) :
    MemLp ((smoothMulDerivClass hζ u g i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.2.2.continuous hζ.1
  have hDζ := fderiv_single_mem_Cc_inftyU hζ i
  obtain ⟨C', hC'⟩ := exists_abs_le_of_hasCompactSupport hDζ.2.2.continuous hDζ.1
  refine (memLp_congr_ae (smoothMulDerivClass_coe hζ u g i)).mpr ?_
  exact (memLp_contMul_of_bounded hζ.2.2.continuous.aestronglyMeasurable hC hg).add
    (memLp_contMul_of_bounded hDζ.2.2.continuous.aestronglyMeasurable hC' hu)

/-- **`ζu ∈ W^{1,p}(U)`** for `ζ ∈ C_c^∞(U)`, `u ∈ W^{1,p}(U)`, every `1 ≤ p ≤ ∞`. -/
theorem smoothMulClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    smoothMulClass hζ u.val ∈ WkpU d 1 p U hU := by
  refine ⟨memLp_smoothMulClass hζ u.val (WkpU.memLp u), fun n hn s ↦ ?_⟩
  have hn1 : n = 1 := le_antisymm hn ((PNat.coe_le_coe 1 n).mp n.pos)
  subst hn1
  let g := smoothMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ s 0)) (s 0)
  have hw : IsWeakMultiDerivU U s (smoothMulClass hζ u.val) g :=
    isWeakMultiDerivU_smoothMulClass hζ u s
  refine ⟨⟨g, hw⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s _ ⟨g, hw⟩ g hw)).mpr ?_⟩
  exact memLp_smoothMulDerivClass hζ u.val _ (WkpU.memLp u)
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ ↦ s 0)) (s 0)

/-- **Leibniz formula**: the weak derivative of `ζu ∈ W^{1,p}(U)` is `ζ ∂ᵢu + (∂ᵢζ) u` a.e. -/
theorem weakDeriv_smoothMulClass_ae {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x := by
  have hw := isWeakMultiDerivU_smoothMulClass hζ u (fun _ ↦ i)
  set v : WkpU d 1 p U hU := ⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩ with hv
  have h1 := WeakmultiderivU_unique hU (fun _ ↦ i) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw
  exact h1.trans (smoothMulDerivClass_coe hζ u.val _ i)

end Sobolev

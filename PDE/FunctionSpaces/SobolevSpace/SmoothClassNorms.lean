import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements

/-!
# Norms of smooth elements of `H¹(U)`

For a bounded open `U ⊆ ℝᵈ`, the `H¹(U) = W^{1,2}(U)` norm splits as
`‖u‖² = ‖u‖²_{L²} + Σₛ ‖∂ₛu‖²_{L²}` (`Sobolev.WkpU_H1_norm_sq_split`), and for the `H¹` element
`smoothClass φ` of a `C¹` function `φ` these `L²` norms are the integrals of `φ²` and of the
classical partial derivatives `(∂ᵢφ)²` over `U`
(`Sobolev.norm_toLp_smoothClass_sq`, `Sobolev.norm_derivtoLp_smoothClass_sq`).
-/

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- `‖toLp φ‖² = ∫ φ²`. -/
theorem norm_toLp_sq_eq_integral (φ : (Fin d → ℝ) → ℝ) (hφ : MemLp φ 2 (μU d U)) :
    ‖hφ.toLp φ‖ ^ 2 = ∫ x, φ x * φ x ∂(μU d U) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx]

/-- **`H¹` norm split on `W^{1,2}(U)`**: `‖u‖² = ‖u‖²_{L²} + Σₛ ‖∂ₛu‖²_{L²}`. -/
theorem WkpU_H1_norm_sq_split (u : WkpU d 1 2 U hU) :
    ‖u‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2
      + ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u (1 : ℕ+) le_rfl s‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = HkU.innerFormula u u := by
    have h := HkU.innerFormula_norm_sq u
    rwa [RCLike.re_to_real] at h
  rw [hnorm]
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  congr 1
  · exact (norm_toLp_sq_eq_integral _ (WkpU.memLp u)).symm
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    exact (norm_toLp_sq_eq_integral _ (WkpU.weakDeriv_memLp u (1 : ℕ+) le_rfl s)).symm

/-- The `L²` norm of `smoothClass φ` is `∫ φ²`. -/
theorem norm_toLp_smoothClass_sq (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ‖WkpU.toLp (smoothClass hU hb hφ)‖ ^ 2 = ∫ x, φ x * φ x ∂(μU d U) := by
  rw [show WkpU.toLp (smoothClass hU hb hφ)
      = (WkpU.memLp (smoothClass hU hb hφ)).toLp _ from rfl,
    norm_toLp_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [smoothClass_coe hU hb hφ] with x hx
  have hx' : (smoothClass hU hb hφ : (Fin d → ℝ) → ℝ) x = φ x := hx
  rw [hx']

/-- The `L²` norm of the `i`-th weak derivative of `smoothClass φ` is `∫ (∂ᵢφ)²`. -/
theorem norm_derivtoLp_smoothClass_sq (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    ‖WkpU.derivtoLp (smoothClass hU hb hφ) (1 : ℕ+) le_rfl (fun _ => i)‖ ^ 2
      = ∫ x, partialDeriv i φ x * partialDeriv i φ x ∂(μU d U) := by
  rw [show WkpU.derivtoLp (smoothClass hU hb hφ) (1 : ℕ+) le_rfl (fun _ => i)
      = (WkpU.weakDeriv_memLp (smoothClass hU hb hφ) 1 le_rfl (fun _ => i)).toLp _ from rfl,
    norm_toLp_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [smoothClass_weakDeriv hU hb hφ i] with x hx
  rw [hx]

end Sobolev

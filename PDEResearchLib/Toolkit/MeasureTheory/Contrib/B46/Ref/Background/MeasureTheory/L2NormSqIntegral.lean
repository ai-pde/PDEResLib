import Mathlib.MeasureTheory.Function.L2Space

namespace GraduateBatchB46

/-! Ported from `PDE.Background.MeasureTheory.L2NormSqIntegral` (reference snapshot `PDE/Background/MeasureTheory/L2NormSqIntegral.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library

open MeasureTheory
open scoped ENNReal

namespace L2NormSq

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]

/-- `‖g‖² = ∫ ‖g x‖² dμ` for `g ∈ L²(μ, F)`. -/
theorem norm_sq_eq_integral (g : Lp F 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := (Lp.memLp g).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  have := Real.rpow_inv_natCast_pow (x := ∫ x, ‖g x‖ ^ 2 ∂μ) (n := 2)
    (integral_nonneg fun x => by positivity) two_ne_zero
  simpa using this

/-- `‖toLp g‖² = ∫ ‖g x‖² dμ` for `g ∈ L²(μ, F)` given as a function. -/
theorem norm_toLp_sq_eq_integral {g : α → F} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

end L2NormSq

end Library

end GraduateBatchB46

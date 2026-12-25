import PDE.FunctionSpaces.SobolevSpace.LowerOrderInclusion
import PDE.FunctionSpaces.SobolevSpace.H1U0Lattice
import PDE.FunctionSpaces.SobolevSpace.WeakDerivCLM

/-!
# The space `H²(U) ∩ H¹₀(U)`

`Sobolev.H2H10 d U hU` is the closed subspace of `H²(U)` consisting of the elements whose
`H¹`-image (`WkpU.toLower`) lies in `H¹₀(U) = closure of C_c^∞(U) in H¹(U)`:

  `X₀ = H²(U) ∩ H¹₀(U) = (toLowerCLM 1)⁻¹ (H¹₀(U))`.

It is closed (preimage of the closed subspace `H¹₀(U)` under the continuous map `H² → H¹`), hence
a Banach space with the `H²` norm (`instCompleteSpaceH2H10`). This is the natural domain of the
Dirichlet realisation of second-order operators `L : H² ∩ H¹₀ → L²`.

Also provided: the continuous linear maps `H2H10.toH1CLM : X₀ →L H¹(U)`,
`H2H10.toLpCLM : X₀ →L L²(U)`, the element `H2H10.toH1U0 w : H¹₀(U)`, and the a.e. identities
relating their underlying functions.
-/

open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- `H²(U) ∩ H¹₀(U)`, as a submodule of `H²(U)`: the elements whose `H¹`-image lies in
`H¹₀(U)`. -/
noncomputable def H2H10 (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :
    Submodule ℝ (HkU d 2 U hU) :=
  (H1U0 d U hU).comap (WkpU.toLowerCLM (hU := hU) 1 : HkU d 2 U hU →L[ℝ] HkU d 1 U hU).toLinearMap

theorem mem_H2H10_iff {w : HkU d 2 U hU} :
    w ∈ H2H10 d U hU ↔ WkpU.toLower (Nat.le_succ 1) w ∈ H1U0 d U hU :=
  Iff.rfl

/-- `H²(U) ∩ H¹₀(U)` is closed in `H²(U)`. -/
theorem isClosed_H2H10 : IsClosed ((H2H10 d U hU : Submodule ℝ (HkU d 2 U hU)) : Set (HkU d 2 U hU)) :=
  (WkpU0.isClosed (d := d) (U := U) (hU := hU) (p := 2)).preimage
    (WkpU.toLowerCLM (hU := hU) 1).continuous

/-- `H²(U) ∩ H¹₀(U)` is a Banach space (with the `H²` norm). -/
instance instCompleteSpaceH2H10 : CompleteSpace (H2H10 d U hU) :=
  isClosed_H2H10.completeSpace_coe

/-- The inclusion `H² ∩ H¹₀ → H¹`. -/
noncomputable def H2H10.toH1CLM : H2H10 d U hU →L[ℝ] HkU d 1 U hU :=
  (WkpU.toLowerCLM (hU := hU) 1).comp (H2H10 d U hU).subtypeL

@[simp] theorem H2H10.toH1CLM_apply (w : H2H10 d U hU) :
    H2H10.toH1CLM w = WkpU.toLower (Nat.le_succ 1) w.val := rfl

/-- The inclusion `H² ∩ H¹₀ → L²`. -/
noncomputable def H2H10.toLpCLM : H2H10 d U hU →L[ℝ] Lp ℝ 2 (μU d U) :=
  WkpU.toLpCLM.comp (H2H10 d U hU).subtypeL

@[simp] theorem H2H10.toLpCLM_apply (w : H2H10 d U hU) :
    H2H10.toLpCLM w = WkpU.toLp w.val := rfl

/-- An element of `H² ∩ H¹₀`, viewed in `H¹₀(U)`. -/
noncomputable def H2H10.toH1U0 (w : H2H10 d U hU) : H1U0 d U hU :=
  ⟨WkpU.toLower (Nat.le_succ 1) w.val, w.property⟩

theorem H2H10.toH1U0_val (w : H2H10 d U hU) :
    (H2H10.toH1U0 w).val = WkpU.toLower (Nat.le_succ 1) w.val := rfl

theorem H2H10.coe_toH1U0 (w : H2H10 d U hU) :
    (((H2H10.toH1U0 w).val : HkU d 1 U hU) : (Fin d → ℝ) → ℝ) = (w.val : (Fin d → ℝ) → ℝ) := rfl

/-- `toH1U0` is injective (indeed `w` and `toH1U0 w` have the same underlying class). -/
theorem H2H10.toH1U0_injective : Function.Injective (H2H10.toH1U0 (d := d) (U := U) (hU := hU)) := by
  intro w₁ w₂ h
  have h' : (H2H10.toH1U0 w₁).val.val = (H2H10.toH1U0 w₂).val.val := by rw [h]
  exact Subtype.ext (Subtype.ext h')

theorem H2H10.toH1U0_eq_zero_iff {w : H2H10 d U hU} : H2H10.toH1U0 w = 0 ↔ w = 0 :=
  ⟨fun h => H2H10.toH1U0_injective (by rw [h]; rfl), fun h => by subst h; rfl⟩

end Sobolev

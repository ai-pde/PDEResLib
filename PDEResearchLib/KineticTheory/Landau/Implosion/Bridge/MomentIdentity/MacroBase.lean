import PDEResearchLib.KineticTheory.Implosion.Spaces.ProfileBounds

/-!
# The moment identity (3.11): shared definitions

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981, Appendix A.2.

Notation for the proof of `bridge_macro_identity` (`Bridge/MomentIdentity/MacroIdentity.lean`), at a time `s`
and a point `X`, with `C = C̄_s(X)`, `U = Ū(X)`, `V̊ = (V − U)/C`:

* `tMom B s g ψ X = ∫ ∇_X(M₁^{1/2} g)(X, V)·V ψ(V̊) dV`, the free-transport moment
  (`tMom … (fun w => w j)` is `I₁(g)ⱼ`, `tMom … (fun w => ‖w‖²/3)` is `I₂(g)`, (2.22c));
* `dVr B s X V e = ∂_e V̊ = −(∇C·e/C) V̊ − C⁻¹ ∇Ū e` (the spatial derivative of `V̊` at fixed `V`);
* `trOne`, `trVec`, `trP`: the closed forms of `tMom` of the macroscopic part `M₁^{1/2}F_M(W)`
  against `1, V̊, |V̊|²/3` (`W = (u, p, b)`, `ρ = p + b`):

    `T₁ = ∇ρ·U + ρ ∇·Ū + ∇C·u + C ∇·u`,
    `T_{V̊} = ∇u U + C∇p + (∇·Ū) u + (∇C·U/C) u + ∇Ū u + 2p∇C + C⁻¹ρ ∇Ū U`,
    `T_P = ∇p·U + (5/3)p ∇·Ū + 3∇C·u + C ∇·u + 2(∇C·U/C) p + (2/3)C⁻¹ u·∇Ū U`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3)

variable (B : KineticTheory.Implosion.Background)

/-- The free-transport moment `∫ ∇_X(M₁^{1/2} g)(X, V)·V ψ(V̊) dV`. -/
def tMom (s : ℝ) (g : PhaseFn) (ψ : Vel 3 → ℝ) (X : Vel 3) : ℝ :=
  ∫ V, fderiv ℝ (fun Y => √(B.M1 s Y V) * g Y V) X V * ψ (B.Vring s X V)

/-- `∂_e V̊ = −(∇C̄_s·e/C̄_s) V̊ − C̄_s⁻¹ ∇Ū e` at fixed `V`. -/
def dVr (s : ℝ) (X V e : Vel 3) : Vel 3 :=
  -(⟪gradient (B.Cs s) X, e⟫ / B.Cs s X) • B.Vring s X V - (B.Cs s X)⁻¹ • fderiv ℝ B.Ubar X e

/-- `T₁ = ∇ρ·U + ρ ∇·Ū + ∇C·u + C ∇·u` (closed form of `tMom` of `M₁^{1/2}F_M(W)` against `1`). -/
def trOne (s : ℝ) (W : MacroField) (X : Vel 3) : ℝ :=
  fderiv ℝ (fun Y => (W Y).2.1 + (W Y).2.2) X (B.Ubar X) +
    ((W X).2.1 + (W X).2.2) * div3 B.Ubar X + ⟪gradient (B.Cs s) X, (W X).1⟫ +
    B.Cs s X * div3 (fun Y => (W Y).1) X

/-- `T_{V̊}` (closed form of `tMom` of `M₁^{1/2}F_M(W)` against `V̊`). -/
def trVec (s : ℝ) (W : MacroField) (X : Vel 3) : Vel 3 :=
  fderiv ℝ (fun Y => (W Y).1) X (B.Ubar X) + B.Cs s X • gradient (fun Y => (W Y).2.1) X +
    div3 B.Ubar X • (W X).1 + (⟪gradient (B.Cs s) X, B.Ubar X⟫ / B.Cs s X) • (W X).1 +
    fderiv ℝ B.Ubar X (W X).1 + (2 * (W X).2.1) • gradient (B.Cs s) X +
    ((B.Cs s X)⁻¹ * ((W X).2.1 + (W X).2.2)) • fderiv ℝ B.Ubar X (B.Ubar X)

/-- `T_P` (closed form of `tMom` of `M₁^{1/2}F_M(W)` against `|V̊|²/3`). -/
def trP (s : ℝ) (W : MacroField) (X : Vel 3) : ℝ :=
  fderiv ℝ (fun Y => (W Y).2.1) X (B.Ubar X) + 5 / 3 * (W X).2.1 * div3 B.Ubar X +
    3 * ⟪gradient (B.Cs s) X, (W X).1⟫ + B.Cs s X * div3 (fun Y => (W Y).1) X +
    2 * (⟪gradient (B.Cs s) X, B.Ubar X⟫ / B.Cs s X) * (W X).2.1 +
    2 / 3 * (B.Cs s X)⁻¹ * ⟪(W X).1, fderiv ℝ B.Ubar X (B.Ubar X)⟫

end KineticTheory.Landau.Implosion.MacroId

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (contDiff_bracket_rpow)

/-- Smooth compactly supported macro fields are regular (all weighted norms finite). -/
theorem isMacroRegular_of_compact {W : MacroField} (hW : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (η : ℝ) : IsMacroRegular η W := by
  refine ⟨hW, fun n => ?_⟩
  refine Integrable.lintegral_lt_top (Continuous.integrable_of_hasCompactSupport ?_ ?_)
  · exact ((contDiff_bracket_rpow _).continuous).mul
      ((hW.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2)
  · exact (HasCompactSupport.comp_left (g := fun v => ‖v‖ ^ 2) (hc.iteratedFDeriv (𝕜 := ℝ) n)
      (by simp)).mul_left

end KineticTheory.Landau.Implosion

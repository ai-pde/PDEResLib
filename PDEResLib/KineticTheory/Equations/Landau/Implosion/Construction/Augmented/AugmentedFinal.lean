import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Augmented.AugmentedBounds
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.RegularFamily.RfFamilyJoint
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Augmented.AugmentedDtBound

/-!
# Construction (BCGJVY §10.1): the reformulation (10.1) ⇒ (9.39), assembled

`aug_system_of_augmented` is `system_of_augmented` (`Solution.lean`, which imports this file):
a global solution `F̃` of (10.1) (`g = 1`) gives the global solution `W₁ = F_E(G) − A₂(Ŵ₁)`,
`F̃_m = P_m G` of (9.39) with the bounds `SolutionBounds`, where `G` is the rotation-invariant
regular family agreeing with `F̃` on `[0, ∞)` (`aug_glued_family`). The system is
`aug_isSystem_of_family`; the bounds are `aug_solutionBounds_of` (all its former hypotheses
follow from the classes `IsRegularFamily`, `IsMacroFamily` since 2026-11-17).

**Proved (W14-D16)**: the two framework lemmas `aug_FE_dt_regular_of` (`AugmentedDt.lean`; the
time derivatives of `F_E(G)` are macro-regular) and `aug_FE_projMicro_dt_bound` (their `Xⁿ` norms
and the `Yⁿ` norms of the time derivatives of `P_m G` are bounded by the `Y^{n'}` norms of
`∂_s^{≤ j} G`). Both are statements about the decomposition of part C for regular families
(not about Landau): with `cᵢ(s, X) = ⟨G(s, X, ·), Φᵢ(s, X, ·)⟩_V`,
`∂_s^j cᵢ = Σ_l (j choose l) ⟨∂_s^l G, ∂_s^{j−l}Φᵢ⟩` and
`|∂^α_X ∂_s^m Φᵢ| ≲_T ⟨X⟩^{−|α|} e^{−a|V − Ū|²}` on `[−T, T]` for all `m`
(`SymCalcT.basis_iterDt_bound`, `Calculus/SymbolCalculusTimeAll.lean`); Cauchy–Schwarz in `V`
gives the weighted `L²_X` bounds of `∂^α_X ∂_s^j cᵢ`, and
`∂_s^j P_m G = ∂_s^j G − Σ_l (j choose l) Σᵢ ∂_s^l cᵢ ∂_s^{j−l}Φᵢ` is bounded in `Yⁿ` in the
same way (as `PMRep.Dab_projMacro_repr` for `j = 0`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-! ### Framework facts on the moments of regular families -/

/-- **Bounds on the time derivatives of `F_E(G)` and `P_m G`** (framework; W14-D16; `ν > 0` added
2026-11-17: for `ν ≤ 0` the `Y^{n'}` norms drop derivative orders, `yCoeff` cut off): on `[0, T]`,
`‖∂_s^j F_E(G)(s)‖_{Xⁿ_{η̄}} + ‖∂_s^j P_m G(s)‖_{Yⁿ_{η̄}} ≤ K Σ_{i ≤ j} ‖∂_s^i G(s)‖_{Y^{n'}_{η̄}}`,
uniformly over regular families `G`. -/
theorem aug_FE_projMicro_dt_bound (B : Background) (Wt : SpatialWeight) (ϖ : ℕ → ℝ → ℝ)
    {ν : ℝ} (hν : 0 < ν) {B' : Background} (hB : B.Sibling B') (n j : ℕ) (T : ℝ) :
    ∃ (n' : ℕ) (K : ℝ), ∀ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G → ∀ s ∈ Icc 0 T,
      XnNorm Wt n (etaBar B.r) (ϖ n (etaBar B.r))
          (iterDtW j (fun τ => B'.FE τ (G τ)) s) +
        B'.YkNorm Wt s ν n (etaBar B.r) (iterDtF j (fun τ => B'.projMicro τ (G τ)) s) ≤
      K * ∑ i ∈ Finset.range (j + 1), B'.YkNorm Wt s ν n' (etaBar B.r) (iterDtF i G s) :=
  aug_FE_projMicro_dt_bound_pos B Wt ϖ hν hB n j T

/-! ### The assembly -/

section Final

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- **The reformulation §10.1** (`system_of_augmented` of `Solution.lean`): a global solution `F̃`
of (10.1) with `g = 1` and input `Ŵ₁` in the ball (9.36), in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`,
from `F̃_mⁱⁿ + F_M(W₁ⁱⁿ + A₂(Ŵ₁)(0))`, gives a global solution of (9.39) with these data and the
bounds `SolutionBounds` (bound function chosen before `Ŵ₁`). See the module docstring. -/
theorem aug_system_of_augmented {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) :
    ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      let B' := B.atScale (landau γ hγ hc ht) δ hR
      ∀ W1in Fmin, IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in → IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin →
      IsRotInvariant Fmin →
      ∃ Cs : ℕ → ℕ → ℝ → ℝ, (∀ n j T, 0 ≤ Cs n j T) ∧
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        (B'.eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      H.InputBounds Cs W1hat →
      ∀ Ft : ℝ → PhaseFn,
        Ft 0 = (fun X V => Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) →
        (∀ T, 0 < T → IsAugmentedSolutionOn H B' δ 1 W1hat T Ft ∧
          ∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ₁) →
        ∃ W1 Fm, H.IsSystem B' δ W1hat W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
          H.SolutionBounds B' Cs W1 Fm := by
  intro δ hδ hδ1 hR B' W1in Fmin hW1r hW1rad hFr hFm hFrot
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  obtain ⟨Cs, hCs0, hCs⟩ := aug_solutionBounds_of H hL hδ hδ1 hR hW1r hFr
  refine ⟨Cs, hCs0, fun W1hat hW1hat hball hin Ft hFt0 hglob => ?_⟩
  -- the datum
  have hA2r := (H.A2_solves W1hat hW1hat).1.2.1 0
  have hreg0 : IsPhaseRegular (etaBar B.r) (Ft 0) := by
    rw [hFt0]
    exact isPhaseRegular_add hFr
      (isPhaseRegular_FM B' le_rfl (Background.isMacroRegular_add_bs hW1r hA2r.1))
  have hrot0 : IsRotInvariant (Ft 0) := by
    rw [hFt0]
    exact rf_isRotInvariant_add hFrot (rf_FM_rot (Implosion.MacroStability.isRadialMacro_add_bs
        hW1rad hA2r.2) 0)
  -- the regular family of the global solution
  obtain ⟨G, hG, hGrot, hGF, hGev⟩ := aug_glued_family H hL hB' hδ hδ1 hW1hat hball hglob
    hreg0 hrot0
  obtain ⟨hsys, hW0, hFm0⟩ := aug_isSystem_of_family H hR hFr hFm hW1hat
    (fun T hT => (hglob T hT).1) hFt0 hG hGrot hGF hGev
  exact ⟨_, _, hsys, hW0, hFm0, hCs W1hat hW1hat hball hin Ft hFt0 hglob G hG hGev⟩

end Final

end KineticTheory.Landau.Implosion

end

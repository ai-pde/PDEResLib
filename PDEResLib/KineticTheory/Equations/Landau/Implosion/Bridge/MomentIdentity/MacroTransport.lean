import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroTransportAux

/-!
# The moment identity (3.11): free transport of the macroscopic part

BCGJVY Appendix A.2, the terms `I`, `II` for `F̃_M`. For phase-regular `g` and `W = F_E(g)`
(so `P_M g = F_M(W)`, `FM_FE`), the free-transport moments of `M₁^{1/2}P_M g` against
`1, V̊, |V̊|²/3` are the closed forms `trOne`, `trVec`, `trP` of `MacroBase.lean`
(`tMom_projMacro`). Proof (conservation form):
`∫ ∇_X(M₁^{1/2}P_M g)·V ψ(V̊) = Σₖ ∂ₖ ∫ M₁^{1/2}P_M g Vₖ ψ(V̊) − ∫ M₁^{1/2}P_M g ∇ψ(V̊)·∂_V V̊`,
the first term by differentiation under the integral (`FMAux.LDX`, `P_M g` phase-regular,
`PMReg.isPhaseRegular_projMacro'`, `TrAux.LDX_mul_poly`) of the closed forms `gauss_one`,
`gauss_vec`, `gauss_P`, the second by `gauss_dvec`, `gauss_dP`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3)

variable (B : KineticTheory.Implosion.Background)

/-- The macroscopic fields `F_E(g)` of a phase-regular `g` are smooth. -/
theorem contDiff_FE {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    ContDiff ℝ ∞ (B.FE s g) :=
  contDiff_FE' B hs hg

/-- **Free transport of the macroscopic part** (BCGJVY App. A.2): the moments
`∫ ∇_X(M₁^{1/2}P_M g)·V ψ(V̊)` for `ψ = 1, V̊ⱼ, |V̊|²/3` are `trOne`, `trVec`, `trP` of
`W = F_E(g)`. -/
theorem tMom_projMacro {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (X : Vel 3) :
    tMom B s (B.projMacro s g) (fun _ => 1) X = trOne B s (B.FE s g) X ∧
    (∀ j : Fin 3, tMom B s (B.projMacro s g) (fun w => w j) X = trVec B s (B.FE s g) X j) ∧
    tMom B s (B.projMacro s g) (fun w => ‖w‖ ^ 2 / 3) X = trP B s (B.FE s g) X :=
  ⟨TrAux.tMom_one B hs hg X, TrAux.tMom_vec B hs hg X, TrAux.tMom_P B hs hg X⟩

end KineticTheory.Landau.Implosion.MacroId

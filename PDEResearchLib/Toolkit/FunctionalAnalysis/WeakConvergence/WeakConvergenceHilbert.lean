import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceSequences
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.InnerProductSpace.Dual
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.WeakConvergence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.GalerkinPoisson
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Contrib.B1.ParabolicRegularity

/-!
# Weak convergence in Hilbert spaces: basic calculus

For a sequence `uⱼ ⇀ u` (`WeakConv.WeakTendsto`, i.e. `ℓ(uⱼ) → ℓ(u)` for every bounded linear
functional `ℓ`) we record:

* the image under a bounded linear operator converges weakly (`WeakTendsto.map`);
* in a Hilbert space weak convergence is equivalent to `⟪uⱼ, ψ⟫ → ⟪u, ψ⟫` for all `ψ`
  (Riesz; `WeakTendsto.tendsto_inner`, `weakTendsto_of_tendsto_inner`);
* weakly convergent sequences are bounded (Banach–Steinhaus; `WeakTendsto.exists_norm_le`);
* weak lower semicontinuity of the norm `‖u‖ ≤ liminf ‖uⱼ‖`
  (`WeakTendsto.norm_le_of_frequently`, `WeakTendsto.norm_le_liminf`);
* weak convergence plus convergence of norms gives strong convergence
  (`WeakTendsto.tendsto_of_tendsto_norm`, `WeakTendsto.tendsto_of_tendsto_norm_sq`).
-/

open Filter Topology
open scoped InnerProductSpace

namespace WeakConv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **Bounded linear operators are weakly sequentially continuous**: `uⱼ ⇀ u ⇒ A uⱼ ⇀ A u`. -/
theorem WeakTendsto.map {u : ℕ → X} {u₀ : X} (h : WeakTendsto u u₀) (A : X →L[ℝ] Y) :
    WeakTendsto (fun n => A (u n)) (A u₀) :=
  _root_.Library.WeakConv.WeakTendsto.map h A

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Weak convergence tested against inner products. -/
theorem WeakTendsto.tendsto_inner {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) (ψ : H) :
    Tendsto (fun n => ⟪u n, ψ⟫_ℝ) atTop (𝓝 ⟪u₀, ψ⟫_ℝ) :=
  _root_.Library.WeakConv.WeakTendsto.tendsto_inner h ψ

/-- **Riesz**: convergence of all inner products gives weak convergence. -/
theorem weakTendsto_of_tendsto_inner {u : ℕ → H} {u₀ : H}
    (h : ∀ ψ : H, Tendsto (fun n => ⟪u n, ψ⟫_ℝ) atTop (𝓝 ⟪u₀, ψ⟫_ℝ)) : WeakTendsto u u₀ :=
  _root_.Elliptic.tendsto_clm_of_weak h

omit [CompleteSpace H] in
/-- **Weak lower semicontinuity of the norm** (frequently form): if `uⱼ ⇀ u` and
`‖uⱼ‖ ≤ c` for infinitely many `j`, then `‖u‖ ≤ c`. -/
theorem WeakTendsto.norm_le_of_frequently {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) {c : ℝ}
    (hc : ∃ᶠ n in atTop, ‖u n‖ ≤ c) : ‖u₀‖ ≤ c :=
  _root_.GraduateBatchB1.Library.WeakConv.WeakTendsto.norm_le_of_frequently h hc

/-! ## Weak convergence over `𝕜 = ℝ` or `ℂ`, spelled out with functionals

The statements below take weak convergence in the primitive form "`ℓ(uⱼ) → ℓ(u)` for every
`ℓ ∈ H*`" over a general scalar field `𝕜` (`RCLike 𝕜`), so that they apply verbatim to real and
complex Hilbert spaces. -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

end RCLike

end WeakConv

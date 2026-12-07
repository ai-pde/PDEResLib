import PDEResearchLib.FluidEquations.Euler.Compressible.LocalExistence.EuclideanHs.Coefficients
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Continuation.BKM

/-!
# Isentropic Euler: the Beale–Kato–Majda criterion

For `Hˢ` perturbations `U = (σ', u')` of a constant state in sound-speed variables
(`s > n/2 + 1`), the maximal solution exists and is unique, and:

* `isentropicEuler_bkm` — if the maximal time `T*` is finite then
  `∫₀^{T*} ‖∇(σ', u')(t)‖_∞ dt = ∞`;
* `isentropicEuler_eq_top_of_bounded` — if the solution stays bounded in `H^{s₀}` for some
  `n/2 + 1 < s₀ ≤ s`, it is global.

Both are the general quasilinear results (`Quasilinear/Continuation/BKM.lean`) for the Euler
coefficients `eulerCoeff`.
-/

open MeasureTheory Set PDEResLib.BesselPotentialSpace HyperbolicEquations
open HyperbolicEquations.Quasilinear
open scoped ENNReal

noncomputable section

namespace FluidEquations.CompressibleEuler

variable {n : ℕ} {s : ℝ}

/-- If `0 < n` and `(n : ℝ) / 2 + 1 < s`, then there exists `(Tmax : ℝ≥0∞) (w : ℝ → 𝐇ᵣ[n, n + 1]
s)` such that `Tmax` is positive and `IsMaximalSolution (eulerCoeff γ σc uc) hs U₀ Tmax w`. -/
theorem isentropicEuler_exists_maximal (γ σc : ℝ) (uc : Fin n → ℝ) (hn : 0 < n)
    (hs : (n : ℝ) / 2 + 1 < s) (U₀ : 𝐇ᵣ[n, n + 1] s) :
    ∃ (Tmax : ℝ≥0∞) (w : ℝ → 𝐇ᵣ[n, n + 1] s),
      0 < Tmax ∧ IsMaximalSolution (eulerCoeff γ σc uc) hs U₀ Tmax w :=
  exists_isMaximalSolution _ hn n.succ_pos hs U₀

/-- **Beale–Kato–Majda criterion for isentropic Euler.** -/
theorem isentropicEuler_bkm {γ σc : ℝ} {uc : Fin n → ℝ} (hn : 0 < n)
    {hs : (n : ℝ) / 2 + 1 < s} {U₀ : 𝐇ᵣ[n, n + 1] s} {Tmax : ℝ≥0∞}
    {w : ℝ → 𝐇ᵣ[n, n + 1] s} (h : IsMaximalSolution (eulerCoeff γ σc uc) hs U₀ Tmax w)
    (hT : Tmax ≠ ⊤) :
    ∫⁻ t in Ico 0 Tmax.toReal, lipNorm hs (w t : 𝐇[n, n + 1] s) = ⊤ :=
  h.lintegral_lipNorm_eq_top hn n.succ_pos hT

/-- **Persistence of regularity for isentropic Euler.** -/
theorem isentropicEuler_eq_top_of_bounded {γ σc : ℝ} {uc : Fin n → ℝ} (hn : 0 < n)
    {hs : (n : ℝ) / 2 + 1 < s} {s₀ : ℝ} (hs₀ : (n : ℝ) / 2 + 1 < s₀) (h₀ : s₀ ≤ s)
    {U₀ : 𝐇ᵣ[n, n + 1] s} {Tmax : ℝ≥0∞} {w : ℝ → 𝐇ᵣ[n, n + 1] s}
    (h : IsMaximalSolution (eulerCoeff γ σc uc) hs U₀ Tmax w)
    (hb : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
      ‖inclusion _ h₀ (w t : 𝐇[n, n + 1] s)‖ ≤ M) :
    Tmax = ⊤ :=
  h.eq_top_of_bounded hn n.succ_pos hs₀ h₀ hb

end FluidEquations.CompressibleEuler

end

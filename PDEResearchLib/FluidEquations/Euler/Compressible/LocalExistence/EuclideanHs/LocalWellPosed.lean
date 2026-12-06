import PDEResearchLib.FluidEquations.Euler.Compressible.LocalExistence.EuclideanHs.Coefficients
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Uniqueness

/-!
# Isentropic compressible Euler: local well-posedness in `Hˢ(ℝⁿ)`

Around a constant state `Ū = (σ̄, ū)` (sound-speed variable `σ̄`, velocity `ū`), write
`U = Ū + U'`. In sound-speed variables, isentropic Euler is the symmetric system
`∂ₜU' + Σₖ Aₖ(Ū + U') ∂ₖU' = 0` (`SoundSpeed.lean`), and `Aₖ(Ū + U') = A⁰ₖ + Σⱼ U'ⱼ Aʲₖ` with
`eulerCoeff γ σ̄ ū` (`eulerCoeff_eval`). The general quasilinear theorem
`HyperbolicEquations.Quasilinear.quasilinear_localWellPosed` therefore applies to the perturbation
`U' ∈ Hˢ(ℝⁿ; ℝ^{n+1})`, `s > n/2 + 1`.

The symmetric form needs no positivity of `σ`; positivity of `σ̄ + σ'` is only needed to translate
back to the density (`isSoundSystemAt_iff_isEulerAt`).

## Main statements

* `isentropicEuler_localWellPosed` — existence on `[0, c/(1 + ‖U'₀‖)]` with the bound
  `2‖U'₀‖ + 1`, continuity into `L²`, and uniqueness among bounded solutions.
-/

open MeasureTheory Set HyperbolicEquations HyperbolicEquations.Quasilinear

noncomputable section

namespace FluidEquations.CompressibleEuler

variable {n : ℕ} {s : ℝ}

/-- **Local well-posedness of isentropic compressible Euler** in sound-speed variables, for
`Hˢ` perturbations `U'` of a constant state `(σc, uc)`, `s > n/2 + 1`. -/
theorem isentropicEuler_localWellPosed (γ σc : ℝ) (uc : Fin n → ℝ) (hn : 0 < n)
    (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ U₀ : 𝐇ᵣ[n, n + 1] s, ∃ U : ℝ → 𝐇ᵣ[n, n + 1] s,
      IsQuasiSolution (eulerCoeff γ σc uc) hs U₀ (c / (1 + ‖U₀‖)) U ∧ StronglyMeasurable U ∧
      (∀ t, ‖U t‖ ≤ 2 * ‖U₀‖ + 1) ∧
      ContinuousOn (fun t => l2emb n (n + 1) hs (U t)) (Icc 0 (c / (1 + ‖U₀‖))) ∧
      ∀ U', IsQuasiSolution (eulerCoeff γ σc uc) hs U₀ (c / (1 + ‖U₀‖)) U' →
        ∀ᵐ t ∂(volume.restrict (Ioc 0 (c / (1 + ‖U₀‖)))), U' t = U t :=
  quasilinear_localWellPosed (eulerCoeff γ σc uc) hn n.succ_pos hs

end FluidEquations.CompressibleEuler

end

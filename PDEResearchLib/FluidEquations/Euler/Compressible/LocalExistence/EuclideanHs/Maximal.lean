import PDEResearchLib.FluidEquations.Euler.Compressible.LocalExistence.EuclideanHs.FluidVariables
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Continuation.Maximal

/-!
# Isentropic Euler: the maximal solution and the blowup alternative

For `Hˢ` perturbations `U₀` of a constant state `(σ̄, ū)` in sound-speed variables
(`s > n/2 + 1`): the maximal solution of the symmetric system exists on `[0, T*)`, is continuous
into `Hˢ`, and if `T* < ∞` then `‖U(t)‖_{Hˢ} ≥ c/(T* − t) − 1 → ∞`. On every `[0, T] ⊂ [0, T*)`
where `σ̄ + σ' > 0`, the fluid fields `ρ = densityOf(σ̄ + σ')`, `u = ū + u'` solve isentropic Euler
classically. Every classical fluid solution with positive density whose perturbation is bounded
in `Hˢ` lives on an interval `[0, T]` with `T < T*` and coincides with it.

Not included: that `σ̄ + σ'` stays positive up to `T*` (transport of `σ` along the flow of `u`), so
the alternative is stated for the symmetric system.

## Main statements

* `isentropicEuler_maximal`.
-/

open MeasureTheory Set Filter Topology HyperbolicEquations
  HyperbolicEquations.Quasilinear
open scoped ENNReal

noncomputable section

namespace FluidEquations.CompressibleEuler

variable {n : ℕ} {s κ γ : ℝ}

/-- On `(0, T)`, where `σ̄ + σ' > 0` on `[0, T] × ℝⁿ` and the path is differentiable in `t`,
Euler for the fluid variables of `w` is the classical system for the perturbation. -/
theorem isEulerAt_iff_hasDerivAt_path (hκ : 0 < κ) (hγ : 1 < γ) (σc : ℝ) (uc : Fin n → ℝ)
    (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ} {w : ℝ → 𝐇ᵣ[n, n + 1] s}
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 < σc + pathState hs w t x 0) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : Sp n) (hdt : DifferentiableAt ℝ (fun τ => pathState hs w τ x) t) :
    IsEulerAt κ γ (density κ γ σc (pathState hs w)) (velocity uc (pathState hs w)) t x ↔
      HasDerivAt (fun τ => pathState hs w τ x)
        (-classicalOp (eulerCoeff γ σc uc) (pathState hs w t) x) t := by
  refine isEulerAt_iff_hasDerivAt hκ hγ σc uc ?_ ?_ hdt
    ((contDiff_pointwise hs _).differentiable one_ne_zero x)
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact hp τ (Ioo_subset_Icc_self hτ) x
  · exact Eventually.of_forall fun y => hp t (Ioo_subset_Icc_self ht) y

/-- **Maximal solution and blowup alternative for isentropic Euler.** -/
theorem isentropicEuler_maximal (hκ : 0 < κ) (hγ : 1 < γ) (σc : ℝ) (uc : Fin n → ℝ)
    (hn : 0 < n) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ U₀ : 𝐇ᵣ[n, n + 1] s,
      ∃ (Tmax : ℝ≥0∞) (w : ℝ → 𝐇ᵣ[n, n + 1] s),
        w 0 = U₀ ∧ ENNReal.ofReal (c / (1 + ‖U₀‖)) < Tmax ∧
        (∀ T : ℝ, ENNReal.ofReal T < Tmax →
          IsSolutionOn (eulerCoeff γ σc uc) hs T w ∧ ContinuousOn w (Icc 0 T)) ∧
        (Tmax ≠ ⊤ → ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
          c / (Tmax.toReal - t) - 1 ≤ ‖w t‖) ∧
        (Tmax ≠ ⊤ → Tendsto (fun t => ‖w t‖) (𝓝[<] Tmax.toReal) atTop) ∧
        (∀ T : ℝ, ENNReal.ofReal T < Tmax → (∀ t ∈ Icc 0 T, ∀ x, 0 < σc + pathState hs w t x 0) →
          ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun τ => pathState hs w τ x) t ∧
            IsEulerAt κ γ (density κ γ σc (pathState hs w)) (velocity uc (pathState hs w)) t x) ∧
        ∀ (T : ℝ) (w' : ℝ → 𝐇ᵣ[n, n + 1] s), 0 ≤ T → w' 0 = U₀ →
          AEStronglyMeasurable w' (volume.restrict (Ioc 0 T)) →
          (∃ R, ∀ t ∈ Icc 0 T, ‖w' t‖ ≤ R) →
          (∀ t ∈ Icc 0 T, ∀ x, 0 < σc + pathState hs w' t x 0) →
          (∀ x, ContinuousOn (fun t => pathState hs w' t x) (Icc 0 T)) →
          (∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun τ => pathState hs w' τ x) t) →
          (∀ t ∈ Ioo 0 T, ∀ x,
            IsEulerAt κ γ (density κ γ σc (pathState hs w')) (velocity uc (pathState hs w')) t x) →
          ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc 0 T, w' t = w t := by
  obtain ⟨c, hc, hmax⟩ := quasilinear_maximal (eulerCoeff γ σc uc) hn n.succ_pos hs
  refine ⟨c, hc, fun U₀ => ?_⟩
  obtain ⟨Tmax, w, hw0, hlife, hsol, huniq, hblow, htend⟩ := hmax U₀
  refine ⟨Tmax, w, hw0, hlife, hsol, hblow, htend, ?_, ?_⟩
  · intro T hT hp t ht x
    have hcl : IsClassicalSolution (eulerCoeff γ σc uc) T (pathState hs w) :=
      (hsol T hT).1.isClassicalSolution
    have hd := (hcl.2 t ht x).2
    exact ⟨hd.differentiableAt,
      (isEulerAt_iff_hasDerivAt_path hκ hγ σc uc hs hp ht x hd.differentiableAt).2 hd⟩
  · intro T w' hT hw'0 hmeas hR hp hcont hdt heul
    have hcl : IsClassicalSolution (eulerCoeff γ σc uc) T (pathState hs w') :=
      ⟨hcont, fun t ht x => ⟨(contDiff_pointwise hs _).differentiable one_ne_zero x,
        (isEulerAt_iff_hasDerivAt_path hκ hγ σc uc hs hp ht x (hdt t ht x)).1 (heul t ht x)⟩⟩
    exact huniq T w' hT (isSolutionOn_of_classical hs hmeas hR hcl) hw'0

end FluidEquations.CompressibleEuler

end

import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarAux

/-!
# Proposition 9.5, (9.66): Theorem 6.3 with micro-ness at one time

Part of `KineticTheory/Implosion/Bootstrap.lean`, used for `boot_bar_deriv_bs`
(`Prop95Bar.lean`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

`Background.Lmic_estimate_at_bs` (Theorem 6.3, (6.8a), at a given `ν`) asks for
`P_m g(τ) = g(τ)` at all `τ ≥ 0`, but its proof uses it only at the time `s` of the estimate; a
solution of (9.39) on `[0, T)` (`IsSystemOn`) is micro only for `τ < T`. Here: (6.8a) and (6.8b)
with micro-ness only at `s` (`Background.Lmic_estimate_loc_bs`, `Background.Lmic_estimate_loc'_bs`),
and `d/ds‖g‖²_{Y^k_η}` as a `HasDerivAt` of `‖g‖_{Y^k_η}²` (`hasDerivAt_YkNorm_sq_bs`).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


/-- **Theorem 6.3, (6.8a), at a given `ν`, with micro-ness at `s` only** (the proof of
`Background.Lmic_estimate_at_bs`, which uses the micro-ness of `g` only at `s`). -/
theorem Background.Lmic_estimate_loc_bs (B : Background) (Q : CollisionOperator)
    (Wt : SpatialWeight) (hQ : TransportAdmissible Q B.r) {Cγ ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r) (hY : B.YCoerciveAt Q Wt Cγ ν k η) :
    ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ∀ g : ℝ → PhaseFn, IsRegularFamily η g → ∀ s, 0 < s →
      B'.projMicro s (g s) = g s →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            B.cx / 2 * (etaBar B.r - η) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            Cγ / (4 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 -
            C * B'.YkNorm Wt s ν k η (g s) ^ (2 * (1 - Q.theta)) *
              B'.YkLamNorm Q Wt s ν k η (g s) ^ (2 * Q.theta) -
            C * B'.YkNorm Wt s ν k η (g s) * B'.YkLamNorm Q Wt s ν k η (g s) :=
  B.Lmic_estimate_core Q Wt hQ hν hν1 k hη hY

/-- **Theorem 6.3, (6.8b), at a given `ν`, with micro-ness at `s` only**:
`⟨(∂_s − L_mic) g, g⟩_{Y^k_η} ≥ ½ d/ds‖g‖²_{Y^k_η} + (2λ_η − Cε_s)‖g‖²_{Y^k_η} +
C̄_γ/(6ε_s)‖g‖²_{Y^k_{Λ,η}}` for `ε_s ≤ 1` (from `Lmic_estimate_loc_bs` by Young's inequality, as
`Lmic_estimate'`; `gain ≤ 6`). -/
theorem Background.Lmic_estimate_loc'_bs (B : Background) (Q : CollisionOperator)
    (Wt : SpatialWeight) (hQ : TransportAdmissible Q B.r) (hgain : Q.gain ≤ 6) {Cγ ν : ℝ}
    (hCγ : 0 < Cγ) (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r)
    (hY : B.YCoerciveAt Q Wt Cγ ν k η) :
    ∃ C : ℝ, ∀ B', B.Sibling B' →
      ∀ ε₀, 0 < ε₀ → ∀ g : ℝ → PhaseFn, IsRegularFamily η g → ∀ s, 0 < s →
      B'.projMicro s (g s) = g s → B'.eps Q ε₀ s ≤ 1 →
        B'.YkInner Wt s ν k η
            (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) (g s) ≥
          1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            (2 * B.lamEta η - C * B'.eps Q ε₀ s) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            Cγ / (6 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 :=
  B.Lmic_estimate_core' Q Wt hQ hgain hCγ hν hν1 k hη hY

/-- `d/ds‖g‖²_{Y^k_η}` along a regular family, as a `HasDerivAt` of `‖g‖_{Y^k_η}²` with the
derivative written as `deriv` (the form of Theorem 6.3). -/
theorem hasDerivAt_YkNorm_sq_bs (B' : Background) (Wt : SpatialWeight) {η : ℝ}
    {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ} (hs : 0 < s) {ν : ℝ} (hν : 0 < ν)
    (k : ℕ) :
    HasDerivAt (fun τ => B'.YkNorm Wt τ ν k η (g τ) ^ 2)
      (deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s) s := by
  have h := B'.hasDerivAt_YkNormSq Wt hg hs hν k
  have e : (fun τ => B'.YkNorm Wt τ ν k η (g τ) ^ 2) =
      fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal :=
    funext fun τ => Real.sq_sqrt ENNReal.toReal_nonneg
  rw [e, h.deriv]
  exact h

end KineticTheory.Implosion

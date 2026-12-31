import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.Main.MicroBoundGen

/-!
# Proposition 9.5, (9.66)–(9.67): the microscopic part of the `E_{k+1,η̄}` inequality

Part of `KineticTheory/Implosion/Bootstrap/All.lean`, used for `boot_bar_deriv_bs`
(`Prop95Bar.lean`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981, §9.5.3.

`d/ds‖F̃_m‖²_{Y^{2k+2}_{η̄}}` by Theorem 6.3 at `η = η̄` (`λ_{η̄} = 0`, micro-ness at `s` only:
`Lmic_estimate_loc'_bs`), the splitting along the micro equation (`bar_micro_split_bs`), the
nonlinear estimates (8.2) (`N(F̃_m, F̃_m)`, `N(F̃_M, F̃_m)`), (8.4a) (`N(F̃_m, F̃_M)`), (8.4b)
(`N(F̃_M, F̃_M)`, both factors in the `η_` weight, `‖F_M(W)‖_{Y^{2k+2}_{η_}} ≲
‖W‖_{X^{2k+2}_{η_}} ≲ ε_s^{1/2−ℓ}` by (9.45a), (9.47a)), and (6.8e) for the error forcing; the
two cross terms `P_m[V·∇_X F̃_M]`, `P_m[(2d_M + d̃_M)F̃_M]` are kept (they are paired with the
macroscopic cross term in `Prop95Bar.lean`).

Since 2026-11-18 the proof is the common micro bound `micro_bound_mg` (`MicroBoundGen.lean`) at
`η = η̄` (`λ_{η̄} = 0`, `ε_s ≤ ε_s^{1/2}`); its (8.4b) step uses the finer
`‖F̃_M‖_{Y^{2k−2}_{η_}} ≲ ε_s^{2/3−ℓ}` of `low_micro_bound_lw`.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **The microscopic part of (9.66)–(9.67)** (BCGJVY §9.5.3, `I_{L,m,1}`, `I_{N,η̄}`,
`I_{E,m,η̄}`):
under the hypotheses of `boot_bar_deriv_bs`,
`d/ds‖F̃_m‖²_{Y^{2k+2}_{η̄}} ≤ −2⟨P_m[V·∇_X F̃_M], F̃_m⟩ − 2⟨P_m[(2d_M + d̃_M)F̃_M], F̃_m⟩ −
(5C̄_γ/24)ε_s⁻¹‖F̃_m‖²_{Y^{2k+2}_{Λ,η̄}} + Cε_s^{1/2}` (pairings in `Y^{2k+2}_{η̄}`,
`F̃_M = F_M(W₁ + W₂)`). Uses the regularity of the nonlinear pieces
(`Background.nonlinColl_ylin_bs`, whose finiteness part `Background.yfin_nonlinColl_bs` follows
from `gamma_continuous` via `Calculus/CollisionWeighted.lean`). -/
theorem bar_micro_bound_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ ↦ B'.YkNorm Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fm τ) ^ 2) D s ∧
        D ≤ -2 * B'.YkInner Wt s P.ν (2 * P.k + 2) (etaBar B.r)
              (B'.projMicro s (freeTransport (B'.FM s (W1 s + H.A2 W1hat s)))) (Fm s) -
            2 * B'.YkInner Wt s P.ν (2 * P.k + 2) (etaBar B.r) (B'.projMicro s fun X V ↦
              (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (W1 s + H.A2 W1hat s) X V)
              (Fm s) -
            5 * E.Cγ / 24 * ((B'.eps Q δ s)⁻¹ *
              B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ^ 2) +
            C * (B'.eps Q δ s) ^ (1 / 2 : ℝ) := by
  obtain ⟨δ₁, C, hδ₁, hC, h⟩ :=
    H.micro_bound_mg hQ E hEta (etaLow_le_etaBar_bs P) le_rfl hν.2 hk22 hgain
  refine ⟨min δ₁ 1, C, lt_min hδ₁ one_pos, hC, ?_⟩
  intro δ hδ hδ1 hR
  dsimp only
  intro W1hat hW hball T W1 Fm hsys s hs hboot
  have hδle : δ ≤ 1 := hδ1.le.trans (min_le_right _ _)
  obtain ⟨D, hD, hle⟩ := h δ hδ (hδ1.trans_le (min_le_left _ _)) hR W1hat hW hball T W1 Fm
    hsys s hs hboot
  obtain ⟨hε0, hεδ, -, -⟩ := scale_facts_bs P hδ hδle hR hs.1.le
  have hp := Real.rpow_le_rpow_of_exponent_ge hε0 (hεδ.trans hδle)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at hp
  have hlam : B.lamEta (etaBar B.r) = 0 := by simp [Background.lamEta]
  rw [hlam] at hle
  exact ⟨D, hD, by linarith [mul_le_mul_of_nonneg_left hp hC]⟩

end MacroStability

end KineticTheory.Implosion

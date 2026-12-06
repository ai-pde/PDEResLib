import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.MicroBoundGen

/-!
# Proposition 9.5, (9.58a): the microscopic part of the `E_{k+1,η_}` inequality

Auxiliary file for `boot_low_deriv_bs` (`Prop95Low.lean`). BCGJVY = Bedrossian–Chen–Gualdani–
Ji–Vicol–Yang, arXiv 2602.05981, §9.5.1.

`d/ds‖F̃_m‖²_{Y^{2k+2}_{η_}}` by Theorem 6.3 (6.8b) at `η = η_` (micro-ness at `s` only:
`Lmic_estimate_loc'_bs`), the splitting along the micro equation (`bar_micro_split_bs` at `η_`),
the nonlinear estimates (8.2) for `N(F̃_m, F̃_m)`, `N(F̃_M, F̃_m)` (`η₁ = η̄`, `η₂ = η_`), (8.4a)
for `N(F̃_m, F̃_M)` (`η₁ = η_`, `η₂ = η̄`), (8.4b) for `N(F̃_M, F̃_M)` (with
`‖F̃_M‖_{Y^{2k−2}_{η_}} ≲ ‖W‖_{X^{2k}_{η_}} ≲ ε_s^{2/3−ℓ}` from (9.45b), (9.47a), and
`‖F̃_M‖_{Y^{2k+2}_{η_}} ≲ ε_s^{1/2−ℓ}` from (9.45a), (9.47a)), and (6.8e) for the error forcing.
The cross term `P_m[(V·∇_X + 2d_M + d̃_M)F̃_M]` is split along `W = W₁ + W₂`
(`YkInner_macroForcing_add_lw`); the pieces are kept (they are estimated in `Prop95Low.lean`).

The finiteness of the `Y_{η_}` norms of the weighted derivatives of `N(f, g)` (needed to split the
pairing) is the hypothesis `hyfin` (BCGJVY use it implicitly; from the interface field
`CollisionOperator.gamma_continuous` it is W14-C24's `YNormSq_Dab_nonlinColl_lt_top`).

Since 2026-11-18 the proof is the common micro bound `micro_bound_mg` (`MicroBoundGen.lean`) at
`η = η_`, which obtains this finiteness from the `η̄` one (`nonlinColl_ylin_bs`), so `hyfin` is
no longer used; only the splitting `YkInner_macroForcing_add_lw` is done here.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **The microscopic part of (9.58a)** (BCGJVY §9.5.1, `I_{L,m,1}`, `I_{L,m,2}`, `I_{N,η_}`,
`I_{E,m,η_}`): under the hypotheses of `boot_low_deriv_bs` and the finiteness `hyfin` of the
`Y_{η_}` norms of the weighted derivatives of `N(f, g)` for `f`, `g` phase-regular at `η̄`,
`d/ds‖F̃_m‖²_{Y^{2k+2}_{η_}} ≤ −4λ_{η_}‖F̃_m‖²_{Y^{2k+2}_{η_}} −
2(⟨P_m[V·∇_X F_M(W₁)], F̃_m⟩ + ⟨P_m[(2d_M + d̃_M)F_M(W₁)], F̃_m⟩) −
2⟨P_m[(V·∇_X + 2d_M + d̃_M)F_M(W₂)], F̃_m⟩ − (5C̄_γ/24)ε_s⁻¹‖F̃_m‖²_{Y^{2k+2}_{Λ,η_}} + Cε_s`
(pairings in `Y^{2k+2}_{η_}`). -/
theorem low_micro_bound_lw (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6)
    (hyfin : ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g, IsPhaseRegular (etaBar B.r) f →
      IsPhaseRegular (etaBar B.r) g → ∀ a b : MI,
        YNormSq P.etaLow (B'.Dab Wt s a b (B'.nonlinColl Q s f g)) < ⊤) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ => B'.YkNorm Wt τ P.ν (2 * P.k + 2) P.etaLow (Fm τ) ^ 2) D s ∧
        D ≤ -(4 * B.lamEta P.etaLow) * B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s) ^ 2 -
            2 * (B'.YkInner Wt s P.ν (2 * P.k + 2) P.etaLow
              (B'.projMicro s (freeTransport (B'.FM s (W1 s)))) (Fm s) +
            B'.YkInner Wt s P.ν (2 * P.k + 2) P.etaLow (B'.projMicro s fun X V =>
              (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (W1 s) X V) (Fm s)) -
            2 * B'.YkInner Wt s P.ν (2 * P.k + 2) P.etaLow
              (B'.macroForcing s (B'.FM s (H.A2 W1hat s))) (Fm s) -
            5 * E.Cγ / 24 * ((B'.eps Q δ s)⁻¹ *
              B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s) ^ 2) +
            C * B'.eps Q δ s := by
  have _hyfin := hyfin -- redundant: `micro_bound_mg` derives the finiteness at `η̄`
  have hηle := etaLow_le_etaBar_bs P
  obtain ⟨δ₁, C, hδ₁, hC, h⟩ := H.micro_bound_mg hQ E hEta le_rfl hηle hν.1 hk22 hgain
  refine ⟨δ₁, C, hδ₁, hC, ?_⟩
  intro δ hδ hδ1 hR
  dsimp only
  intro W1hat hW hball T W1 Fm hsys s hs hboot
  obtain ⟨D, hD, hle⟩ := h δ hδ hδ1 hR W1hat hW hball T W1 Fm hsys s hs hboot
  have hcr := (B.atScale Q δ hR).YkInner_macroForcing_add_lw Wt hs.1.le P.ν (2 * P.k + 2)
    (isMacroRegular_mono_bs hηle (hsys.1.2.1 s).1)
    (isMacroRegular_mono_bs hηle ((H.A2_solves W1hat hW).1.2.1 s).1)
    ((hsys.2.1.mono_bs hηle).isPhaseRegular s)
  exact ⟨D, hD, by linarith⟩

end MacroStability

end KineticTheory.Implosion

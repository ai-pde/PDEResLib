import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.Main
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Operator.TimeDependent

/-!
# Linear stability of the macroscopic part: the package used in §9 (BCGJVY §4)

`macro_linear_stability` collects what the nonlinear argument of BCGJVY §9 uses from §4, for
`k ≥ k₀` and `η ∈ [−6, η̄)`, in the space `X^{2k}_{ℂ,η}` of Theorem 4.2:

* the coercivity (4.5a) of `L_{E,s}` (Theorem 4.2), uniformly in `s ≥ 0`, `R₀ ≥ R₀₁`;
* the compact operator `K_{k,η}` (Proposition 4.6 (a), (b), (d));
* the semigroups `e^{sL_E}`, `e^{s(L_E − K)}` with `‖e^{s(L_E−K)}‖ ≤ e^{−λ_η s}`,
  `‖e^{sL_E}‖ ≤ e^{C_k s}`, `{Re z > −λ_η} ⊂ ρ(L_E − K)` (Proposition 4.7);
* for every `λ_s < λ_η`, the finite-codimension decomposition with decay `e^{−λ_s s}` on the stable
  part (§4.3.3).

It is **proved** from Proposition 4.6 (`compact_perturbation`), the generation part of
Proposition 4.7 (`exists_c0Semigroup_LE`), and the abstract semigroup results
(`semigroup_estimates`, `hyperbolic_decomposition_abstract`).
-/

open Real Set MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

/-- Scalar multiplication on `XC p n` is continuous. -/
local instance (p : XPar) (n : ℕ) : ContinuousSMul ℂ (XC p n) :=
  IsBoundedSMul.continuousSMul

/-- **Macroscopic linear stability** (BCGJVY Theorem 4.2, Propositions 4.6, 4.7, §4.3.3). -/
theorem macro_linear_stability {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    (hr : P.r ≤ 2) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη : ℝ, 0 < Rη ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ (ϖ : ℝ) (hϖ : 0 < ϖ) (Cb : ℝ), 0 < Cb ∧
        (∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
          RCLike.re (xInner w.field η ϖ (2 * k) (LEs P χ R0 s W) W) ≤
            -lamEta P η * xNormSq w.field η ϖ (2 * k) W +
              Cb * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2) ∧
        ∃ K0 : XC (w.par η 1 one_pos) 0 →L[ℂ] XC (w.par η 1 one_pos) (2 * k + 6),
          (∀ f, K0 f ∈ supportedIn (w.par η 1 one_pos) (2 * k + 6) (4 * Rη)) ∧
          IsCompactOperator (kOnX P w hϖ k K0) ∧
          (∀ R0 s : ℝ, w.R01 ≤ R0 → ∀ hR0 : 1 ≤ R0, 0 ≤ s → ∀ W : radialTest,
            RCLike.re ⟪ofRad (LEsRad P hχ (zero_le_one.trans hR0) s W) - kOnX P w hϖ k K0 (ofRad W),
              (ofRad W : XC (w.par η ϖ hϖ) (2 * k))⟫_ℂ ≤
              -lamEta P η * ‖(ofRad W : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2) ∧
          ∃ TL TD : C0Semigroup ℂ (XC (w.par η ϖ hϖ) (2 * k)),
            TL.generator = (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).closure ∧
            TD.generator = C0Semigroup.addBounded TL.generator (-kOnX P w hϖ k K0) ∧
            TD.IsBound 1 (-lamEta P η) ∧
            TL.IsBound 1 (-lamEta P η + ‖kOnX P w hϖ k K0‖) ∧
            {z : ℂ | -lamEta P η < z.re} ⊆ Spectral.resolventSet TD.generator ∧
            ∀ lamS : ℝ, lamS < lamEta P η →
              ∃ Q : XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] XC (w.par η ϖ hϖ) (2 * k), Q * Q = Q ∧
                FiniteDimensional ℂ (LinearMap.range
                  (Q : XC (w.par η ϖ hϖ) (2 * k) →ₗ[ℂ] XC (w.par η ϖ hϖ) (2 * k))) ∧
                (∀ t : ℝ, 0 ≤ t → Commute (TL t) Q) ∧
                (∀ x, Q x ∈ TL.generator.domain) ∧
                (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, Q x = 0 →
                  ‖TL t x‖ ≤ C * Real.exp (-lamS * t) * ‖x‖) ∧
                (Spectral.spectrum TL.generator ∩ {z : ℂ | -lamS < z.re}).Finite ∧
                ∀ z ∈ Spectral.spectrum TL.generator, -lamS < z.re →
                  Spectral.HasEigenvalue TL.generator z := by
  obtain ⟨k1, hk1, hcp⟩ := compact_perturbation P hχ w hr
  obtain ⟨k2, -, hgen⟩ := exists_c0Semigroup_LE P hχ w hr
  refine ⟨max k1 k2, hk1.trans (le_max_left _ _), fun η hη ↦ ?_⟩
  obtain ⟨Rη, hRη, hcpη⟩ := hcp η hη
  refine ⟨Rη, hRη, fun k hk ↦ ?_⟩
  obtain ⟨ϖ, hϖ, Cb, hCb, hcoer, K0, ha, hb, -, hdS, hdE⟩ :=
    hcpη k ((le_max_left _ _).trans hk)
  obtain ⟨TL, hTL, -⟩ := hgen η hη k ((le_max_right _ _).trans hk) ϖ hϖ
  obtain ⟨TD, hTD, hbD, hbL, hres⟩ := semigroup_estimates P TL hTL (kOnX P w hϖ k K0) hdE
  refine ⟨ϖ, hϖ, Cb, hCb, hcoer, K0, ha, hb, hdS, TL, TD, hTL, hTD, hbD, hbL, hres,
    fun lamS hlamS ↦ ?_⟩
  exact hyperbolic_decomposition_abstract TL TD _ hb hTD hbD hlamS

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end

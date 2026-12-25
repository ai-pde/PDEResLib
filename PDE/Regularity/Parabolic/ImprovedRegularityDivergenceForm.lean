import PDE.Methods.Galerkin.Parabolic.HilbertWeakTimeDerivative
import PDE.FunctionSpaces.SobolevSpace.H2H10
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.SmoothBoundary
import PDE.Background.CalculusMeasureTheory.ENCoordinates

/-!
# Improved regularity for symmetric divergence-form parabolic equations (Evans §7.1.3, Thm 5(ii))

Setting (Evans §7.1.3, (45); USTC PDE2 Lecture-note Problem 3.3.2): `U ⊆ ℝᵈ` bounded open with
smooth boundary, `T > 0`, and the time-independent symmetric divergence-form operator

  `Lv = −∂ⱼ(aⁱʲ(x) ∂ᵢv)`,   `aⁱʲ = aʲⁱ` smooth on `Ū`,   `λ|ξ|² ≤ aⁱʲ(x) ξᵢ ξⱼ ≤ Λ|ξ|²`  (`0 < λ ≤ Λ`).

For `f ∈ H¹(0,T;L²(U))`, `g ∈ H²(U) ∩ H¹₀(U)` and the weak solution `u` of
`uₜ + Lu = f`, `u = 0` on `∂U`, `u(0) = g`, the theorem asserts

  `u ∈ L^∞(0,T;H²(U))`, `uₜ ∈ L^∞(0,T;L²(U)) ∩ L²(0,T;H¹₀(U))`, `uₜₜ ∈ L²(0,T;H⁻¹(U))`

with `ess sup_t (‖u(t)‖²_{H²} + ‖uₜ(t)‖²_{L²}) + ‖uₜ‖²_{L²(0,T;H¹₀)} + ‖uₜₜ‖²_{L²(0,T;H⁻¹)}
≤ C (‖f‖²_{H¹(0,T;L²)} + ‖g‖²_{H²})`, `C = C(U, T, λ, Λ, a)`.

This module fixes the **statement** in the library's Gelfand-triple language
(`H1U0 ⊂ L² ⊂ H1U0_dual`, Bochner spaces `L2TH10U`, `L2TH10U_dual`, `L2TL2`, `LinfTL2`, the
weak time derivative `IsWeakTimeDeriv`, the `H¹(0,T;L²)` relation
`HilbertBochner.IsWeakTimeDerivHilbert`, and `H²(U) ∩ H¹₀(U) = Sobolev.H2H10`):

* `Parabolic.ImprovedRegularity.principalForm a u v = ∫_U Σᵢⱼ aⁱʲ ∂ᵢu ∂ⱼv` — the form `B[u,v]`;
* `Parabolic.ImprovedRegularity.IsWeakSolutionDivForm a T f u u'` — `u'` is the weak time
  derivative of `u` and `⟨u'(t), v⟩ + B[u(t), v] = (f(t), v)_{L²}` for a.e. `t` and all `v ∈ H¹₀`;
* `Parabolic.ImprovedRegularity.HasInitialValue T u g₀` — `u(0) = g₀` through the continuous
  `L²(U)`-representative of `u` on `[0,T]`;
* `Parabolic.ImprovedRegularity.IsSmoothSymmetricElliptic a U lam Lam` — the coefficient
  hypotheses (smooth on a neighbourhood of `Ū`, symmetric and uniformly elliptic with constants
  `λ ≤ Λ` on `Ū`);
* `Parabolic.ImprovedRegularity.Conclusion T C f f' g u u'` — the three regularity assertions and
  the estimate with constant `C`;
* `Parabolic.ImprovedRegularity.ImprovedRegularitySmoothDomains` — the theorem for every bounded
  smooth domain `Ω ⊆ EN m` (Sobolev spaces on `toPi m '' Ω ⊆ RN m`), **currently an open
  library obligation** (see `audits/graduate_v2/deps/parabolic_improved_regularity.md` for the
  decomposition into the source's intermediate steps).
-/

open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone

namespace Parabolic.ImprovedRegularity

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The symmetric divergence-form bilinear form `B[u,v] = ∫_U Σᵢⱼ aⁱʲ(x) ∂ᵢu ∂ⱼv dx` on `H¹₀(U)`
(weak partial derivatives `partialU`). -/
noncomputable def principalForm (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (u v : H1U0 d U hU) : ℝ :=
  ∫ x, ∑ i, ∑ j, a i j x * partialU i u x * partialU j v x ∂(μU d U)

/-- **Weak solution** of `uₜ + Lu = f`, `u = 0` on `∂U` (Evans §7.1.1, Def. 5, without the
initial condition): `u ∈ L²(0,T;H¹₀)`, its weak time derivative `u' ∈ L²(0,T;H⁻¹)`
(`IsWeakTimeDeriv`), and `⟨u'(t), v⟩ + B[u(t), v] = (f(t), v)_{L²(U)}` for a.e. `t ∈ [0,T]` and
every `v ∈ H¹₀(U)`. -/
def IsWeakSolutionDivForm (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (T : ℝ) (f : L2TL2 d U T)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) : Prop :=
  IsWeakTimeDeriv T u u' ∧
    ∀ v : H1U0 d U hU, ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      (u' t) v + principalForm a (u t) v = ⟪f t, WkpU.toLp v.val⟫_ℝ

/-- **Initial condition `u(0) = g₀`** for `u ∈ L²(0,T;H¹₀(U))`: `u` has a representative
`ũ ∈ C([0,T];L²(U))` (`ũ(t) = u(t)` in `L²(U)` for a.e. `t`) with `ũ(0) = g₀`. -/
def HasInitialValue (T : ℝ) (u : L2TH10U d U hU T) (g₀ : Lp ℝ 2 (μU d U)) : Prop :=
  ∃ ũ : ℝ → Lp ℝ 2 (μU d U), ContinuousOn ũ (Icc (0:ℝ) T) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ũ t = WkpU.toLp (u t).val) ∧ ũ 0 = g₀

/-- **Coefficient hypotheses** of Evans §7.1.3 (45) for the symmetric divergence-form operator:
`aⁱʲ` smooth on a neighbourhood of `Ū` (the extension reading of `C^∞(Ū)`), symmetric on `Ū`,
and uniformly elliptic with `λ|ξ|² ≤ aⁱʲ(x) ξᵢ ξⱼ ≤ Λ|ξ|²` on `Ū`, `0 < λ ≤ Λ`. -/
def IsSmoothSymmetricElliptic (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ))
    (lam Lam : ℝ) : Prop :=
  (∃ O : Set (Fin d → ℝ), IsOpen O ∧ closure U ⊆ O ∧ ∀ i j, ContDiffOn ℝ ∞ (a i j) O) ∧
  (∀ i j, ∀ x ∈ closure U, a i j x = a j i x) ∧
  0 < lam ∧ lam ≤ Lam ∧
  (∀ x ∈ closure U, ∀ ξ : Fin d → ℝ,
    lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j ∧
    ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)

/-- **Conclusion of the improved regularity theorem** with constant `C`, for data
`f ∈ H¹(0,T;L²(U))` (derivative `f'`), `g ∈ H²(U) ∩ H¹₀(U)` and the weak solution `(u, u')`:

* `u ∈ L^∞(0,T;H²(U))`: an element `u₂ ∈ L^∞(0,T; H² ∩ H¹₀)` with `u₂(t) = u(t)` in `H¹₀` a.e.;
* `uₜ ∈ L²(0,T;H¹₀(U))`: an element `ut ∈ L²(0,T;H¹₀)` with `u'(t) = ι(ut(t))` in `H⁻¹` a.e.
  (`ι : H¹₀ → H⁻¹` the Gelfand-triple inclusion `w ↦ (w, ·)_{L²}`);
* `uₜ ∈ L^∞(0,T;L²(U))`: an element `utInf ∈ L^∞(0,T;L²)` with `utInf(t) = ut(t)` in `L²` a.e.;
* `uₜₜ ∈ L²(0,T;H⁻¹(U))`: an element `utt ∈ L²(0,T;H⁻¹)` which is the weak time derivative of
  `ut`;
* the estimate, in the equivalent a.e. form of the essential supremum:
  `‖u₂(t)‖²_{H²} + ‖ut(t)‖²_{L²} + ‖ut‖²_{L²(0,T;H¹₀)} + ‖utt‖²_{L²(0,T;H⁻¹)}
     ≤ C (‖f‖²_{L²(0,T;L²)} + ‖f'‖²_{L²(0,T;L²)} + ‖g‖²_{H²})` for a.e. `t ∈ [0,T]`. -/
def Conclusion (T C : ℝ) (f f' : L2TL2 d U T) (g : Sobolev.H2H10 d U hU)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) : Prop :=
  ∃ (u₂ : Lp (Sobolev.H2H10 d U hU) (⊤ : ℝ≥0∞) (volume.restrict (Icc (0:ℝ) T)))
    (ut : L2TH10U d U hU T) (utInf : LinfTL2 d U T) (utt : L2TH10U_dual d U hU T),
    (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), Sobolev.H2H10.toH1U0 (u₂ t) = u t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), u' t = H1U0_inclusion_Hinv (ut t)) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), utInf t = WkpU.toLp (ut t).val) ∧
    IsWeakTimeDeriv T ut utt ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      ‖u₂ t‖ ^ 2 + ‖WkpU.toLp (ut t).val‖ ^ 2 + ‖ut‖ ^ 2 + ‖utt‖ ^ 2
        ≤ C * (‖f‖ ^ 2 + ‖f'‖ ^ 2 + ‖(g : HkU d 2 U hU)‖ ^ 2))

/-- **Improved parabolic regularity on bounded smooth domains** (Evans §7.1.3, Theorem 5(ii), for
the symmetric divergence-form operator `Lv = −∂ⱼ(aⁱʲ ∂ᵢv)`): for every bounded open
`Ω ⊆ ℝⁿ` (`n = m + 1`) with smooth boundary, `T > 0`, and smooth symmetric uniformly elliptic
coefficients with constants `λ ≤ Λ`, there is `C = C(Ω, T, λ, Λ, a)` such that for all
`f ∈ H¹(0,T;L²)` (derivative `f'`), `g ∈ H² ∩ H¹₀` and every weak solution `(u, u')` of
`uₜ + Lu = f`, `u = 0` on `∂Ω`, `u(0) = g`, the `Conclusion` holds with constant `C`.

The Sobolev spaces live on `toPi m '' Ω ⊆ RN m` (`ENCoordinates`); `HasSmoothBoundary` is the
cylinder-chart smooth-boundary condition of the divergence-theorem framework. -/
def ImprovedRegularitySmoothDomains : Prop :=
  ∀ (m : ℕ) (Ω : Set (EN m)) (hΩ : IsOpen Ω), IsBounded Ω → HasSmoothBoundary Ω →
  ∀ (T : ℝ), 0 < T →
  ∀ (a : Fin (dN m : ℕ) → Fin (dN m : ℕ) → RN m → ℝ) (lam Lam : ℝ),
    IsSmoothSymmetricElliptic a (toPi m '' Ω) lam Lam →
  ∃ C : ℝ, ∀ (f f' : L2TL2 (dN m) (toPi m '' Ω) T),
    HilbertBochner.IsWeakTimeDerivHilbert T f f' →
    ∀ (g : Sobolev.H2H10 (dN m) (toPi m '' Ω) (isOpen_image_toPi hΩ))
      (u : L2TH10U (dN m) (toPi m '' Ω) (isOpen_image_toPi hΩ) T)
      (u' : L2TH10U_dual (dN m) (toPi m '' Ω) (isOpen_image_toPi hΩ) T),
      IsWeakSolutionDivForm a T f u u' → HasInitialValue T u (WkpU.toLp g.val) →
      Conclusion T C f f' g u u'

end Parabolic.ImprovedRegularity

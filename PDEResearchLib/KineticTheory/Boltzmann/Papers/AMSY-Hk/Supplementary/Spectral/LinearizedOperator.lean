import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator

/-!
# The linearized Boltzmann operator in the Gaussian space

AMSY §4.1 studies `L(µ) h = µ^{-1/2}(Q(µ^{1/2} h, µ) + Q(µ, µ^{1/2} h))` on `L²_v`, "defined on a
dense subset" and self-adjoint by [CIP, Ch. 7]. Its quadratic form is the Dirichlet form
`-⟨L(µ) h, h⟩ = ¼ ∫∫∫ B |Δh|²` (`complexDirichletForm`). We realize `L(µ)` as the self-adjoint
operator of the closure of this form on the Schwartz functions:

* `T = Δ / 2` restricted to Schwartz functions is closable (it is contained in the closed maximal
  operator `collisionDifferenceOp`), and its closure `coreCollisionDifferenceOp K` is densely
  defined;
* `L(µ) = -T†T` (`linearizedOperator K`) is self-adjoint, nonpositive, and
  `-⟨L(µ) g, h⟩ = ⟨T g, T h⟩`, in particular `-⟨L(µ) g, g⟩ = ¼ ∫ |Δg|²`.

This is the Friedrichs realization of `L(µ)` from the Schwartz core. Its form domain is the
closure of the Schwartz functions in the energy norm; on it the spectral gap holds without any
moment premise (`LinearizedGap`).

## Hypotheses

Only the upper half of AMSY (1.3) enters: the kinetic factor `|z|^γ` off the diagonal, the
angular tail bound of order `2s` with `s < 1`, and `γ + 2s ≥ 0`. AMSY assumes
`b(cos θ) sin θ ∼ θ^{-1-2s}`, `0 < s < 1`, `0 < γ ≤ 1`, which implies these.

## Main definitions

* `schwartzCore d`: the complex Schwartz functions in `L²(ℝᵈ)`;
* `coreCollisionDifferenceOp K`: the closure of `Δ / 2` on the Schwartz core;
* `linearizedOperator K`: `L(µ) = -T†T`.

## Main results

* `isSelfAdjoint_linearizedOperator`;
* `inner_linearizedOperator`: `⟪L(µ) g, h⟫ = -⟪T g, T h⟫`;
* `re_inner_linearizedOperator_self`: `re ⟪L(µ) g, g⟫ = -¼ ∫ |Δg|²`;
* `inner_linearizedOperator_comm`: symmetry; `re_inner_linearizedOperator_self_nonpos`.
-/

open MeasureTheory Metric Filter Set PDEResLib LinearPMap
open scoped ENNReal NNReal SchwartzMap InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- `L(µ)` is self-adjoint ([CIP, Ch. 7] in AMSY §4.1). -/
theorem isSelfAdjoint_linearizedOperator {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    IsSelfAdjoint (linearizedOperator K) :=
  isSelfAdjoint_neg (isSelfAdjoint_adjointCompSelf
    (dense_coreCollisionDifferenceOp_domain h hd hs hγ hk)
    (isClosed_coreCollisionDifferenceOp K))

/-- `-⟪L(µ) g, g⟫ = ¼ ∫∫∫ B |Δg|²`: the quadratic form of `-L(µ)` is the Dirichlet form. -/
theorem re_inner_linearizedOperator_self {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (g : (linearizedOperator K).domain) :
    RCLike.re ⟪linearizedOperator K g, (g : GaussianVelocitySpace d)⟫_ℂ =
      -(complexDirichletForm K ((g : GaussianVelocitySpace d) : Vel d → ℂ)).toReal := by
  have hn := norm_coreCollisionDifferenceOp_sq K ⟨g, linearizedOperator_domain_le K g.2⟩
  rw [inner_linearizedOperator h hd hs hγ hk g ⟨g, linearizedOperator_domain_le K g.2⟩,
    inner_self_eq_norm_sq_to_K, _root_.map_neg, ← hn]
  norm_cast

/-- `L(µ)` is nonpositive. -/
theorem re_inner_linearizedOperator_self_nonpos {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (g : (linearizedOperator K).domain) :
    RCLike.re ⟪linearizedOperator K g, (g : GaussianVelocitySpace d)⟫_ℂ ≤ 0 := by
  rw [re_inner_linearizedOperator_self h hd hs hγ hk g, neg_nonpos]
  exact ENNReal.toReal_nonneg

/-- `L(µ)` is symmetric: `⟪L(µ) g, h⟫ = ⟪g, L(µ) h⟫`. -/
theorem inner_linearizedOperator_comm {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (g f : (linearizedOperator K).domain) :
    ⟪linearizedOperator K g, (f : GaussianVelocitySpace d)⟫_ℂ =
      ⟪(g : GaussianVelocitySpace d), linearizedOperator K f⟫_ℂ := by
  rw [inner_linearizedOperator h hd hs hγ hk g ⟨f, linearizedOperator_domain_le K f.2⟩,
    ← inner_conj_symm (g : GaussianVelocitySpace d),
    inner_linearizedOperator h hd hs hγ hk f ⟨g, linearizedOperator_domain_le K g.2⟩,
    _root_.map_neg, inner_conj_symm]

end KineticTheory.Boltzmann.AMSY

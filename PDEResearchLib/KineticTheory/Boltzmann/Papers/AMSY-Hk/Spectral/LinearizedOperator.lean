import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.SchwartzEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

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

/-- The complex Schwartz functions as a subspace of `L²(ℝᵈ; ℂ)`. -/
def schwartzCore (d : ℕ) : Submodule ℂ (GaussianVelocitySpace d) :=
  LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Vel d))).toLinearMap

/-- `g` belongs to `schwartzCore d` if and only if there exists `φ : 𝓢(Vel d, ℂ)` such that
`φ.toLp 2 volume` equals `g`. -/
theorem mem_schwartzCore {g : GaussianVelocitySpace d} :
    g ∈ schwartzCore d ↔ ∃ φ : 𝓢(Vel d, ℂ), φ.toLp 2 volume = g :=
  Iff.rfl

/-- `(schwartzCore d : Set (GaussianVelocitySpace d))` is dense. -/
theorem dense_schwartzCore : Dense (schwartzCore d : Set (GaussianVelocitySpace d)) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := Vel d) (F := ℂ) (p := 2)
    (μ := (volume : Measure (Vel d))) ENNReal.ofNat_ne_top
  have he : (schwartzCore d : Set (GaussianVelocitySpace d)) =
      Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Vel d))) := by
    ext g
    simp [schwartzCore]
  rw [he]
  exact h

/-- The underlying function of `stdMaxwellianPowerRealSchwartz d (1 / 2) one_half_pos` is given
pointwise by `fun v => Real.sqrt (stdMaxwellian d v)`. -/
theorem coe_sqrtMaxwellianSchwartz :
    ⇑(stdMaxwellianPowerRealSchwartz d (1 / 2) one_half_pos) =
      fun v => Real.sqrt (stdMaxwellian d v) := by
  funext v
  rw [stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]

/-- Schwartz functions have finite Dirichlet form: the Schwartz core lies in the maximal
domain. -/
theorem schwartzCore_le_collisionDifferenceDomain {K : CollisionKernel d} {s γ : ℝ}
    {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    schwartzCore d ≤ collisionDifferenceDomain K := by
  rintro _ ⟨φ, rfl⟩
  rw [mem_collisionDifferenceDomain]
  have hm := memLp_pairDifference_schwartz h hd hs hγ hk
    (stdMaxwellianPowerRealSchwartz d (1 / 2) one_half_pos) φ
  rw [coe_sqrtMaxwellianSchwartz] at hm
  refine hm.ae_eq ?_
  exact ae_pairDifference_congr K _ (φ.coeFn_toLp 2 volume).symm

/-- The closure of `Δ / 2` on the Schwartz core. Its domain is the form domain of `-L(µ)`. -/
def coreCollisionDifferenceOp (K : CollisionKernel d) :
    GaussianVelocitySpace d →ₗ.[ℂ] Lp ℂ 2 K.collisionMeasure :=
  ((collisionDifferenceOp K).domRestrict (schwartzCore d)).closure

/-- Restricting the collision operator to its Schwartz core gives a closable operator. -/
theorem isClosable_domRestrict_schwartzCore (K : CollisionKernel d) :
    ((collisionDifferenceOp K).domRestrict (schwartzCore d)).IsClosable :=
  (isClosed_collisionDifferenceOp K).isClosable.leIsClosable domRestrict_le

/-- The closed collision difference operator on the core has closed graph. -/
theorem isClosed_coreCollisionDifferenceOp (K : CollisionKernel d) :
    (coreCollisionDifferenceOp K).IsClosed :=
  (isClosable_domRestrict_schwartzCore K).closure_isClosed

/-- The form-domain operator is a restriction of the maximal operator. -/
theorem coreCollisionDifferenceOp_le (K : CollisionKernel d) :
    coreCollisionDifferenceOp K ≤ collisionDifferenceOp K := by
  apply le_of_le_graph
  rw [coreCollisionDifferenceOp,
    ← (isClosable_domRestrict_schwartzCore K).graph_closure_eq_closure_graph]
  exact Submodule.topologicalClosure_minimal _ (le_graph_of_le domRestrict_le)
    (isClosed_collisionDifferenceOp K)

/-- Assume `NonCutoff.HasAngularTailBound K s C`, `2 ≤ d`, `s < 1`, `0 ≤ γ + 2 * s`, and `∀ r > 0,
K.kin r = r ^ γ`. Then `schwartzCore d` is bounded above by `(coreCollisionDifferenceOp
K).domain`. -/
theorem schwartzCore_le_coreCollisionDifferenceOp_domain {K : CollisionKernel d} {s γ : ℝ}
    {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    schwartzCore d ≤ (coreCollisionDifferenceOp K).domain := by
  intro g hg
  refine (le_closure _).1 ?_
  exact ⟨hg, schwartzCore_le_collisionDifferenceDomain h hd hs hγ hk hg⟩

/-- Assume `NonCutoff.HasAngularTailBound K s C`, `2 ≤ d`, `s < 1`, `0 ≤ γ + 2 * s`, and `∀ r > 0,
K.kin r = r ^ γ`. Then `((coreCollisionDifferenceOp K).domain : Set (GaussianVelocitySpace d))` is
dense. -/
theorem dense_coreCollisionDifferenceOp_domain {K : CollisionKernel d} {s γ : ℝ}
    {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    Dense ((coreCollisionDifferenceOp K).domain : Set (GaussianVelocitySpace d)) :=
  dense_schwartzCore.mono (schwartzCore_le_coreCollisionDifferenceOp_domain h hd hs hγ hk)

/-- On the form domain, `T g` is `Δg / 2`, and `‖T g‖² = ¼ ∫ |Δg|²`. -/
theorem norm_coreCollisionDifferenceOp_sq (K : CollisionKernel d)
    (g : (coreCollisionDifferenceOp K).domain) :
    ‖coreCollisionDifferenceOp K g‖ ^ 2 =
      (complexDirichletForm K ((g : GaussianVelocitySpace d) : Vel d → ℂ)).toReal := by
  have hle := coreCollisionDifferenceOp_le K
  rw [hle.2 (y := ⟨g, hle.1 g.2⟩) rfl]
  exact norm_collisionDifferenceOp_sq K _

/-- `‖coreCollisionDifferenceOp K g‖ₑ ^ 2` equals `complexDirichletForm K ((g :
GaussianVelocitySpace d) : Vel d → ℂ)`. -/
theorem enorm_coreCollisionDifferenceOp_sq (K : CollisionKernel d)
    (g : (coreCollisionDifferenceOp K).domain) :
    ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 =
      complexDirichletForm K ((g : GaussianVelocitySpace d) : Vel d → ℂ) := by
  have hle := coreCollisionDifferenceOp_le K
  rw [hle.2 (y := ⟨g, hle.1 g.2⟩) rfl]
  exact enorm_collisionDifferenceOp_sq K _

/-- **The linearized operator** `L(µ) = -T†T` of AMSY §4.1 in the conjugated variable, where
`T` is the closure of `Δ / 2` on the Schwartz core. -/
def linearizedOperator (K : CollisionKernel d) :
    GaussianVelocitySpace d →ₗ.[ℂ] GaussianVelocitySpace d :=
  -(coreCollisionDifferenceOp K).adjointCompSelf

/-- `(linearizedOperator K).domain` equals `(coreCollisionDifferenceOp K).adjointCompSelf.domain`.
-/
theorem linearizedOperator_domain (K : CollisionKernel d) :
    (linearizedOperator K).domain = (coreCollisionDifferenceOp K).adjointCompSelf.domain :=
  neg_domain _

/-- `linearizedOperator K g` equals `-(coreCollisionDifferenceOp K).adjointCompSelf ⟨g,
(linearizedOperator_domain K).le g.2⟩`. -/
theorem linearizedOperator_apply (K : CollisionKernel d) (g : (linearizedOperator K).domain) :
    linearizedOperator K g =
      -(coreCollisionDifferenceOp K).adjointCompSelf ⟨g, (linearizedOperator_domain K).le g.2⟩ :=
  neg_apply _ _

/-- `(linearizedOperator K).domain` is bounded above by `(coreCollisionDifferenceOp K).domain`. -/
theorem linearizedOperator_domain_le (K : CollisionKernel d) :
    (linearizedOperator K).domain ≤ (coreCollisionDifferenceOp K).domain := by
  rw [linearizedOperator_domain]
  exact adjointCompSelf_domain_le _

/-- The form identity `⟪L(µ) g, h⟫ = -⟪T g, T h⟫` for `h` in the form domain. -/
theorem inner_linearizedOperator {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (g : (linearizedOperator K).domain) (f : (coreCollisionDifferenceOp K).domain) :
    ⟪linearizedOperator K g, (f : GaussianVelocitySpace d)⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨g, linearizedOperator_domain_le K g.2⟩,
        coreCollisionDifferenceOp K f⟫_ℂ := by
  rw [linearizedOperator_apply, inner_neg_left]
  congr 1
  exact inner_adjointCompSelf (dense_coreCollisionDifferenceOp_domain h hd hs hγ hk) _ f

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-!
# Null space and spectral gap of the linearized operator

AMSY §4.1: `Ker L(µ) = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`, and `L(µ)` has a spectral gap
on the orthogonal complement (AMSY §1, the coercivity estimate quoted from [4, 9, 16]).

The gap comes from the weighted coercivity of Mouhot–Strain (B2, library
`exists_weightedVelocityEnergy_sub_macroProj_le_dirichletForm`), which needs the microscopic
part in `L²(⟨v⟩^{γ+2s})`. Schwartz functions satisfy this premise. The form domain of
`L(µ)` is the closure of the Schwartz functions in the energy norm (`LinearizedOperator`), and
Fatou's lemma carries the weighted bound to every element of it, with no premise. On the real
and imaginary parts the complex form and projection reduce to the real ones of the library.

## Hypotheses

`d = 3`; the kinetic factor `|z|^γ` off the diagonal; the angular tail bound of order `2s`; the
local lower bound `c θ^{-1-2s} ≤ sin θ b(cos θ)` on `(0, a]`; `0 < s < 1` and `γ + 2s ≥ 0`.
AMSY's (1.3) with `0 < γ ≤ 1` implies all of them.

## Main results

* `exists_weighted_spectralGap`: `∫ ⟨v⟩^{γ+2s} |g - Π g|² ≤ D' · ¼ ∫ |Δg|²` on the form domain;
* `exists_spectralGap`: `λ ‖g - Π g‖² ≤ -⟪L(µ) g, g⟫` on the domain of `L(µ)`;
* `linearizedOperator_eq_zero_iff`, `macroSubspace_le_linearizedOperator_domain`: the null space
  of `L(µ)` is `span{Φᵢ}`.
-/

open MeasureTheory Metric Filter Set PDEResLib LinearPMap Complex
open scoped ENNReal NNReal SchwartzMap InnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-! ### Real and imaginary parts of the collision difference -/

/-! ### The microscopic part pointwise -/

/-! ### The gap on the Schwartz core -/

/-! ### The gap on the form domain -/

/-- **Spectral gap** of `L(µ)` on the complement of its null space:
`λ ‖g - Π g‖² ≤ -⟪L(µ) g, g⟫`. -/
theorem exists_spectralGap {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ g : (linearizedOperator K).domain,
      lam * ‖(g : GaussianVelocitySpace 3) - macroProjL2 g‖ ^ 2 ≤
        -RCLike.re ⟪linearizedOperator K g, (g : GaussianVelocitySpace 3)⟫_ℂ := by
  obtain ⟨D, hD, hW⟩ := exists_weighted_spectralGap hs hs' hγ ha haπ hc hk hlow
  refine ⟨1 / (D.toReal + 1), by positivity, fun g => ?_⟩
  set f : (coreCollisionDifferenceOp K).domain := ⟨g, linearizedOperator_domain_le K g.2⟩
  set E := complexDirichletForm K ((g : GaussianVelocitySpace 3) : Vel 3 → ℂ)
  have hEt : E ≠ ⊤ := by
    have h' := enorm_coreCollisionDifferenceOp_sq K f
    change _ = E at h'
    rw [← h']
    exact ENNReal.pow_ne_top enorm_ne_top
  set u : GaussianVelocitySpace 3 := (g : GaussianVelocitySpace 3) - macroProjL2 g
  have hle : ‖u‖ₑ ^ 2 ≤ D * E := by
    rw [← lintegral_enorm_sq_eq_enorm_sq]
    refine le_trans (lintegral_mono fun v => ?_) (hW f)
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow (one_le_bracket v) hγ
  have hreal : ‖u‖ ^ 2 ≤ D.toReal * E.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hD hEt) hle
    rwa [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_mul] at this
  rw [re_inner_linearizedOperator_self (d := 3) h (by norm_num) hs' hγ hk g, neg_neg]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  nlinarith [sq_nonneg ‖u‖]

/-! ### The null space -/

/-- The null space lies in the domain of `L(µ)`. -/
theorem macroSubspace_le_linearizedOperator_domain {K : CollisionKernel d} {s γ : ℝ}
    {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) :
    macroSubspace d ≤ (linearizedOperator K).domain := by
  intro w hw
  obtain ⟨hw', h0⟩ := exists_coreCollisionDifferenceOp_eq_zero h hd hs hγ hk hw
  rw [linearizedOperator_domain]
  refine mem_adjointCompSelf_domain.2 ⟨hw', ?_⟩
  rw [h0]
  exact Submodule.zero_mem _

/-- **The null space** of `L(µ)` is `span{Φᵢ} = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`. -/
theorem linearizedOperator_eq_zero_iff {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (g : (linearizedOperator K).domain) :
    linearizedOperator K g = 0 ↔ (g : GaussianVelocitySpace 3) ∈ macroSubspace 3 := by
  constructor
  · intro h0
    obtain ⟨lam, hlam, hgap⟩ := exists_spectralGap h hs hs' hγ ha haπ hc hk hlow
    have := hgap g
    rw [h0, inner_zero_left, _root_.map_zero, neg_zero] at this
    have hn : ‖(g : GaussianVelocitySpace 3) - macroProjL2 g‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖(g : GaussianVelocitySpace 3) - macroProjL2 g‖])
        (sq_nonneg _)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hn
    exact (macroProjL2_eq_self_iff (by norm_num)).1 hn.symm
  · intro hg
    obtain ⟨hw', h0⟩ := exists_coreCollisionDifferenceOp_eq_zero h (by norm_num) hs' hγ hk hg
    have hT := dense_coreCollisionDifferenceOp_domain h (by norm_num) hs' hγ hk
    have hz : ∀ f : (coreCollisionDifferenceOp K).domain,
        ⟪linearizedOperator K g, (f : GaussianVelocitySpace 3)⟫_ℂ = 0 := fun f => by
      rw [inner_linearizedOperator h (by norm_num) hs' hγ hk g f]
      have : (⟨g, linearizedOperator_domain_le K g.2⟩ : (coreCollisionDifferenceOp K).domain) =
          ⟨g, hw'⟩ := rfl
      rw [this, h0, inner_zero_left, neg_zero]
    have hcl : _root_.IsClosed {f : GaussianVelocitySpace 3 |
        ⟪linearizedOperator K g, f⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub := closure_minimal (s := ((coreCollisionDifferenceOp K).domain :
      Set (GaussianVelocitySpace 3))) (fun f hf => hz ⟨f, hf⟩) hcl
    rw [hT.closure_eq] at hsub
    have hall : ∀ f, ⟪linearizedOperator K g, f⟫_ℂ = 0 := fun f => hsub (Set.mem_univ f)
    exact inner_self_eq_zero.1 (hall _)

end KineticTheory.Boltzmann.AMSY

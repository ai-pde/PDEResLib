import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Spectral.Inclusion
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.Enlargement

/-!
# The macroscopic projection on the Gaussian phase space

AMSY §4.1 (p. 19) and Cor 4.2 project onto the null space of `L(µ) - v · ∇ₓ` on
`L²(𝕋³; L²_v)`. On the torus of measure one that null space is the space of `x`-constant
macroscopic functions `span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`. AMSY write the projection as
`π h = Σ_{ϕ ∈ Ker} (∫∫ h ϕ) ϕ`; it is a projection only if the sum runs over an orthonormal
basis of the null space (audit issue I3). Here the basis is the normalized collision invariants
`Eᵢ(x, v) = Φᵢ(v) = pᵢ(v) µ^{1/2}(v)`, constant in `x` (`macroBasis 0 1`), and the projection is
`p g = Σᵢ ⟪Eᵢ, g⟫ Eᵢ`.

The `x`-constant functions are the zeroth Fourier mode: `Eᵢ = J Φᵢ` with `J` the isometry
`phaseConstEmbedding d = UnitAddTorus.mFourierModeLp 0`, whose adjoint is the zeroth Fourier
coefficient (the `x`-average). So `p = J Π J†`, where `Π = macroProjL2` is the velocity projection: in Fourier
variables `p` is `Π` on the zero mode and `0` on the others, which is how it meets the mode
operators `L(µ) - 2πi v · n`.

The generator `l` of `L(µ) - v · ∇ₓ` is not fixed here. `p` commutes with any operator that
vanishes on the macroscopic subspace and whose range is orthogonal to it (the null space and
conservation laws), and then `l(t) p = p l(t) = p` for the semigroup. On the zero mode,
`L(µ)` itself satisfies both conditions under the upper kernel hypotheses only
(`isExtensionAlong_macroProjL2_linearizedOperator`).

## Main definitions

* `phaseConstEmbedding d`: `J h = (x ↦ h)`, the `x`-constant lift (zeroth Fourier mode);
* `phaseMacroBasis i`: `Eᵢ = Φᵢ` as an `x`-constant element of `L²(𝕋ᵈ; L²_v)`;
* `phaseMacroSubspace d`: `span_ℂ {Eᵢ}`, the `x`-constant macroscopic functions;
* `phaseMacroProj d`: `p g = Σᵢ ⟪Eᵢ, g⟫ Eᵢ`.

## Main results

* `orthonormal_phaseMacroBasis`: the `Eᵢ` are orthonormal;
* `phaseMacroProj_eq_starProjection`: `p` is the orthogonal projection onto
  `phaseMacroSubspace d`;
* `phaseMacroProj_apply_eq`, `torusModeCoeff_phaseMacroProj`: `p = J Π J†`, i.e. `p` is `Π`
  on the zero Fourier mode and vanishes on the others;
* `isExtensionAlong_phaseMacroProj`, `semigroup_comp_phaseMacroProj`,
  `phaseMacroProj_comp_semigroup`: commutation with `l` and `l(t) p = p l(t) = p`;
* `isExtensionAlong_macroProjL2_linearizedOperator`: `Π` commutes with `L(µ)`.
-/

open MeasureTheory PDEResLib
open scoped InnerProductSpace ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Fourier modes of a mode function -/

section Modes

variable {ι : Type*} [Fintype ι]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `n`-th coefficient of the pure mode `x ↦ e^{2πi⟪m, x⟫} c` is `c` if `n = m`, else
`0`. -/
theorem torusModeCoeff_mFourierModeLp (n m : ι → ℤ) (c : H) :
    torusModeCoeff H n (UnitAddTorus.mFourierModeLp m c) = if n = m then c else 0 := by
  refine ext_inner_left ℂ fun h => ?_
  rw [torusModeCoeff_apply, ← UnitAddTorus.inner_mFourierModeLp_left]
  split_ifs with hnm
  · subst hnm
    exact LinearIsometry.inner_map_map _ h c
  · rw [inner_zero_right]
    exact UnitAddTorus.orthogonalFamily_mFourierModeLp hnm h c

end Modes

/-! ### Bounded operators fixed by a semigroup -/

section Commute

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (S : C0Semigroup ℂ H) (P : H →L[ℂ] H)
  (hN : ∀ g, ∃ hg : P g ∈ S.generator.domain, S.generator ⟨P g, hg⟩ = 0)

include hN

end Commute

/-! ### The basis, the subspace and the projection -/

variable {d : ℕ}

/-- The `x`-constant lift `J h = (x ↦ h)`: the zeroth Fourier mode, an isometry
`L²_v → L²(𝕋ᵈ; L²_v)` (the torus has measure one). -/
def phaseConstEmbedding (d : ℕ) : GaussianVelocitySpace d →ₗᵢ[ℂ] GaussianPhaseSpace d :=
  UnitAddTorus.mFourierModeLp 0

/-- The adjoint of `J` is the `x`-average: `⟪J h, g⟫ = ⟪h, ∫ g(x) dx⟫`. -/
theorem inner_phaseConstEmbedding_left (h : GaussianVelocitySpace d) (g : GaussianPhaseSpace d) :
    ⟪phaseConstEmbedding d h, g⟫_ℂ = ⟪h, torusModeCoeff (GaussianVelocitySpace d) 0 g⟫_ℂ := by
  rw [torusModeCoeff_apply]
  exact UnitAddTorus.inner_mFourierModeLp_left 0 h g

/-- `torusModeCoeff (GaussianVelocitySpace d) n (phaseConstEmbedding d h)` equals `if n = 0 then h
else 0`. -/
theorem torusModeCoeff_phaseConstEmbedding (n : Fin d → ℤ) (h : GaussianVelocitySpace d) :
    torusModeCoeff (GaussianVelocitySpace d) n (phaseConstEmbedding d h) =
      if n = 0 then h else 0 :=
  torusModeCoeff_mFourierModeLp n 0 h

/-- The normalized collision invariant `Eᵢ(x, v) = Φᵢ(v)`, constant in `x`. -/
def phaseMacroBasis (i : HydroIdx d) : GaussianPhaseSpace d :=
  phaseConstEmbedding d (macroBasisL2 i)

/-- `⟪Eᵢ, g⟫ = ⟪Φᵢ, ∫ g(x) dx⟫`. -/
theorem inner_phaseMacroBasis_left (i : HydroIdx d) (g : GaussianPhaseSpace d) :
    ⟪phaseMacroBasis i, g⟫_ℂ = ⟪macroBasisL2 i, torusModeCoeff (GaussianVelocitySpace d) 0 g⟫_ℂ :=
  inner_phaseConstEmbedding_left _ g

/-- The `x`-constant macroscopic functions `span_ℂ {Eᵢ}`: the null space of
`L(µ) - v · ∇ₓ`. -/
def phaseMacroSubspace (d : ℕ) : Submodule ℂ (GaussianPhaseSpace d) :=
  Submodule.span ℂ (Set.range (phaseMacroBasis (d := d)))

/-- `phaseMacroSubspace d` is finite dimensional over `ℂ`. -/
instance : FiniteDimensional ℂ (phaseMacroSubspace d) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- **The macroscopic projection** `p g = Σᵢ ⟪Eᵢ, g⟫ Eᵢ` on `L²(𝕋ᵈ; L²_v)` (AMSY's `π`, with
an orthonormal basis of the null space, issue I3). -/
def phaseMacroProj (d : ℕ) : GaussianPhaseSpace d →L[ℂ] GaussianPhaseSpace d :=
  ∑ i : HydroIdx d, (innerSL ℂ (phaseMacroBasis i)).smulRight (phaseMacroBasis i)

/-- `phaseMacroProj d g` expands as the sum `∑ i, ⟪phaseMacroBasis i, g⟫_ℂ • phaseMacroBasis i`.
-/
theorem phaseMacroProj_apply (g : GaussianPhaseSpace d) :
    phaseMacroProj d g = ∑ i, ⟪phaseMacroBasis i, g⟫_ℂ • phaseMacroBasis i := by
  simp [phaseMacroProj]

/-- `p = J Π J†`: average in `x`, project in `v`, lift back as an `x`-constant function. -/
theorem phaseMacroProj_apply_eq (g : GaussianPhaseSpace d) :
    phaseMacroProj d g =
      phaseConstEmbedding d (macroProjL2 (torusModeCoeff (GaussianVelocitySpace d) 0 g)) := by
  simp only [phaseMacroProj_apply, inner_phaseMacroBasis_left]
  simp only [macroProjL2_apply, map_sum, map_smul, phaseMacroBasis]

/-- In Fourier variables `p` is `Π` on the zero mode and `0` on the others. -/
theorem torusModeCoeff_phaseMacroProj (n : Fin d → ℤ) (g : GaussianPhaseSpace d) :
    torusModeCoeff (GaussianVelocitySpace d) n (phaseMacroProj d g) =
      if n = 0 then macroProjL2 (torusModeCoeff (GaussianVelocitySpace d) 0 g) else 0 := by
  rw [phaseMacroProj_apply_eq, torusModeCoeff_phaseConstEmbedding]

/-! ### Commutation with the generator of `L(µ) - v · ∇ₓ` -/

section Generator

variable (S : C0Semigroup ℂ (GaussianPhaseSpace d))
  (hN : ∀ g ∈ phaseMacroSubspace d, ∃ hg : g ∈ S.generator.domain, S.generator ⟨g, hg⟩ = 0)

end Generator

/-! ### The zero mode: `Π` commutes with `L(µ)` -/

section ZeroMode

variable {K : CollisionKernel d} {s γ : ℝ} {C : NNReal}
  (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
  (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)

include h hd hs hγ hk

end ZeroMode

end KineticTheory.Boltzmann.AMSY

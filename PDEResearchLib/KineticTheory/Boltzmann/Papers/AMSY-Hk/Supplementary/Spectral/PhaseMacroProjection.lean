import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap

/-!
# The macroscopic projection on the Gaussian phase space

AMSY §4.1 (p. 19) and Cor 4.2 project onto the null space of `L(µ) - v · ∇ₓ` on
`L²(𝕋³; L²_v)`. On the torus of measure one that null space is the space of `x`-constant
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

end Modes

/-! ### Bounded operators fixed by a semigroup -/

section Commute

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (S : C0Semigroup ℂ H) (P : H →L[ℂ] H)
  (hN : ∀ g, ∃ hg : P g ∈ S.generator.domain, S.generator ⟨P g, hg⟩ = 0)

include hN

/-- If the range of `P` lies in the kernel of the generator, then `S(t) P = P`. -/
theorem semigroup_comp_eq_of_generator_eq_zero {t : ℝ} (ht : 0 ≤ t) : (S t).comp P = P := by
  ext1 g
  obtain ⟨hg, h0⟩ := hN g
  have h := S.apply_eq_exp_smul_of_eigen ⟨_, hg⟩ (z := 0) (by rw [h0, zero_smul]) ht
  rw [mul_zero, Complex.exp_zero, one_smul] at h
  exact h

/-- If moreover `P` commutes with the generator, then `P S(t) = P`. -/
theorem comp_semigroup_eq_of_generator_eq_zero
    (hP : Spectral.IsExtensionAlong S.generator S.generator P) {t : ℝ} (ht : 0 ≤ t) :
    P.comp (S t) = P := by
  rw [← C0Semigroup.comp_eq_of_generator_intertwines S S P hP ht]
  exact semigroup_comp_eq_of_generator_eq_zero S P hN ht

end Commute

/-! ### The basis, the subspace and the projection -/

variable {d : ℕ}

/-- `torusModeCoeff (GaussianVelocitySpace d) 0 (phaseConstEmbedding d h)` equals `h`. -/
theorem torusModeCoeff_zero_phaseConstEmbedding (h : GaussianVelocitySpace d) :
    torusModeCoeff (GaussianVelocitySpace d) 0 (phaseConstEmbedding d h) = h := by
  rw [torusModeCoeff_phaseConstEmbedding, if_pos rfl]

/-- If `0 < d`, then `⟪phaseMacroBasis i, phaseMacroBasis j⟫_ℂ` equals `if i = j then 1 else 0`.
-/
theorem inner_phaseMacroBasis (hd : 0 < d) (i j : HydroIdx d) :
    ⟪phaseMacroBasis i, phaseMacroBasis j⟫_ℂ = if i = j then 1 else 0 := by
  rw [phaseMacroBasis, phaseMacroBasis, LinearIsometry.inner_map_map, inner_macroBasisL2 hd]

/-- The normalized collision invariants are orthonormal in `L²(𝕋ᵈ; L²_v)` (the torus has
measure one). -/
theorem orthonormal_phaseMacroBasis (hd : 0 < d) :
    Orthonormal ℂ (phaseMacroBasis (d := d)) :=
  orthonormal_iff_ite.2 (inner_phaseMacroBasis hd)

/-- `phaseMacroSubspace d` is the image of the velocity null space under `x`-constant
lifting. -/
theorem phaseMacroSubspace_eq_map :
    phaseMacroSubspace d = (macroSubspace d).map
      (phaseConstEmbedding d).toLinearMap := by
  rw [phaseMacroSubspace, macroSubspace, Submodule.map_span, ← Set.range_comp]
  rfl

/-- `g` belongs to `phaseMacroSubspace d` if and only if there exists `w ∈ macroSubspace d` such
that `phaseConstEmbedding d w` equals `g`. -/
theorem mem_phaseMacroSubspace_iff {g : GaussianPhaseSpace d} :
    g ∈ phaseMacroSubspace d ↔ ∃ w ∈ macroSubspace d, phaseConstEmbedding d w = g := by
  rw [phaseMacroSubspace_eq_map]
  rfl

/-- `phaseMacroProj d g` belongs to `phaseMacroSubspace d`. -/
theorem phaseMacroProj_mem (g : GaussianPhaseSpace d) : phaseMacroProj d g ∈ phaseMacroSubspace d :=
  mem_phaseMacroSubspace_iff.2 ⟨_, macroProjL2_mem _, (phaseMacroProj_apply_eq g).symm⟩

/-- `phaseMacroProj d g` vanishes if and only if the macroscopic projection of `torusModeCoeff
(GaussianVelocitySpace d) 0 g` vanishes. -/
theorem phaseMacroProj_eq_zero_iff {g : GaussianPhaseSpace d} :
    phaseMacroProj d g = 0 ↔ macroProjL2 (torusModeCoeff (GaussianVelocitySpace d) 0 g) = 0 := by
  rw [phaseMacroProj_apply_eq, map_eq_zero_iff _ (LinearIsometry.injective _)]

/-- `torusModeCoeff (GaussianVelocitySpace d) 0 (g - phaseMacroProj d g)` equals `torusModeCoeff
(GaussianVelocitySpace d) 0 g - macroProjL2 (torusModeCoeff (GaussianVelocitySpace d) 0 g)`. -/
theorem torusModeCoeff_sub_phaseMacroProj (g : GaussianPhaseSpace d) :
    torusModeCoeff (GaussianVelocitySpace d) 0 (g - phaseMacroProj d g) =
      torusModeCoeff (GaussianVelocitySpace d) 0 g -
        macroProjL2 (torusModeCoeff (GaussianVelocitySpace d) 0 g) := by
  simp only [map_sub, phaseMacroProj_apply_eq, torusModeCoeff_zero_phaseConstEmbedding]

/-- `g - p g` is orthogonal to the `x`-constant macroscopic functions. -/
theorem inner_sub_phaseMacroProj_eq_zero (hd : 0 < d) (g : GaussianPhaseSpace d)
    {w : GaussianPhaseSpace d} (hw : w ∈ phaseMacroSubspace d) :
    ⟪g - phaseMacroProj d g, w⟫_ℂ = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_phaseMacroSubspace_iff.1 hw
  have h : ⟪phaseConstEmbedding d u, g - phaseMacroProj d g⟫_ℂ = 0 := by
    simp only [inner_phaseConstEmbedding_left, torusModeCoeff_sub_phaseMacroProj]
    rw [← inner_conj_symm, inner_sub_macroProjL2_eq_zero hd _ hu, map_zero]
  simp only [← inner_conj_symm (g - phaseMacroProj d g), h, map_zero]

/-- **`p` is the orthogonal projection** onto the `x`-constant macroscopic functions. -/
theorem phaseMacroProj_eq_starProjection (hd : 0 < d) :
    phaseMacroProj d = (phaseMacroSubspace d).starProjection :=
  ContinuousLinearMap.ext fun g => (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (phaseMacroProj_mem g) fun _ hw => inner_sub_phaseMacroProj_eq_zero hd g hw).symm

/-- If `0 < d`, then `(phaseMacroProj d).comp (phaseMacroProj d)` equals `phaseMacroProj d`. -/
theorem phaseMacroProj_comp_self (hd : 0 < d) :
    (phaseMacroProj d).comp (phaseMacroProj d) = phaseMacroProj d := by
  rw [phaseMacroProj_eq_starProjection hd]
  exact (phaseMacroSubspace d).isIdempotentElem_starProjection

/-- If `0 < d`, then `phaseMacroProj d g` equals `g` if and only if `g` belongs to
`phaseMacroSubspace d`. -/
theorem phaseMacroProj_eq_self_iff (hd : 0 < d) {g : GaussianPhaseSpace d} :
    phaseMacroProj d g = g ↔ g ∈ phaseMacroSubspace d := by
  rw [phaseMacroProj_eq_starProjection hd, Submodule.starProjection_eq_self_iff]

/-! ### Commutation with the generator of `L(µ) - v · ∇ₓ` -/

section Generator

/-- `p` commutes with any operator `l` that vanishes on the `x`-constant macroscopic functions
(null space) and whose range `p` annihilates (conservation of mass, momentum and energy):
`p D(l) ⊆ D(l)` and `l p = p l` (`= 0`) on `D(l)`. -/
theorem isExtensionAlong_phaseMacroProj (l : GaussianPhaseSpace d →ₗ.[ℂ] GaussianPhaseSpace d)
    (hN : ∀ g ∈ phaseMacroSubspace d, ∃ hg : g ∈ l.domain, l ⟨g, hg⟩ = 0)
    (hC : ∀ g : l.domain, phaseMacroProj d (l g) = 0) :
    Spectral.IsExtensionAlong l l (phaseMacroProj d) := by
  intro g
  have hm := hN _ (phaseMacroProj_mem (g : GaussianPhaseSpace d))
  obtain ⟨hg, h0⟩ := hm
  have h1 := hC g
  exact ⟨hg, h0.trans h1.symm⟩

variable (S : C0Semigroup ℂ (GaussianPhaseSpace d))
  (hN : ∀ g ∈ phaseMacroSubspace d, ∃ hg : g ∈ S.generator.domain, S.generator ⟨g, hg⟩ = 0)

include hN in
/-- `l(t) p = p`: the semigroup fixes the `x`-constant macroscopic functions. -/
theorem semigroup_comp_phaseMacroProj {t : ℝ} (ht : 0 ≤ t) :
    (S t).comp (phaseMacroProj d) = phaseMacroProj d :=
  semigroup_comp_eq_of_generator_eq_zero S _ (fun g => hN _ (phaseMacroProj_mem g)) ht

include hN in
/-- `p l(t) = p`: the macroscopic part is conserved. -/
theorem phaseMacroProj_comp_semigroup
    (hC : ∀ g : S.generator.domain, phaseMacroProj d (S.generator g) = 0) {t : ℝ} (ht : 0 ≤ t) :
    (phaseMacroProj d).comp (S t) = phaseMacroProj d :=
  comp_semigroup_eq_of_generator_eq_zero S _ (fun g => hN _ (phaseMacroProj_mem g))
    (isExtensionAlong_phaseMacroProj S.generator hN hC) ht

end Generator

/-! ### The zero mode: `Π` commutes with `L(µ)` -/

section ZeroMode

variable {K : CollisionKernel d} {s γ : ℝ} {C : NNReal}
  (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
  (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ)

include h hd hs hγ hk

/-- `L(µ)` vanishes on the macroscopic subspace, under the upper kernel hypotheses only (the
converse, `linearizedOperator_eq_zero_iff`, needs the lower bound). -/
theorem exists_linearizedOperator_eq_zero {w : GaussianVelocitySpace d}
    (hw : w ∈ macroSubspace d) :
    ∃ hw' : w ∈ (linearizedOperator K).domain, linearizedOperator K ⟨w, hw'⟩ = 0 := by
  have hdom := macroSubspace_le_linearizedOperator_domain h hd hs hγ hk hw
  refine ⟨hdom, ?_⟩
  obtain ⟨hT, h0⟩ := exists_coreCollisionDifferenceOp_eq_zero h hd hs hγ hk hw
  refine (dense_coreCollisionDifferenceOp_domain h hd hs hγ hk).eq_zero_of_inner_left ℂ
    fun f hf => ?_
  rw [inner_linearizedOperator h hd hs hγ hk ⟨w, hdom⟩ ⟨f, hf⟩]
  have he : (⟨w, linearizedOperator_domain_le K hdom⟩ : (coreCollisionDifferenceOp K).domain) =
      ⟨w, hT⟩ := rfl
  rw [he, h0, inner_zero_left, neg_zero]

/-- Conservation laws: `Π L(µ) = 0`. -/
theorem macroProjL2_linearizedOperator (g : (linearizedOperator K).domain) :
    macroProjL2 (linearizedOperator K g) = 0 := by
  rw [macroProjL2_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨hT, h0⟩ := exists_coreCollisionDifferenceOp_eq_zero h hd hs hγ hk
    (Submodule.subset_span ⟨i, rfl⟩ : macroBasisL2 i ∈ macroSubspace d)
  rw [← inner_conj_symm, inner_linearizedOperator h hd hs hγ hk g ⟨_, hT⟩, h0, inner_zero_right,
    neg_zero, map_zero, zero_smul]

/-- `Π` commutes with `L(µ)` (the mode `n = 0` of `L(µ) - v · ∇ₓ`). -/
theorem isExtensionAlong_macroProjL2_linearizedOperator :
    Spectral.IsExtensionAlong (linearizedOperator K) (linearizedOperator K) macroProjL2 := by
  intro g
  obtain ⟨hg, h0⟩ := exists_linearizedOperator_eq_zero h hd hs hγ hk (macroProjL2_mem g)
  refine ⟨hg, ?_⟩
  rw [h0, macroProjL2_linearizedOperator h hd hs hγ hk g]

end ZeroMode

end KineticTheory.Boltzmann.AMSY

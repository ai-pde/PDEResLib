import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# Restriction of fractional Sobolev functions to open subsets

For open sets `Ω' ⊆ Ω`, restriction of functions maps `W^{k,p}(Ω; F)` into `W^{k,p}(Ω'; F)` and
`W^{s,p}(Ω; F)` into `W^{s,p}(Ω'; F)` without increasing the norms (for an s-finite measure `μ`
in the fractional case).

## Main definitions

* `PDEResLib.WspSpace.restrict`: the restriction, a continuous linear map of norm at most `1`
  (`WspSpace.restrictₗ`: as a linear map). The integer-order restriction `WkpSpace.restrict` is in
  `Sobolev/Basic/Space.lean`.

## Main results

* `MemWsp.mono_set`: `W^{s,p}(Ω) ⊆ W^{s,p}(Ω')`.
* `WspSpace.norm_restrictₗ_le`, `WspSpace.toWkpSpace_restrictₗ`.

## Implementation notes

* Restricting classes in `Lᵖ` goes through the linear map `PDEResLib.lpOfLE : Lᵖ(ν) → Lᵖ(ν')`,
  `ν' ≤ ν` (`Sobolev/Basic/Lp.lean`).
* `WspSpace` takes open sets. Restriction to arbitrary sets is available at the level of the
  seminorm (`fracDiffENorm_mono_set`).
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### Auxiliary results -/

section Aux

/-- The `Lᵖ` norm on a product of two spaces is monotone in the norms of the components. -/
private theorem prodLp_norm_le_of_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α' β' : Type*}
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup β] [SeminormedAddCommGroup α']
    [SeminormedAddCommGroup β'] {x : WithLp p (α × β)} {y : WithLp p (α' × β')}
    (h₁ : ‖x.fst‖ ≤ ‖y.fst‖) (h₂ : ‖x.snd‖ ≤ ‖y.snd‖) : ‖x‖ ≤ ‖y‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup]
    exact sup_le_sup h₁ h₂
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [WithLp.prod_norm_eq_add hp0, WithLp.prod_norm_eq_add hp0]
    gcongr

end Aux

/-! ### The predicate `MemWsp` -/

section MemWsp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **Restriction**: `W^{s,p}(Ω) ⊆ W^{s,p}(Ω')` for open `Ω' ⊆ Ω`. -/
theorem MemWsp.mono_set [SFinite μ] (h : MemWsp μ Ω p s f) (hΩ : Ω' ≤ Ω) :
    MemWsp μ Ω' p s f := by
  refine ⟨h.1.mono_set hΩ, fun hs => ?_⟩
  have hD := h.1.hasWeakFTaylorSeriesUpTo
  rw [fracDiffENorm_congr_ae ((hD.mono_set hΩ).weakIteratedFDeriv_ae_eq le_rfl)]
  exact (fracDiffENorm_mono_set hΩ _).trans_lt (h.2 hs)

end MemWsp

/-! ### Restriction in `W^{s,p}` -/

namespace WspSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [SFinite μ] {Ω Ω' : Opens E} {p : ℝ≥0∞} {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (p s F) in
/-- **Restriction** `W^{s,p}(Ω; F) → W^{s,p}(Ω'; F)` to an open subset `Ω' ⊆ Ω`, as a linear map.
See `WspSpace.restrict` for the continuous linear map. -/
def restrictₗ (hΩ : Ω' ≤ Ω) : WspSpace μ Ω p s F →ₗ[ℝ] WspSpace μ Ω' p s F where
  toFun u := toWspSpace ⟨lpOfLE (Measure.restrict_mono hΩ le_rfl) u.toLp,
    (u.memWsp.mono_set hΩ).congr_ae (coeFn_lpOfLE _ _).symm⟩
  map_add' u v := ext (map_add (lpOfLE _) u.toLp v.toLp)
  map_smul' c u := ext (map_smul (lpOfLE _) c u.toLp)

/-- The restriction of `u` is a.e. equal to `u` on `Ω'`. -/
theorem coeFn_restrictₗ (hΩ : Ω' ≤ Ω) (u : WspSpace μ Ω p s F) :
    (restrictₗ p s F hΩ u : E → F) =ᵐ[μ.restrict Ω'] u :=
  coeFn_lpOfLE _ _

/-- Restriction commutes with `toWkpSpace`. -/
theorem toWkpSpace_restrictₗ (hΩ : Ω' ≤ Ω) (u : WspSpace μ Ω p s F) :
    (restrictₗ p s F hΩ u).toWkpSpace = WkpSpace.restrictₗ p ⌊s⌋₊ F hΩ u.toWkpSpace := rfl

end Algebraic

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] {Ω Ω' : Opens E} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Restriction does not increase the `W^{s,p}` norm. -/
theorem norm_restrictₗ_le (hΩ : Ω' ≤ Ω) (u : WspSpace μ Ω p s F) :
    ‖restrictₗ p s F hΩ u‖ ≤ ‖u‖ := by
  refine prodLp_norm_le_of_le (x := toProdLp μ Ω' p s F (restrictₗ p s F hΩ u))
    (y := toProdLp μ Ω p s F u) ?_ ?_
  · exact WkpSpace.norm_restrictₗ_le hΩ u.toWkpSpace
  by_cases hs : Int.fract s = 0
  · simp [fracDiffQuotLp_of_fract_eq_zero hs]
  rw [toProdLp_snd, toProdLp_snd, ← enorm_le_iff_norm_le, enorm_fracDiffQuotLp hs,
    enorm_fracDiffQuotLp hs, homogeneousWspENorm_congr_ae (coeFn_restrictₗ hΩ u)]
  exact homogeneousWspENorm_mono_set hΩ _

variable (p s F) in
/-- **Restriction** `W^{s,p}(Ω; F) → W^{s,p}(Ω'; F)` to an open subset `Ω' ⊆ Ω`, a continuous
linear map of norm at most `1`. -/
def restrict (hΩ : Ω' ≤ Ω) : WspSpace μ Ω p s F →L[ℝ] WspSpace μ Ω' p s F :=
  (restrictₗ p s F hΩ).mkContinuous 1 fun u => by simpa using norm_restrictₗ_le hΩ u

/-- The restriction of `u` is a.e. equal to `u` on `Ω'`. -/
theorem coeFn_restrict (hΩ : Ω' ≤ Ω) (u : WspSpace μ Ω p s F) :
    (restrict p s F hΩ u : E → F) =ᵐ[μ.restrict Ω'] u :=
  coeFn_restrictₗ hΩ u

/-- `‖u|_{Ω'}‖_{W^{s,p}(Ω')} ≤ ‖u‖_{W^{s,p}(Ω)}`. -/
theorem norm_restrict_apply_le (hΩ : Ω' ≤ Ω) (u : WspSpace μ Ω p s F) :
    ‖restrict p s F hΩ u‖ ≤ ‖u‖ :=
  norm_restrictₗ_le hΩ u

/-- The restriction `W^{s,p}(Ω) → W^{s,p}(Ω')` has norm at most `1`. -/
theorem norm_restrict_le (hΩ : Ω' ≤ Ω) : ‖restrict (μ := μ) p s F hΩ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Normed

end WspSpace

end PDEResLib

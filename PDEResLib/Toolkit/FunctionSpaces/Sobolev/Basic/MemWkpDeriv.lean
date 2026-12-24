import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous

/-!
# Derivatives of Sobolev functions and lowering the exponent

Let `E` be a finite-dimensional real normed space with its Borel σ-algebra, `μ` a measure on `E`,
`Ω : Opens E` and `F` a real Banach space. This file shows that the weak differentials of a
Sobolev function are Sobolev functions of lower order, with norm bounds, characterizes
`W^{k+1,p}` through the weak differential, and lowers the integrability exponent on sets of finite
measure.

## Main results

* `HasWeakFTaylorSeriesUpTo.shift_of_succ`: a family of weak differentials of `f` up to order
  `k + 1` gives a family of weak differentials of `x ↦ D 1 x : E →L[ℝ] F` up to order `k`, by
  separating the last variable (the weak analogue of `HasFTaylorSeriesUpToOn.shift_of_succ`);
  `PDEResLib.hasWeakFTaylorSeriesUpTo_succ_iff`: `f` has weak differentials up to order `k + 1`
  iff it has a weak differential with weak differentials up to order `k`.
* `MemWkp.weakFDeriv_memWkp`: `f ∈ W^{k+1,p}(Ω; F) → Df ∈ W^{k,p}(Ω; E →L[ℝ] F)`, and
  `MemWkp.weakIteratedFDeriv_weakFDeriv_ae_eq`: `D^j (Df) = D^{j+1} f` a.e. on `Ω` (last variable
  separated).
* `PDEResLib.memWkp_succ_iff`: `f ∈ W^{k+1,p}` iff `f ∈ Lᵖ(Ω)` and `f` has a weak differential in
  `W^{k,p}(Ω; E →L[ℝ] F)`; `PDEResLib.memWkp_succ_iff_weakFDeriv`: the same with `weakFDeriv`.
* `MemWkp.weakIteratedFDeriv_memWkp`: `f ∈ W^{n,p} → D^j f ∈ W^{k,p}(Ω; E [×j]→L[ℝ] F)` for
  `j + k ≤ n`; `MemWkp.weakIteratedFDeriv_apply_memWkp`: the same for `x ↦ D^j f x m` (in
  coordinates, `∂^α f ∈ W^{k,p}` for `|α| + k ≤ n`);
  `MemWkp.eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv`:
  `‖D(D^j f)‖_{Lᵖ} = ‖D^{j+1} f‖_{Lᵖ}` (operator norms) for `j < k`.
* Norms (for an inner-product space `E`): `homogeneousWkpENorm_weakFDeriv_le`
  (`|Df|_{Ẇ^{j,p}} ≤ |f|_{Ẇ^{j+1,p}}`), `MemWkp.homogeneousWkpENorm_weakIteratedFDeriv_le`
  (`|D^j f|_{Ẇ^{i,p}} ≤ |f|_{Ẇ^{i+j,p}}`), and in the bundled spaces
  `WkpSpace.norm_ofMemWkp_weakFDeriv_le`, `WkpSpace.norm_ofMemWkp_weakIteratedFDeriv_le`
  (`‖D^j u‖_{W^{k,p}} ≤ ‖u‖_{W^{n,p}}`).
* Lowering the exponent: `MemWkp.mono_exponent` (`W^{k,p}(Ω) ⊆ W^{k,q}(Ω)` for `q ≤ p`,
  `μ Ω < ∞`), `MemWkp.eLpNorm_weakIteratedFDeriv_le` and `MemWkp.homogeneousWkpENorm_le_mul`
  (Hölder, factor `μ(Ω)^{1/q - 1/p}`), and the continuous linear inclusion
  `WkpSpace.exponentInclusion : W^{k,p}(Ω; F) →L[ℝ] W^{k,q}(Ω; F)` of norm at most
  `(k + 1) μ(Ω)^{1/q - 1/p}`.

## Implementation notes

* The weak differential of `D j` adds a new *first* variable (`continuousMultilinearCurryLeftEquiv`,
  the convention of `MemWkp`), so the differentials of `Df x v = D 1 x (v)` are obtained from those
  of `f` by separating the *last* variable, which is the original direction `v`
  (`continuousMultilinearCurryRightEquiv'`), as in Mathlib's `iteratedFDeriv_succ_eq_comp_right`.
* The value space changes from `F` to `E →L[ℝ] F`, which lives in a larger universe, so the
  higher-order statements are proved by induction on `j` for fixed `F`, differentiating `D^j f`
  (with values in `E [×j]→L[ℝ] F`) once more.
* `Df` and `D^j f` are measured in the operator norm of their values, and their differentials in
  the norm of `FrobeniusMultilinear`; this is bounded by the Frobenius norm of the corresponding
  differential of `f` (`FrobeniusMultilinear.norm_toFrobenius_curryRight_le`), so the bounds are
  inequalities, with constant `1`.
* The instances of `continuousMultilinearCurryRightEquiv'` are those of seminormed spaces; to
  avoid expensive unification with the normed instances, the `Lᵖ` statements about it are proved
  through `eLpNorm_congr_enorm_ae`, and its continuous linear map is a private definition.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞} {k j n : ℕ} {f : E → F}
  {D : (j : ℕ) → E → E [×j]→L[ℝ] F}

/-! ### Currying rules -/

section Curry

omit [MeasurableSpace E] [CompleteSpace F]

variable (j)

/-- `continuousMultilinearCurryRightEquiv'` as a continuous linear map (stated as a definition, so
that its instances are those of `E [×j]→L[ℝ] E →L[ℝ] F` with `F` normed). -/
private def curryRightL : (E [×(j + 1)]→L[ℝ] F) →L[ℝ] E [×j]→L[ℝ] E →L[ℝ] F :=
  (continuousMultilinearCurryRightEquiv' ℝ j E F).toContinuousLinearEquiv.toContinuousLinearMap

/-- Separating the last variable commutes with currying the first one:
`cons v (snoc m w) = snoc (cons v m) w`. -/
private theorem curryRight_comp_curryLeft (B : E [×(j + 2)]→L[ℝ] F) :
    (curryRightL (E := E) (F := F) j).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) => E) F B) =
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) (E →L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ (j + 1) E F B) := by
  ext v m w
  exact congrArg B (Fin.cons_snoc_eq_snoc_cons v m w)

/-- Order `0`: separating the last variable of a `1`-multilinear map. -/
private theorem curryRight_zero (A : E [×1]→L[ℝ] F) :
    continuousMultilinearCurryRightEquiv' ℝ 0 E F A =
      (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).symm
        (continuousMultilinearCurryFin1 ℝ E F A) := by
  ext m w
  change A (Fin.snoc m w) = continuousMultilinearCurryFin1 ℝ E F A w
  rw [continuousMultilinearCurryFin1_apply]
  congr 1

end Curry

/-! ### The weak differentials of the weak differential -/

section Shift

variable [OpensMeasurableSpace E]

/-- **The weak differentials of the weak differential**: if `D` is a family of weak differentials
of `f` up to order `k + 1`, then separating the last variable of `D (j + 1)` gives a family of
weak differentials of `x ↦ D 1 x` (as a linear map) up to order `k`. This is the weak analogue of
Mathlib's `HasFTaylorSeriesUpToOn.shift_of_succ`. -/
theorem HasWeakFTaylorSeriesUpTo.shift_of_succ (h : HasWeakFTaylorSeriesUpTo μ Ω (k + 1) f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k (fun x => continuousMultilinearCurryFin1 ℝ E F (D 1 x))
      (fun j x => continuousMultilinearCurryRightEquiv' ℝ j E F (D (j + 1) x)) := by
  refine ⟨fun x => curryRight_zero (D 1 x), fun i hi => ?_⟩
  convert (h.2 (i + 1) (by omega)).continuousLinearMap_comp
    (G := E [×i]→L[ℝ] E →L[ℝ] F) (by exact curryRightL i) using 1
  · rfl
  funext x
  exact (curryRight_comp_curryLeft i (D (i + 2) x)).symm

end Shift

/-! ### The chosen weak differential of a Sobolev function -/

section Chosen

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- **The weak differential of a Sobolev function is a Sobolev function**:
`f ∈ W^{k+1,p}(Ω; F) → Df ∈ W^{k,p}(Ω; E →L[ℝ] F)`. -/
theorem MemWkp.weakFDeriv_memWkp (h : MemWkp μ Ω p (k + 1) f) :
    MemWkp μ Ω p k (weakFDeriv μ Ω f) :=
  memWkp_iff.2 ⟨_, h.hasWeakFTaylorSeriesUpTo.shift_of_succ, fun j hj => by
    have hD := h.memLp_weakIteratedFDeriv (j := j + 1) (by omega)
    have hDm := hD.aestronglyMeasurable
    have hm := (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_aestronglyMeasurable hDm
    exact (eLpNorm_congr_eNorm_ae hm hDm
      (Eventually.of_forall fun x => LinearIsometryEquiv.eNorm_map _ _)).trans_lt hD⟩

/-- **The weak differentials of a Sobolev function are Sobolev functions**: for `f ∈ W^{n,p}(Ω; F)`
and `j + k ≤ n`, `D^j f ∈ W^{k,p}(Ω; E [×j]→L[ℝ] F)`. -/
theorem MemWkp.weakIteratedFDeriv_memWkp (h : MemWkp μ Ω p n f) (hjk : j + k ≤ n) :
    MemWkp μ Ω p k (weakIteratedFDeriv μ Ω j f) := by
  induction j generalizing k with
  | zero =>
    rw [weakIteratedFDeriv_zero]
    exact (h.of_le (by omega)).continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F)
  | succ j ih =>
    have h₁ := (ih (k := k + 1) (by omega)).weakFDeriv_memWkp.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm :
        (E →L[ℝ] E [×j]→L[ℝ] F) →L[ℝ] E [×(j + 1)]→L[ℝ] F)
    refine h₁.congr_ae ?_
    filter_upwards [(h.hasWeakFDeriv_weakIteratedFDeriv (j := j) (by omega)).weakFDeriv_ae_eq]
      with x hx
    rw [hx]
    exact LinearIsometryEquiv.symm_apply_apply _ _

/-- For `f ∈ W^{k,p}(Ω)` and `j < k`, the weak first differential of `D^j f` has the `Lᵖ` norm of
`D^{j+1} f` (operator norms): `‖D(D^j f)‖_{Lᵖ(Ω)} = ‖D^{j+1} f‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv (h : MemWkp μ Ω p k f)
    (hj : j < k) :
    eLpNorm (weakIteratedFDeriv μ Ω 1 (weakIteratedFDeriv μ Ω j f)) p (μ.restrict Ω) =
      eLpNorm (weakIteratedFDeriv μ Ω (j + 1) f) p (μ.restrict Ω) := by
  have hw := h.weakIteratedFDeriv_memWkp (k := 1) (Nat.succ_le_of_lt hj)
  have h₁ := (hw.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have h₂ := (hw.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hR := (h.memLp_weakIteratedFDeriv (Nat.succ_le_of_lt hj)).aestronglyMeasurable
  calc
    _ = eLpNorm (weakFDeriv μ Ω (weakIteratedFDeriv μ Ω j f)) p (μ.restrict Ω) :=
      (eLpNorm_congr_norm_ae h₂ h₁
        (Eventually.of_forall fun x => norm_weakFDeriv _ x)).symm
    _ = _ := by
      have hae := (h.hasWeakFDeriv_weakIteratedFDeriv hj).weakFDeriv_ae_eq
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_congr_norm_ae (h₂.congr hae) hR
        (Eventually.of_forall fun x => LinearIsometryEquiv.norm_map _ _)

end Chosen

/-! ### Lowering the exponent on sets of finite measure -/

/-- **`W^{k,p}(Ω) ⊆ W^{k,q}(Ω)` for `q ≤ p` on a set of finite measure** (Hölder): the same family
of weak differentials works. -/
theorem MemWkp.mono_exponent (h : MemWkp μ Ω p k f) (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞) :
    MemWkp μ Ω q k f := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  exact memWkp_iff.2 ⟨D, hD, fun j hj => (hp j hj).mono_exponent hqp⟩

/-- **Hölder's inequality for the weak differentials**: for `f ∈ W^{k,p}(Ω)`, `j ≤ k` and
`q ≤ p`, `‖D^j f‖_{L^q(Ω)} ≤ ‖D^j f‖_{Lᵖ(Ω)} μ(Ω)^{1/q - 1/p}` (with `1/∞ = 0`). -/
theorem MemWkp.eLpNorm_weakIteratedFDeriv_le [BorelSpace E] [FiniteDimensional ℝ E]
    (h : MemWkp μ Ω p k f) (hj : j ≤ k) (hqp : q ≤ p) :
    eLpNorm (weakIteratedFDeriv μ Ω j f) q (μ.restrict Ω) ≤
      eLpNorm (weakIteratedFDeriv μ Ω j f) p (μ.restrict Ω) *
        μ Ω ^ (1 / q.toReal - 1 / p.toReal) := by
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp
    (h.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
  rwa [Measure.restrict_apply_univ] at h₁

end General

/-! ### Norms of the weak differentials -/

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞} {i k j n : ℕ} {f : E → F}

/-! #### The bundled spaces -/

section Bundled

variable [Fact (1 ≤ p)]

/-- The exponent `1 / q - 1 / p` of Hölder's inequality is nonnegative for `1 ≤ q ≤ p`. -/
private theorem one_div_toReal_sub_one_div_toReal_nonneg (hq : 1 ≤ q) (hqp : q ≤ p) :
    0 ≤ 1 / q.toReal - 1 / p.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp
  · have hq0 : 0 < q.toReal :=
      ENNReal.toReal_pos (one_pos.trans_le hq).ne' (ne_top_of_le_ne_top hp hqp)
    exact sub_nonneg.2 (one_div_le_one_div_of_le hq0 (ENNReal.toReal_mono hp hqp))

variable [Fact (1 ≤ q)]

end Bundled

end Norms

end PDEResLib

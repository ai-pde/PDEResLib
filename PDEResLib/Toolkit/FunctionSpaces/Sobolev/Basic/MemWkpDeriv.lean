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

/-- The inverse of `curryRightL` as a continuous linear map. -/
private def curryRightSymmL : (E [×j]→L[ℝ] E →L[ℝ] F) →L[ℝ] E [×(j + 1)]→L[ℝ] F :=
  (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The map `curryRightL` is currying in the last variable. -/
private theorem curryRightL_apply (A : E [×(j + 1)]→L[ℝ] F) :
    curryRightL j A = continuousMultilinearCurryRightEquiv' ℝ j E F A := rfl

/-- The map `curryRightSymmL` is uncurrying in the last variable. -/
private theorem curryRightSymmL_apply (A : E [×j]→L[ℝ] E →L[ℝ] F) :
    curryRightSymmL j A = (continuousMultilinearCurryRightEquiv' ℝ j E F).symm A := rfl

/-- Separating the last variable commutes with currying the first one:
`cons v (snoc m w) = snoc (cons v m) w`. -/
private theorem curryRight_comp_curryLeft (B : E [×(j + 2)]→L[ℝ] F) :
    (curryRightL (E := E) (F := F) j).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) ↦ E) F B) =
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) (E →L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ (j + 1) E F B) := by
  ext v m w
  exact congrArg B (Fin.cons_snoc_eq_snoc_cons v m w)

/-- The inverse form of `curryRight_comp_curryLeft`. -/
private theorem curryRight_symm_comp_curryLeft (C : E [×(j + 1)]→L[ℝ] E →L[ℝ] F) :
    (curryRightSymmL (E := E) (F := F) j).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) (E →L[ℝ] F) C) =
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) ↦ E) F
      ((continuousMultilinearCurryRightEquiv' ℝ (j + 1) E F).symm C) := by
  set B := (continuousMultilinearCurryRightEquiv' ℝ (j + 1) E F).symm C
  have hC : C = continuousMultilinearCurryRightEquiv' ℝ (j + 1) E F B := by simp [B]
  rw [hC, ← curryRight_comp_curryLeft, ← ContinuousLinearMap.comp_assoc]
  ext v m
  simp [B, curryRightL_apply, curryRightSymmL_apply]

/-- Order `0`: separating the last variable of a `1`-multilinear map. -/
private theorem curryRight_zero (A : E [×1]→L[ℝ] F) :
    continuousMultilinearCurryRightEquiv' ℝ 0 E F A =
      (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).symm
        (continuousMultilinearCurryFin1 ℝ E F A) := by
  ext m w
  change A (Fin.snoc m w) = continuousMultilinearCurryFin1 ℝ E F A w
  rw [continuousMultilinearCurryFin1_apply]
  congr 1

/-- Order `0`: the curried first variable of a `1`-multilinear map. -/
private theorem curryFin0_comp_curryLeft (A : E [×1]→L[ℝ] F) :
    (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 ↦ E) F A) =
    continuousMultilinearCurryFin1 ℝ E F A := by
  ext v
  change A (Fin.cons v _) = A _
  congr 1
  funext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  rfl

/-- Order `0`: the inverse form of `curryRight_zero` composed with currying the first variable. -/
private theorem curryFin0_symm_comp (L : E →L[ℝ] F) :
    ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F).comp L =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 ↦ E) F
        ((continuousMultilinearCurryRightEquiv' ℝ 0 E F).symm
          ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).symm L)) := by
  ext v m
  simp

end Curry

/-! ### The weak differentials of the weak differential -/

section Shift

variable [OpensMeasurableSpace E]

/-- The order-`1` term of a family of weak differentials, as a linear map, is a weak differential
of `f`. -/
theorem HasWeakFTaylorSeriesUpTo.hasWeakFDeriv_one (h : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (hk : 0 < k) :
    HasWeakFDeriv μ Ω f (fun x ↦ continuousMultilinearCurryFin1 ℝ E F (D 1 x)) := by
  convert (h.2 0 hk).continuousLinearMap_comp
    (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F) using 1
  · funext x
    simp [h.1 x]
  · funext x
    exact (curryFin0_comp_curryLeft (D 1 x)).symm

/-- **The weak differentials of the weak differential**: if `D` is a family of weak differentials
of `f` up to order `k + 1`, then separating the last variable of `D (j + 1)` gives a family of
weak differentials of `x ↦ D 1 x` (as a linear map) up to order `k`. This is the weak analogue of
Mathlib's `HasFTaylorSeriesUpToOn.shift_of_succ`. -/
theorem HasWeakFTaylorSeriesUpTo.shift_of_succ (h : HasWeakFTaylorSeriesUpTo μ Ω (k + 1) f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k (fun x ↦ continuousMultilinearCurryFin1 ℝ E F (D 1 x))
      (fun j x ↦ continuousMultilinearCurryRightEquiv' ℝ j E F (D (j + 1) x)) := by
  refine ⟨fun x ↦ curryRight_zero (D 1 x), fun i hi ↦ ?_⟩
  convert (h.2 (i + 1) (by omega)).continuousLinearMap_comp
    (G := E [×i]→L[ℝ] E →L[ℝ] F) (by exact curryRightL i) using 1
  · rfl
  funext x
  exact (curryRight_comp_curryLeft i (D (i + 2) x)).symm

/-- The family of weak differentials of `f` built from `f` and a family `D'` of weak differentials
of a weak differential of `f` (the inverse of `HasWeakFTaylorSeriesUpTo.shift_of_succ`). -/
private def succFamily (f : E → F) (D' : (j : ℕ) → E → E [×j]→L[ℝ] (E →L[ℝ] F)) :
    (j : ℕ) → E → E [×j]→L[ℝ] F
  | 0 => fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (f x)
  | j + 1 => fun x ↦ (continuousMultilinearCurryRightEquiv' ℝ j E F).symm (D' j x)

/-- A weak differential with a family of weak differentials gives a family for `f`. -/
private theorem HasWeakFDeriv.hasWeakFTaylorSeriesUpTo_succFamily {Df : E → E →L[ℝ] F}
    {D' : (j : ℕ) → E → E [×j]→L[ℝ] (E →L[ℝ] F)} (hf : HasWeakFDeriv μ Ω f Df)
    (h : HasWeakFTaylorSeriesUpTo μ Ω k Df D') :
    HasWeakFTaylorSeriesUpTo μ Ω (k + 1) f (succFamily f D') := by
  refine ⟨fun x ↦ rfl, fun i hi ↦ ?_⟩
  cases i with
  | zero =>
    convert hf.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F) using 1
    · rfl
    funext x
    simp only [succFamily, h.1 x]
    exact curryFin0_symm_comp (Df x)
  | succ i =>
    convert (h.2 i (by omega)).continuousLinearMap_comp
      (G := E [×(i + 1)]→L[ℝ] F) (by exact curryRightSymmL i) using 1
    · rfl
    funext x
    exact (curryRight_symm_comp_curryLeft i (D' (i + 1) x)).symm

/-- **Weak differentials of order `k + 1`**: `f` has weak differentials up to order `k + 1` on `Ω`
iff it has a weak differential which has weak differentials up to order `k`. -/
theorem hasWeakFTaylorSeriesUpTo_succ_iff :
    (∃ D, HasWeakFTaylorSeriesUpTo μ Ω (k + 1) f D) ↔
      ∃ Df : E → E →L[ℝ] F, HasWeakFDeriv μ Ω f Df ∧ ∃ D', HasWeakFTaylorSeriesUpTo μ Ω k Df D' :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.hasWeakFDeriv_one k.succ_pos, _, h.shift_of_succ⟩,
    fun ⟨_, hf, _, h⟩ ↦ ⟨_, hf.hasWeakFTaylorSeriesUpTo_succFamily h⟩⟩

/-- **`W^{k+1,p}` through the weak differential**: `f ∈ W^{k+1,p}(Ω; F)` iff `f ∈ Lᵖ(Ω)` and `f`
has a weak differential in `W^{k,p}(Ω; E →L[ℝ] F)`. -/
theorem memWkp_succ_iff :
    MemWkp μ Ω p (k + 1) f ↔
      MemLp f p (μ.restrict Ω) ∧
        ∃ Df : E → E →L[ℝ] F, HasWeakFDeriv μ Ω f Df ∧ MemWkp μ Ω p k Df := by
  refine ⟨fun h ↦ ⟨h.memLp, ?_⟩, fun ⟨hf, Df, hDf, h⟩ ↦ ?_⟩
  · obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
    refine ⟨_, hD.hasWeakFDeriv_one k.succ_pos, memWkp_iff.2 ⟨_, hD.shift_of_succ, fun j hj ↦ ?_⟩⟩
    exact ((hp (j + 1) (by omega)).congr_norm
      ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_aestronglyMeasurable
        (hp (j + 1) (by omega)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ (LinearIsometryEquiv.norm_map _ _).symm))
  · obtain ⟨D', hD', hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
    refine memWkp_iff.2 ⟨_, hDf.hasWeakFTaylorSeriesUpTo_succFamily hD', fun i hi ↦ ?_⟩
    cases i with
    | zero => exact ((continuousMultilinearCurryFin0 ℝ E F).symm :
        F →L[ℝ] E [×0]→L[ℝ] F).comp_memLp' hf
    | succ i =>
      exact ((hp i (by omega)).congr_norm
        ((continuousMultilinearCurryRightEquiv' ℝ i E F).symm.continuous.comp_aestronglyMeasurable
          (hp i (by omega)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (LinearIsometryEquiv.norm_map _ _).symm))

end Shift

/-! ### The chosen weak differential of a Sobolev function -/

section Chosen

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- **The weak differential of a Sobolev function is a Sobolev function**:
`f ∈ W^{k+1,p}(Ω; F) → Df ∈ W^{k,p}(Ω; E →L[ℝ] F)`. -/
theorem MemWkp.weakFDeriv_memWkp (h : MemWkp μ Ω p (k + 1) f) :
    MemWkp μ Ω p k (weakFDeriv μ Ω f) :=
  memWkp_iff.2 ⟨_, h.hasWeakFTaylorSeriesUpTo.shift_of_succ, fun j hj ↦ by
    have hD := h.memLp_weakIteratedFDeriv (j := j + 1) (by omega)
    exact ((hD).congr_norm
      ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_aestronglyMeasurable
        (hD).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ (LinearIsometryEquiv.norm_map _ _).symm))⟩

/-- **The weak differentials of the weak differential**: for `f ∈ W^{k+1,p}(Ω)` and `j ≤ k`,
`D^j (Df) x (m) (v) = D^{j+1} f x (m, v)` for a.e. `x ∈ Ω`. -/
theorem MemWkp.weakIteratedFDeriv_weakFDeriv_ae_eq (h : MemWkp μ Ω p (k + 1) f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (weakFDeriv μ Ω f) =ᵐ[μ.restrict Ω]
      fun x ↦ continuousMultilinearCurryRightEquiv' ℝ j E F (weakIteratedFDeriv μ Ω (j + 1) f x) :=
  h.hasWeakFTaylorSeriesUpTo.shift_of_succ.weakIteratedFDeriv_ae_eq hj

/-- **`W^{k+1,p}` through the chosen weak differential**: `f ∈ W^{k+1,p}(Ω; F)` iff
`f ∈ W^{1,p}(Ω; F)` and `weakFDeriv μ Ω f ∈ W^{k,p}(Ω; E →L[ℝ] F)`. -/
theorem memWkp_succ_iff_weakFDeriv :
    MemWkp μ Ω p (k + 1) f ↔ MemWkp μ Ω p 1 f ∧ MemWkp μ Ω p k (weakFDeriv μ Ω f) :=
  ⟨fun h ↦ ⟨h.of_le (by omega), h.weakFDeriv_memWkp⟩, fun ⟨h₁, h₂⟩ ↦
    memWkp_succ_iff.2 ⟨h₁.memLp, _, h₁.hasWeakFDeriv_weakFDeriv le_rfl, h₂⟩⟩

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
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm :
        (E →L[ℝ] E [×j]→L[ℝ] F) →L[ℝ] E [×(j + 1)]→L[ℝ] F)
    refine h₁.congr_ae ?_
    filter_upwards [(h.hasWeakFDeriv_weakIteratedFDeriv (j := j) (by omega)).weakFDeriv_ae_eq]
      with x hx
    rw [hx]
    exact LinearIsometryEquiv.symm_apply_apply _ _

/-- **Directional weak derivatives of a Sobolev function are Sobolev functions**: for
`f ∈ W^{n,p}(Ω; F)`, `j + k ≤ n` and vectors `m : Fin j → E`, `x ↦ D^j f x (m) ∈ W^{k,p}(Ω; F)`
(in coordinates: `∂^α f ∈ W^{k,p}(Ω)` for `|α| + k ≤ n`). -/
theorem MemWkp.weakIteratedFDeriv_apply_memWkp (h : MemWkp μ Ω p n f) (hjk : j + k ≤ n)
    (m : Fin j → E) : MemWkp μ Ω p k (fun x ↦ weakIteratedFDeriv μ Ω j f x m) :=
  (h.weakIteratedFDeriv_memWkp hjk).continuousLinearMap_comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F m)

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
        (Eventually.of_forall fun x ↦ norm_weakFDeriv _ x)).symm
    _ = _ := by
      have hae := (h.hasWeakFDeriv_weakIteratedFDeriv hj).weakFDeriv_ae_eq
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_congr_norm_ae (h₂.congr hae) hR
        (Eventually.of_forall fun x ↦ LinearIsometryEquiv.norm_map _ _)

end Chosen

/-! ### Lowering the exponent on sets of finite measure -/

/-- **`W^{k,p}(Ω) ⊆ W^{k,q}(Ω)` for `q ≤ p` on a set of finite measure** (Hölder): the same family
of weak differentials works. -/
theorem MemWkp.mono_exponent (h : MemWkp μ Ω p k f) (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞) :
    MemWkp μ Ω q k f := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  exact memWkp_iff.2 ⟨D, hD, fun j hj ↦ (hp j hj).mono_exponent hqp⟩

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

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- **Separating the last variable does not increase the norm of `FrobeniusMultilinear`**: the
values of `A` on basis tuples are measured individually on the right, while on the left the last
variable is absorbed into the operator norm of `E →L[ℝ] F`. -/
theorem FrobeniusMultilinear.norm_toFrobenius_curryRight_le (A : E [×(j + 1)]→L[ℝ] F) :
    ‖FrobeniusMultilinear.toFrobenius (E₂ := E) (F₂ := E →L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ j E F A)‖ ≤
      ‖FrobeniusMultilinear.toFrobenius A‖ := by
  set b := stdOrthonormalBasis ℝ E
  set ι := Fin (Module.finrank ℝ E)
  -- the operator norm of a linear map is at most its Hilbert–Schmidt norm
  have hL : ∀ L : E →L[ℝ] F, ‖L‖ ^ 2 ≤ ∑ i : ι, ‖L (b i)‖ ^ 2 := fun L ↦ by
    have h₁ := FrobeniusMultilinear.norm_le_norm_toFrobenius
      ((continuousMultilinearCurryFin1 ℝ E F).symm L)
    rw [LinearIsometryEquiv.norm_map] at h₁
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq ?_
    rw [FrobeniusMultilinear.norm_sq_eq_sum_std, ← (Equiv.funUnique (Fin 1) ι).sum_comp]
    rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [FrobeniusMultilinear.norm_sq_eq_sum_std, FrobeniusMultilinear.norm_sq_eq_sum_std,
    ← (Fin.snocEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ ↦ (hL _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [continuousMultilinearCurryRightEquiv_apply']
  exact congrArg (fun m ↦ ‖A m‖ ^ 2) (Fin.comp_snoc b s i).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] in
/-- A continuous linear map which does not increase norms has (extended) norm at most `1`. -/
private theorem enorm_le_one_of_norm_apply_le [NormedSpace ℝ E] {A : E →L[ℝ] F}
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) : ‖A‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (A.opNorm_le_bound zero_le_one fun x ↦ by simpa using hA x)

/-- **The homogeneous seminorms of the weak differential**: `|Df|_{Ẇ^{j,p}(Ω)} ≤ |f|_{Ẇ^{j+1,p}(Ω)}`
for every `f` (`Df` with values in `E →L[ℝ] F`, measured in the operator norm). -/
theorem homogeneousWkpENorm_weakFDeriv_le (f : E → F) :
    homogeneousWkpENorm μ Ω p j (weakFDeriv μ Ω f) ≤ homogeneousWkpENorm μ Ω p (j + 1) f := by
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω (j + 1) f D
  · obtain ⟨D, hD⟩ := h
    rw [homogeneousWkpENorm_congr_ae (hD.hasWeakFDeriv_one j.succ_pos).weakFDeriv_ae_eq,
      hD.shift_of_succ.homogeneousWkpENorm_eq, hD.homogeneousWkpENorm_eq]
    by_cases hDm : AEStronglyMeasurable (D (j + 1)) (μ.restrict Ω)
    · exact eLpNorm_mono (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_aestronglyMeasurable
          hDm)) fun x ↦ FrobeniusMultilinear.norm_toFrobenius_curryRight_le _
    · rw [eLpNorm_of_not_aestronglyMeasurable (f := fun x ↦
        FrobeniusMultilinear.toFrobenius (D (j + 1) x))
        (FrobeniusMultilinear.aestronglyMeasurable_toFrobenius_iff.not.2 hDm)]
      exact le_top
  · rw [homogeneousWkpENorm_of_not h]
    exact le_top

/-- **The homogeneous seminorms of the weak differentials**: for `f ∈ W^{n,p}(Ω; F)`,
`j + k ≤ n` and `i ≤ k`, `|D^j f|_{Ẇ^{i,p}(Ω)} ≤ |f|_{Ẇ^{i+j,p}(Ω)}` (`D^j f` with values in
`E [×j]→L[ℝ] F`, measured in the operator norm). -/
theorem MemWkp.homogeneousWkpENorm_weakIteratedFDeriv_le (h : MemWkp μ Ω p n f)
    (hjk : j + k ≤ n) (hi : i ≤ k) :
    homogeneousWkpENorm μ Ω p i (weakIteratedFDeriv μ Ω j f) ≤
      homogeneousWkpENorm μ Ω p (i + j) f := by
  induction j generalizing i k with
  | zero =>
    rw [weakIteratedFDeriv_zero, Nat.add_zero]
    exact ((h.of_le (j := i) (by omega)).hasWeakFTaylorSeriesUpTo
      |>.homogeneousWkpENorm_continuousLinearMap_comp_le
        ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F)).trans
      (mul_le_of_le_one_left zero_le (enorm_le_one_of_norm_apply_le fun x ↦ by simp))
  | succ j ih =>
    have hDj := h.weakIteratedFDeriv_memWkp (j := j) (k := k + 1) (by omega)
    have hcongr : weakIteratedFDeriv μ Ω (j + 1) f =ᵐ[μ.restrict Ω] fun x ↦
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm
          (weakFDeriv μ Ω (weakIteratedFDeriv μ Ω j f) x) := by
      filter_upwards [(h.hasWeakFDeriv_weakIteratedFDeriv (j := j) (by omega)).weakFDeriv_ae_eq]
        with x hx
      rw [hx]
      exact (LinearIsometryEquiv.symm_apply_apply _ _).symm
    rw [homogeneousWkpENorm_congr_ae hcongr]
    refine (((hDj.weakFDeriv_memWkp.of_le (j := i) hi).hasWeakFTaylorSeriesUpTo
      ).homogeneousWkpENorm_continuousLinearMap_comp_le
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm :
        (E →L[ℝ] E [×j]→L[ℝ] F) →L[ℝ] E [×(j + 1)]→L[ℝ] F)).trans ?_
    refine (mul_le_of_le_one_left zero_le (enorm_le_one_of_norm_apply_le fun x ↦ by
      simp)).trans ((homogeneousWkpENorm_weakFDeriv_le _).trans ?_)
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact ih (k := k + 1) (by omega) (by omega)

/-- **Hölder's inequality for the homogeneous seminorms**: for `f ∈ W^{k,p}(Ω)`, `j ≤ k` and
`q ≤ p`, `|f|_{Ẇ^{j,q}(Ω)} ≤ |f|_{Ẇ^{j,p}(Ω)} μ(Ω)^{1/q - 1/p}` (with `1/∞ = 0`). -/
theorem MemWkp.homogeneousWkpENorm_le_mul (h : MemWkp μ Ω p k f) (hj : j ≤ k) (hqp : q ≤ p) :
    homogeneousWkpENorm μ Ω q j f ≤
      homogeneousWkpENorm μ Ω p j f * μ Ω ^ (1 / q.toReal - 1 / p.toReal) := by
  have hD := h.hasWeakFTaylorSeriesUpTo.of_le hj
  rw [hD.homogeneousWkpENorm_eq, hD.homogeneousWkpENorm_eq]
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp
    (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
      (h.memLp_weakIteratedFDeriv hj).aestronglyMeasurable)
  rwa [Measure.restrict_apply_univ] at h₁

/-! #### The bundled spaces -/

section Bundled

variable [Fact (1 ≤ p)]

/-- Comparison of Sobolev norms through the homogeneous seminorms, with a shift `j` of the
orders: if `|v|_{Ẇ^{i,p}} ≤ |u|_{Ẇ^{i+j,p}}` for `i ≤ k` and `j + k ≤ n`, then
`‖v‖_{W^{k,p}} ≤ ‖u‖_{W^{n,p}}`. -/
private theorem WkpSpace.norm_le_of_homogeneousWkpENorm_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (v : WkpSpace μ Ω p k G) (u : WkpSpace μ Ω p n F)
    (hjk : j + k ≤ n)
    (h : ∀ i ≤ k, homogeneousWkpENorm μ Ω p i v ≤ homogeneousWkpENorm μ Ω p (i + j) u) :
    ‖v‖ ≤ ‖u‖ := by
  have hd : ∀ i (hi : i ≤ k), ‖WkpSpace.derivLp i hi v‖ ≤
      ‖WkpSpace.derivLp (j + i) (by omega) u‖ := fun i hi ↦ by
    rw [← eNorm_le_iff_norm_le, ← WkpSpace.homogeneousWkpENorm_eq_enorm_derivLp,
      ← WkpSpace.homogeneousWkpENorm_eq_enorm_derivLp, Nat.add_comm j i]
    exact h i hi
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [WkpSpace.norm_eq_iSup]
    exact ciSup_le fun i ↦ (hd i _).trans (WkpSpace.norm_derivLp_le _ _ u)
  · rw [WkpSpace.norm_eq_sum hp, WkpSpace.norm_eq_sum hp]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    let a : ℕ → ℝ := fun m ↦ if hm : m ≤ n then ‖WkpSpace.derivLp m hm u‖ ^ p.toReal else 0
    have ha : ∀ m, 0 ≤ a m := fun m ↦ by simp only [a]; split_ifs <;> positivity
    calc ∑ i : Fin (k + 1), ‖WkpSpace.derivLp i (Nat.lt_succ_iff.1 i.isLt) v‖ ^ p.toReal
        ≤ ∑ i : Fin (k + 1), a (j + i) := Finset.sum_le_sum fun i _ ↦ by
          simp only [a, dite_eq_left (show j + (i : ℕ) ≤ n by omega)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hd i _) (by positivity)
      _ = ∑ m ∈ Finset.Ico j (j + k + 1), a m := by
          rw [Finset.sum_Ico_eq_sum_range, show j + k + 1 - j = k + 1 by omega]
          exact Fin.sum_univ_eq_sum_range (fun i ↦ a (j + i)) (k + 1)
      _ ≤ ∑ m ∈ Finset.range (n + 1), a m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_Ico.1 hm; omega))
            fun m _ _ ↦ ha m
      _ = ∑ m : Fin (n + 1), ‖WkpSpace.derivLp m (Nat.lt_succ_iff.1 m.isLt) u‖ ^ p.toReal := by
          rw [← Fin.sum_univ_eq_sum_range a (n + 1)]
          exact Finset.sum_congr rfl fun m _ ↦ by
            simp only [a, dite_eq_left (Nat.lt_succ_iff.1 m.isLt)]

/-- **The weak differential in the bundled spaces**: for `u ∈ W^{k+1,p}(Ω; F)`, the weak
differential `Du ∈ W^{k,p}(Ω; E →L[ℝ] F)` satisfies `‖Du‖_{W^{k,p}} ≤ ‖u‖_{W^{k+1,p}}`. -/
theorem WkpSpace.norm_ofMemWkp_weakFDeriv_le (u : WkpSpace μ Ω p (k + 1) F) :
    ‖WkpSpace.ofMemWkp u.memWkp.weakFDeriv_memWkp‖ ≤ ‖u‖ :=
  WkpSpace.norm_le_of_homogeneousWkpENorm_le (j := 1) _ u (by omega) fun i _ ↦ by
    rw [homogeneousWkpENorm_congr_ae (WkpSpace.coeFn_ofMemWkp _)]
    exact homogeneousWkpENorm_weakFDeriv_le _

/-- **The weak differentials in the bundled spaces**: for `u ∈ W^{n,p}(Ω; F)` and `j + k ≤ n`,
the weak differential `D^j u ∈ W^{k,p}(Ω; E [×j]→L[ℝ] F)` satisfies
`‖D^j u‖_{W^{k,p}} ≤ ‖u‖_{W^{n,p}}`. -/
theorem WkpSpace.norm_ofMemWkp_weakIteratedFDeriv_le (u : WkpSpace μ Ω p n F)
    (hjk : j + k ≤ n) :
    ‖WkpSpace.ofMemWkp (u.memWkp.weakIteratedFDeriv_memWkp hjk)‖ ≤ ‖u‖ :=
  WkpSpace.norm_le_of_homogeneousWkpENorm_le _ u hjk fun i hi ↦ by
    rw [homogeneousWkpENorm_congr_ae (WkpSpace.coeFn_ofMemWkp _)]
    exact u.memWkp.homogeneousWkpENorm_weakIteratedFDeriv_le hjk hi

/-- A bound on all the differentials bounds the Sobolev norm: if `‖D^i v‖_{Lᵖ} ≤ C` for
`i ≤ k`, then `‖v‖_{W^{k,p}} ≤ (k + 1) C`. -/
private theorem WkpSpace.norm_le_of_norm_derivLp_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (v : WkpSpace μ Ω p k G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i (hi : i ≤ k), ‖WkpSpace.derivLp i hi v‖ ≤ C) : ‖v‖ ≤ (k + 1) * C := by
  have hk : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [WkpSpace.norm_eq_iSup]
    exact ciSup_le fun i ↦ (h i _).trans (le_mul_of_one_le_left hC hk)
  · have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
    rw [WkpSpace.norm_eq_sum hp]
    calc (∑ i : Fin (k + 1), ‖WkpSpace.derivLp i (Nat.lt_succ_iff.1 i.isLt) v‖ ^ p.toReal) ^
          (1 / p.toReal)
        ≤ (∑ _i : Fin (k + 1), C ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (norm_nonneg _) (h i _) hq0.le) (by positivity)
      _ = ((k : ℝ) + 1) ^ (1 / p.toReal) * C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC,
            mul_one_div_cancel hq0.ne', Real.rpow_one]
          push_cast
          ring_nf
      _ ≤ (k + 1) * C := by
          gcongr
          exact Real.rpow_le_self_of_one_le hk (by rw [div_le_one hq0]; exact hq)

/-- The exponent `1 / q - 1 / p` of Hölder's inequality is nonnegative for `1 ≤ q ≤ p`. -/
private theorem one_div_toReal_sub_one_div_toReal_nonneg (hq : 1 ≤ q) (hqp : q ≤ p) :
    0 ≤ 1 / q.toReal - 1 / p.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp
  · have hq0 : 0 < q.toReal :=
      ENNReal.toReal_pos (one_pos.trans_le hq).ne' (ne_top_of_le_ne_top hp hqp)
    exact sub_nonneg.2 (one_div_le_one_div_of_le hq0 (ENNReal.toReal_mono hp hqp))

variable [Fact (1 ≤ q)]

variable (μ Ω k) in
/-- **Lowering the exponent**: the inclusion `W^{k,p}(Ω; F) → W^{k,q}(Ω; F)` for `q ≤ p` and
`μ Ω < ∞`, as a linear map. See `WkpSpace.exponentInclusion` for the continuous linear map. -/
def WkpSpace.exponentInclusionₗ (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞) :
    WkpSpace μ Ω p k F →ₗ[ℝ] WkpSpace μ Ω q k F where
  toFun u := WkpSpace.ofMemWkp (u.memWkp.mono_exponent hqp hΩ)
  map_add' u v := WkpSpace.ext (Lp.ext
    (((WkpSpace.coeFn_ofMemWkp ((u + v).memWkp.mono_exponent hqp hΩ)).trans
      ((Lp.coeFn_add u.toLp v.toLp).trans
        ((WkpSpace.coeFn_ofMemWkp (u.memWkp.mono_exponent hqp hΩ)).add
          (WkpSpace.coeFn_ofMemWkp (v.memWkp.mono_exponent hqp hΩ))).symm)).trans
      (Lp.coeFn_add _ _).symm))
  map_smul' c u := WkpSpace.ext (Lp.ext
    (((WkpSpace.coeFn_ofMemWkp ((c • u).memWkp.mono_exponent hqp hΩ)).trans
      ((Lp.coeFn_smul c u.toLp).trans
        ((WkpSpace.coeFn_ofMemWkp (u.memWkp.mono_exponent hqp hΩ)).const_smul c).symm)).trans
      (Lp.coeFn_smul _ _).symm))

omit [FiniteDimensional ℝ E] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The exponent inclusion does not change the function. -/
theorem WkpSpace.coeFn_exponentInclusionₗ (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞)
    (u : WkpSpace μ Ω p k F) :
    (WkpSpace.exponentInclusionₗ μ Ω k hqp hΩ u : E → F) =ᵐ[μ.restrict Ω] u :=
  WkpSpace.coeFn_ofMemWkp (u.memWkp.mono_exponent hqp hΩ)

/-- **Hölder's inequality in the bundled spaces**: for `q ≤ p` and `μ Ω < ∞`,
`‖u‖_{W^{k,q}(Ω)} ≤ (k + 1) μ(Ω)^{1/q - 1/p} ‖u‖_{W^{k,p}(Ω)}`. -/
theorem WkpSpace.norm_exponentInclusionₗ_le (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞)
    (u : WkpSpace μ Ω p k F) :
    ‖WkpSpace.exponentInclusionₗ μ Ω k hqp hΩ u‖ ≤
      (k + 1) * (μ Ω ^ (1 / q.toReal - 1 / p.toReal)).toReal * ‖u‖ := by
  have hM : μ Ω ^ (1 / q.toReal - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_toReal_sub_one_div_toReal_nonneg Fact.out hqp) hΩ
  rw [mul_assoc]
  refine WkpSpace.norm_le_of_norm_derivLp_le _ (by positivity) fun i hi ↦ ?_
  rw [← toReal_eNorm (WkpSpace.derivLp i hi (WkpSpace.exponentInclusionₗ μ Ω k hqp hΩ u)),
    ← WkpSpace.homogeneousWkpENorm_eq_enorm_derivLp,
    homogeneousWkpENorm_congr_ae (WkpSpace.coeFn_exponentInclusionₗ hqp hΩ u)]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ hM)
    (u.memWkp.homogeneousWkpENorm_le_mul hi hqp)).trans ?_
  · exact ((WkpSpace.homogeneousWkpENorm_le_enorm u hi).trans_lt eNorm_lt_top).ne
  · rw [ENNReal.toReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono eNorm_ne_top
      (WkpSpace.homogeneousWkpENorm_le_enorm u hi)).trans_eq (toReal_eNorm u))
      ENNReal.toReal_nonneg

variable (μ Ω k) in
/-- **Lowering the exponent**: the inclusion `W^{k,p}(Ω; F) → W^{k,q}(Ω; F)` for `1 ≤ q ≤ p` and
`μ Ω < ∞`, a continuous linear map of norm at most `(k + 1) μ(Ω)^{1/q - 1/p}`. -/
def WkpSpace.exponentInclusion (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞) :
    WkpSpace μ Ω p k F →L[ℝ] WkpSpace μ Ω q k F :=
  (WkpSpace.exponentInclusionₗ μ Ω k hqp hΩ).mkContinuous _
    (WkpSpace.norm_exponentInclusionₗ_le hqp hΩ)

/-- The exponent inclusion does not change the function. -/
theorem WkpSpace.coeFn_exponentInclusion (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞) (u : WkpSpace μ Ω p k F) :
    (WkpSpace.exponentInclusion μ Ω k hqp hΩ u : E → F) =ᵐ[μ.restrict Ω] u :=
  WkpSpace.coeFn_ofMemWkp (u.memWkp.mono_exponent hqp hΩ)

end Bundled

end Norms

end PDEResLib

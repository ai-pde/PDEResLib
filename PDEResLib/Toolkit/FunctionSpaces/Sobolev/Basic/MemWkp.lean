import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import PDEResLib.Toolkit.MeasureTheory.Lp.NormCongr
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Sobolev functions: the predicate `MemWkp`

This file develops the basic theory of the predicate `PDEResLib.MemWkp μ Ω p k f`
(`f ∈ W^{k,p}(Ω; F)`, defined in `Sobolev/Basic/Defs.lean`). Throughout, `E` is a
finite-dimensional real normed space with its Borel σ-algebra, `μ` a measure on `E` (an additive
Haar measure only for consistency with classical derivatives), `Ω : Opens E`, and `F` a real
Banach space.

## Main definitions

* `PDEResLib.HasWeakFTaylorSeriesUpTo μ Ω k f D`: `D j : E → E [×j]→L[ℝ] F` (`j ≤ k`) is a
  family of weak iterated differentials of `f` on `Ω`: `D 0 = f` (curried) and each `D (j + 1)` is
  the weak differential of `D j`. This is the weak analogue of Mathlib's `HasFTaylorSeriesUpToOn`,
  and `MemWkp` asks for such a family in `Lᵖ(Ω)`.
* `PDEResLib.weakIteratedFDeriv μ Ω j f`: a chosen weak `j`-th differential of `f` on `Ω` (the
  weak analogue of `iteratedFDeriv`). It does not depend on `p` or `k`, is defined everywhere
  for `j = 0` (`weakIteratedFDeriv_zero`), and is `0` when `f` has no weak `j`-th differential.
* `PDEResLib.weakFDeriv μ Ω f : E → E →L[ℝ] F`: the weak differential (the weak analogue of
  `fderiv`), `weakIteratedFDeriv μ Ω 1 f` uncurried through `continuousMultilinearCurryFin1`.

## Main results

* Uniqueness: `HasWeakFTaylorSeriesUpTo.ae_eq_of_ae_eq`, `HasWeakFTaylorSeriesUpTo.ae_eq`: two
  families of weak differentials of (a.e. equal) functions agree a.e. on `Ω`;
  `HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_ae_eq`: every family agrees a.e. with the chosen
  one, and `weakIteratedFDeriv_congr_ae`: the chosen one only depends on the a.e. class of `f`.
* `PDEResLib.memWkp_iff_weakIteratedFDeriv`: `f ∈ W^{k,p}` iff the chosen weak differentials up to
  order `k` form a family of weak differentials and lie in `Lᵖ(Ω)`.
* `MemWkp.congr_ae`, `MemWkp.of_le` (monotonicity in `k`), `MemWkp.mono_set` (restriction), and
  `HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq`,
  `MemWkp.weakIteratedFDeriv_mono_set_ae_eq`: on `Ω' ⊆ Ω`, the weak differentials of `f` on `Ω'`
  are a.e. those on `Ω`.
* Linearity: `memWkp_zero`, `MemWkp.add`, `.neg`, `.sub`, `.const_smul`, and the corresponding
  a.e. identities for `weakIteratedFDeriv` (`MemWkp.weakIteratedFDeriv_add`, ...).
* `PDEResLib.memWkp_zero_iff`: `W^{0,p}(Ω) = Lᵖ(Ω)`.
* `PDEResLib.memWkp_one_iff`: `f ∈ W^{1,p}` iff `f ∈ Lᵖ(Ω)` and `f` has a weak differential in
  `Lᵖ(Ω)` (no assumption on `p`: local integrability is part of the definition of a weak
  differential).
* `MemWkp.continuousLinearMap_comp`: postcomposition with a continuous linear map of the values.
* The weak differential: `weakFDeriv_apply`, `weakIteratedFDeriv_one_eq`, `norm_weakFDeriv`,
  `eLpNorm_weakFDeriv` (relation to `weakIteratedFDeriv μ Ω 1`), `MemWkp.hasWeakFDeriv` and
  `MemWkp.hasWeakFDeriv_weakFDeriv` (it is a weak differential of `f ∈ W^{k,p}`, `k ≥ 1`),
  `MemWkp.memLp_weakFDeriv`, `HasWeakFDeriv.weakFDeriv_ae_eq` (uniqueness) and
  `weakFDeriv_ae_eq_fderiv` (agreement with `fderiv` for `C¹` functions).
* **Symmetry**: `HasWeakFTaylorSeriesUpTo.ae_apply_comp_perm`,
  `MemWkp.ae_weakIteratedFDeriv_apply_comp_perm`: `D j x` is a symmetric multilinear map for a.e.
  `x ∈ Ω`; `HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply`:
  `D (j + 1) (v, m) = ∂_v [D j (m)]` weakly.
* **Integration by parts against test functions** (Evans' definition):
  `HasWeakFTaylorSeriesUpTo.setIntegral_iteratedFDeriv_smul_eq` and
  `MemWkp.setIntegral_iteratedFDeriv_smul_eq`: `∫_Ω D^j φ (m) • f = (-1)^j ∫_Ω φ • D^j f (m)`.
* `PDEResLib.memWkp_of_contDiffOn`: a `C^k` function on `Ω` whose iterated derivatives up to
  order `k` lie in `Lᵖ(Ω)` is in `W^{k,p}(Ω)` (for an additive Haar measure), and
  `weakIteratedFDeriv_ae_eq_iteratedFDeriv`: its weak and classical differentials agree a.e.;
  `PDEResLib.memWkp_of_contDiffOn_of_isCompact`: a `C^k` function on `Ω` lies in `W^{k,p}(Ω')` for
  every `p` and every open `Ω'` contained in a compact subset of `Ω` (with Mathlib's
  `ContinuousOn.continuousOn_iteratedFDeriv` and the auxiliary
  `PDEResLib.memLp_restrict_of_continuousOn`).
-/

open MeasureTheory TopologicalSpace Filter Distributions
open scoped ContDiff ENNReal LineDeriv

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {k j : ℕ} {f g : E → F}
  {D D' D₁ D₂ : (j : ℕ) → E → E [×j]→L[ℝ] F}

/-! ### Families of weak differentials -/

variable (μ Ω k) in
/-- `D` is a **family of weak iterated differentials** of `f` up to order `k` on `Ω`: `D 0` is `f`
(as a `0`-multilinear map) and, for `j < k`, `D (j + 1)` is (after currying) the weak differential
of `D j`. This is the weak analogue of Mathlib's `HasFTaylorSeriesUpToOn`. -/
def HasWeakFTaylorSeriesUpTo (f : E → F) (D : (j : ℕ) → E → E [×j]→L[ℝ] F) : Prop :=
  (∀ x, D 0 x = (continuousMultilinearCurryFin0 ℝ E F).symm (f x)) ∧
    ∀ j < k, HasWeakFDeriv μ Ω (D j)
      (fun x ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (D (j + 1) x))

/-- `MemWkp` in terms of `HasWeakFTaylorSeriesUpTo`. -/
theorem memWkp_iff :
    MemWkp μ Ω p k f ↔ ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D ∧
      ∀ j ≤ k, MemLp (D j) p (μ.restrict Ω) :=
  ⟨fun ⟨D, h0, hp, hD⟩ ↦ ⟨D, ⟨h0, hD⟩, hp⟩, fun ⟨D, ⟨h0, hD⟩, hp⟩ ↦ ⟨D, h0, hp, hD⟩⟩

/-- A Sobolev function has a family of weak differentials in `Lᵖ(Ω)`. -/
theorem MemWkp.exists_hasWeakFTaylorSeriesUpTo (h : MemWkp μ Ω p k f) :
    ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D ∧ ∀ j ≤ k, MemLp (D j) p (μ.restrict Ω) :=
  memWkp_iff.1 h

/-- Replace the order-`0` term of a family by (the currying of) `g`. -/
private def withZero (D : (j : ℕ) → E → E [×j]→L[ℝ] F) (g : E → F) :
    (j : ℕ) → E → E [×j]→L[ℝ] F
  | 0 => fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (g x)
  | j + 1 => D (j + 1)

section CurryLeft

omit [MeasurableSpace E] [CompleteSpace F]

variable (j)

/-! The algebraic rules for `continuousMultilinearCurryLeftEquiv` used below; they are stated
explicitly since instance unification through `Fin (j + 1)` defeats the generic `map_add`. -/

/-- `continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F 0` vanishes. -/
private theorem curryLeft_zero :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F 0 = 0 := by
  ext v m; rfl

/-- `continuousMultilinearCurryLeftEquiv` commutes with negation. -/
private theorem curryLeft_neg (A : E [×(j + 1)]→L[ℝ] F) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (-A) =
      -continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F A := by
  ext v m; rfl

/-- `continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F` preserves addition. -/
private theorem curryLeft_add (A B : E [×(j + 1)]→L[ℝ] F) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (A + B) =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F A +
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F B := by
  ext v m; rfl

end CurryLeft

namespace HasWeakFTaylorSeriesUpTo

/-- The order-`0` term of a family of weak differentials is the function itself. -/
theorem zero_eq (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    D 0 = fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (f x) :=
  funext h.1

/-- Each term of a family of weak differentials is the weak differential of the previous one. -/
theorem hasWeakFDeriv (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hj : j < k) :
    HasWeakFDeriv μ Ω (D j)
      (fun x ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (D (j + 1) x)) :=
  h.2 j hj

/-- A family up to order `k` is a family up to every smaller order. -/
theorem of_le (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hjk : j ≤ k) :
    HasWeakFTaylorSeriesUpTo μ Ω j f D :=
  ⟨h.1, fun i hi ↦ h.2 i (hi.trans_le hjk)⟩

/-- A family of weak differentials on `Ω` is a family on every smaller open set. -/
theorem mono_set (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hΩ : Ω' ≤ Ω) :
    HasWeakFTaylorSeriesUpTo μ Ω' k f D :=
  ⟨h.1, fun i hi ↦ (h.2 i hi).mono hΩ⟩

/-- For `k ≥ 1`, a function with a family of weak differentials is locally integrable. -/
theorem locallyIntegrableOn (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hk : 0 < k) :
    LocallyIntegrableOn f Ω μ := by
  have := (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F).locallyIntegrableOn_comp
    (h.2 0 hk).locallyIntegrableOn
  simpa [Function.comp_def, h.1] using this

/-- For `k ≥ 1`, the top term of a family of weak differentials is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_top (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hk : 0 < k) :
    LocallyIntegrableOn (D k) Ω μ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm :
    (E →L[ℝ] E [×j]→L[ℝ] F) →L[ℝ] E [×(j + 1)]→L[ℝ] F).locallyIntegrableOn_comp
      (h.hasWeakFDeriv (Nat.lt_succ_self j)).locallyIntegrableOn_deriv
  simpa [Function.comp_def] using h1

/-- For `k ≥ 1`, the top term of a family of weak differentials is a.e. strongly measurable on
`Ω`. -/
theorem aestronglyMeasurable_top [FiniteDimensional ℝ E] (h : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (hk : 0 < k) : AEStronglyMeasurable (D k) (μ.restrict Ω) :=
  (h.locallyIntegrableOn_top hk).aestronglyMeasurable

/-- Families of weak differentials are compatible with a.e. equality on `Ω` of the function. -/
theorem congr_ae (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hfg : f =ᵐ[μ.restrict Ω] g) :
    HasWeakFTaylorSeriesUpTo μ Ω k g (withZero D g) := by
  have h0 : D 0 =ᵐ[μ.restrict Ω] withZero D g 0 :=
    hfg.mono fun x hx ↦ by simp [withZero, h.1 x, hx]
  refine ⟨fun x ↦ rfl, fun i hi ↦ ?_⟩
  cases i with
  | zero => exact (h.2 0 hi).congr_ae h0 EventuallyEq.rfl
  | succ i => exact h.2 (i + 1) hi

section Uniqueness

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Uniqueness of weak differentials**: families of weak differentials of two functions that
agree a.e. on `Ω` agree a.e. on `Ω` up to order `k`. -/
theorem ae_eq_of_ae_eq (h : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (h' : HasWeakFTaylorSeriesUpTo μ Ω k g D') (hfg : f =ᵐ[μ.restrict Ω] g) (hj : j ≤ k) :
    D j =ᵐ[μ.restrict Ω] D' j := by
  induction j with
  | zero => exact hfg.mono fun x hx ↦ by rw [h.1, h'.1, hx]
  | succ j ih =>
    have h1 := (h.2 j hj).congr_ae (ih (by omega)) EventuallyEq.rfl
    filter_upwards [h1.ae_eq (h'.2 j hj)] with x hx
    exact (continuousMultilinearCurryLeftEquiv ℝ _ F).injective hx

/-- **Uniqueness of weak differentials**: two families of weak differentials of `f` agree a.e. on
`Ω` up to order `k`. -/
theorem ae_eq (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (h' : HasWeakFTaylorSeriesUpTo μ Ω k f D')
    (hj : j ≤ k) : D j =ᵐ[μ.restrict Ω] D' j :=
  h.ae_eq_of_ae_eq h' EventuallyEq.rfl hj

end Uniqueness

/-! #### Linearity -/

/-- The zero function has the zero family of weak differentials. -/
theorem zero : HasWeakFTaylorSeriesUpTo μ Ω k (0 : E → F) 0 :=
  ⟨fun x ↦ by simp only [Pi.zero_apply, map_zero], fun i _ ↦ by
    convert (hasWeakFDeriv_zero (μ := μ) (Ω := Ω) (F := E [×i]→L[ℝ] F)) using 1
    funext x
    exact curryLeft_zero (E := E) (F := F) i⟩

/-- Families of weak differentials commute with negation. -/
theorem neg (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k (-f) (-D) :=
  ⟨fun x ↦ by simp only [Pi.neg_apply, h.1 x, map_neg], fun i hi ↦ by
    convert (h.2 i hi).neg using 1
    funext x
    exact curryLeft_neg (E := E) (F := F) i _⟩

/-- Families of weak differentials commute with multiplication by a constant of any normed field
`𝕜` acting on `F` (commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued `f`. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k (c • f) (c • D) :=
  ⟨fun x ↦ by ext; simp [h.1 x], fun i hi ↦
    ⟨(h.2 i hi).1.smul c, fun v ↦ by
      exact ((h.2 i hi).2 v).const_smul c⟩⟩

variable [OpensMeasurableSpace E]

/-- Families of weak differentials are additive. -/
theorem add (h₁ : HasWeakFTaylorSeriesUpTo μ Ω k f D₁) (h₂ : HasWeakFTaylorSeriesUpTo μ Ω k g D₂) :
    HasWeakFTaylorSeriesUpTo μ Ω k (f + g) (D₁ + D₂) :=
  ⟨fun x ↦ by simp only [Pi.add_apply, h₁.1 x, h₂.1 x, map_add], fun i hi ↦ by
    convert (h₁.2 i hi).add (h₂.2 i hi) using 1
    funext x
    exact curryLeft_add (E := E) (F := F) i _ _⟩

/-- Families of weak differentials commute with subtraction. -/
theorem sub (h₁ : HasWeakFTaylorSeriesUpTo μ Ω k f D₁) (h₂ : HasWeakFTaylorSeriesUpTo μ Ω k g D₂) :
    HasWeakFTaylorSeriesUpTo μ Ω k (f - g) (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Postcomposition of a family of weak differentials with a continuous linear map `A` of the
values. -/
theorem continuousLinearMap_comp (A : F →L[ℝ] G) (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k (fun x ↦ A (f x))
      (fun j x ↦ A.compContinuousMultilinearMap (D j x)) :=
  ⟨fun x ↦ by ext m; simp [h.1 x], fun i hi ↦ by
    convert (h.2 i hi).continuousLinearMap_comp
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ E) F G A) using 1
    all_goals funext x; ext; simp⟩

end HasWeakFTaylorSeriesUpTo

/-! ### The chosen weak differentials -/

open scoped Classical in
variable (μ Ω j) in
/-- A **weak `j`-th differential** of `f` on `Ω`, chosen among the families of weak differentials
of `f` up to order `j` (the weak analogue of `iteratedFDeriv`); `0` if there is none. It is
unique up to `μ.restrict Ω`-a.e. equality (`HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_ae_eq`),
and does not depend on an integrability exponent. -/
def weakIteratedFDeriv (f : E → F) : E → E [×j]→L[ℝ] F :=
  if h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω j f D then h.choose j else 0

/-- Every function has a family of weak differentials up to order `0`. -/
theorem hasWeakFTaylorSeriesUpTo_zero_order (f : E → F) :
    HasWeakFTaylorSeriesUpTo μ Ω 0 f (withZero 0 f) :=
  ⟨fun _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- The weak differential of order `0` is the function itself (everywhere). -/
@[simp]
theorem weakIteratedFDeriv_zero :
    weakIteratedFDeriv μ Ω 0 f = fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (f x) := by
  have h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω 0 f D := ⟨_, hasWeakFTaylorSeriesUpTo_zero_order f⟩
  rw [weakIteratedFDeriv, dite_eq_left h]
  exact h.choose_spec.zero_eq

/-- `weakIteratedFDeriv μ Ω 0 f x` equals `(continuousMultilinearCurryFin0 ℝ E F).symm (f x)`. -/
theorem weakIteratedFDeriv_zero_apply (x : E) :
    weakIteratedFDeriv μ Ω 0 f x = (continuousMultilinearCurryFin0 ℝ E F).symm (f x) := by
  simp

/-- Without weak differentials up to order `j`, the chosen one is `0`. -/
theorem weakIteratedFDeriv_of_not
    (h : ¬∃ D, HasWeakFTaylorSeriesUpTo μ Ω j f D) : weakIteratedFDeriv μ Ω j f = 0 :=
  dite_eq_right h

variable (μ Ω) in
/-- The **weak differential** `Df : E → E →L[ℝ] F` of `f` on `Ω` (the weak analogue of `fderiv`):
the chosen weak first differential `weakIteratedFDeriv μ Ω 1 f`, uncurried through
`continuousMultilinearCurryFin1`. For `f ∈ W^{k,p}(Ω)`, `k ≥ 1`, it is a weak differential of `f`
(`MemWkp.hasWeakFDeriv_weakFDeriv`). -/
def weakFDeriv (f : E → F) : E → E →L[ℝ] F :=
  fun x ↦ continuousMultilinearCurryFin1 ℝ E F (weakIteratedFDeriv μ Ω 1 f x)

omit [MeasurableSpace E] [CompleteSpace F] in
/-- `curryFin0 (curryLeft A v) = curryFin1 A v` for a `1`-multilinear map `A`. -/
private theorem curryFin0_curryLeft (A : E [×1]→L[ℝ] F) (v : E) :
    continuousMultilinearCurryFin0 ℝ E F
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (0 + 1) ↦ E) F A v) =
      continuousMultilinearCurryFin1 ℝ E F A v := by
  rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryLeftEquiv_apply,
    continuousMultilinearCurryFin1_apply]
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The weak differential applied to `v` is the weak first differential at `(v)`. -/
theorem weakFDeriv_apply (f : E → F) (x v : E) :
    weakFDeriv μ Ω f x v = weakIteratedFDeriv μ Ω 1 f x (fun _ ↦ v) := by
  rw [weakFDeriv, continuousMultilinearCurryFin1_apply]
  congr 1

/-- The weak first differential is the weak differential, curried through
`continuousMultilinearCurryFin1`. -/
theorem weakIteratedFDeriv_one_eq (f : E → F) :
    weakIteratedFDeriv μ Ω 1 f = fun x ↦ (continuousMultilinearCurryFin1 ℝ E F).symm
      (weakFDeriv μ Ω f x) := by
  funext x
  simp [weakFDeriv]

/-- The weak differential and the weak first differential have the same norm. -/
@[simp]
theorem norm_weakFDeriv (f : E → F) (x : E) :
    ‖weakFDeriv μ Ω f x‖ = ‖weakIteratedFDeriv μ Ω 1 f x‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The weak differential and the weak first differential have the same `Lᵖ` norms. -/
theorem eLpNorm_weakFDeriv (f : E → F) (p : ℝ≥0∞) (ν : Measure E) :
    eLpNorm (weakFDeriv μ Ω f) p ν =
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν :=
  eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin1 ℝ E F) _

section Uniqueness

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- Every family of weak differentials agrees a.e. on `Ω` with the chosen weak differentials. -/
theorem HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_ae_eq
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j f =ᵐ[μ.restrict Ω] D j := by
  have h' : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω j f D := ⟨D, h.of_le hj⟩
  rw [weakIteratedFDeriv, dite_eq_left h']
  exact h'.choose_spec.ae_eq (h.of_le hj) le_rfl

/-- The chosen weak differentials up to order `k` form a family of weak differentials whenever
some family exists. -/
theorem HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    HasWeakFTaylorSeriesUpTo μ Ω k f (fun j ↦ weakIteratedFDeriv μ Ω j f) :=
  ⟨fun x ↦ weakIteratedFDeriv_zero_apply x, fun i hi ↦
    (h.2 i hi).congr_ae (h.weakIteratedFDeriv_ae_eq hi.le).symm
      ((h.weakIteratedFDeriv_ae_eq hi).fun_comp
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F)).symm⟩

/-- `f` has weak differentials up to order `k` iff the chosen ones form such a family. -/
theorem exists_hasWeakFTaylorSeriesUpTo_iff :
    (∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D) ↔
      HasWeakFTaylorSeriesUpTo μ Ω k f (fun j ↦ weakIteratedFDeriv μ Ω j f) :=
  ⟨fun ⟨_, h⟩ ↦ h.weakIteratedFDeriv, fun h ↦ ⟨_, h⟩⟩

/-- The chosen weak differentials only depend on the a.e. class of `f` on `Ω`. -/
theorem weakIteratedFDeriv_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) :
    weakIteratedFDeriv μ Ω j f =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j g := by
  by_cases hf : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω j f D
  · obtain ⟨D, h⟩ := hf
    have hg := h.congr_ae hfg
    filter_upwards [h.weakIteratedFDeriv_ae_eq le_rfl, hg.weakIteratedFDeriv_ae_eq le_rfl,
      h.ae_eq_of_ae_eq hg hfg le_rfl] with x h1 h2 h3
    rw [h1, h2, h3]
  · have hg : ¬∃ D, HasWeakFTaylorSeriesUpTo μ Ω j g D := fun ⟨D, h⟩ ↦
      hf ⟨_, h.congr_ae hfg.symm⟩
    rw [weakIteratedFDeriv_of_not hf, weakIteratedFDeriv_of_not hg]

end Uniqueness

/-! ### Basic properties of `MemWkp` -/

namespace MemWkp

/-- A function in `W^{k,p}(Ω)` with `k ≥ 1` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn (h : MemWkp μ Ω p k f) (hk : 0 < k) : LocallyIntegrableOn f Ω μ :=
  let ⟨_, hD, _⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  hD.locallyIntegrableOn hk

/-- `W^{k,p}` is decreasing in `k`. -/
theorem of_le (h : MemWkp μ Ω p k f) (hjk : j ≤ k) : MemWkp μ Ω p j f :=
  let ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  memWkp_iff.2 ⟨D, hD.of_le hjk, fun i hi ↦ hp i (hi.trans hjk)⟩

/-- Restriction of a Sobolev function to a smaller open set. -/
theorem mono_set (h : MemWkp μ Ω p k f) (hΩ : Ω' ≤ Ω) : MemWkp μ Ω' p k f :=
  let ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  memWkp_iff.2 ⟨D, hD.mono_set hΩ, fun i hi ↦
    (hp i hi).mono_measure (Measure.restrict_mono hΩ le_rfl)⟩

/-- Membership in `W^{k,p}(Ω)` only depends on the a.e. class of `f` on `Ω`. -/
theorem congr_ae (h : MemWkp μ Ω p k f) (hfg : f =ᵐ[μ.restrict Ω] g) : MemWkp μ Ω p k g := by
  obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  refine memWkp_iff.2 ⟨_, hD.congr_ae hfg, fun i hi ↦ ?_⟩
  cases i with
  | zero => exact (hp 0 hi).ae_eq (hfg.mono fun x hx ↦ by simp [withZero, hD.1 x, hx])
  | succ i => exact hp (i + 1) hi

end MemWkp

/-- Membership in `W^{k,p}(Ω)` only depends on the a.e. class of `f` on `Ω`. -/
theorem memWkp_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) : MemWkp μ Ω p k f ↔ MemWkp μ Ω p k g :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- `W^{0,p}(Ω) = Lᵖ(Ω)`. -/
theorem memWkp_zero_iff : MemWkp μ Ω p 0 f ↔ MemLp f p (μ.restrict Ω) := by
  refine ⟨fun h ↦ ?_, fun h ↦ memWkp_iff.2 ⟨_, hasWeakFTaylorSeriesUpTo_zero_order f,
    fun i hi ↦ ?_⟩⟩
  · obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
    have := (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F).comp_memLp'
      (hp 0 le_rfl)
    simpa [Function.comp_def, hD.1] using this
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm :
      F →L[ℝ] E [×0]→L[ℝ] F).comp_memLp' h

/-- A function in `W^{k,p}(Ω)` is in `Lᵖ(Ω)`. -/
theorem MemWkp.memLp (h : MemWkp μ Ω p k f) : MemLp f p (μ.restrict Ω) :=
  memWkp_zero_iff.1 (h.of_le (Nat.zero_le k))

/-- If `MemWkp μ Ω p k f`, then `f` is almost everywhere strongly measurable with respect to
`μ.restrict Ω`. -/
theorem MemWkp.aestronglyMeasurable (h : MemWkp μ Ω p k f) :
    AEStronglyMeasurable f (μ.restrict Ω) :=
  h.memLp.aestronglyMeasurable

/-! ### The whole space `Ω = ⊤` -/

omit [NormedSpace ℝ E] in
/-- Restricting a measure to `⊤ : Opens E` does nothing. -/
theorem restrict_top_eq (ν : Measure E) : ν.restrict ((⊤ : Opens E) : Set E) = ν := by
  simp

omit [NormedSpace ℝ E] in
/-- An a.e. property on `⊤ : Opens E` holds a.e. -/
theorem ae_of_ae_restrict_top {ν : Measure E} {P : E → Prop}
    (h : ∀ᵐ x ∂ν.restrict ((⊤ : Opens E) : Set E), P x) : ∀ᵐ x ∂ν, P x := by
  rwa [restrict_top_eq] at h

omit [NormedSpace ℝ E] in
/-- A lower integral over `⊤ : Opens E` is the lower integral over `E`. -/
theorem lintegral_restrict_top {ν : Measure E} (g : E → ℝ≥0∞) :
    ∫⁻ x in ((⊤ : Opens E) : Set E), g x ∂ν = ∫⁻ x, g x ∂ν := by
  rw [restrict_top_eq]

/-- A function in `W^{k,p}(E)` is in `Lᵖ(E)`. -/
theorem MemWkp.memLp_top (h : MemWkp μ ⊤ p k f) : MemLp f p μ := by
  simpa only [restrict_top_eq] using h.memLp

/-- A function in `Lᵖ(Ω)` with `1 ≤ p` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_of_memLp_restrict [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ]
    {H : Type*} [NormedAddCommGroup H] {f : E → H} (hf : MemLp f p (μ.restrict Ω)) (hp : 1 ≤ p) :
    LocallyIntegrableOn f Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h := hf.restrict K
  rw [Measure.restrict_restrict_of_subset hKΩ] at h
  exact h.integrable hp

omit [CompleteSpace F] in
/-- The values `x ↦ A x m` of an `Lᵖ` family of multilinear maps at fixed vectors are in `Lᵖ`. -/
theorem memLp_apply_const {j : ℕ} {A : E → E [×j]→L[ℝ] F}
    (hA : MemLp A p μ) (m : Fin j → E) : MemLp (fun x ↦ A x m) p μ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F m).comp_memLp' hA

/-! ### The chosen weak differentials of a Sobolev function -/

section Chosen

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- The chosen weak differentials of `f ∈ W^{k,p}(Ω)` form a family of weak differentials up to
order `k`. -/
theorem MemWkp.hasWeakFTaylorSeriesUpTo (h : MemWkp μ Ω p k f) :
    HasWeakFTaylorSeriesUpTo μ Ω k f (fun j ↦ weakIteratedFDeriv μ Ω j f) :=
  let ⟨_, hD, _⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  hD.weakIteratedFDeriv

/-- The chosen weak differentials of `f ∈ W^{k,p}(Ω)` up to order `k` are in `Lᵖ(Ω)`. -/
theorem MemWkp.memLp_weakIteratedFDeriv (h : MemWkp μ Ω p k f) (hj : j ≤ k) :
    MemLp (weakIteratedFDeriv μ Ω j f) p (μ.restrict Ω) :=
  let ⟨_, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  (hp j hj).ae_eq (hD.weakIteratedFDeriv_ae_eq hj).symm

/-- The weak derivatives up to order `k` of `f ∈ W^{k,p}(E)` (`Ω = ⊤`) are in `Lᵖ(E)`. -/
theorem MemWkp.memLp_weakIteratedFDeriv_top (h : MemWkp μ ⊤ p k f) (hj : j ≤ k) :
    MemLp (weakIteratedFDeriv μ ⊤ j f) p μ := by
  simpa using h.memLp_weakIteratedFDeriv hj

/-- For `f ∈ W^{k,p}(Ω)` and `j < k`, the chosen weak `(j + 1)`-th differential is the weak
differential of the chosen weak `j`-th differential. -/
theorem MemWkp.hasWeakFDeriv_weakIteratedFDeriv (h : MemWkp μ Ω p k f) (hj : j < k) :
    HasWeakFDeriv μ Ω (weakIteratedFDeriv μ Ω j f) (fun x ↦
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
        (weakIteratedFDeriv μ Ω (j + 1) f x)) :=
  h.hasWeakFTaylorSeriesUpTo.2 j hj

/-- `f ∈ W^{k,p}(Ω)` iff its chosen weak differentials up to order `k` form a family of weak
differentials and lie in `Lᵖ(Ω)`. -/
theorem memWkp_iff_weakIteratedFDeriv :
    MemWkp μ Ω p k f ↔
      HasWeakFTaylorSeriesUpTo μ Ω k f (fun j ↦ weakIteratedFDeriv μ Ω j f) ∧
        ∀ j ≤ k, MemLp (weakIteratedFDeriv μ Ω j f) p (μ.restrict Ω) :=
  ⟨fun h ↦ ⟨h.hasWeakFTaylorSeriesUpTo, fun _ hj ↦ h.memLp_weakIteratedFDeriv hj⟩,
    fun h ↦ memWkp_iff.2 ⟨_, h⟩⟩

/-- On `Ω' ⊆ Ω`, the chosen weak differentials of `f` on `Ω'` agree a.e. with those on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq
    {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hΩ : Ω' ≤ Ω)
    (hj : j ≤ k) :
    PDEResLib.weakIteratedFDeriv μ Ω' j f =ᵐ[μ.restrict Ω']
      PDEResLib.weakIteratedFDeriv μ Ω j f := by
  filter_upwards [(h.mono_set hΩ).weakIteratedFDeriv_ae_eq hj,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hΩ)
      (h.weakIteratedFDeriv_ae_eq hj)] with x h1 h2
  rw [h1, h2]

/-- On `Ω' ⊆ Ω`, the weak differentials of `f ∈ W^{k,p}(Ω)` on `Ω'` agree a.e. with those on
`Ω`. -/
theorem MemWkp.weakIteratedFDeriv_mono_set_ae_eq (h : MemWkp μ Ω p k f) (hΩ : Ω' ≤ Ω)
    (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω' j f =ᵐ[μ.restrict Ω'] weakIteratedFDeriv μ Ω j f :=
  h.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq hΩ hj

end Chosen

/-! ### Linearity -/

section Linearity

/-- The zero function is in `W^{k,p}(Ω)`. -/
theorem memWkp_zero : MemWkp μ Ω p k (0 : E → F) :=
  memWkp_iff.2 ⟨0, .zero, fun i _ ↦ MemLp.zero (ε := E [×i]→L[ℝ] F)⟩

namespace MemWkp

/-- `W^{k,p}(Ω)` is closed under negation. -/
theorem neg (h : MemWkp μ Ω p k f) : MemWkp μ Ω p k (-f) :=
  let ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  memWkp_iff.2 ⟨-D, hD.neg, fun i hi ↦ (hp i hi).neg⟩

/-- `W^{k,p}(Ω)` is closed under multiplication by a constant of any normed field `𝕜` acting on
`F` (commuting with the real scalars), e.g. `𝕜 = ℂ` for complex-valued `f`. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : MemWkp μ Ω p k f) : MemWkp μ Ω p k (c • f) :=
  let ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  memWkp_iff.2 ⟨c • D, hD.const_smul c, fun i hi ↦ (hp i hi).const_smul c⟩

variable [OpensMeasurableSpace E]

/-- `W^{k,p}(Ω)` is closed under addition. -/
theorem add (hf : MemWkp μ Ω p k f) (hg : MemWkp μ Ω p k g) : MemWkp μ Ω p k (f + g) := by
  obtain ⟨D₁, hD₁, hp₁⟩ := hf.exists_hasWeakFTaylorSeriesUpTo
  obtain ⟨D₂, hD₂, hp₂⟩ := hg.exists_hasWeakFTaylorSeriesUpTo
  -- the explicit value type avoids a slow unification of the `ESeminormedAddMonoid` instances
  exact memWkp_iff.2 ⟨D₁ + D₂, hD₁.add hD₂, fun i hi ↦
    MemLp.add (ε := E [×i]→L[ℝ] F) (hp₁ i hi) (hp₂ i hi)⟩

/-- `W^{k,p}(Ω)` is closed under subtraction. -/
theorem sub (hf : MemWkp μ Ω p k f) (hg : MemWkp μ Ω p k g) : MemWkp μ Ω p k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Postcomposition of a Sobolev function with a continuous linear map `A` of the values. -/
theorem continuousLinearMap_comp (A : F →L[ℝ] G) (h : MemWkp μ Ω p k f) :
    MemWkp μ Ω p k (fun x ↦ A (f x)) :=
  let ⟨_, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  memWkp_iff.2 ⟨_, hD.continuousLinearMap_comp A, fun i hi ↦
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ E) F G A).comp_memLp'
      (hp i hi)⟩

end MemWkp

/-! #### Linearity of the chosen weak differentials -/

variable [BorelSpace E] [FiniteDimensional ℝ E]

namespace MemWkp

theorem weakIteratedFDeriv_neg (h : MemWkp μ Ω p k f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (-f) =ᵐ[μ.restrict Ω] -weakIteratedFDeriv μ Ω j f :=
  h.hasWeakFTaylorSeriesUpTo.neg.weakIteratedFDeriv_ae_eq hj

/-- `D^j (c • f) = c • D^j f` a.e. on `Ω`, for a constant `c` of any normed field `𝕜` acting on
`F` (commuting with the real scalars). -/
theorem weakIteratedFDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : MemWkp μ Ω p k f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (c • f) =ᵐ[μ.restrict Ω] c • weakIteratedFDeriv μ Ω j f :=
  (h.hasWeakFTaylorSeriesUpTo.const_smul c).weakIteratedFDeriv_ae_eq hj

/-- The weak differentials are additive, a.e. on `Ω`. -/
theorem weakIteratedFDeriv_add (hf : MemWkp μ Ω p k f) (hg : MemWkp μ Ω p k g) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (f + g) =ᵐ[μ.restrict Ω]
      weakIteratedFDeriv μ Ω j f + weakIteratedFDeriv μ Ω j g :=
  (hf.hasWeakFTaylorSeriesUpTo.add hg.hasWeakFTaylorSeriesUpTo).weakIteratedFDeriv_ae_eq hj

/-- Assume `MemWkp μ Ω p k f`, `MemWkp μ Ω p k g`, and `j ≤ k`. Then `weakIteratedFDeriv μ Ω j (f
- g)` agrees with `weakIteratedFDeriv μ Ω j f - weakIteratedFDeriv μ Ω j g` almost everywhere with
respect to `μ.restrict Ω`. -/
theorem weakIteratedFDeriv_sub (hf : MemWkp μ Ω p k f) (hg : MemWkp μ Ω p k g) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (f - g) =ᵐ[μ.restrict Ω]
      weakIteratedFDeriv μ Ω j f - weakIteratedFDeriv μ Ω j g :=
  (hf.hasWeakFTaylorSeriesUpTo.sub hg.hasWeakFTaylorSeriesUpTo).weakIteratedFDeriv_ae_eq hj

/-- The chosen weak differentials of `A ∘ f` are `A ∘ D j f`, a.e. on `Ω`. -/
theorem weakIteratedFDeriv_continuousLinearMap_comp (A : F →L[ℝ] G) (h : MemWkp μ Ω p k f)
    (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (fun x ↦ A (f x)) =ᵐ[μ.restrict Ω]
      fun x ↦ A.compContinuousMultilinearMap (weakIteratedFDeriv μ Ω j f x) :=
  (h.hasWeakFTaylorSeriesUpTo.continuousLinearMap_comp A).weakIteratedFDeriv_ae_eq hj

end MemWkp

end Linearity

/-! ### First order -/

section FirstOrder

variable [OpensMeasurableSpace E]

/-- The family of weak differentials up to order `1` built from `f` and a weak differential `Df`
of `f`. -/
private def firstOrderFamily (f : E → F) (Df : E → E →L[ℝ] F) : (j : ℕ) → E → E [×j]→L[ℝ] F
  | 0 => fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (f x)
  | 1 => fun x ↦ (continuousMultilinearCurryFin1 ℝ E F).symm (Df x)
  | _ + 2 => 0

/-- A weak differential gives a family of weak differentials up to order `1`. -/
private theorem HasWeakFDeriv.hasWeakFTaylorSeriesUpTo_firstOrderFamily {Df : E → E →L[ℝ] F}
    (hDf : HasWeakFDeriv μ Ω f Df) : HasWeakFTaylorSeriesUpTo μ Ω 1 f (firstOrderFamily f Df) := by
  refine ⟨fun x ↦ rfl, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  convert hDf.continuousLinearMap_comp
    ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F) using 1
  · rfl
  · funext x
    ext1 v
    apply (continuousMultilinearCurryFin0 ℝ E F).injective
    refine (curryFin0_curryLeft _ v).trans ?_
    simp [firstOrderFamily]

/-- `W^{1,p}(Ω)`: `f ∈ W^{1,p}(Ω)` iff `f ∈ Lᵖ(Ω)` and `f` has a weak differential in `Lᵖ(Ω)`.
No assumption on `p` is needed, since local integrability is part of the definition of a weak
differential. -/
theorem memWkp_one_iff :
    MemWkp μ Ω p 1 f ↔
      MemLp f p (μ.restrict Ω) ∧ ∃ Df, HasWeakFDeriv μ Ω f Df ∧ MemLp Df p (μ.restrict Ω) := by
  refine ⟨fun h ↦ ⟨h.memLp, ?_⟩, fun ⟨hf, Df, hDf, hp⟩ ↦ ?_⟩
  · obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
    refine ⟨fun x ↦ continuousMultilinearCurryFin1 ℝ E F (D 1 x), ?_,
      (continuousMultilinearCurryFin1 ℝ E F : (E [×1]→L[ℝ] F) →L[ℝ] E →L[ℝ] F).comp_memLp'
        (hp 1 le_rfl)⟩
    convert (hD.2 0 Nat.one_pos).continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F) using 1
    · funext x
      simp [hD.1 x]
    · funext x
      ext1 v
      exact (curryFin0_curryLeft _ v).symm
  · refine memWkp_iff.2 ⟨_, hDf.hasWeakFTaylorSeriesUpTo_firstOrderFamily, fun i hi ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · exact ((continuousMultilinearCurryFin0 ℝ E F).symm :
        F →L[ℝ] E [×0]→L[ℝ] F).comp_memLp' hf
    · exact ((continuousMultilinearCurryFin1 ℝ E F).symm :
        (E →L[ℝ] F) →L[ℝ] E [×1]→L[ℝ] F).comp_memLp' hp

end FirstOrder

/-! ### The weak differential -/

section WeakFDeriv

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- The weak differential only depends on the a.e. class of `f` on `Ω`. -/
theorem weakFDeriv_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) :
    weakFDeriv μ Ω f =ᵐ[μ.restrict Ω] weakFDeriv μ Ω g :=
  (weakIteratedFDeriv_congr_ae (j := 1) hfg).mono fun x hx ↦ by simp only [weakFDeriv, hx]

/-- **Uniqueness**: every weak differential of `f` agrees a.e. on `Ω` with `weakFDeriv μ Ω f`. -/
theorem HasWeakFDeriv.weakFDeriv_ae_eq {Df : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω f Df) :
    weakFDeriv μ Ω f =ᵐ[μ.restrict Ω] Df := by
  filter_upwards [h.hasWeakFTaylorSeriesUpTo_firstOrderFamily.weakIteratedFDeriv_ae_eq le_rfl]
    with x hx
  simp [weakFDeriv, hx, firstOrderFamily]

/-- `f ∈ W^{1,p}(Ω; F)` has the weak differential `x ↦ D¹f x`, the chosen weak first differential
(`weakIteratedFDeriv μ Ω 1 f`) as a linear map. -/
theorem MemWkp.hasWeakFDeriv {p : ℝ≥0∞} {f : E → F} (h : MemWkp μ Ω p 1 f) :
    HasWeakFDeriv μ Ω f
      (fun x ↦ continuousMultilinearCurryFin1 ℝ E F (weakIteratedFDeriv μ Ω 1 f x)) := by
  convert (h.hasWeakFDeriv_weakIteratedFDeriv (j := 0) Nat.one_pos).continuousLinearMap_comp
    (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F) using 1
  · funext x
    simp [weakIteratedFDeriv_zero_apply]
  · funext x
    ext1 v
    exact (curryFin0_curryLeft _ v).symm

/-- For `f ∈ W^{k,p}(Ω)`, `k ≥ 1`, `weakFDeriv μ Ω f` is a weak differential of `f`. -/
theorem MemWkp.hasWeakFDeriv_weakFDeriv (h : MemWkp μ Ω p k f) (hk : 1 ≤ k) :
    HasWeakFDeriv μ Ω f (weakFDeriv μ Ω f) :=
  (h.of_le hk).hasWeakFDeriv

/-- For `f ∈ W^{k,p}(Ω)`, `k ≥ 1`, the weak differential is in `Lᵖ(Ω)`. -/
theorem MemWkp.memLp_weakFDeriv (h : MemWkp μ Ω p k f) (hk : 1 ≤ k) :
    MemLp (weakFDeriv μ Ω f) p (μ.restrict Ω) :=
  (continuousMultilinearCurryFin1 ℝ E F : (E [×1]→L[ℝ] F) →L[ℝ] E →L[ℝ] F).comp_memLp'
    (h.memLp_weakIteratedFDeriv hk)

/-- For `f ∈ W^{k,p}(Ω)` and `j < k`, the weak differential of `D^j f` is in `L^q(Ω)` when
`D^{j+1} f` is. -/
theorem MemWkp.memLp_weakFDeriv_weakIteratedFDeriv {q : ℝ≥0∞} (h : MemWkp μ Ω p k f) (hj : j < k)
    (hD : MemLp (weakIteratedFDeriv μ Ω (j + 1) f) q (μ.restrict Ω)) :
    MemLp (weakFDeriv μ Ω (weakIteratedFDeriv μ Ω j f)) q (μ.restrict Ω) := by
  have hae := (h.hasWeakFDeriv_weakIteratedFDeriv hj).weakFDeriv_ae_eq
  have hm : AEStronglyMeasurable (fun x ↦ continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) ↦ E) F (weakIteratedFDeriv μ Ω (j + 1) f x)) (μ.restrict Ω) :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) ↦ E) F).continuous.comp_aestronglyMeasurable hD.aestronglyMeasurable
  refine hD.congr_norm (hm.congr hae.symm) ?_
  filter_upwards [hae] with x hx
  rw [hx]
  exact ((continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (j + 1) ↦ E) F).norm_map _).symm

/-- **Consistency**: for `f ∈ C¹(Ω)` and an additive Haar measure, the weak differential is the
classical one, a.e. on `Ω`. -/
theorem weakFDeriv_ae_eq_fderiv [μ.IsAddHaarMeasure] (hf : ContDiffOn ℝ 1 f Ω) :
    weakFDeriv μ Ω f =ᵐ[μ.restrict Ω] fderiv ℝ f :=
  (hasWeakFDeriv_of_contDiffOn hf).weakFDeriv_ae_eq

end WeakFDeriv

/-! ### Symmetry of the weak differentials and integration by parts -/

section Symmetry

/-- For a family of weak differentials, `x ↦ D (j + 1) x (v, m)` is the weak derivative along `v`
of `x ↦ D j x m`. -/
theorem HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply [OpensMeasurableSpace E]
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hj : j < k) (v : E) (m : Fin j → E) :
    HasWeakLineDeriv μ Ω (fun x ↦ D j x m) v (fun x ↦ D (j + 1) x (Fin.cons v m)) := by
  simpa using ((h.hasWeakFDeriv hj).hasWeakLineDeriv v).continuousLinearMap_comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F m)

omit [MeasurableSpace E] [CompleteSpace F] in
/-- The `j`-th derivative of `∂_v φ` is the `(j + 1)`-th derivative of `φ` with `v` as the last
direction. -/
private theorem iteratedFDeriv_lineDerivOp_apply (φ : 𝓓(Ω, ℝ)) (v : E) (t : Fin j → E) (x : E) :
    iteratedFDeriv ℝ j (∂_{v} φ : 𝓓(Ω, ℝ)) x t = iteratedFDeriv ℝ (j + 1) φ x (Fin.snoc t v) := by
  have e : ((∂_{v} φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ (φ : E → ℝ) :=
    funext fun y ↦ testFunction_lineDerivOp_apply φ v y
  rw [e, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
    (φ.contDiff.fderiv_right (m := ∞) le_rfl).contDiffAt (by exact_mod_cast le_top),
    iteratedFDeriv_succ_apply_right]
  simp

/-- **Integration by parts against test functions**, iterated: for a family `D` of weak
differentials of `f` up to order `k`, `j ≤ k`, a test function `φ` and directions `m`,
`∫_Ω D^j φ (m_{j-1}, …, m_0) • f = (-1)^j ∫_Ω φ • D j (m_0, …, m_{j-1})`. The directions are
reversed on the left since `D j` takes its outermost direction first; for `f ∈ W^{k,p}` the order
does not matter (`MemWkp.setIntegral_iteratedFDeriv_smul_eq`). -/
theorem HasWeakFTaylorSeriesUpTo.setIntegral_iteratedFDeriv_smul_eq [OpensMeasurableSpace E]
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) (hj : j ≤ k) (φ : 𝓓(Ω, ℝ)) (m : Fin j → E) :
    ∫ x in Ω, iteratedFDeriv ℝ j φ x (m ∘ Fin.rev) • f x ∂μ =
      (-1 : ℝ) ^ j • ∫ x in Ω, φ x • D j x m ∂μ := by
  induction j generalizing φ with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, pow_zero, one_smul, h.1,
      continuousMultilinearCurryFin0_symm_apply_apply]
  | succ j ih =>
    have hjk : j < k := Nat.lt_of_succ_le hj
    have hL : ∀ x, iteratedFDeriv ℝ (j + 1) φ x (m ∘ Fin.rev) =
        iteratedFDeriv ℝ j (∂_{m 0} φ : 𝓓(Ω, ℝ)) x (Fin.tail m ∘ Fin.rev) := fun x ↦ by
      rw [iteratedFDeriv_lineDerivOp_apply]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp
      · simp [Fin.tail, Fin.rev_castSucc]
    have hR := (h.hasWeakLineDeriv_apply hjk (m 0) (Fin.tail m)).setIntegral_fderiv_smul_eq φ
    rw [Fin.cons_self_tail] at hR
    simp only [hL, ih hjk.le (∂_{m 0} φ) (Fin.tail m), testFunction_lineDerivOp_apply, hR,
      pow_succ, mul_neg, mul_one, neg_smul, smul_neg]

variable [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [CompleteSpace F] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A multilinear map that is invariant under the adjacent transpositions of its arguments, on
tuples of basis vectors, is invariant under all permutations there. -/
private theorem apply_basis_comp_perm_of_swap {ι : Type*} (b : Module.Basis ι ℝ E)
    (A : E [×(j + 1)]→L[ℝ] F)
    (h : ∀ (i : Fin j) (s : Fin (j + 1) → ι),
      A (fun m ↦ b (s (Equiv.swap i.castSucc i.succ m))) = A (fun m ↦ b (s m)))
    (σ : Equiv.Perm (Fin (j + 1))) (s : Fin (j + 1) → ι) :
    A (fun m ↦ b (s (σ m))) = A (fun m ↦ b (s m)) := by
  let M : Submonoid (Equiv.Perm (Fin (j + 1))) :=
    { carrier := {σ | ∀ s : Fin (j + 1) → ι, A (fun m ↦ b (s (σ m))) = A (fun m ↦ b (s m))}
      one_mem' := fun s ↦ rfl
      mul_mem' := fun {σ τ} hσ hτ s ↦ by
        simp only [Set.mem_ofPred_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hσ hτ ⊢
        exact (hτ (fun m ↦ s (σ m))).trans (hσ s) }
  have hM : Submonoid.closure (Set.range fun i : Fin j ↦ Equiv.swap i.castSucc i.succ) ≤ M :=
    Submonoid.closure_le.2 (Set.range_subset_iff.2 h)
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hM
  exact hM (Submonoid.mem_top σ) s
/-- **Symmetry of weak differentials**: `D j x` is a symmetric multilinear map for a.e. `x ∈ Ω`
(`j ≤ k`), as the iterated differentials of a `C^k` function are. -/
theorem HasWeakFTaylorSeriesUpTo.ae_apply_comp_perm (h : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ (σ : Equiv.Perm (Fin j)) (v : Fin j → E), D j x (v ∘ σ) = D j x v := by
  let b := Module.finBasis ℝ E
  set ι := Fin (Module.finrank ℝ E)
  suffices H : ∀ j ≤ k, ∀ᵐ x ∂μ.restrict Ω, ∀ (σ : Equiv.Perm (Fin j)) (s : Fin j → ι),
      D j x (fun m ↦ b (s (σ m))) = D j x (fun m ↦ b (s m)) by
    filter_upwards [H j hj] with x hx σ v
    have := Module.Basis.ext_multilinear (f := (D j x).toMultilinearMap.domDomCongr σ)
      (g := (D j x).toMultilinearMap) (fun _ ↦ b) (hx σ)
    exact congrArg (fun g : ((Fin j → E) →ₘₗ[ℝ] F) ↦ g v) this
  intro j hj
  induction j with
  | zero =>
    refine Eventually.of_forall fun x σ s ↦ ?_
    rw [Subsingleton.elim σ 1]
    rfl
  | succ j ih =>
    have ih := ih (by omega)
    -- invariance under each adjacent transposition, for each tuple of basis vectors
    have key : ∀ (i : Fin j) (s : Fin (j + 1) → ι), ∀ᵐ x ∂μ.restrict Ω,
        D (j + 1) x (fun m ↦ b (s (Equiv.swap i.castSucc i.succ m))) =
          D (j + 1) x (fun m ↦ b (s m)) := by
      intro i s
      cases j with
      | zero => exact i.elim0
      | succ j =>
        induction i using Fin.cases with
        | zero =>
          -- the first two directions: weak derivatives commute
          set t : Fin j → ι := fun m ↦ s m.succ.succ
          have e1 : (fun m ↦ b (s m)) =
              Fin.cons (b (s 0)) (Fin.cons (b (s 1)) fun m ↦ b (t m)) := by
            funext m
            exact Fin.cases rfl (fun m ↦ Fin.cases rfl (fun m ↦ rfl) m) m
          have e2 : (fun m ↦ b (s (Equiv.swap (0 : Fin (j + 1)).castSucc
              (0 : Fin (j + 1)).succ m))) =
              Fin.cons (b (s 1)) (Fin.cons (b (s 0)) fun m ↦ b (t m)) := by
            funext m
            refine Fin.cases ?_ (fun m ↦ Fin.cases ?_ (fun m ↦ ?_) m) m
            · simp
            · simp
            · simp only [Fin.cons_succ]
              rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
          rw [e1, e2]
          exact (h.hasWeakLineDeriv_apply (by omega) _ _).ae_eq_swap
            (h.hasWeakLineDeriv_apply (by omega) _ _) (h.hasWeakLineDeriv_apply (by omega) _ _)
            (h.hasWeakLineDeriv_apply (by omega) _ _)
        | succ i =>
          -- later directions: symmetry of the lower-order differential
          set t : Fin (j + 1) → ι := fun m ↦ s m.succ
          have e1 : (fun m ↦ b (s m)) = Fin.cons (b (s 0)) fun m ↦ b (t m) := by
            funext m
            exact Fin.cases rfl (fun m ↦ rfl) m
          have e2 : (fun m ↦ b (s (Equiv.swap i.succ.castSucc i.succ.succ m))) =
              Fin.cons (b (s 0)) fun m ↦ b (t (Equiv.swap i.castSucc i.succ m)) := by
            funext m
            refine Fin.cases ?_ (fun m ↦ ?_) m
            · simp only [Fin.cons_zero]
              rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
            · simp only [Fin.cons_succ, t, ← Fin.succ_castSucc]
              rw [← (Fin.succ_injective _).swap_apply]
          rw [e1, e2]
          have h3 : (fun x ↦ D (j + 1) x fun m ↦ b (t (Equiv.swap i.castSucc i.succ m))) =ᵐ[
              μ.restrict Ω] fun x ↦ D (j + 1) x fun m ↦ b (t m) := by
            filter_upwards [ih] with x hx
            exact hx _ t
          exact ((h.hasWeakLineDeriv_apply (j := j + 1) (by omega) (b (s 0)) _).congr_ae h3
            EventuallyEq.rfl).ae_eq (h.hasWeakLineDeriv_apply (j := j + 1) (by omega) _ _)
    have key' : ∀ᵐ x ∂μ.restrict Ω, ∀ (i : Fin j) (s : Fin (j + 1) → ι),
        D (j + 1) x (fun m ↦ b (s (Equiv.swap i.castSucc i.succ m))) =
          D (j + 1) x (fun m ↦ b (s m)) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact key i
    filter_upwards [key'] with x hx σ s
    exact apply_basis_comp_perm_of_swap b (D (j + 1) x) hx σ s

/-- **Symmetry of weak differentials** of a Sobolev function, a.e. on `Ω`. -/
theorem MemWkp.ae_weakIteratedFDeriv_apply_comp_perm {p : ℝ≥0∞} (h : MemWkp μ Ω p k f)
    (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ (σ : Equiv.Perm (Fin j)) (v : Fin j → E),
      weakIteratedFDeriv μ Ω j f x (v ∘ σ) = weakIteratedFDeriv μ Ω j f x v :=
  h.hasWeakFTaylorSeriesUpTo.ae_apply_comp_perm hj

/-- **Integration by parts against test functions** for `f ∈ W^{k,p}(Ω)` (Evans' definition of
the weak derivatives): for `j ≤ k`, every test function `φ` and all directions `m`,
`∫_Ω D^j φ (m) • f = (-1)^j ∫_Ω φ • D^j f (m)`. -/
theorem MemWkp.setIntegral_iteratedFDeriv_smul_eq (h : MemWkp μ Ω p k f) (hj : j ≤ k)
    (φ : 𝓓(Ω, ℝ)) (m : Fin j → E) :
    ∫ x in Ω, iteratedFDeriv ℝ j φ x m • f x ∂μ =
      (-1 : ℝ) ^ j • ∫ x in Ω, φ x • weakIteratedFDeriv μ Ω j f x m ∂μ := by
  have H := h.hasWeakFTaylorSeriesUpTo.setIntegral_iteratedFDeriv_smul_eq hj φ (m ∘ Fin.rev)
  have e : (m ∘ Fin.rev) ∘ Fin.rev = m := funext fun i ↦ by simp
  rw [e] at H
  rw [H]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h.ae_weakIteratedFDeriv_apply_comp_perm hj] with x hx
  exact congrArg (φ x • ·) (hx Fin.revPerm m)

end Symmetry

/-! ### Smooth functions -/

section Smooth

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- **Consistency**: the classical iterated differentials of `f ∈ C^k(Ω)` form a family of weak
differentials up to order `k` on `Ω`. -/
theorem hasWeakFTaylorSeriesUpTo_iteratedFDeriv (hf : ContDiffOn ℝ k f Ω) :
    HasWeakFTaylorSeriesUpTo μ Ω k f (fun j ↦ iteratedFDeriv ℝ j f) := by
  refine ⟨fun x ↦ by dsimp only; rw [iteratedFDeriv_zero_eq_comp]; rfl, fun j hj ↦ ?_⟩
  have hC : ContDiffOn ℝ 1 (iteratedFDeriv ℝ j f) Ω := fun x hx ↦
    ((hf.contDiffAt (Ω.isOpen.mem_nhds hx)).iteratedFDeriv_right
      (by exact_mod_cast (by omega : 1 + j ≤ k))).contDiffWithinAt
  convert hasWeakFDeriv_of_contDiffOn (μ := μ) hC using 1
  funext x
  dsimp only
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Consistency**: the weak differentials of `f ∈ C^k(Ω)` up to order `k` are its classical
iterated differentials, a.e. on `Ω`. -/
theorem weakIteratedFDeriv_ae_eq_iteratedFDeriv (hf : ContDiffOn ℝ k f Ω) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j f =ᵐ[μ.restrict Ω] iteratedFDeriv ℝ j f :=
  (hasWeakFTaylorSeriesUpTo_iteratedFDeriv hf).weakIteratedFDeriv_ae_eq hj

/-- **Smooth Sobolev functions**: a function of class `C^k` on `Ω` whose iterated differentials up
to order `k` are in `Lᵖ(Ω)` is in `W^{k,p}(Ω)`. -/
theorem memWkp_of_contDiffOn (hf : ContDiffOn ℝ k f Ω)
    (hp : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j f) p (μ.restrict Ω)) : MemWkp μ Ω p k f :=
  memWkp_iff.2 ⟨_, hasWeakFTaylorSeriesUpTo_iteratedFDeriv hf, hp⟩

omit [μ.IsAddHaarMeasure] in
/-- A function continuous on a compact set `K` is in `Lᵖ(K)` for every `p`, for a measure finite
on compact sets. -/
theorem memLp_restrict_of_continuousOn [IsFiniteMeasureOnCompacts μ] {G : Type*}
    [NormedAddCommGroup G] {K : Set E} (hK : IsCompact K) {g : E → G} (hg : ContinuousOn g K) :
    MemLp g p (μ.restrict K) := by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aestronglyMeasurable hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

/-- **Smooth functions are locally Sobolev**: a `C^k` function on `Ω` lies in `W^{k,p}(Ω')` for
every `p` and every open `Ω'` contained in a compact subset `K` of `Ω`. -/
theorem memWkp_of_contDiffOn_of_isCompact {g : E → F} (hg : ContDiffOn ℝ k g Ω) {K : Set E}
    (hK : IsCompact K) (hΩ'K : (Ω' : Set E) ⊆ K) (hKΩ : K ⊆ Ω) : MemWkp μ Ω' p k g :=
  memWkp_of_contDiffOn (hg.mono (hΩ'K.trans hKΩ)) fun _ hj ↦
    (memLp_restrict_of_continuousOn hK ((ContinuousOn.continuousOn_iteratedFDeriv hg Ω.isOpen
      (by exact_mod_cast hj)).mono hKΩ)).mono_measure (Measure.restrict_mono hΩ'K le_rfl)

end Smooth

end PDEResLib

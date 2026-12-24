import PDEResLib.KineticTheory.Calculus.PhaseSpace.Partials
import PDEResLib.KineticTheory.Calculus.PhaseSpace.DerivBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted symbol calculus on phase space

Phase space `Vel dx × Vel dv`, phase-space functions `f : PhaseFun dx dv`. Estimates of the form

  `|∂^α_X ∂^β_V f(X, V)| ≤ C_{α,β} · m(X, V) · a(X, V)^{−|α|} · b(X, V)^{−|β|}`

("`f` is a symbol of order `m` at the scales `a` in `X` and `b` in `V`") are proved, throughout the
implosion formalization, by the *rescaling trick*: the function
`q = (Y, W) ↦ f(X₀ + a Y, V₀ + b W)` (with `a = a(X₀, V₀)`, `b = b(X₀, V₀)` frozen) has
derivatives at `0` bounded by `K · m(X₀, V₀)` (a `BDn.BD` statement), and
`PhaseSpace.abs_scaled_pdXV_le` turns this into the coordinate bound. This file packages the
trick once and for all, uniformly over an index family (e.g. siblings `B'` and times `s ≥ 0`).

## Definitions

* `rs f X V a b = fun q => f (X + a • q.1) (V + b • q.2)` — the rescaled function
  (`= jt (resc X V a b f)`, `rs_eq`).
* `IsSymbol P a b m f` (`f a b m : ι → PhaseFun dx dv`, `P : ι → Prop`): every `f j` (`P j`) is
  jointly smooth, and for every `n` there is one `K ≥ 0` with
  `BDn.BD n (K * m j X V) (rs (f j) X V (a j X V) (b j X V))` for all `j` with `P j` and all
  `(X, V)`. **Read: `f` is a symbol of order `m` at scales `(a, b)`, uniformly on `P`.**
* `IsDSymbol P a b m f`: the same for `rs f − f(X, V)`, i.e. only the derivatives of order `≥ 1`
  are controlled ("log-symbols", e.g. `|V̊|²` at the Gaussian scales, whose exponential is a
  symbol: `IsDSymbol.exp`).
* `ScaleWeights P a b m`: positivity and slow variation of the weights on unit boxes; only used for
  the box characterization `isSymbol_iff_box`.

## Main results

* **Bridge to coordinate derivatives**: `IsSymbol.pdXV_le`:
  `|a^{|α|} b^{|β|} ∂^α_X ∂^β_V f| ≤ C · m`; `IsSymbol.value_le`: `|f| ≤ K m`.
* **Algebra**: `add`, `neg`, `sub`, `const_mul`, `mul` (orders multiply), `pow`, `sum`,
  `isSymbol_const`, `isSymbol_zero`, `mono` (`m ≤ C m'`), `congr`, `congr_order`.
* **Building blocks**: `isSymbol_of_X` (functions of `X` alone, from `iteratedFDeriv` bounds — the
  form of `SpAux.SymbFam`, `coef_bounds_r`, …), `isSymbol_coordX`, `isSymbol_coordV` (`Xᵢ`, `Vᵢ`).
* **Derivatives**: `IsSymbol.pdX`, `IsSymbol.pdV` (`∂_{Xᵢ} f` has order `m / a`, `∂_{Vᵢ} f` has
  order `m / b`).
* **Composition (Faà di Bruno)**: `IsSymbol.rpow` (positive, self-order symbols: `f^p` has order
  `f^p`), hence `IsSymbol.inv`, `IsSymbol.sqrt`; `IsDSymbol.exp` (`e^f` has order `e^f` when `f` is
  a log-symbol of order `1`).
* **Change of scales**: `IsSymbol.scale_mono` (smaller scales, `a' ≤ C a`, `b' ≤ C b`);
  `IsDSymbol.scale_gain` (scales `a' ≤ ε a`, `b' ≤ ε b`, `ε ≤ 1`: the derivative part gains `ε`).
* **Log-symbols**: `IsSymbol.toD`, `IsDSymbol.add`, `const_mul`, `sum`, `mul` (product rule).
* **Rescaling characterization** (`isSymbol_iff_box`): under `ScaleWeights`, `f` is a symbol iff
  the rescalings `rs f X V a b` have derivatives of each order bounded by `K m(X, V)` on the whole
  unit box `‖q‖ ≤ 1`, uniformly in `(X, V)` (`IsSymbol.box`).

## How to use

1. Fix the index set `ι` and predicate `P` of the uniform estimate (e.g. `Background × ℝ` with
   `SpAux.Adm B`), and scales `a b` (functions of `(j, X, V)`).
2. Prove the building blocks once (`isSymbol_of_X` from known `iteratedFDeriv` bounds,
   `isSymbol_coordV`, …), then assemble a symbol by `mul`/`add`/`rpow`/`exp`/`scale_mono`, and
   finish with `mono` to reach the desired order `m`.
3. Read off `|a^{|α|} b^{|β|} ∂^α∂^β f| ≤ C m` with `pdXV_le` (or a weighted-derivative bridge
   built on it, e.g. `Implosion.SymCalc.ImpSym.Dab_le`).

Orders and scales are functions `ι → PhaseFun dx dv`; write constant orders as
`fun _ _ _ => 1`. All the closure lemmas take nonnegativity of the orders as explicit hypotheses
when they need it. The `d = 3` implosion instance (BCGJVY, arXiv 2602.05981, App. C) is
`KineticTheory/Implosion/Calculus/SymbolCalculus.lean`.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace KineticTheory

namespace BDn

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {C : ℝ}

/-- Precomposition with a linear map of norm `≤ c`, `1 ≤ c`. -/
theorem BD.comp_clm_le {f : E → F} (hf : BD n C f) (L : G →L[ℝ] E) {c : ℝ} (hc : 1 ≤ c)
    (hL : ‖L‖ ≤ c) : BD n (c ^ n * C) (fun x => f (L x)) := by
  refine ⟨hf.1.comp L.contDiff, fun i hi => ?_⟩
  rw [show (fun x => f (L x)) = f ∘ L from rfl,
    L.iteratedFDeriv_comp_right hf.1 0 (natCast_le_top i), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _k : Fin i, ‖L‖ ≤ c ^ i := by
    calc ∏ _k : Fin i, ‖L‖ ≤ ∏ _k : Fin i, c :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hL
      _ = c ^ i := by simp
  calc ‖iteratedFDeriv ℝ i f 0‖ * ∏ _k : Fin i, ‖L‖ ≤ C * c ^ i :=
        mul_le_mul (hf.2 i hi) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hf.nonneg
    _ ≤ c ^ n * C := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hi) hf.nonneg

/-- Precomposing a function vanishing at `0` with a linear map of norm `≤ ε ≤ 1` gains `ε`. -/
theorem BD.comp_clm_small {f : E → F} (hf : BD n C f) (h0 : f 0 = 0) (L : G →L[ℝ] E) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ‖L‖ ≤ ε) : BD n (ε * C) (fun x => f (L x)) := by
  refine ⟨hf.1.comp L.contDiff, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero, map_zero, h0, norm_zero]
    exact mul_nonneg hε hf.nonneg
  rw [show (fun x => f (L x)) = f ∘ L from rfl,
    L.iteratedFDeriv_comp_right hf.1 0 (natCast_le_top i), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _k : Fin i, ‖L‖ ≤ ε := by
    calc ∏ _k : Fin i, ‖L‖ ≤ ∏ _k : Fin i, ε :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hL
      _ = ε ^ i := by simp
      _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε1 hi0
      _ = ε := pow_one ε
  calc ‖iteratedFDeriv ℝ i f 0‖ * ∏ _k : Fin i, ‖L‖ ≤ C * ε :=
        mul_le_mul (hf.2 i hi) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hf.nonneg
    _ = ε * C := mul_comm _ _

/-- A directional derivative `x ↦ Df(x) u`, `‖u‖ ≤ 1`, loses one order. -/
theorem BD.fderiv_apply {f : E → F} (hf : BD (n + 1) C f) (u : E) (hu : ‖u‖ ≤ 1) :
    BD n C (fun x => fderiv ℝ f x u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (m := ∞) le_rfl
  have hB : BD n C (fderiv ℝ f) :=
    ⟨hd, fun i hi => by rw [norm_iteratedFDeriv_fderiv]; exact hf.2 (i + 1) (by omega)⟩
  have hA : ‖ContinuousLinearMap.apply ℝ F u‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [ContinuousLinearMap.apply_apply, one_mul]
      exact (L.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  exact (hB.clm_comp (ContinuousLinearMap.apply ℝ F u)).mono
    (mul_le_of_le_one_left hB.nonneg hA)

end BDn

namespace PhaseSpace

variable {dx dv : ℕ} {ι : Type*}

/-! ### The rescaled function -/

/-- The rescaled function `q ↦ f(X + a q₁, V + b q₂)` on phase space. -/
def rs (f : PhaseFun dx dv) (X : Vel dx) (V : Vel dv) (a b : ℝ) : Vel dx × Vel dv → ℝ :=
  fun q => f (X + a • q.1) (V + b • q.2)

/-- `rs f X V a b` equals `jt (resc X V a b f)`. -/
theorem rs_eq (f : PhaseFun dx dv) (X : Vel dx) (V : Vel dv) (a b : ℝ) :
    rs f X V a b = jt (resc X V a b f) := rfl

/-- `rs f X V a b 0` equals `f X V`. -/
@[simp] theorem rs_zero (f : PhaseFun dx dv) (X : Vel dx) (V : Vel dv) (a b : ℝ) :
    rs f X V a b 0 = f X V := by simp [rs]

/-- `Lr a b q` equals `(a • q.1, b • q.2)`. -/
theorem Lr_apply (a b : ℝ) (q : Vel dx × Vel dv) : Lr a b q = (a • q.1, b • q.2) := rfl

/-- Assume `0 ≤ c`, `|s| ≤ c`, and `|t| ≤ c`. Then the norm of `(Lr s t : Vel dx × Vel dv →L[ℝ]
Vel dx × Vel dv)` is bounded above by `c`. -/
theorem norm_Lr_le {s t c : ℝ} (hc : 0 ≤ c) (hs : |s| ≤ c) (ht : |t| ≤ c) :
    ‖(Lr s t : Vel dx × Vel dv →L[ℝ] Vel dx × Vel dv)‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun q => ?_
  rw [Lr_apply, Prod.norm_def, Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_max_of_nonneg _ _ hc]
  exact max_le_max (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Rescaling at the scales `(a', b')` is rescaling at `(a, b)` composed with `Lr (a'/a) (b'/b)`. -/
theorem rs_comp_Lr (f : PhaseFun dx dv) (X : Vel dx) (V : Vel dv) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (a' b' : ℝ) :
    rs f X V a' b' = fun q => rs f X V a b (Lr (a' / a) (b' / b) q) := by
  funext q
  simp only [rs, Lr_apply, smul_smul, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]

/-- Rescaling, moved to the point `q` of the box. -/
theorem rs_add (f : PhaseFun dx dv) (X : Vel dx) (V : Vel dv) {a b a' b' : ℝ} (ha : a' ≠ 0)
    (hb : b' ≠ 0) (q : Vel dx × Vel dv) :
    (fun r => rs f X V a b (q + r)) =
      fun r => rs f (X + a • q.1) (V + b • q.2) a' b' (Lr (a / a') (b / b') r) := by
  funext r
  simp only [rs, Lr_apply, Prod.fst_add, Prod.snd_add, smul_add, smul_smul,
    mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb, add_assoc]

/-! ### Symbols -/

/-- **`f` is a symbol of order `m` at scales `(a, b)`, uniformly on `P`**: smooth, and the
rescalings `rs (f j) X V (a j X V) (b j X V)` have derivatives of order `≤ n` at `0` bounded by
`K_n · m j X V`. -/
structure IsSymbol (P : ι → Prop) (a b m f : ι → PhaseFun dx dv) : Prop where
  /-- For every `j`, if `P j`, then `f j` is jointly smooth. -/
  smooth : ∀ j, P j → Sm (f j)
  /-- At each derivative order, the rescaled fields satisfy the `BDn.BD` bound with a common
  constant times the amplitude `m j X V` for all indices satisfying `P`. -/
  bd : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j, P j → ∀ X V,
    BDn.BD n (K * m j X V) (rs (f j) X V (a j X V) (b j X V))

/-- **Log-symbols**: only the derivatives of order `≥ 1` are controlled (by `K m`). -/
structure IsDSymbol (P : ι → Prop) (a b m f : ι → PhaseFun dx dv) : Prop where
  /-- For every `j`, if `P j`, then `f j` is jointly smooth. -/
  smooth : ∀ j, P j → Sm (f j)
  /-- At each derivative order, the rescaled increment from `f j X V` satisfies the `BDn.BD` bound
  with a common constant times `m j X V` for all indices satisfying `P`. -/
  bd : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j, P j → ∀ X V,
    BDn.BD n (K * m j X V) (fun q => rs (f j) X V (a j X V) (b j X V) q - f j X V)

variable {P : ι → Prop} {a b m m' f g : ι → PhaseFun dx dv}

namespace IsSymbol

/-- **The bridge to coordinate derivatives**: `|a^{|α|} b^{|β|} ∂^α_X ∂^β_V f| ≤ C m`. -/
theorem pdXV_le (h : IsSymbol P a b m f) (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j, P j → ∀ X V,
      |a j X V ^ mabs α * b j X V ^ mabs β * pdXV α β (f j) X V| ≤ C * m j X V := by
  obtain ⟨K, hK, hb⟩ := h.bd (mabs α + mabs β)
  exact ⟨K, hK, fun j hj X V => (abs_scaled_pdXV_le (h.smooth j hj) α β X V _ _).trans
    ((hb j hj X V).2 _ le_rfl)⟩

/-- `|f| ≤ K m`. -/
theorem value_le (h : IsSymbol P a b m f) :
    ∃ C, 0 ≤ C ∧ ∀ j, P j → ∀ X V, |f j X V| ≤ C * m j X V := by
  obtain ⟨K, hK, hb⟩ := h.bd 0
  refine ⟨K, hK, fun j hj X V => ?_⟩
  have := (hb j hj X V).2 0 le_rfl
  rwa [norm_iteratedFDeriv_zero, rs_zero, Real.norm_eq_abs] at this

/-- Assume `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P` and `∀ j, P j → ∀
X V, f j X V = f' j X V`. Then `f'` is a symbol of order `m` at scales `a` and `b`, uniformly on
`P`. -/
theorem congr (h : IsSymbol P a b m f) {f' : ι → PhaseFun dx dv}
    (e : ∀ j, P j → ∀ X V, f j X V = f' j X V) : IsSymbol P a b m f' := by
  have e' : ∀ j, P j → f j = f' j := fun j hj => funext fun X => funext fun V => e j hj X V
  refine ⟨fun j hj => e' j hj ▸ h.smooth j hj, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  exact ⟨K, hK, fun j hj X V => e' j hj ▸ hb j hj X V⟩

/-- Assume `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P` and `∀ j, P j → ∀
X V, m j X V = m' j X V`. Then `f` is a symbol of order `m'` at scales `a` and `b`, uniformly on
`P`. -/
theorem congr_order (h : IsSymbol P a b m f) (e : ∀ j, P j → ∀ X V, m j X V = m' j X V) :
    IsSymbol P a b m' f := by
  refine ⟨h.smooth, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  exact ⟨K, hK, fun j hj X V => by rw [← e j hj X V]; exact hb j hj X V⟩

/-- Raising the order: `m ≤ C m'`. -/
theorem mono (h : IsSymbol P a b m f) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ j, P j → ∀ X V, m j X V ≤ C * m' j X V) : IsSymbol P a b m' f := by
  refine ⟨h.smooth, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  refine ⟨K * C, mul_nonneg hK hC, fun j hj X V => (hb j hj X V).mono ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hm j hj X V) hK

/-- A symbol from **normalized** rescaled bounds `BD n K (m⁻¹ · rs f)` (`m > 0`). -/
theorem of_normalized (hs : ∀ j, P j → Sm (f j)) (hm : ∀ j, P j → ∀ X V, 0 < m j X V)
    (hbd : ∀ n : ℕ, ∃ K : ℝ, ∀ j, P j → ∀ X V, BDn.BD n K
      (fun q : Vel dx × Vel dv => (m j X V)⁻¹ * f j (X + a j X V • q.1) (V + b j X V • q.2))) :
    IsSymbol P a b m f := by
  refine ⟨hs, fun n => ?_⟩
  obtain ⟨K, hK⟩ := hbd n
  refine ⟨|K|, abs_nonneg K, fun j hj X V => ?_⟩
  have h := ((hK j hj X V).mono (le_abs_self K)).const_smul (m j X V)
  rw [abs_of_pos (hm j hj X V)] at h
  refine (h.congr (funext fun q => ?_)).mono (le_of_eq (mul_comm _ _))
  simp only [smul_eq_mul, rs]
  field_simp [(hm j hj X V).ne']

/-- The normalized rescaled bounds of a symbol (converse of `of_normalized`). -/
theorem normalized (h : IsSymbol P a b m f) (hm : ∀ j, P j → ∀ X V, 0 < m j X V) (n : ℕ) :
    ∃ K : ℝ, ∀ j, P j → ∀ X V, BDn.BD n K
      (fun q : Vel dx × Vel dv => (m j X V)⁻¹ * f j (X + a j X V • q.1) (V + b j X V • q.2)) := by
  obtain ⟨K, -, hb⟩ := h.bd n
  refine ⟨K, fun j hj X V => ?_⟩
  have := (hb j hj X V).const_smul (m j X V)⁻¹
  rwa [abs_of_pos (inv_pos.2 (hm j hj X V)), mul_comm K, inv_mul_cancel_left₀
    (hm j hj X V).ne'] at this

/-- Assume `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P` and `g` is a
symbol of order `m` at scales `a` and `b`, uniformly on `P`. Then `fun j X V => f j X V + g j X V`
is a symbol of order `m` at scales `a` and `b`, uniformly on `P`. -/
theorem add (hf : IsSymbol P a b m f) (hg : IsSymbol P a b m g) :
    IsSymbol P a b m (fun j X V => f j X V + g j X V) := by
  refine ⟨fun j hj => (hf.smooth j hj).add (hg.smooth j hj), fun n => ?_⟩
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bd n
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bd n
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun j hj X V => ?_⟩
  rw [add_mul]; exact (h₁ j hj X V).add (h₂ j hj X V)

/-- If `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P`, then `fun j X V => c
* f j X V` is a symbol of order `m` at scales `a` and `b`, uniformly on `P`. -/
theorem const_mul (h : IsSymbol P a b m f) (c : ℝ) :
    IsSymbol P a b m (fun j X V => c * f j X V) := by
  refine ⟨fun j hj => (h.smooth j hj).const_smul c, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, fun j hj X V => ?_⟩
  rw [mul_assoc]; exact (hb j hj X V).const_smul c

/-- If `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P`, then `fun j X V => -f
j X V` is a symbol of order `m` at scales `a` and `b`, uniformly on `P`. -/
theorem neg (h : IsSymbol P a b m f) : IsSymbol P a b m (fun j X V => -f j X V) :=
  (h.const_mul (-1)).congr fun _ _ _ _ => by ring

/-- Assume `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P` and `g` is a
symbol of order `m` at scales `a` and `b`, uniformly on `P`. Then `fun j X V => f j X V - g j X V`
is a symbol of order `m` at scales `a` and `b`, uniformly on `P`. -/
theorem sub (hf : IsSymbol P a b m f) (hg : IsSymbol P a b m g) :
    IsSymbol P a b m (fun j X V => f j X V - g j X V) :=
  (hf.add hg.neg).congr fun _ _ _ _ => by ring

/-- **Products**: orders multiply. -/
theorem mul {m₁ m₂ : ι → PhaseFun dx dv} (hf : IsSymbol P a b m₁ f) (hg : IsSymbol P a b m₂ g) :
    IsSymbol P a b (fun j X V => m₁ j X V * m₂ j X V) (fun j X V => f j X V * g j X V) := by
  refine ⟨fun j hj => (hf.smooth j hj).mul (hg.smooth j hj), fun n => ?_⟩
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bd n
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bd n
  refine ⟨2 ^ n * K₁ * K₂, by positivity, fun j hj X V => ?_⟩
  have := (h₁ j hj X V).mul (h₂ j hj X V)
  exact this.mono (le_of_eq (by ring))

/-- Assume `f` is a symbol of order `m` at scales `a` and `b`, uniformly on `P` and `fun _ _ _ =>
1` is a symbol of order `fun _ _ _ => 1` at scales `a` and `b`, uniformly on `P`. Then `fun j X V
=> f j X V ^ k` is a symbol of order `fun j X V => m j X V ^ k` at scales `a` and `b`, uniformly
on `P`. -/
theorem pow (h : IsSymbol P a b m f) (k : ℕ) (h1 : IsSymbol P a b (fun _ _ _ => 1)
    (fun _ _ _ => 1)) :
    IsSymbol P a b (fun j X V => m j X V ^ k) (fun j X V => f j X V ^ k) := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    exact ((ih.mul h).congr_order fun _ _ _ _ => (pow_succ _ _).symm).congr
      fun _ _ _ _ => (pow_succ _ _).symm

end IsSymbol

/-- Constants are symbols of order `1`. -/
theorem isSymbol_const (c : ℝ) : IsSymbol P a b (fun _ _ _ => 1) (fun _ _ _ => c) := by
  refine ⟨fun _ _ => contDiff_const, fun n => ⟨|c|, abs_nonneg c, fun j _ X V => ?_⟩⟩
  rw [mul_one, ← Real.norm_eq_abs]; exact BDn.BD.const c

/-- `0` is a symbol of every order. -/
theorem isSymbol_zero : IsSymbol P a b m (fun _ _ _ => 0) := by
  refine ⟨fun _ _ => contDiff_const, fun n => ⟨0, le_rfl, fun j _ X V => ?_⟩⟩
  have h0 := BDn.BD.const (n := n) (E := Vel dx × Vel dv) (0 : ℝ)
  rw [norm_zero] at h0
  rw [zero_mul]; exact h0

/-- `x^k` needs `1` to be a symbol of order `1`; this is `isSymbol_const 1`. -/
theorem IsSymbol.pow' (h : IsSymbol P a b m f) (k : ℕ) :
    IsSymbol P a b (fun j X V => m j X V ^ k) (fun j X V => f j X V ^ k) :=
  h.pow k (isSymbol_const 1)

/-- If `∀ k ∈ s, IsSymbol P a b m (F k)`, then `(fun j X V => ∑ k ∈ s, F k j X V)` is a symbol of
order `m` at scales `a` and `b`, uniformly on `P`. -/
theorem IsSymbol.sum {κ : Type*} (s : Finset κ) {F : κ → ι → PhaseFun dx dv}
    (h : ∀ k ∈ s, IsSymbol P a b m (F k)) :
    IsSymbol P a b m (fun j X V => ∑ k ∈ s, F k j X V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isSymbol_zero (P := P) (a := a) (b := b) (m := m))
  | insert k s hk ih =>
    have := (h k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
    exact this.congr fun _ _ _ _ => by rw [Finset.sum_insert hk]

/-! ### Building blocks -/

/-- **Functions of `X` alone**, from `iteratedFDeriv` bounds `‖Dᵏw(X)‖ aᵏ ≤ C_k m`. -/
theorem isSymbol_of_X {w : ι → Vel dx → ℝ} (hw : ∀ j, P j → ContDiff ℝ ∞ (w j))
    (ha : ∀ j, P j → ∀ X V, 0 ≤ a j X V) (hm : ∀ j, P j → ∀ X V, 0 ≤ m j X V)
    (hb : ∀ k : ℕ, ∃ C, ∀ j, P j → ∀ X V,
      ‖iteratedFDeriv ℝ k (w j) X‖ * a j X V ^ k ≤ C * m j X V) :
    IsSymbol P a b m (fun j X _ => w j X) := by
  refine ⟨fun j hj => (hw j hj).comp contDiff_fst, fun n => ?_⟩
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), |C i|, by positivity, fun j hj X V => ?_⟩
  have h1 : BDn.BD n ((∑ i ∈ Finset.range (n + 1), |C i|) * m j X V)
      (fun Y => w j (X + a j X V • Y)) :=
    BDn.BD.of_point (hw j hj) X (ha j hj X V) fun i hi => (hC i j hj X V).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
        (hm j hj X V))
  have hL : ‖ContinuousLinearMap.fst ℝ (Vel dx) (Vel dv)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      rw [one_mul]; exact norm_fst_le q
  exact h1.comp_clm _ hL

/-- `‖q ↦ q.2 i‖ ≤ 1`. -/
theorem norm_coordV_le (i : Fin dv) :
    ‖(EuclideanSpace.proj i : Vel dv →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel dx) (Vel dv))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]
    exact (PiLp.norm_apply_le q.2 i).trans (norm_snd_le q)

/-- `‖q ↦ q.1 i‖ ≤ 1`. -/
theorem norm_coordX_le (i : Fin dx) :
    ‖(EuclideanSpace.proj i : Vel dx →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Vel dx) (Vel dv))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]
    exact (PiLp.norm_apply_le q.1 i).trans (norm_fst_le q)

/-- **The coordinate `Vᵢ`** is a symbol of order `m` when `|Vᵢ| ≤ C m` and `b ≤ C m`. -/
theorem isSymbol_coordV (i : Fin dv) (hb : ∀ j, P j → ∀ X V, 0 ≤ b j X V) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ j, P j → ∀ X V, |V i| ≤ C * m j X V) (hbm : ∀ j, P j → ∀ X V, b j X V ≤ C * m j X V) :
    IsSymbol P a b m (fun _ _ V => V i) := by
  refine ⟨fun _ _ => (contDiff_apply ℝ (fun _ => ℝ) i).comp ((PiLp.contDiff_ofLp).comp contDiff_snd),
    fun n => ⟨2 * C, by positivity, fun j hj X V => ?_⟩⟩
  have h1 := (BDn.BD.clm (n := n) _ (norm_coordV_le (dx := dx) i)).const_smul (b j X V)
  have h2 := (BDn.BD.const (n := n) (E := Vel dx × Vel dv) (V i)).add h1
  refine (h2.congr (funext fun q => ?_)).mono ?_
  · simp [rs, smul_eq_mul]
  · rw [Real.norm_eq_abs, abs_of_nonneg (hb j hj X V), mul_one]
    have := hV j hj X V
    have := hbm j hj X V
    linarith

/-- **The coordinate `Xᵢ`** is a symbol of order `m` when `|Xᵢ| ≤ C m` and `a ≤ C m`. -/
theorem isSymbol_coordX (i : Fin dx) (ha : ∀ j, P j → ∀ X V, 0 ≤ a j X V) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ j, P j → ∀ X V, |X i| ≤ C * m j X V) (ham : ∀ j, P j → ∀ X V, a j X V ≤ C * m j X V) :
    IsSymbol P a b m (fun _ X _ => X i) := by
  refine ⟨fun _ _ => (contDiff_apply ℝ (fun _ => ℝ) i).comp ((PiLp.contDiff_ofLp).comp contDiff_fst),
    fun n => ⟨2 * C, by positivity, fun j hj X V => ?_⟩⟩
  have h1 := (BDn.BD.clm (n := n) _ (norm_coordX_le (dv := dv) i)).const_smul (a j X V)
  have h2 := (BDn.BD.const (n := n) (E := Vel dx × Vel dv) (X i)).add h1
  refine (h2.congr (funext fun q => ?_)).mono ?_
  · simp [rs, smul_eq_mul]
  · rw [Real.norm_eq_abs, abs_of_nonneg (ha j hj X V), mul_one]
    have := hX j hj X V
    have := ham j hj X V
    linarith

/-! ### Derivatives -/

/-- `rs (dd u f) = c⁻¹ • D(rs f)(·) u` when the scaling acts on `u` by `c`. -/
theorem rs_dd {f : PhaseFun dx dv} (hf : Sm f) (X : Vel dx) (V : Vel dv) (a b : ℝ)
    (u : Vel dx × Vel dv) {c : ℝ} (hc : c ≠ 0) (hu : Lr a b u = c • u) :
    rs (dd u f) X V a b = fun q => c⁻¹ * fderiv ℝ (rs f X V a b) q u := by
  have h := dd_resc hf X V a b u
  rw [hu, dd_smul_dir] at h
  funext q
  have h2 := congrFun (congrFun h q.1) q.2
  simp only [resc, Pi.smul_apply, smul_eq_mul] at h2
  rw [rs, eq_inv_mul_iff_mul_eq₀ hc, ← h2]
  rfl

/-- The norm of `(eX i : Vel dx × Vel dv)` is bounded above by `1`. -/
theorem norm_eX_le (i : Fin dx) : ‖(eX i : Vel dx × Vel dv)‖ ≤ 1 := by
  simp [eX, Prod.norm_def]

/-- The norm of `(eV i : Vel dx × Vel dv)` is bounded above by `1`. -/
theorem norm_eV_le (i : Fin dv) : ‖(eV i : Vel dx × Vel dv)‖ ≤ 1 := by
  simp [eV, Prod.norm_def]

/-- **`∂_{Xᵢ}` lowers the order by `a`**: `∂_{Xᵢ} f` is a symbol of order `m / a`. -/
theorem IsSymbol.pdX (h : IsSymbol P a b m f) (i : Fin dx)
    (ha : ∀ j, P j → ∀ X V, 0 < a j X V) :
    IsSymbol P a b (fun j X V => m j X V / a j X V) (fun j => pdX i (f j)) := by
  refine ⟨fun j hj => (pdX_eq (h.smooth j hj) i) ▸ (h.smooth j hj).deriv _, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd (n + 1)
  refine ⟨K, hK, fun j hj X V => ?_⟩
  have hA := ha j hj X V
  rw [pdX_eq (h.smooth j hj) i, rs_dd (h.smooth j hj) X V _ _ _ hA.ne' (by simp [Lr_apply, eX])]
  have := ((hb j hj X V).fderiv_apply (eX i) (norm_eX_le i)).const_smul (a j X V)⁻¹
  refine this.mono (le_of_eq ?_)
  rw [abs_of_pos (inv_pos.2 hA)]; ring

/-- **`∂_{Vᵢ}` lowers the order by `b`**: `∂_{Vᵢ} f` is a symbol of order `m / b`. -/
theorem IsSymbol.pdV (h : IsSymbol P a b m f) (i : Fin dv)
    (hb' : ∀ j, P j → ∀ X V, 0 < b j X V) :
    IsSymbol P a b (fun j X V => m j X V / b j X V) (fun j => pdV i (f j)) := by
  refine ⟨fun j hj => (pdV_eq (h.smooth j hj) i) ▸ (h.smooth j hj).deriv _, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd (n + 1)
  refine ⟨K, hK, fun j hj X V => ?_⟩
  have hB := hb' j hj X V
  rw [pdV_eq (h.smooth j hj) i, rs_dd (h.smooth j hj) X V _ _ _ hB.ne' (by simp [Lr_apply, eV])]
  have := ((hb j hj X V).fderiv_apply (eV i) (norm_eV_le i)).const_smul (b j X V)⁻¹
  refine this.mono (le_of_eq ?_)
  rw [abs_of_pos (inv_pos.2 hB)]; ring

/-! ### Change of scales -/

/-- **Smaller scales**: a symbol at scales `(a, b)` is a symbol at `(a', b')` if
`0 ≤ a' ≤ C a`, `0 ≤ b' ≤ C b` (`1 ≤ C`). -/
theorem IsSymbol.scale_mono (h : IsSymbol P a b m f) {a' b' : ι → PhaseFun dx dv} {C : ℝ}
    (hC : 1 ≤ C) (ha : ∀ j, P j → ∀ X V, 0 < a j X V) (hb : ∀ j, P j → ∀ X V, 0 < b j X V)
    (ha' : ∀ j, P j → ∀ X V, 0 ≤ a' j X V ∧ a' j X V ≤ C * a j X V)
    (hb' : ∀ j, P j → ∀ X V, 0 ≤ b' j X V ∧ b' j X V ≤ C * b j X V) :
    IsSymbol P a' b' m f := by
  refine ⟨h.smooth, fun n => ?_⟩
  obtain ⟨K, hK, hbd⟩ := h.bd n
  refine ⟨C ^ n * K, by positivity, fun j hj X V => ?_⟩
  have hA := ha j hj X V
  have hB := hb j hj X V
  rw [rs_comp_Lr _ X V hA.ne' hB.ne', mul_assoc]
  refine (hbd j hj X V).comp_clm_le _ hC (norm_Lr_le (by linarith) ?_ ?_)
  · rw [abs_of_nonneg (div_nonneg (ha' j hj X V).1 hA.le), div_le_iff₀ hA]
    exact (ha' j hj X V).2
  · rw [abs_of_nonneg (div_nonneg (hb' j hj X V).1 hB.le), div_le_iff₀ hB]
    exact (hb' j hj X V).2

/-! ### Composition -/

/-- `(fun y : ℝ => y ^ p)` is smooth on `Set.Ioi 0`. -/
theorem contDiffOn_rpow_Ioi (p : ℝ) : ContDiffOn ℝ ∞ (fun y : ℝ => y ^ p) (Set.Ioi 0) :=
  fun _ hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt

/-- **Powers of positive self-order symbols**: if `f > 0` is a symbol of order `f`, then `f^p` is
a symbol of order `f^p` (Faà di Bruno, `BDn.BD.comp`). -/
theorem IsSymbol.rpow (h : IsSymbol P a b f f) (hpos : ∀ j, P j → ∀ X V, 0 < f j X V) (p : ℝ) :
    IsSymbol P a b (fun j X V => f j X V ^ p) (fun j X V => f j X V ^ p) := by
  refine ⟨fun j hj => (h.smooth j hj).rpow_const_of_ne fun x => (hpos j hj x.1 x.2).ne',
    fun n => ?_⟩
  obtain ⟨K, hK, hbd⟩ := h.bd n
  set K' := n.factorial * BDn.outerC (fun y : ℝ => y ^ p) (Set.Ioi 0) 1 n * max 1 K ^ n
  have hK' : 0 ≤ K' := by
    have : 0 ≤ BDn.outerC (fun y : ℝ => y ^ p) (Set.Ioi 0) 1 n :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  refine ⟨K', hK', fun j hj X V => ?_⟩
  have hf := hpos j hj X V
  have hR : BDn.BD n K (fun q => (f j X V)⁻¹ • rs (f j) X V (a j X V) (b j X V) q) :=
    ((hbd j hj X V).const_smul _).mono (le_of_eq (by
      rw [abs_of_pos (inv_pos.2 hf)]; field_simp))
  have h0 : (fun q => (f j X V)⁻¹ • rs (f j) X V (a j X V) (b j X V) q) 0 = 1 := by
    simp [inv_mul_cancel₀ hf.ne']
  have hc := (hR.comp _ isOpen_Ioi (contDiffOn_rpow_Ioi p) (fun q => Set.mem_Ioi.2
    (mul_pos (inv_pos.2 hf) (hpos j hj _ _))) h0).const_smul (f j X V ^ p)
  rw [abs_of_pos (Real.rpow_pos_of_pos hf p), mul_comm] at hc
  refine hc.congr (funext fun q => ?_)
  have hq := hpos j hj (X + a j X V • q.1) (V + b j X V • q.2)
  simp only [rs, smul_eq_mul]
  rw [Real.mul_rpow (inv_pos.2 hf).le hq.le, Real.inv_rpow hf.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hf p).ne', one_mul]

/-- Assume `f` is a symbol of order `f` at scales `a` and `b`, uniformly on `P` and `∀ j, P j → ∀
X V, 0 < f j X V`. Then `fun j X V => (f j X V)⁻¹` is a symbol of order `fun j X V => (f j X V)⁻¹`
at scales `a` and `b`, uniformly on `P`. -/
theorem IsSymbol.inv (h : IsSymbol P a b f f) (hpos : ∀ j, P j → ∀ X V, 0 < f j X V) :
    IsSymbol P a b (fun j X V => (f j X V)⁻¹) (fun j X V => (f j X V)⁻¹) :=
  ((h.rpow hpos (-1)).congr fun _ _ _ _ => Real.rpow_neg_one _).congr_order
    fun _ _ _ _ => Real.rpow_neg_one _

/-- Assume `f` is a symbol of order `f` at scales `a` and `b`, uniformly on `P` and `∀ j, P j → ∀
X V, 0 < f j X V`. Then `fun j X V => √(f j X V)` is a symbol of order `fun j X V => √(f j X V)`
at scales `a` and `b`, uniformly on `P`. -/
theorem IsSymbol.sqrt (h : IsSymbol P a b f f) (hpos : ∀ j, P j → ∀ X V, 0 < f j X V) :
    IsSymbol P a b (fun j X V => √(f j X V)) (fun j X V => √(f j X V)) :=
  ((h.rpow hpos (1 / 2)).congr fun _ _ _ _ => (Real.sqrt_eq_rpow _).symm).congr_order
    fun _ _ _ _ => (Real.sqrt_eq_rpow _).symm

/-! ### Log-symbols -/

namespace IsDSymbol

/-- Assume the positive-order derivatives of `f` satisfy the symbol bounds of order `m` at scales
`a` and `b`, uniformly on `P` and `∀ j, P j → ∀ X V, f j X V = f' j X V`. Then the positive-order
derivatives of `f'` satisfy the symbol bounds of order `m` at scales `a` and `b`, uniformly on
`P`. -/
theorem congr (h : IsDSymbol P a b m f) {f' : ι → PhaseFun dx dv}
    (e : ∀ j, P j → ∀ X V, f j X V = f' j X V) : IsDSymbol P a b m f' := by
  have e' : ∀ j, P j → f j = f' j := fun j hj => funext fun X => funext fun V => e j hj X V
  refine ⟨fun j hj => e' j hj ▸ h.smooth j hj, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  exact ⟨K, hK, fun j hj X V => e' j hj ▸ hb j hj X V⟩

/-- Assume the positive-order derivatives of `f` satisfy the symbol bounds of order `m` at scales
`a` and `b`, uniformly on `P`, `0 ≤ C`, and `∀ j, P j → ∀ X V, m j X V ≤ C * m' j X V`. Then the
positive-order derivatives of `f` satisfy the symbol bounds of order `m'` at scales `a` and `b`,
uniformly on `P`. -/
theorem mono (h : IsDSymbol P a b m f) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ j, P j → ∀ X V, m j X V ≤ C * m' j X V) : IsDSymbol P a b m' f := by
  refine ⟨h.smooth, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  refine ⟨K * C, mul_nonneg hK hC, fun j hj X V => (hb j hj X V).mono ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hm j hj X V) hK

/-- Adding two log-symbols of the same order preserves the bounds on positive-order derivatives.
-/
theorem add (hf : IsDSymbol P a b m f) (hg : IsDSymbol P a b m g) :
    IsDSymbol P a b m (fun j X V => f j X V + g j X V) := by
  refine ⟨fun j hj => (hf.smooth j hj).add (hg.smooth j hj), fun n => ?_⟩
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bd n
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bd n
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun j hj X V => ?_⟩
  rw [add_mul]
  exact ((h₁ j hj X V).add (h₂ j hj X V)).congr (funext fun q => by simp only [rs]; ring)

/-- Assume the positive-order derivatives of `f` satisfy the symbol bounds of order `m` at scales
`a` and `b`, uniformly on `P`. Then the positive-order derivatives of `fun j X V => c * f j X V`
satisfy the symbol bounds of order `m` at scales `a` and `b`, uniformly on `P`. -/
theorem const_mul (h : IsDSymbol P a b m f) (c : ℝ) :
    IsDSymbol P a b m (fun j X V => c * f j X V) := by
  refine ⟨fun j hj => (h.smooth j hj).const_smul c, fun n => ?_⟩
  obtain ⟨K, hK, hb⟩ := h.bd n
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, fun j hj X V => ?_⟩
  rw [mul_assoc]
  exact ((hb j hj X V).const_smul c).congr (funext fun q => by simp only [rs, smul_eq_mul]; ring)

/-- If `∀ k ∈ s, IsDSymbol P a b m (F k)`, then the positive-order derivatives of `(fun j X V => ∑
k ∈ s, F k j X V)` satisfy the symbol bounds of order `m` at scales `a` and `b`, uniformly on `P`.
-/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ι → PhaseFun dx dv}
    (h : ∀ k ∈ s, IsDSymbol P a b m (F k)) :
    IsDSymbol P a b m (fun j X V => ∑ k ∈ s, F k j X V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => by simp only [Finset.sum_empty]; exact contDiff_const,
      fun n => ⟨0, le_rfl, fun j _ X V => ?_⟩⟩
    have h0 := BDn.BD.const (n := n) (E := Vel dx × Vel dv) (0 : ℝ)
    rw [norm_zero] at h0
    rw [zero_mul]; exact h0.congr (funext fun q => by simp [rs])
  | insert k s hk ih =>
    have := (h k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
    exact this.congr fun _ _ _ _ => by rw [Finset.sum_insert hk]

/-- **Product rule** for log-symbols with value bounds `|f| ≤ C v₁`, `|g| ≤ C v₂`:
`f g` is a log-symbol of order `d₁ d₂ + v₁ d₂ + v₂ d₁`. -/
theorem mul {d₁ d₂ v₁ v₂ : ι → PhaseFun dx dv} (hf : IsDSymbol P a b d₁ f)
    (hg : IsDSymbol P a b d₂ g) {C : ℝ} (hC : 0 ≤ C)
    (hfv : ∀ j, P j → ∀ X V, |f j X V| ≤ C * v₁ j X V)
    (hgv : ∀ j, P j → ∀ X V, |g j X V| ≤ C * v₂ j X V)
    (hd₁ : ∀ j, P j → ∀ X V, 0 ≤ d₁ j X V) (hd₂ : ∀ j, P j → ∀ X V, 0 ≤ d₂ j X V)
    (hv₁ : ∀ j, P j → ∀ X V, 0 ≤ v₁ j X V) (hv₂ : ∀ j, P j → ∀ X V, 0 ≤ v₂ j X V) :
    IsDSymbol P a b (fun j X V => d₁ j X V * d₂ j X V + v₁ j X V * d₂ j X V +
      v₂ j X V * d₁ j X V) (fun j X V => f j X V * g j X V) := by
  refine ⟨fun j hj => (hf.smooth j hj).mul (hg.smooth j hj), fun n => ?_⟩
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bd n
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bd n
  refine ⟨2 ^ n * K₁ * K₂ + C * K₂ + C * K₁, by positivity, fun j hj X V => ?_⟩
  have H := (((h₁ j hj X V).mul (h₂ j hj X V)).add ((h₂ j hj X V).const_smul (f j X V))).add
    ((h₁ j hj X V).const_smul (g j X V))
  refine (H.congr (funext fun q => by simp only [rs, smul_eq_mul]; ring)).mono ?_
  have e1 := mul_le_mul_of_nonneg_right (hfv j hj X V) (mul_nonneg hK₂ (hd₂ j hj X V))
  have e2 := mul_le_mul_of_nonneg_right (hgv j hj X V) (mul_nonneg hK₁ (hd₁ j hj X V))
  have h1 := hd₁ j hj X V; have h2 := hd₂ j hj X V
  have h3 := hv₁ j hj X V; have h4 := hv₂ j hj X V
  have hA : 0 ≤ 2 ^ n * K₁ * K₂ := by positivity
  have hB : 0 ≤ C * K₂ := mul_nonneg hC hK₂
  have hB' : 0 ≤ C * K₁ := mul_nonneg hC hK₁
  nlinarith [mul_nonneg hA (mul_nonneg h3 h2), mul_nonneg hA (mul_nonneg h4 h1),
    mul_nonneg hB (mul_nonneg h1 h2), mul_nonneg hB (mul_nonneg h4 h1),
    mul_nonneg hB' (mul_nonneg h1 h2), mul_nonneg hB' (mul_nonneg h3 h2)]

/-- **Finer scales gain**: if `0 ≤ a' ≤ ε a`, `0 ≤ b' ≤ ε b`, `0 ≤ ε ≤ 1`, a log-symbol of order
`m` at `(a, b)` is a log-symbol of order `ε m` at `(a', b')`. -/
theorem scale_gain (h : IsDSymbol P a b m f) {a' b' ε : ι → PhaseFun dx dv}
    (ha : ∀ j, P j → ∀ X V, 0 < a j X V) (hb : ∀ j, P j → ∀ X V, 0 < b j X V)
    (hε : ∀ j, P j → ∀ X V, 0 ≤ ε j X V ∧ ε j X V ≤ 1)
    (ha' : ∀ j, P j → ∀ X V, 0 ≤ a' j X V ∧ a' j X V ≤ ε j X V * a j X V)
    (hb' : ∀ j, P j → ∀ X V, 0 ≤ b' j X V ∧ b' j X V ≤ ε j X V * b j X V) :
    IsDSymbol P a' b' (fun j X V => ε j X V * m j X V) f := by
  refine ⟨h.smooth, fun n => ?_⟩
  obtain ⟨K, hK, hbd⟩ := h.bd n
  refine ⟨K, hK, fun j hj X V => ?_⟩
  have hA := ha j hj X V
  have hB := hb j hj X V
  rw [rs_comp_Lr _ X V hA.ne' hB.ne']
  have H := (hbd j hj X V).comp_clm_small (by simp) _ (hε j hj X V).1 (hε j hj X V).2
    (norm_Lr_le (s := a' j X V / a j X V) (t := b' j X V / b j X V) (hε j hj X V).1 ?_ ?_)
  · exact H.mono (le_of_eq (by ring))
  · rw [abs_of_nonneg (div_nonneg (ha' j hj X V).1 hA.le), div_le_iff₀ hA]
    exact (ha' j hj X V).2
  · rw [abs_of_nonneg (div_nonneg (hb' j hj X V).1 hB.le), div_le_iff₀ hB]
    exact (hb' j hj X V).2

/-- **Exponentials**: if `f` is a log-symbol of order `1`, then `e^f` is a symbol of order
`e^f`. -/
theorem exp (h : IsDSymbol P a b (fun _ _ _ => 1) f) :
    IsSymbol P a b (fun j X V => Real.exp (f j X V)) (fun j X V => Real.exp (f j X V)) := by
  refine ⟨fun j hj => Real.contDiff_exp.comp (h.smooth j hj), fun n => ?_⟩
  obtain ⟨K, hK, hbd⟩ := h.bd n
  set K' := n.factorial * BDn.outerC Real.exp Set.univ 0 n * max 1 K ^ n
  have hK' : 0 ≤ K' := by
    have : 0 ≤ BDn.outerC Real.exp Set.univ 0 n := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  refine ⟨K', hK', fun j hj X V => ?_⟩
  have hb1 : BDn.BD n K (fun q => rs (f j) X V (a j X V) (b j X V) q - f j X V) := by
    simpa using hbd j hj X V
  have h0 : (fun q => rs (f j) X V (a j X V) (b j X V) q - f j X V) 0 = 0 := by simp
  have hc := (hb1.comp Real.exp isOpen_univ Real.contDiff_exp.contDiffOn
    (fun _ => Set.mem_univ _) h0).const_smul (Real.exp (f j X V))
  rw [abs_of_pos (Real.exp_pos _), mul_comm] at hc
  refine hc.congr (funext fun q => ?_)
  simp only [rs, smul_eq_mul, ← Real.exp_add]
  ring_nf

end IsDSymbol

/-- A symbol of order `m` is a log-symbol of order `m`. -/
theorem IsSymbol.toD (h : IsSymbol P a b m f) : IsDSymbol P a b m f := by
  refine ⟨h.smooth, fun n => ?_⟩
  obtain ⟨K, hK, hbd⟩ := h.bd n
  refine ⟨2 * K, by positivity, fun j hj X V => ?_⟩
  have hv := (hbd j hj X V).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, rs_zero] at hv
  have H := (hbd j hj X V).add (BDn.BD.const (n := n) (-f j X V))
  refine (H.congr (funext fun q => by ring)).mono ?_
  rw [norm_neg]; linarith

/-! ### The rescaling characterization on unit boxes -/

/-- **Admissible weights**: positive scales, nonnegative order, and slow variation on the boxes
`{(X + a Y, V + b W) : ‖(Y, W)‖ ≤ 1}`: `a ≤ C a'`, `b ≤ C b'`, `m' ≤ C m` at the moved point. -/
structure ScaleWeights (P : ι → Prop) (a b m : ι → PhaseFun dx dv) : Prop where
  /-- For every `j`, if `P j`, then for every `X V`, `a j X V` is positive. -/
  a_pos : ∀ j, P j → ∀ X V, 0 < a j X V
  /-- For every `j`, if `P j`, then for every `X V`, `b j X V` is positive. -/
  b_pos : ∀ j, P j → ∀ X V, 0 < b j X V
  /-- For every `j`, if `P j`, then for every `X V`, `m j X V` is nonnegative. -/
  m_nonneg : ∀ j, P j → ∀ X V, 0 ≤ m j X V
  /-- The order function varies by a bounded factor on the prescribed rescaled neighborhood. -/
  slow : ∃ C, 1 ≤ C ∧ ∀ j, P j → ∀ X V (q : Vel dx × Vel dv), ‖q‖ ≤ 1 →
    a j X V ≤ C * a j (X + a j X V • q.1) (V + b j X V • q.2) ∧
    b j X V ≤ C * b j (X + a j X V • q.1) (V + b j X V • q.2) ∧
    m j (X + a j X V • q.1) (V + b j X V • q.2) ≤ C * m j X V

/-- A symbol has rescalings with derivatives bounded on the whole unit box. -/
theorem IsSymbol.box (h : IsSymbol P a b m f) (hw : ScaleWeights P a b m) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ j, P j → ∀ X V (q : Vel dx × Vel dv), ‖q‖ ≤ 1 → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (rs (f j) X V (a j X V) (b j X V)) q‖ ≤ K * m j X V := by
  obtain ⟨C, hC, hs⟩ := hw.slow
  obtain ⟨K, hK, hbd⟩ := h.bd n
  refine ⟨C ^ n * K * C, by positivity, fun j hj X V q hq i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs j hj X V q hq
  set X' := X + a j X V • q.1
  set V' := V + b j X V • q.2
  have hA := hw.a_pos j hj X' V'
  have hB := hw.b_pos j hj X' V'
  have e := rs_add (f j) X V (a := a j X V) (b := b j X V) hA.ne' hB.ne' q
  have H := (hbd j hj X' V').comp_clm_le (Lr (a j X V / a j X' V') (b j X V / b j X' V')) hC
    (norm_Lr_le (by linarith)
      (by rw [abs_of_pos (div_pos (hw.a_pos j hj X V) hA), div_le_iff₀ hA]; exact h1)
      (by rw [abs_of_pos (div_pos (hw.b_pos j hj X V) hB), div_le_iff₀ hB]; exact h2))
  have hD : iteratedFDeriv ℝ i (rs (f j) X V (a j X V) (b j X V)) q =
      iteratedFDeriv ℝ i (fun r => rs (f j) X V (a j X V) (b j X V) (q + r)) 0 := by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  rw [hD, e]
  refine (H.2 i hi).trans ?_
  calc C ^ n * (K * m j X' V') ≤ C ^ n * (K * (C * m j X V)) := by gcongr
    _ = C ^ n * K * C * m j X V := by ring

/-- **The rescaling characterization**: under `ScaleWeights`, `f` is a symbol of order `m` iff
it is smooth and its rescalings have derivatives of order `≤ n` bounded by `K_n m(X, V)` on the
unit box, uniformly. -/
theorem isSymbol_iff_box (hw : ScaleWeights P a b m) :
    IsSymbol P a b m f ↔ (∀ j, P j → Sm (f j)) ∧ ∀ n : ℕ, ∃ K, 0 ≤ K ∧ ∀ j, P j → ∀ X V
      (q : Vel dx × Vel dv), ‖q‖ ≤ 1 → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (rs (f j) X V (a j X V) (b j X V)) q‖ ≤ K * m j X V := by
  refine ⟨fun h => ⟨h.smooth, h.box hw⟩, fun ⟨hs, hb⟩ => ⟨hs, fun n => ?_⟩⟩
  obtain ⟨K, hK, h⟩ := hb n
  refine ⟨K, hK, fun j hj X V => ⟨?_, fun i hi => h j hj X V 0 (by simp) i hi⟩⟩
  have := (hs j hj).resc X V (a j X V) (b j X V)
  exact this

end PhaseSpace

end KineticTheory

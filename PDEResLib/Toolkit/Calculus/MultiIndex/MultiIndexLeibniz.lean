import PDEResLib.Toolkit.Calculus.Differentiation.PartialDerivativeCalculus
import PDEResLib.Toolkit.Calculus.MultiIndex.MultiIndexBasic
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Multi-index derivatives and the Leibniz formula

For a multi-index `α : Fin n → ℕ` we define the higher partial derivative of a function
`f : ℝⁿ → ℝ` in Evans's convention

`D^α f = ∂₁^{α₁} ∂₂^{α₂} ⋯ ∂ₙ^{αₙ} f`

(`MultiIndex.multiDeriv`), built from the project partial derivative `Elliptic.pd`, as well as
the multinomial binomial coefficient `binom(α, β) = ∏ᵢ choose(αᵢ, βᵢ)` (`MultiIndex.multiChoose`),
and prove:

* smooth functions have smooth multi-index derivatives (`MultiIndex.contDiff_multiDeriv`), and
  compactly supported functions have compactly supported multi-index derivatives
  (`MultiIndex.hasCompactSupport_multiDeriv`);
* `D^{α + eᵢ} f = ∂ᵢ D^α f` for smooth `f` (`MultiIndex.multiDeriv_add_single`), which uses the
  symmetry of mixed partials to move `∂ᵢ` past the other factors;
* the Leibniz formula for smooth `u v : ℝⁿ → ℝ`
  (`MultiIndex.multiDeriv_mul`, Evans, *PDE*, Chapter 1, Problem 4):

  `D^α (u v) = ∑_{β ≤ α} binom(α, β) D^β u D^{α - β} v`.

The sum runs over `Finset.Iic α = {β | β ≤ α}`, where `β ≤ α` is the pointwise order on
`Fin n → ℕ`, and `α - β` is the pointwise (truncated, but here exact) difference.
-/

open scoped ContDiff
open Elliptic

namespace MultiIndex

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The multi-index derivative along a list of coordinates: `foldrDeriv [i₁, …, iₘ] α f =
∂_{i₁}^{α i₁} ⋯ ∂_{iₘ}^{α iₘ} f`. -/
noncomputable def foldrDeriv (L : List (Fin n)) (α : Fin n → ℕ) (f : E → ℝ) : E → ℝ :=
  L.foldr (fun i g ↦ (pd i)^[α i] g) f

/-- Evans's multi-index derivative `D^α f = ∂₁^{α₁} ∂₂^{α₂} ⋯ ∂ₙ^{αₙ} f`. -/
noncomputable def multiDeriv (α : Fin n → ℕ) (f : E → ℝ) : E → ℝ :=
  foldrDeriv (List.finRange n) α f

/-- The multi-index binomial coefficient `binom(α, β) = ∏ᵢ choose(αᵢ, βᵢ)`; it equals
`α! / (β! (α - β)!)` when `β ≤ α` and vanishes otherwise. -/
def multiChoose (α β : Fin n → ℕ) : ℕ := ∏ i, (α i).choose (β i)


/-- `foldrDeriv [] α f` equals `f`. -/
@[simp] theorem foldrDeriv_nil (α : Fin n → ℕ) (f : E → ℝ) : foldrDeriv [] α f = f := rfl

/-- `foldrDeriv (i :: L) α f` equals `(pd i)^[α i] (foldrDeriv L α f)`. -/
@[simp] theorem foldrDeriv_cons (i : Fin n) (L : List (Fin n)) (α : Fin n → ℕ) (f : E → ℝ) :
    foldrDeriv (i :: L) α f = (pd i)^[α i] (foldrDeriv L α f) := rfl

/-! ### Smoothness -/

/-- If `f` is smooth, then the partial derivative of `f` in direction `i` is smooth. -/
theorem contDiff_pd_top {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (pd i f) :=
  contDiff_infty.mpr fun k ↦
    contDiff_pd (n := k) (hf.of_le (by exact_mod_cast le_top)) i

/-- If `f` is smooth, then `(pd i)^[k] f` is smooth. -/
theorem contDiff_pd_iterate {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) (k : ℕ) :
    ContDiff ℝ ∞ ((pd i)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_pd_top ih i

/-- If `f` is smooth, then `foldrDeriv L α f` is smooth. -/
theorem contDiff_foldrDeriv {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : List (Fin n))
    (α : Fin n → ℕ) : ContDiff ℝ ∞ (foldrDeriv L α f) := by
  induction L with
  | nil => simpa using hf
  | cons i L ih =>
    rw [foldrDeriv_cons]
    exact contDiff_pd_iterate ih i (α i)

/-- If `f` is smooth, then `multiDeriv α f` is smooth. -/
theorem contDiff_multiDeriv {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (multiDeriv α f) :=
  contDiff_foldrDeriv hf _ α

/-- If `f` is smooth, then `f` is differentiable. -/
theorem differentiable_of_contDiff_top {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f :=
  hf.differentiable (by simp)

/-! ### Commutation of `∂ᵢ` with iterated derivatives -/

/-- If `f` is smooth, then the partial derivative of `(pd j)^[k] f` in direction `i` equals `(pd
j)^[k] (pd i f)`. -/
theorem pd_iterate_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin n) (k : ℕ) :
    pd i ((pd j)^[k] f) = (pd j)^[k] (pd i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    exact pd_comm ((contDiff_pd_iterate hf j k).of_le (WithTop.coe_le_coe.mpr le_top)) i j x

/-- A partial derivative commutes with the iterated derivative `foldrDeriv L α` of a smooth
function. -/
theorem pd_foldrDeriv_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : List (Fin n))
    (α : Fin n → ℕ) (i : Fin n) : pd i (foldrDeriv L α f) = foldrDeriv L α (pd i f) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [foldrDeriv_cons, foldrDeriv_cons, pd_iterate_comm (contDiff_foldrDeriv hf L α) i j, ih]

/-- The fold only depends on the values of `α` on the list. -/
theorem foldrDeriv_congr {α α' : Fin n → ℕ} (L : List (Fin n)) (h : ∀ j ∈ L, α j = α' j)
    (f : E → ℝ) : foldrDeriv L α f = foldrDeriv L α' f := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [foldrDeriv_cons, foldrDeriv_cons, h j (List.mem_cons_self ..),
      ih fun k hk ↦ h k (List.mem_cons_of_mem _ hk)]

/-- If `f` is smooth and `i ∈ L`, then `foldrDeriv L (α + Pi.single i 1) f` equals the partial
derivative of `foldrDeriv L α f` in direction `i`. -/
theorem foldrDeriv_add_single {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : List (Fin n))
    (hL : L.Nodup) (α : Fin n → ℕ) {i : Fin n} (hi : i ∈ L) :
    foldrDeriv L (α + Pi.single i 1) f = pd i (foldrDeriv L α f) := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [foldrDeriv_cons, foldrDeriv_cons]
    rcases List.nodup_cons.mp hL with ⟨hjL, hL'⟩
    by_cases hij : j = i
    · subst hij
      have hcongr : foldrDeriv L (α + Pi.single j 1) f = foldrDeriv L α f := by
        refine foldrDeriv_congr L (fun k hk ↦ ?_) f
        have hkj : k ≠ j := fun h ↦ hjL (h ▸ hk)
        simp [hkj]
      rw [hcongr]
      simp only [Pi.add_apply, Pi.single_eq_same]
      exact Function.iterate_succ_apply' (pd j) (α j) _
    · have hi' : i ∈ L := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hij
        · exact h
      rw [ih hL' hi', pd_iterate_comm (contDiff_foldrDeriv hf L α) i j]
      simp [hij]

/-- The iterated derivative of multi-index `0` is the function itself. -/
theorem foldrDeriv_zero (L : List (Fin n)) (f : E → ℝ) : foldrDeriv L 0 f = f := by
  induction L with
  | nil => rfl
  | cons j L ih => rw [foldrDeriv_cons, ih]; rfl

/-- `multiDeriv 0 f` equals `f`. -/
@[simp] theorem multiDeriv_zero (f : E → ℝ) : multiDeriv 0 f = f :=
  foldrDeriv_zero _ f

/-- `D^{α + eᵢ} f = ∂ᵢ D^α f` for smooth `f`. -/
theorem multiDeriv_add_single {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) (i : Fin n) :
    multiDeriv (α + Pi.single i 1) f = pd i (multiDeriv α f) :=
  foldrDeriv_add_single hf _ (List.nodup_finRange n) α (List.mem_finRange i)

/-! ### Linearity of `∂ᵢ` -/

/-- If `∀ β ∈ s, DifferentiableAt ℝ (g β) x`, then `pd i (fun y ↦ ∑ β ∈ s, g β y) x` expands as
the sum `∑ β ∈ s, pd i (g β) x`. -/
theorem pd_finset_sum {ι : Type*} (s : Finset ι) (g : ι → E → ℝ) {x : E}
    (hg : ∀ β ∈ s, DifferentiableAt ℝ (g β) x) (i : Fin n) :
    pd i (fun y ↦ ∑ β ∈ s, g β y) x = ∑ β ∈ s, pd i (g β) x := by
  unfold pd
  rw [fderiv_fun_sum hg]
  exact sum_apply _ _ _

/-- If `f` is differentiable at `x` and `g` is differentiable at `x`, then `pd i (fun y ↦ c * f y
* g y) x` equals `c * pd i f x * g x + c * f x * pd i g x`. -/
theorem pd_const_mul_mul (c : ℝ) {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y ↦ c * f y * g y) x = c * pd i f x * g x + c * f x * pd i g x := by
  have h : pd i (fun y ↦ c * f y * g y) x =
      pd i (fun y ↦ c * f y) x * g x + (c * f x) * pd i g x :=
    pd_mul i (hf.const_mul c) hg
  rw [pd_const_mul i c hf] at h
  rw [h]

/-! ### Multi-index binomial coefficients -/

/-- If `¬ β ≤ α`, then `multiChoose α β` vanishes. -/
theorem multiChoose_eq_zero_of_not_le {α β : Fin n → ℕ} (h : ¬ β ≤ α) : multiChoose α β = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, α j < β j := by
    by_contra hcon
    exact h fun j ↦ not_lt.mp fun hlt ↦ hcon ⟨j, hlt⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Nat.choose_eq_zero_of_lt hj)

/-- `multiChoose α 0` equals one. -/
@[simp] theorem multiChoose_zero_right (α : Fin n → ℕ) : multiChoose α 0 = 1 := by
  simp [multiChoose]

/-- Pascal's rule for multi-index binomial coefficients:
`binom(α + eᵢ, γ) = binom(α, γ - eᵢ) + binom(α, γ)`, the first term being read as `0` when
`γᵢ = 0`. -/
theorem multiChoose_add_single (α γ : Fin n → ℕ) (i : Fin n) :
    multiChoose (α + Pi.single i 1) γ =
      (if γ i = 0 then 0 else multiChoose α (γ - Pi.single i 1)) + multiChoose α γ := by
  unfold multiChoose
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
    Fintype.prod_eq_mul_prod_compl i]
  have h1 : ∏ j ∈ ({i}ᶜ : Finset (Fin n)), ((α + Pi.single i 1 : Fin n → ℕ) j).choose (γ j) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (α j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hji : j ≠ i := by simpa using hj
      simp [hji]
  have h2 : ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (α j).choose ((γ - Pi.single i 1 : Fin n → ℕ) j) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (α j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hji : j ≠ i := by simpa using hj
      simp [hji]
  rw [h1, h2]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]
  split_ifs with h
  · rw [h, Nat.choose_zero_right, Nat.choose_zero_right]
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hm, Nat.choose_succ_succ', Nat.succ_sub_one]
    ring

/-! ### Decomposing a nonzero multi-index as `α' + eᵢ` -/

/-- If `order α ≠ 0`, then there exists `i` such that `α i` is nonzero. -/
theorem exists_ne_zero_of_order_ne_zero {α : Fin n → ℕ} (h : order α ≠ 0) : ∃ i, α i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi⟩

/-- If `α i ≠ 0`, then `Function.update α i (α i - 1) + Pi.single i 1` equals `α`. -/
theorem update_add_single {α : Fin n → ℕ} {i : Fin n} (hi : α i ≠ 0) :
    Function.update α i (α i - 1) + Pi.single i 1 = α := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
    omega
  · simp [hj]

/-- `order (α + Pi.single i 1)` equals `order α + 1`. -/
theorem order_add_single (α : Fin n → ℕ) (i : Fin n) :
    order (α + Pi.single i 1) = order α + 1 := by
  unfold order
  simp [Finset.sum_add_distrib]

/-- If `order α = 0`, then `α` vanishes. -/
theorem eq_zero_of_order_eq_zero {α : Fin n → ℕ} (h : order α = 0) : α = 0 := by
  funext j
  exact (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)

/-! ### The Leibniz formula -/

/-- Leibniz's formula as an equality of functions, by induction on the order `|α|`. -/
theorem multiDeriv_mul_of_order {u v : E → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ∀ m : ℕ, ∀ α : Fin n → ℕ, order α = m →
      multiDeriv α (fun y ↦ u y * v y) = fun x ↦
        ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * multiDeriv β u x * multiDeriv (α - β) v x := by
  intro m
  induction m with
  | zero =>
    intro α hα
    rw [eq_zero_of_order_eq_zero hα]
    funext x
    have h0 : Finset.Iic (0 : Fin n → ℕ) = {0} := by
      rw [show (0 : Fin n → ℕ) = ⊥ from rfl]
      exact Finset.Iic_bot
    simp [h0]
  | succ m ih =>
    intro α hα
    obtain ⟨i, hi⟩ := exists_ne_zero_of_order_ne_zero (by omega : order α ≠ 0)
    set α' := Function.update α i (α i - 1) with hα'
    have hαα' : α' + Pi.single i 1 = α := update_add_single hi
    have hord : order α' = m := by
      have := order_add_single α' i
      rw [hαα'] at this
      omega
    have hIH := ih α' hord
    rw [← hαα', multiDeriv_add_single (hu.mul hv) α' i, hIH]
    funext x
    -- differentiability of the summands
    have hdu : ∀ β, Differentiable ℝ (multiDeriv β u) := fun β ↦
      differentiable_of_contDiff_top (contDiff_multiDeriv hu β)
    have hdv : ∀ β, Differentiable ℝ (multiDeriv β v) := fun β ↦
      differentiable_of_contDiff_top (contDiff_multiDeriv hv β)
    rw [pd_finset_sum (Finset.Iic α')
      (fun β y ↦ (multiChoose α' β : ℝ) * multiDeriv β u y * multiDeriv (α' - β) v y)
      (fun β _ ↦ (((hdu β).const_mul _).mul (hdv _)).differentiableAt) i]
    -- product rule in each summand, and `∂ᵢ D^β = D^{β + eᵢ}`
    have hterm : ∀ β ∈ Finset.Iic α',
        pd i (fun y ↦ (multiChoose α' β : ℝ) * multiDeriv β u y * multiDeriv (α' - β) v y) x =
          (multiChoose α' β : ℝ) * multiDeriv (β + Pi.single i 1) u x * multiDeriv (α' - β) v x +
          (multiChoose α' β : ℝ) * multiDeriv β u x *
            multiDeriv (α' + Pi.single i 1 - β) v x := by
      intro β hβ
      have hβ' : β ≤ α' := Finset.mem_Iic.mp hβ
      have hsub : α' - β + Pi.single i 1 = α' + Pi.single i 1 - β := by
        funext j
        simp only [Pi.sub_apply, Pi.add_apply]
        have := Pi.le_def.mp hβ' j
        omega
      rw [pd_const_mul_mul _ ((hdu β).differentiableAt) ((hdv _).differentiableAt) i,
        ← multiDeriv_add_single hu β i, ← multiDeriv_add_single hv (α' - β) i, hsub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Pascal's rule on the right-hand side
    have hpascal : ∀ γ ∈ Finset.Iic (α' + Pi.single i 1),
        (multiChoose (α' + Pi.single i 1) γ : ℝ) * multiDeriv γ u x *
            multiDeriv (α' + Pi.single i 1 - γ) v x =
          (if γ i = 0 then (0 : ℝ) else (multiChoose α' (γ - Pi.single i 1) : ℝ)) *
              multiDeriv γ u x * multiDeriv (α' + Pi.single i 1 - γ) v x +
            (multiChoose α' γ : ℝ) * multiDeriv γ u x *
              multiDeriv (α' + Pi.single i 1 - γ) v x := by
      intro γ _
      rw [multiChoose_add_single, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, add_mul]
    rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
    have hsubset : Finset.Iic α' ⊆ Finset.Iic (α' + Pi.single i 1) := by
      intro β hβ
      rw [Finset.mem_Iic] at hβ ⊢
      intro j
      exact le_trans (hβ j) (Nat.le_add_right _ _)
    congr 1
    · -- the `D^{β + eᵢ} u` terms: shift `β ↦ β + eᵢ`
      have hR1 : ∑ γ ∈ Finset.Iic (α' + Pi.single i 1),
          (if γ i = 0 then (0 : ℝ) else (multiChoose α' (γ - Pi.single i 1) : ℝ)) *
            multiDeriv γ u x * multiDeriv (α' + Pi.single i 1 - γ) v x =
          ∑ γ ∈ (Finset.Iic (α' + Pi.single i 1)).filter (fun γ ↦ γ i ≠ 0),
            (multiChoose α' (γ - Pi.single i 1) : ℝ) * multiDeriv γ u x *
              multiDeriv (α' + Pi.single i 1 - γ) v x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        by_cases h0 : γ i = 0 <;> simp [h0]
      rw [hR1]
      refine Finset.sum_nbij' (fun β ↦ β + Pi.single i 1) (fun γ ↦ γ - Pi.single i 1)
        ?_ ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_Iic, Pi.le_def] at hβ
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Pi.le_def.mpr fun j ↦ ?_), by simp⟩
        simp only [Pi.add_apply]
        exact Nat.add_le_add_right (hβ j) _
      · intro γ hγ
        obtain ⟨hγ, hγi⟩ := Finset.mem_filter.mp hγ
        rw [Finset.mem_Iic, Pi.le_def] at hγ ⊢
        intro j
        have := hγ j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply] at this ⊢
          omega
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero,
            Nat.sub_zero] at this ⊢
          exact this
      · intro β _
        exact add_tsub_cancel_right β _
      · intro γ hγ
        obtain ⟨-, hγi⟩ := Finset.mem_filter.mp hγ
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hj]
      · intro β _
        rw [add_tsub_cancel_right, add_tsub_add_eq_tsub_right]
    · -- the `D^{α' + eᵢ - β} v` terms: extend the sum to `Iic (α' + eᵢ)`
      refine Finset.sum_subset hsubset fun γ _ hγ ↦ ?_
      rw [multiChoose_eq_zero_of_not_le (fun h ↦ hγ (Finset.mem_Iic.mpr h))]
      simp

/-- **Leibniz's formula** (Evans, Chapter 1, Problem 4). For smooth `u v : ℝⁿ → ℝ` and every
multi-index `α`,

`D^α (u v) = ∑_{β ≤ α} binom(α, β) D^β u D^{α - β} v`. -/
theorem multiDeriv_mul {u v : E → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (α : Fin n → ℕ) (x : E) :
    multiDeriv α (fun y ↦ u y * v y) x =
      ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * multiDeriv β u x * multiDeriv (α - β) v x :=
  congrFun (multiDeriv_mul_of_order hu hv (order α) α rfl) x

/-! ### The inductive step of the Leibniz formula, abstractly -/

/-- `|α − β| ≤ |α|`. -/
theorem order_tsub_le (α β : Fin n → ℕ) : order (α - β) ≤ order α :=
  Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _

/-- **Inductive step of the Leibniz formula**, abstracted from the derivatives: for families
`a b : (Fin n → ℕ) → R` (`a β` playing the role of `D^β u`, `b γ` of `D^γ v`), the two sums
obtained by differentiating `∑_{β ≤ α} binom(α, β) a(β) b(α − β)` once more in direction `i`
(product rule: the derivative falls on `b` or on `a`) recombine, by Pascal's rule
`multiChoose_add_single`, into the sum over `β ≤ α + eᵢ`. -/
theorem sum_multiChoose_mul_add_single {R : Type*} [CommSemiring R] (a b : (Fin n → ℕ) → R)
    (α : Fin n → ℕ) (i : Fin n) :
    (∑ β ∈ Finset.Iic α, (multiChoose α β : R) * a β * b (α - β + Pi.single i 1)) +
      ∑ β ∈ Finset.Iic α, (multiChoose α β : R) * a (β + Pi.single i 1) * b (α - β) =
    ∑ γ ∈ Finset.Iic (α + Pi.single i 1),
      (multiChoose (α + Pi.single i 1) γ : R) * a γ * b (α + Pi.single i 1 - γ) := by
  symm
  -- Pascal's rule on the right-hand side
  have hpascal : ∀ γ ∈ Finset.Iic (α + Pi.single i 1),
      (multiChoose (α + Pi.single i 1) γ : R) * a γ * b (α + Pi.single i 1 - γ) =
        (if γ i = 0 then (0 : R) else (multiChoose α (γ - Pi.single i 1) : R)) * a γ *
            b (α + Pi.single i 1 - γ) +
          (multiChoose α γ : R) * a γ * b (α + Pi.single i 1 - γ) := by
    intro γ _
    rw [multiChoose_add_single, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, add_mul]
  rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib, add_comm]
  have hsubset : Finset.Iic α ⊆ Finset.Iic (α + Pi.single i 1) := by
    intro β hβ
    rw [Finset.mem_Iic] at hβ ⊢
    intro j
    exact le_trans (hβ j) (Nat.le_add_right _ _)
  congr 1
  · -- the `b(α − β + eᵢ)` terms: the sum over `Iic (α + eᵢ)` is a sum over `Iic α`
    rw [← Finset.sum_subset hsubset fun γ _ hγ ↦ by
      rw [multiChoose_eq_zero_of_not_le fun h ↦ hγ (Finset.mem_Iic.mpr h)]; simp]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ' : β ≤ α := Finset.mem_Iic.mp hβ
    have hsub : α + Pi.single i 1 - β = α - β + Pi.single i 1 := by
      funext j
      simp only [Pi.sub_apply, Pi.add_apply]
      have := Pi.le_def.mp hβ' j
      omega
    rw [hsub]
  · -- the `a(β + eᵢ)` terms: shift `β ↦ β + eᵢ`
    symm
    have hR1 : ∑ γ ∈ Finset.Iic (α + Pi.single i 1),
        (if γ i = 0 then (0 : R) else (multiChoose α (γ - Pi.single i 1) : R)) * a γ *
          b (α + Pi.single i 1 - γ) =
        ∑ γ ∈ (Finset.Iic (α + Pi.single i 1)).filter (fun γ ↦ γ i ≠ 0),
          (multiChoose α (γ - Pi.single i 1) : R) * a γ * b (α + Pi.single i 1 - γ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      by_cases h0 : γ i = 0 <;> simp [h0]
    rw [hR1]
    refine Finset.sum_nbij' (fun β ↦ β + Pi.single i 1) (fun γ ↦ γ - Pi.single i 1)
      ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_Iic, Pi.le_def] at hβ
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Pi.le_def.mpr fun j ↦ ?_), by simp⟩
      simp only [Pi.add_apply]
      exact Nat.add_le_add_right (hβ j) _
    · intro γ hγ
      obtain ⟨hγ, hγi⟩ := Finset.mem_filter.mp hγ
      rw [Finset.mem_Iic, Pi.le_def] at hγ ⊢
      intro j
      have := hγ j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply] at this ⊢
        omega
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero,
          Nat.sub_zero] at this ⊢
        exact this
    · intro β _
      exact add_tsub_cancel_right β _
    · intro γ hγ
      obtain ⟨-, hγi⟩ := Finset.mem_filter.mp hγ
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hj]
    · intro β _
      rw [add_tsub_cancel_right, add_tsub_add_eq_tsub_right]

/-! ### Compact support -/

/-- If `f` has compact support, then `(pd i)^[k] f` has compact support. -/
theorem hasCompactSupport_pd_iterate {f : E → ℝ} (hf : HasCompactSupport f) (i : Fin n)
    (k : ℕ) : HasCompactSupport ((pd i)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hasCompactSupport_pd ih i

/-- If `f` has compact support, then `foldrDeriv L α f` has compact support. -/
theorem hasCompactSupport_foldrDeriv {f : E → ℝ} (hf : HasCompactSupport f) (L : List (Fin n))
    (α : Fin n → ℕ) : HasCompactSupport (foldrDeriv L α f) := by
  induction L with
  | nil => simpa using hf
  | cons i L ih =>
    rw [foldrDeriv_cons]
    exact hasCompactSupport_pd_iterate ih i (α i)

/-- `D^α f` has compact support whenever `f` does. -/
theorem hasCompactSupport_multiDeriv {f : E → ℝ} (hf : HasCompactSupport f) (α : Fin n → ℕ) :
    HasCompactSupport (multiDeriv α f) :=
  hasCompactSupport_foldrDeriv hf _ α

/-! ### Constant multiples -/

/-- A constant factor comes out of a partial derivative, as an identity of functions. -/
theorem pd_const_mul_fun (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    pd i (fun x ↦ c * f x) = fun x ↦ c * pd i f x :=
  funext fun x ↦ pd_const_mul i c (differentiable_of_contDiff_top hf x)

/-- A constant factor comes out of an iterated partial derivative. -/
theorem pd_iterate_const_mul (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) (k : ℕ) :
    (pd i)^[k] (fun x ↦ c * f x) = fun x ↦ c * (pd i)^[k] f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      pd_const_mul_fun c (contDiff_pd_iterate hf i k) i]

/-- A constant factor comes out of the iterated derivative `foldrDeriv L α`. -/
theorem foldrDeriv_const_mul (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : List (Fin n))
    (α : Fin n → ℕ) : foldrDeriv L α (fun x ↦ c * f x) = fun x ↦ c * foldrDeriv L α f x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [foldrDeriv_cons, ih, foldrDeriv_cons, pd_iterate_const_mul c (contDiff_foldrDeriv hf L α)]

/-- `D^α (c f) = c D^α f` for smooth `f`. -/
theorem multiDeriv_const_mul (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) :
    multiDeriv α (fun x ↦ c * f x) = fun x ↦ c * multiDeriv α f x :=
  foldrDeriv_const_mul c hf _ α

end MultiIndex

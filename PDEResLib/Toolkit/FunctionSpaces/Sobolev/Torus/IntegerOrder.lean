import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.WeakDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv

/-!
# `Hᵏ(𝕋ᵈ)` and the weak derivatives of periodic lifts

For an integer `k`, `u ∈ L²(𝕋ᵈ)` lies in `Hᵏ(𝕋ᵈ)` (`TorusSobolev.MemHs k u`) iff its periodic lift
`ũ = u ∘ π` (`π = TorusSobolev.toTorus`, on `EuclideanSpace ℝ (Fin n)`) has weak derivatives up to
order `k` in `L²_loc`, i.e. lies in Core's `W^{k,2}(Ω)` (`MemWkp volume Ω 2 k ũ`) on every bounded
open `Ω`. The weak derivatives are the lifts of the Fourier derivatives, and the `Hᵏ` norm is an
explicit combination of the `L²` norms of the weak derivatives over the unit cell.

## Main statements

* `memWkp_comp_toTorus_of_memHs`: `u ∈ Hᵏ(𝕋ᵈ)` gives `ũ ∈ W^{k,2}(Ω)` for every bounded open `Ω`;
* `memHs_of_memWkp_comp_toTorus`: conversely `ũ ∈ W^{k,2}(Ω)` on a single open `Ω` containing the
  closed unit cube gives `u ∈ Hᵏ(𝕋ᵈ)`;
* `memHs_iff_forall_memWkp`, `memHs_iff_memWkp`: the characterizations;
* `weakPartialDeriv_comp_toTorus_ae_eq` (**derivative identity**): for `u ∈ Hᵏ`, `|α| ≤ k`, the weak
  derivative `∂^α ũ` is the lift of the function with coefficients `(2πik)^α û(k)`;
* `weakPartialDerivSingle_comp_toTorus_ae_eq`: the lift of `TorusSobolev.partialDeriv j u` is
  `∂ⱼ ũ`;
* `norm_sq_eq_sum_integral` (**norm identity**): for `u ∈ Hᵏ(𝕋ᵈ)`,
  `‖u‖²_{Hᵏ} = Σ_{j ≤ k} C(k, j) (2π)^{-2j} Σ_{s : Fin j → Fin n} ∫_{(0,1]ᵈ} |∂^{α(s)} ũ|²`,
  where `α(s) = multiIndexOf s` (the sum over ordered tuples `s` is the squared Frobenius norm of
  `D^j ũ`).

## Conventions

The `Hᵏ` weight is `⟨k⟩^{2k} = (1 + |k|²)^k` (no `2π`), while `∂^α` has symbol `(2πik)^α`; hence
the factors `(2π)^{-2j}` in the norm identity (see the docstring of `Core/Torus/Basic.lean`).

## Implementation notes

The derivatives are built one direction at a time (`Fin.cons`), by the first-order bridge of
`Core/Torus/WeakDeriv.lean` and the uniqueness of weak derivatives. The characterizations assume
`n ≥ 1` (`[NeZero n]`), as Core's textbook characterization `memWkp_iff_exists_multiIndex`. An open
unit cube is not enough in `memHs_of_memWkp_comp_toTorus`: the lift of `x ↦ x` on `(0, 1]` is smooth
on `(0, 1)` but has a jump across the integers.
-/

noncomputable section

open MeasureTheory Set UnitAddTorus TopologicalSpace Filter Finset
open scoped ENNReal ComplexConjugate

namespace PDEResLib

namespace TorusSobolev

variable {n : ℕ}

/-- `ℝⁿ` as `EuclideanSpace ℝ (Fin n)`. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `L²(𝕋ⁿ)` for the normalised Haar measure. -/
local notation "L²(𝕋)" => Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))

/-! ### The symbols `(2πik)^α` -/

/-- The symbol `(2πik)^α` of `∂^α`. -/
private def sym (α : Fin n → ℕ) (m : Fin n → ℤ) : ℂ :=
  ∏ i, (2 * Real.pi * Complex.I * (m i : ℂ)) ^ α i

/-- `sym 0 m` equals one. -/
private theorem sym_zero (m : Fin n → ℤ) : sym 0 m = 1 := by simp [sym]

/-- `sym (α + Pi.single i 1) m` equals `2 * Real.pi * Complex.I * (m i : ℂ) * sym α m`. -/
private theorem sym_add_single (α : Fin n → ℕ) (i : Fin n) (m : Fin n → ℤ) :
    sym (α + Pi.single i 1) m = 2 * Real.pi * Complex.I * (m i : ℂ) * sym α m := by
  simp only [sym, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- `sym (multiIndexOf s) m` equals `∏ l, 2 * Real.pi * Complex.I * (m (s l) : ℂ)`. -/
private theorem sym_multiIndexOf {j : ℕ} (s : Fin j → Fin n) (m : Fin n → ℤ) :
    sym (multiIndexOf s) m = ∏ l, 2 * Real.pi * Complex.I * (m (s l) : ℂ) := by
  induction j with
  | zero => simp [multiIndexOf_of_fin_zero, sym_zero]
  | succ j ih =>
    rw [← Fin.cons_self_tail s, multiIndexOf_cons, sym_add_single, ih, Fin.prod_univ_succ]
    simp

/-- The norm of `2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)` equals `2 * Real.pi * |(t : ℝ)|`. -/
private theorem norm_two_pi_I_mul (t : ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)‖ = 2 * Real.pi * |(t : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one, ← Complex.ofReal_intCast, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num

/-- The symbol of `∂^α` is bounded by `(2π⟨m⟩)^{|α|}`. -/
private theorem norm_sym_le (α : Fin n → ℕ) (m : Fin n → ℤ) :
    ‖sym α m‖ ≤ (2 * Real.pi * bracket m) ^ (∑ i, α i) := by
  rw [sym, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_pow, norm_two_pi_I_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (abs_le_bracket m i) (by positivity)) _

/-- For `u` in `H^k` and `|α| ≤ k`, the Fourier coefficients of `∂^α u` are square summable. -/
private theorem summable_sym {u : L²(𝕋)} {k : ℕ} (hu : MemHs (k : ℝ) u) {α : Fin n → ℕ}
    (hα : ∑ i, α i ≤ k) :
    Summable fun m ↦ ‖sym α m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    (hu.mul_left ((2 * Real.pi) ^ (2 * k)))
  have hb := one_le_bracket m
  have h1 : ‖sym α m‖ ^ 2 ≤ (2 * Real.pi) ^ (2 * k) * bracket m ^ (2 * (k : ℝ)) := by
    calc ‖sym α m‖ ^ 2 ≤ ((2 * Real.pi * bracket m) ^ (∑ i, α i)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sym_le α m) 2
      _ ≤ ((2 * Real.pi * bracket m) ^ k) ^ 2 := by
          gcongr
          · nlinarith [Real.two_le_pi, hb]
      _ = (2 * Real.pi) ^ (2 * k) * bracket m ^ (2 * (k : ℝ)) := by
          rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          ring
  rw [norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- A square-summable sequence is the sequence of Fourier coefficients of a function in `L²`. -/
private theorem exists_mFourierCoeff_eq {c : (Fin n → ℤ) → ℂ}
    (hc : Summable fun m ↦ ‖c m‖ ^ 2) :
    ∃ g : L²(𝕋), ∀ m, mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) m = c m :=
  ⟨l2Equiv (ofCoeff (s := 0) c (by simpa using hc)), fun m ↦ by
    rw [mFourierCoeff_l2Equiv, coeff_ofCoeff]⟩

/-- Two `L²` functions on the torus with the same Fourier coefficients are equal. -/
private theorem eq_of_mFourierCoeff_eq {f g : L²(𝕋)}
    (h : ∀ m, mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m =
      mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) m) : f = g :=
  mFourierBasis.repr.injective <| lp.ext <| funext fun m ↦ by
    rw [mFourierBasis_repr, mFourierBasis_repr, h]

/-! ### Iterated weak derivatives of lifts -/

/-- Iterated weak derivatives of `ũ ∈ W^{k,2}(Ω)` are lifts, given a first-order step. -/
private theorem exists_weakPartialDeriv_ae_eq {u : L²(𝕋)} {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hu : MemWkp volume Ω 2 k ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus))
    (hstep : ∀ α : Fin n → ℕ, ∑ i, α i < k → ∀ (i : Fin n) (G : L²(𝕋))
      (h : EuclideanSpace ℝ (Fin n) → ℂ),
      (∀ m, mFourierCoeff (G : UnitAddTorus (Fin n) → ℂ) m =
        sym α m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m) →
      HasWeakLineDeriv volume Ω ((G : UnitAddTorus (Fin n) → ℂ) ∘ toTorus)
        (EuclideanSpace.single i 1) h →
      MemLp h 2 (volume.restrict Ω) →
      ∃ G' : L²(𝕋), (∀ m, mFourierCoeff (G' : UnitAddTorus (Fin n) → ℂ) m =
        sym (α + Pi.single i 1) m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m) ∧
        h =ᵐ[volume.restrict Ω] (G' : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) :
    ∀ j ≤ k, ∀ s : Fin j → Fin n, ∃ G : L²(𝕋),
      (∀ m, mFourierCoeff (G : UnitAddTorus (Fin n) → ℂ) m =
        sym (multiIndexOf s) m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m) ∧
      weakPartialDeriv volume Ω (multiIndexOf s) ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus)
        =ᵐ[volume.restrict Ω] (G : UnitAddTorus (Fin n) → ℂ) ∘ toTorus := by
  intro j
  induction j with
  | zero =>
    intro _ s
    rw [multiIndexOf_of_fin_zero, weakPartialDeriv_zero]
    exact ⟨u, fun m ↦ by rw [sym_zero, one_mul], EventuallyEq.rfl⟩
  | succ j ih =>
    intro hj s
    rw [← Fin.cons_self_tail s, multiIndexOf_cons]
    obtain ⟨G, hG, hae⟩ := ih (by omega) (Fin.tail s)
    have hα : ∑ i, multiIndexOf (Fin.tail s) i < k := by rw [sum_multiIndexOf]; omega
    have hα' : ∑ i, (multiIndexOf (Fin.tail s) + Pi.single (s 0) 1 : Fin n → ℕ) i ≤ k := by
      rw [← multiIndexOf_cons, sum_multiIndexOf]; omega
    exact hstep _ hα (s 0) G _ hG
      ((hu.hasWeakLineDeriv_weakPartialDeriv hα (s 0)).congr_ae hae EventuallyEq.rfl)
      (hu.memLp_weakPartialDeriv hα')

/-- The first-order step under `u ∈ Hᵏ(𝕋ⁿ)`, on any open set. -/
private theorem hstep_of_memHs {u : L²(𝕋)} {k : ℕ} (hu : MemHs (k : ℝ) u)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (α : Fin n → ℕ) (hα : ∑ i, α i < k) (i : Fin n)
    (G : L²(𝕋)) (h : EuclideanSpace ℝ (Fin n) → ℂ)
    (hG : ∀ m, mFourierCoeff (G : UnitAddTorus (Fin n) → ℂ) m =
      sym α m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m)
    (hh : HasWeakLineDeriv volume Ω ((G : UnitAddTorus (Fin n) → ℂ) ∘ toTorus)
      (EuclideanSpace.single i 1) h) :
    ∃ G' : L²(𝕋), (∀ m, mFourierCoeff (G' : UnitAddTorus (Fin n) → ℂ) m =
      sym (α + Pi.single i 1) m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m) ∧
      h =ᵐ[volume.restrict Ω] (G' : UnitAddTorus (Fin n) → ℂ) ∘ toTorus := by
  have hα' : ∑ i', (α + Pi.single i 1 : Fin n → ℕ) i' ≤ k := by
    have : ∑ i', (α + Pi.single i 1 : Fin n → ℕ) i' = ∑ i', α i' + 1 := by
      simp [Finset.sum_add_distrib]
    omega
  obtain ⟨G', hG'⟩ := exists_mFourierCoeff_eq (summable_sym hu hα')
  refine ⟨G', hG', hh.ae_eq (hasWeakLineDeriv_comp_toTorus (fun m ↦ ?_) Ω)⟩
  rw [hG', hG, sym_add_single]
  ring

/-! ### From `Hᵏ(𝕋ⁿ)` to `W^{k,2}` -/

/-- **`Hᵏ(𝕋ⁿ) ⊂ W^{k,2}_loc`**: the lift of `u ∈ Hᵏ(𝕋ⁿ)` lies in `W^{k,2}(Ω)` for every bounded
open `Ω ⊆ ℝⁿ`. -/
theorem memWkp_comp_toTorus_of_memHs [NeZero n] {u : L²(𝕋)} {k : ℕ} (hu : MemHs (k : ℝ) u)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded (Ω : Set 𝔼)) :
    MemWkp volume Ω 2 k ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) := by
  classical
  let G : (Fin n → ℕ) → L²(𝕋) := fun α ↦
    if α = 0 then u else
      if h : ∑ i, α i ≤ k then (exists_mFourierCoeff_eq (summable_sym hu h)).choose else 0
  have hG : ∀ α, ∑ i, α i ≤ k → ∀ m, mFourierCoeff (G α : UnitAddTorus (Fin n) → ℂ) m =
      sym α m * mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m := by
    intro α hα m
    by_cases h0 : α = 0
    · subst h0; simp [G, sym_zero]
    · simp only [G, ite_eq_right h0, dite_eq_left hα]
      exact (exists_mFourierCoeff_eq (summable_sym hu hα)).choose_spec m
  refine memWkp_iff_exists_multiIndex.2 ⟨fun α ↦ (G α : UnitAddTorus (Fin n) → ℂ) ∘ toTorus,
    by simp [G], fun α hα i ↦ hasWeakLineDeriv_comp_toTorus (fun m ↦ ?_) Ω,
    fun α _ ↦ memLp_comp_toTorus (Lp.memLp _) hΩ⟩
  have hα' : ∑ i', (α + Pi.single i 1 : Fin n → ℕ) i' ≤ k := by
    have : ∑ i', (α + Pi.single i 1 : Fin n → ℕ) i' = ∑ i', α i' + 1 := by
      simp [Finset.sum_add_distrib]
    omega
  rw [hG _ hα', hG _ hα.le, sym_add_single]
  ring

/-- **The derivative identity**: for `u ∈ Hᵏ(𝕋ⁿ)` and `|α| ≤ k`, the weak derivative `∂^α ũ` on a
bounded open `Ω` is the lift of any `g ∈ L²(𝕋ⁿ)` with `ĝ(m) = (2πim)^α û(m)`. -/
theorem weakPartialDeriv_comp_toTorus_ae_eq [NeZero n] {u : L²(𝕋)} {k : ℕ}
    (hu : MemHs (k : ℝ) u) {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k) {g : L²(𝕋)}
    (hg : ∀ m, mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) m =
      (∏ i, (2 * Real.pi * Complex.I * (m i : ℂ)) ^ α i) *
        mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded (Ω : Set 𝔼)) :
    weakPartialDeriv volume Ω α ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus)
      =ᵐ[volume.restrict Ω] (g : UnitAddTorus (Fin n) → ℂ) ∘ toTorus := by
  have h := exists_weakPartialDeriv_ae_eq (memWkp_comp_toTorus_of_memHs hu hΩ)
    (fun β hβ i G h hG hh _ ↦ hstep_of_memHs hu β hβ i G h hG hh) _ hα (multiIndexTuple α)
  rw [multiIndexOf_multiIndexTuple] at h
  obtain ⟨G, hG, hae⟩ := h
  rwa [eq_of_mFourierCoeff_eq fun m ↦ (hG m).trans (hg m).symm] at hae

/-- **`∂ⱼ` on `Hˢ(𝕋ⁿ)` is the weak partial derivative**: for `u ∈ Hˢ(𝕋ⁿ)`, `s ≥ 1`, and a bounded
open `Ω`, `∂ⱼ ũ = (partialDeriv j u)~` a.e. on `Ω`. -/
theorem weakPartialDerivSingle_comp_toTorus_ae_eq [NeZero n] {s : ℝ} (hs : 1 ≤ s)
    (u : TorusSobolev (Fin n) s) (j : Fin n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set 𝔼)) :
    weakPartialDerivSingle volume Ω j
        ((toL2 (by linarith) u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus)
      =ᵐ[volume.restrict Ω]
        (toL2 (by linarith) (partialDeriv j u) : UnitAddTorus (Fin n) → ℂ) ∘ toTorus := by
  refine weakPartialDeriv_comp_toTorus_ae_eq (k := 1)
    ((memHs_toL2 (by linarith) u).mono (by exact_mod_cast hs)) (by simp) (fun m ↦ ?_) hΩ
  rw [mFourierCoeff_toL2, mFourierCoeff_toL2, coeff_partialDeriv]
  congr 1
  rw [Finset.prod_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-! ### From `W^{k,2}` to `Hᵏ(𝕋ⁿ)` -/

/-- `⟨m⟩^{2k} = Σ_{j ≤ k} C(k, j) (2π)^{-2j} Σ_{s : Fin j → Fin n} |(2πim)^{α(s)}|²`. -/
private theorem rpow_bracket_eq_sum (k : ℕ) (m : Fin n → ℤ) :
    bracket m ^ (2 * (k : ℝ)) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
      ((2 * Real.pi) ^ (2 * j))⁻¹ * ∑ s : Fin j → Fin n, ‖sym (multiIndexOf s) m‖ ^ 2 := by
  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul,
    bracket_sq, add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : ∑ s : Fin j → Fin n, ‖sym (multiIndexOf s) m‖ ^ 2 =
      (2 * Real.pi) ^ (2 * j) * normSq m ^ j := by
    calc ∑ s : Fin j → Fin n, ‖sym (multiIndexOf s) m‖ ^ 2
        = ∑ s : Fin j → Fin n, ∏ l, ‖2 * (Real.pi : ℂ) * Complex.I * (m (s l) : ℂ)‖ ^ 2 := by
          simp_rw [sym_multiIndexOf, norm_prod, ← Finset.prod_pow]
      _ = (∑ i, ‖2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)‖ ^ 2) ^ j :=
          (Fintype.sum_pow (fun i ↦ ‖2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)‖ ^ 2) j).symm
      _ = (2 * Real.pi) ^ (2 * j) * normSq m ^ j := by
          simp_rw [norm_two_pi_I_mul, mul_pow, sq_abs]
          rw [← Finset.mul_sum, mul_pow, normSq]
          simp only [pow_mul]
          ring
  rw [hs, one_pow, mul_one]
  have : (2 * Real.pi) ^ (2 * j) ≠ 0 := by positivity
  field_simp

/-- **`W^{k,2}` near the unit cube gives `Hᵏ(𝕋ⁿ)`**: if the lift of `u ∈ L²(𝕋ⁿ)` lies in
`W^{k,2}(Ω)` for an open `Ω` containing the closed unit cube, then `u ∈ Hᵏ(𝕋ⁿ)`. -/
theorem memHs_of_memWkp_comp_toTorus {u : L²(𝕋)} {k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Ω)
    (h : MemWkp volume Ω 2 k ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus)) : MemHs (k : ℝ) u := by
  have hpart := exists_weakPartialDeriv_ae_eq h fun α _ i G h' hG hh hmem ↦ by
    obtain ⟨G', hG', hae⟩ := exists_eq_comp_toTorus_of_hasWeakLineDeriv hΩ hh hmem
    exact ⟨G', fun m ↦ by rw [hG', hG, sym_add_single]; ring, hae⟩
  have hsum : ∀ j ≤ k, ∀ s : Fin j → Fin n, Summable fun m ↦
      ‖sym (multiIndexOf s) m‖ ^ 2 * ‖mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2 := by
    intro j hj s
    obtain ⟨G, hG, -⟩ := hpart j hj s
    simpa [hG, norm_mul, mul_pow] using (hasSum_sq_mFourierCoeff G).summable
  have hpt : ∀ m, bracket m ^ (2 * (k : ℝ)) * ‖mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2
      = ∑ j ∈ range (k + 1), ∑ s : Fin j → Fin n, (k.choose j : ℝ) *
        ((2 * Real.pi) ^ (2 * j))⁻¹ * (‖sym (multiIndexOf s) m‖ ^ 2 *
          ‖mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2) := fun m ↦ by
    rw [rpow_bracket_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  unfold MemHs
  simp_rw [hpt]
  exact summable_sum fun j hj ↦ summable_sum fun s _ ↦
    (hsum j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) s).mul_left _

/-- The open ball of radius `n + 1` contains the closed unit cube. -/
theorem cube_subset_ball :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Metric.ball 0 (n + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_lt' (by positivity)]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have := hx i
        rw [Set.mem_Icc] at this
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [this.1, this.2]
    _ = n := by simp
    _ < (n + 1) ^ 2 := by nlinarith

/-- **`Hᵏ(𝕋ⁿ)` through one bounded set**: for a bounded open `Ω` containing the closed unit cube,
`u ∈ Hᵏ(𝕋ⁿ)` iff the lift `ũ` lies in `W^{k,2}(Ω)`. -/
theorem memHs_iff_memWkp [NeZero n] {u : L²(𝕋)} {k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (Ω : Set 𝔼))
    (hΩ : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Ω) :
    MemHs (k : ℝ) u ↔ MemWkp volume Ω 2 k ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) :=
  ⟨fun hu ↦ memWkp_comp_toTorus_of_memHs hu hb, memHs_of_memWkp_comp_toTorus hΩ⟩

/-- **`Hᵏ(𝕋ⁿ)` is the periodic `W^{k,2}_loc`**: `u ∈ Hᵏ(𝕋ⁿ)` iff the lift `ũ` lies in `W^{k,2}(Ω)`
for every bounded open `Ω ⊆ ℝⁿ`. -/
theorem memHs_iff_forall_memWkp [NeZero n] (u : L²(𝕋)) (k : ℕ) :
    MemHs (k : ℝ) u ↔ ∀ Ω : Opens (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded (Ω : Set 𝔼) →
      MemWkp volume Ω 2 k ((u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) :=
  ⟨fun hu _ hb ↦ memWkp_comp_toTorus_of_memHs hu hb, fun h ↦
    memHs_of_memWkp_comp_toTorus (Ω := ⟨Metric.ball 0 (n + 1), Metric.isOpen_ball⟩)
      cube_subset_ball (h _ Metric.isBounded_ball)⟩

/-! ### The norm identity -/

/-- **The norm identity**: for `u ∈ Hᵏ(𝕋ⁿ)` and a bounded open `Ω` containing the unit cell
`(0, 1]ⁿ`,
`‖u‖²_{Hᵏ} = Σ_{j ≤ k} C(k, j) (2π)^{-2j} Σ_{s : Fin j → Fin n} ∫_{(0,1]ⁿ} |∂^{α(s)} ũ|²`,
`α(s) = multiIndexOf s`. The inner sum is `∫_{(0,1]ⁿ} ‖D^j ũ‖²` for the Frobenius norm of the
`j`-th weak differential. -/
theorem norm_sq_eq_sum_integral [NeZero n] {k : ℕ} (u : TorusSobolev (Fin n) k)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded (Ω : Set 𝔼))
    (hΩ : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioc (0 : ℝ) 1} ⊆ Ω) :
    ‖u‖ ^ 2 = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((2 * Real.pi) ^ (2 * j))⁻¹ *
      ∑ s : Fin j → Fin n, ∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
        ‖weakPartialDeriv volume Ω (multiIndexOf s)
          ((toL2 (Nat.cast_nonneg k) u : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) x‖ ^ 2 := by
  set f := toL2 (Nat.cast_nonneg k) u
  have hu : MemHs (k : ℝ) f := memHs_toL2 _ u
  have hcell : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable
  -- each weak derivative is the lift of an `L²` function with the expected coefficients
  have hG : ∀ j ≤ k, ∀ s : Fin j → Fin n,
      (Summable fun m ↦ ‖sym (multiIndexOf s) m‖ ^ 2 *
        ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2) ∧
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
        ‖weakPartialDeriv volume Ω (multiIndexOf s)
          ((f : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) x‖ ^ 2 =
        ∑' m, ‖sym (multiIndexOf s) m‖ ^ 2 *
          ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2 := by
    intro j hj s
    obtain ⟨G, hGc, hae⟩ := exists_weakPartialDeriv_ae_eq (memWkp_comp_toTorus_of_memHs hu hb)
      (fun β hβ i G h hG hh _ ↦ hstep_of_memHs hu β hβ i G h hG hh) j hj s
    have hsq : ∀ m, ‖mFourierCoeff (G : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2 =
        ‖sym (multiIndexOf s) m‖ ^ 2 * ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2 :=
      fun m ↦ by rw [hGc, norm_mul, mul_pow]
    refine ⟨by simpa [hsq] using (hasSum_sq_mFourierCoeff G).summable, ?_⟩
    rw [integral_congr_ae (g := fun x ↦ ‖((G : UnitAddTorus (Fin n) → ℂ) ∘ toTorus) x‖ ^ 2)
      ((ae_restrict_of_ae_restrict_of_subset hΩ hae).mono fun x hx ↦ by simp only [hx])]
    refine (setIntegral_cell_comp_toTorus
      (fun θ ↦ ‖(G : UnitAddTorus (Fin n) → ℂ) θ‖ ^ 2)).trans ?_
    rw [← (hasSum_sq_mFourierCoeff G).tsum_eq]
    simp only [hsq]
  set c : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * ((2 * Real.pi) ^ (2 * j))⁻¹
  calc ‖u‖ ^ 2 = ∑' m, ∑ j ∈ range (k + 1), ∑ s : Fin j → Fin n, c j *
        (‖sym (multiIndexOf s) m‖ ^ 2 * ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2) := by
        rw [norm_sq_eq]
        refine tsum_congr fun m ↦ ?_
        rw [← mFourierCoeff_toL2 (Nat.cast_nonneg k) u, rpow_bracket_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ = ∑ j ∈ range (k + 1), ∑ s : Fin j → Fin n, c j * ∑' m,
        (‖sym (multiIndexOf s) m‖ ^ 2 * ‖mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2) := by
        rw [Summable.tsum_finsetSum fun j hj ↦ summable_sum fun s _ ↦
          ((hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) s).1.mul_left _)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Summable.tsum_finsetSum fun s _ ↦
          ((hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) s).1.mul_left _)]
        exact Finset.sum_congr rfl fun s _ ↦ tsum_mul_left
    _ = _ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [(hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) s).2]

end TorusSobolev

end PDEResLib

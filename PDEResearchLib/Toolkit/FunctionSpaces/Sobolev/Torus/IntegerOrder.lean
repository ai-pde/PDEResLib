import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.WeakDeriv
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv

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
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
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
    exact ⟨u, fun m => by rw [sym_zero, one_mul], EventuallyEq.rfl⟩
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

/-! ### From `Hᵏ(𝕋ⁿ)` to `W^{k,2}` -/

/-! ### From `W^{k,2}` to `Hᵏ(𝕋ⁿ)` -/

/-- `⟨m⟩^{2k} = Σ_{j ≤ k} C(k, j) (2π)^{-2j} Σ_{s : Fin j → Fin n} |(2πim)^{α(s)}|²`. -/
private theorem rpow_bracket_eq_sum (k : ℕ) (m : Fin n → ℤ) :
    bracket m ^ (2 * (k : ℝ)) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
      ((2 * Real.pi) ^ (2 * j))⁻¹ * ∑ s : Fin j → Fin n, ‖sym (multiIndexOf s) m‖ ^ 2 := by
  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul,
    bracket_sq, add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ∑ s : Fin j → Fin n, ‖sym (multiIndexOf s) m‖ ^ 2 =
      (2 * Real.pi) ^ (2 * j) * normSq m ^ j := by
    calc ∑ s : Fin j → Fin n, ‖sym (multiIndexOf s) m‖ ^ 2
        = ∑ s : Fin j → Fin n, ∏ l, ‖2 * (Real.pi : ℂ) * Complex.I * (m (s l) : ℂ)‖ ^ 2 := by
          simp_rw [sym_multiIndexOf, norm_prod, ← Finset.prod_pow]
      _ = (∑ i, ‖2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)‖ ^ 2) ^ j :=
          (Fintype.sum_pow (fun i => ‖2 * (Real.pi : ℂ) * Complex.I * (m i : ℂ)‖ ^ 2) j).symm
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
  have hpart := exists_weakPartialDeriv_ae_eq h fun α _ i G h' hG hh hmem => by
    obtain ⟨G', hG', hae⟩ := exists_eq_comp_toTorus_of_hasWeakLineDeriv hΩ hh hmem
    exact ⟨G', fun m => by rw [hG', hG, sym_add_single]; ring, hae⟩
  have hsum : ∀ j ≤ k, ∀ s : Fin j → Fin n, Summable fun m =>
      ‖sym (multiIndexOf s) m‖ ^ 2 * ‖mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2 := by
    intro j hj s
    obtain ⟨G, hG, -⟩ := hpart j hj s
    simpa [hG, norm_mul, mul_pow] using (hasSum_sq_mFourierCoeff G).summable
  have hpt : ∀ m, bracket m ^ (2 * (k : ℝ)) * ‖mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2
      = ∑ j ∈ range (k + 1), ∑ s : Fin j → Fin n, (k.choose j : ℝ) *
        ((2 * Real.pi) ^ (2 * j))⁻¹ * (‖sym (multiIndexOf s) m‖ ^ 2 *
          ‖mFourierCoeff (u : UnitAddTorus (Fin n) → ℂ) m‖ ^ 2) := fun m => by
    rw [rpow_bracket_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  unfold MemHs
  simp_rw [hpt]
  exact summable_sum fun j hj => summable_sum fun s _ =>
    (hsum j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) s).mul_left _

/-- The open ball of radius `n + 1` contains the closed unit cube. -/
theorem cube_subset_ball :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ Metric.ball 0 (n + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_lt' (by positivity)]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have := hx i
        rw [Set.mem_Icc] at this
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [this.1, this.2]
    _ = n := by simp
    _ < (n + 1) ^ 2 := by nlinarith

/-! ### The norm identity -/

end TorusSobolev

end PDEResLib

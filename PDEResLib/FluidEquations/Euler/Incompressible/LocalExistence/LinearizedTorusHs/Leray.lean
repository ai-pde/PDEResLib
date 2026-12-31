import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.VectorField

/-!
# The Leray projector on `𝕋ᵈ`

Copied from `Galerkin/Tests/Problem104/Leray.lean`; declarations renamed.

* `leraySymbol i j k = δᵢⱼ − kᵢkⱼ/|k|²` (and `δᵢⱼ` at `k = 0`), a bounded multiplier;
* `leray : VectorField d s →L[ℂ] VectorField d s`, the Leray projector `ℙ` onto divergence-free
fields;
* `leray_leray`, `inner_leray_left`, `norm_leray_le`, `isDivFree_leray`, `leray_of_isDivFree`,
  `IsReal.leray`, `leray_mem_sigma`, `leray_incl`.

Every property comes from the per-mode formula `Σⱼ Lᵢⱼ(k) xⱼ = xᵢ − kᵢ (k·x)/|k|²`.
(Declarations are kept in the namespace `TorusSobolev.VHs`, next to the vector fields they act on.)
-/

noncomputable section

open MeasureTheory UnitAddTorus Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (normSq normSq_nonneg normSq_neg sq_le_normSq IsMultiplier VectorField)

variable {d : Type*} [Fintype d] {s t r : ℝ}

/-! ### The Leray projector -/

section Leray

variable [DecidableEq d]

/-- The Leray symbol `δᵢⱼ − kᵢkⱼ/|k|²` (`δᵢⱼ` at `k = 0`). -/
def leraySymbol (i j : d) (k : d → ℤ) : ℂ :=
  (if i = j then 1 else 0) - (if normSq k = 0 then 0 else (((k i : ℝ) * k j / normSq k : ℝ) : ℂ))

/-- The norm of `leraySymbol i j k` is bounded above by `1`. -/
private theorem norm_leraySymbol_le (i j : d) (k : d → ℤ) : ‖leraySymbol i j k‖ ≤ 1 := by
  by_cases hN : normSq k = 0
  · unfold leraySymbol; rw [ite_eq_left hN]; split_ifs <;> simp
  have hNpos : 0 < normSq k := lt_of_le_of_ne (normSq_nonneg k) (Ne.symm hN)
  have e : leraySymbol i j k =
      (((if i = j then 1 else 0) - (k i : ℝ) * k j / normSq k : ℝ) : ℂ) := by
    unfold leraySymbol; rw [ite_eq_right hN]; split_ifs <;> push_cast <;> ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have h1 : 0 ≤ (k i : ℝ) * k i / normSq k := by
      rw [← sq]; positivity
    have h2 : (k i : ℝ) * k i / normSq k ≤ 1 := by
      rw [div_le_one hNpos, ← sq]; exact sq_le_normSq k i
    rw [abs_le]; constructor <;> linarith
  · rw [ite_eq_right hij, zero_sub, abs_neg, abs_div, abs_of_pos hNpos, div_le_one hNpos]
    have h : |(k i : ℝ) * k j| ≤ |normSq k| := by
      rw [abs_le_iff_mul_self_le]
      have := mul_le_mul (sq_le_normSq k i) (sq_le_normSq k j) (sq_nonneg _) (normSq_nonneg k)
      nlinarith
    rwa [abs_of_pos hNpos] at h

/-- The Leray projection symbol is a Sobolev multiplier of norm at most one at fixed regularity.
-/
theorem isMultiplier_leraySymbol (i j : d) : IsMultiplier (leraySymbol i j) s s 1 :=
  IsMultiplier.of_bounded zero_le_one (norm_leraySymbol_le i j) s

/-- `leraySymbol j i k` equals `leraySymbol i j k`. -/
private theorem leraySymbol_comm (i j : d) (k : d → ℤ) : leraySymbol j i k = leraySymbol i j k := by
  unfold leraySymbol
  congr 1
  · by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [mul_comm ((k j : ℤ) : ℝ)]

/-- The complex conjugate of `leraySymbol i j k` equals `leraySymbol j i k`. -/
private theorem conj_leraySymbol (i j : d) (k : d → ℤ) : conj (leraySymbol i j k) = leraySymbol j i
    k := by
  rw [leraySymbol_comm]
  unfold leraySymbol
  split_ifs <;> simp

/-- `leraySymbol i j (-k)` equals `leraySymbol i j k`. -/
private theorem leraySymbol_neg (i j : d) (k : d → ℤ) : leraySymbol i j (-k) = leraySymbol i j k :=
    by
  simp [leraySymbol, normSq_neg]

/-- `∑ j, leraySymbol i j k * x j` equals `x i - if normSq k = 0 then 0 else (k i : ℂ) * (∑ j, (k
j : ℂ) * x j) / (normSq k : ℂ)`. -/
private theorem sum_leraySymbol_mul (k : d → ℤ) (x : d → ℂ) (i : d) :
    ∑ j, leraySymbol i j k * x j =
      x i - if normSq k = 0 then 0 else (k i : ℂ) * (∑ j, (k j : ℂ) * x j) / (normSq k : ℂ) := by
  by_cases hN : normSq k = 0
  · simp [leraySymbol, hN]
  · simp only [leraySymbol, hN, ite_false, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring

/-- `∑ i, (k i : ℂ) * ∑ j, leraySymbol i j k * x j` vanishes. -/
private theorem sum_mul_sum_leraySymbol (k : d → ℤ) (x : d → ℂ) :
    ∑ i, (k i : ℂ) * ∑ j, leraySymbol i j k * x j = 0 := by
  simp_rw [sum_leraySymbol_mul]
  by_cases hN : normSq k = 0
  · have hk : ∀ i, (k i : ℂ) = 0 := by
      intro i
      have h1 := sq_le_normSq k i
      rw [hN] at h1
      have h2 : (k i : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
      exact_mod_cast h2
    simp [hk]
  · simp only [hN, ite_false, mul_sub, Finset.sum_sub_distrib]
    have hN' : (normSq k : ℂ) ≠ 0 := by exact_mod_cast hN
    have hNs : (normSq k : ℂ) = ∑ i, (k i : ℂ) ^ 2 := by simp [normSq]
    rw [sub_eq_zero]
    set S := ∑ j, (k j : ℂ) * x j
    rw [Finset.sum_congr rfl (fun i _ ↦ show (k i : ℂ) * ((k i : ℂ) * S / (normSq k : ℂ)) =
      (k i : ℂ) ^ 2 * (S / (normSq k : ℂ)) by ring), ← Finset.sum_mul, ← hNs,
      mul_div_cancel₀ _ hN']

/-- If `∑ j, (k j : ℂ) * x j = 0`, then `∑ j, leraySymbol i j k * x j` equals `x i`. -/
private theorem sum_leraySymbol_mul_of_div (k : d → ℤ) (x : d → ℂ) (i : d)
    (hx : ∑ j, (k j : ℂ) * x j = 0) : ∑ j, leraySymbol i j k * x j = x i := by
  rw [sum_leraySymbol_mul, hx]
  simp

/-- The Leray projector `ℙ` onto divergence-free fields. -/
def leray : VectorField d s →L[ℂ] VectorField d s :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : d ↦ TorusSobolev d s)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j, (TorusSobolev.mult (leraySymbol i j) (isMultiplier_leraySymbol (s := s) i j)).comp
          (component j))

/-- `component i (leray u)` expands as the sum `∑ j, TorusSobolev.mult (leraySymbol i j)
(isMultiplier_leraySymbol (s := s) i j) (component j u)`. -/
private theorem comp_leray (u : VectorField d s) (i : d) : component i (leray u) =
    ∑ j, TorusSobolev.mult (leraySymbol i j) (isMultiplier_leraySymbol (s := s) i j) (component j u)
        := by
  change (∑ j, (TorusSobolev.mult (leraySymbol i j) (isMultiplier_leraySymbol (s := s) i j)).comp
    (component j)) u = _
  rw [sum_apply]
  rfl

/-- `coeff (leray u) i k` expands as the sum `∑ j, leraySymbol i j k * coeff u j k`. -/
@[simp] theorem coeff_leray (u : VectorField d s) (i : d) (k : d → ℤ) :
    coeff (leray u) i k = ∑ j, leraySymbol i j k * coeff u j k := by
  rw [coeff, comp_leray, ← TorusSobolev.coeffCLM_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ TorusSobolev.coeff_mult _ _ _ k

/-- `leray (leray u)` equals `leray u`. -/
theorem leray_leray (u : VectorField d s) : leray (leray u) = leray u := by
  refine ext_coeff fun i k ↦ ?_
  rw [coeff_leray]
  simp only [coeff_leray]
  exact sum_leraySymbol_mul_of_div k _ i (sum_mul_sum_leraySymbol k _)

/-- `⟪leray u, v⟫_ℂ` equals `⟪u, leray v⟫_ℂ`. -/
theorem inner_leray_left (u v : VectorField d s) : ⟪leray u, v⟫_ℂ = ⟪u, leray v⟫_ℂ := by
  rw [inner_eq, inner_eq]
  simp_rw [comp_leray, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TorusSobolev.inner_mult_left]
  congr 1
  exact TorusSobolev.ext fun k ↦ by rw [TorusSobolev.coeff_mult, TorusSobolev.coeff_mult,
      conj_leraySymbol]

/-- The norm of `leray u` is bounded above by the norm of `u`. -/
theorem norm_leray_le (u : VectorField d s) : ‖leray u‖ ≤ ‖u‖ := by
  have h1 : ⟪leray u, u - leray u⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_leray_left u (leray u), leray_leray, inner_leray_left u u, sub_self]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h1
  rw [add_sub_cancel] at h2
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [h2]
  linarith [mul_self_nonneg ‖u - leray u‖]

/-- `leray u` is divergence-free. -/
theorem isDivFree_leray (u : VectorField d s) : IsDivFree (leray u) := by
  intro k
  simp only [coeff_leray]
  exact sum_mul_sum_leraySymbol k _

/-- If `u` is divergence-free, then `leray u` equals `u`. -/
theorem leray_of_isDivFree {u : VectorField d s} (hu : IsDivFree u) : leray u = u :=
  ext_coeff fun i k ↦ by rw [coeff_leray]; exact sum_leraySymbol_mul_of_div k _ i (hu k)

/-- The Leray projection preserves reality of a Sobolev vector field. -/
theorem IsReal.leray {u : VectorField d s} (hu : IsReal u) : IsReal (leray u) := by
  intro i k
  rw [coeff_leray, coeff_leray, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [leraySymbol_neg, hu j k, map_mul, conj_leraySymbol, leraySymbol_comm]

/-- If `u` is real, then `leray u` belongs to `solenoidal d s`. -/
theorem leray_mem_sigma {u : VectorField d s} (hu : IsReal u) : leray u ∈ solenoidal d s :=
  ⟨IsReal.leray hu, isDivFree_leray u⟩

/-- If `t ≤ s`, then `leray (inclusion h u)` equals `inclusion h (leray u)`. -/
theorem leray_incl (h : t ≤ s) (u : VectorField d s) : leray (inclusion h u) = inclusion h (leray u)
    :=
  ext_coeff fun i k ↦ by simp only [coeff_leray, coeff_inclusion]

end Leray

end FluidEquations.IncompressibleTorus

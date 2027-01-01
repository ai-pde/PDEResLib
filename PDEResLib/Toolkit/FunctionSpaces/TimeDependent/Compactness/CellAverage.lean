import Mathlib.MeasureTheory.Function.Floor
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Continuous

/-!
# Averages over the cells of a uniform partition of a time interval

Let `a < b` and `N ≥ 1`. The interval `(a, b]` is the disjoint union of the `N` cells
`(x_k, x_{k+1}]`, `x_k = a + k (b - a)/N`, of length `δ = (b - a)/N`. For `f : ℝ → E` the
**cell average** `cellAverage a b N f` is the piecewise constant function equal on each cell to the
mean `δ⁻¹ ∫_{x_k}^{x_{k+1}} f` of `f` over that cell (a conditional expectation onto a finite
partition). It is the approximation used in the proof of the Aubin–Lions–Simon compactness theorem
(`Compactness/Criterion.lean`, `Compactness/Theorem.lean`):

* it is a contraction of `Lᵖ(a, b; E)`, `1 ≤ p < ∞` (`eLpNorm_cellAverage_le`);
* it commutes with continuous linear maps (`map_cellAverage`);
* its values are means `δ⁻¹ ∫_{x_k}^{x_{k+1}} f`, bounded by `δ⁻¹ ∫_a^b ‖f‖`
  (`norm_cellMean_le`);
* if `u` has a weak derivative `g ∈ L¹(a, b; E)`, then
  `‖u - cellAverage u‖_{Lᵖ(a, b)} ≤ δ^{1/p} ∫_a^b ‖g‖` (`eLpNorm_sub_cellAverage_le`), a
  Poincaré inequality on the cells, uniform for `g` bounded in `L¹`.

## Main definitions

* `TimeDependent.cellPoint a b N k = a + k (b - a)/N`, `TimeDependent.cell a b N k` (the cell
  `(x_k, x_{k+1}]`), `TimeDependent.cellIndex a b N t` (the index of the cell containing `t`).
* `TimeDependent.cellMean a b N f k`: the mean of `f` over the `k`-th cell.
* `TimeDependent.cellAverage a b N f t = cellMean a b N f (cellIndex a b N t)`.

## Implementation notes

* The cells are half-open, so they partition `(a, b]` exactly; `volume.restrict (Ioo a b)` and
  `volume.restrict (Ioc a b)` are equal, so integrals over `(a, b)` split into sums over cells
  (`lintegral_Ioc_eq_sum_cell`, `eLpNorm_rpow_eq_sum_cell`).
* Outside `(a, b]` (and for `N = 0`) the definitions return junk values, never used.
-/

open MeasureTheory Set Filter
open scoped ENNReal Interval

noncomputable section

namespace PDEResLib

namespace TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {N k : ℕ}

/-! ### The uniform partition -/

/-- The `k`-th node `a + k (b - a)/N` of the uniform partition of `[a, b]` into `N` cells. -/
def cellPoint (a b : ℝ) (N k : ℕ) : ℝ := a + k * ((b - a) / N)

/-- The `k`-th cell `(x_k, x_{k+1}]` of the uniform partition of `(a, b]` into `N` cells. -/
def cell (a b : ℝ) (N k : ℕ) : Set ℝ := Ioc (cellPoint a b N k) (cellPoint a b N (k + 1))

/-- The index `k` of the cell `(x_k, x_{k+1}]` containing `t ∈ (a, b]`. -/
def cellIndex (a b : ℝ) (N : ℕ) (t : ℝ) : ℕ := ⌈(t - a) / ((b - a) / N)⌉₊ - 1

/-- The mean `δ⁻¹ ∫_{x_k}^{x_{k+1}} f` of `f` over the `k`-th cell, `δ = (b - a)/N`. -/
def cellMean (a b : ℝ) (N : ℕ) (f : ℝ → E) (k : ℕ) : E :=
  ((b - a) / N)⁻¹ • ∫ s in cellPoint a b N k..cellPoint a b N (k + 1), f s

/-- The **cell average** of `f`: the piecewise constant function equal on each cell of the uniform
partition of `(a, b]` into `N` cells to the mean of `f` over that cell. -/
def cellAverage (a b : ℝ) (N : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  cellMean a b N f (cellIndex a b N t)

/-- The first division point is `a`. -/
theorem cellPoint_zero : cellPoint a b N 0 = a := by simp [cellPoint]

/-- The last division point is `b`. -/
theorem cellPoint_self (hN : N ≠ 0) : cellPoint a b N N = b := by
  simp only [cellPoint]
  field_simp
  ring

/-- Consecutive division points differ by `(b - a) / N`. -/
theorem cellPoint_succ_sub (k : ℕ) :
    cellPoint a b N (k + 1) - cellPoint a b N k = (b - a) / N := by
  simp only [cellPoint]; push_cast; ring

/-- The division points are increasing. -/
theorem cellPoint_mono (hab : a ≤ b) : Monotone (cellPoint a b N) := fun k l hkl ↦ by
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hkl)
    (div_nonneg (sub_nonneg.2 hab) (Nat.cast_nonneg N))
  simp only [cellPoint]
  linarith

/-- Each cell is contained in `(a, b]`. -/
theorem cell_subset_Ioc (hab : a ≤ b) (hN : N ≠ 0) (hk : k < N) : cell a b N k ⊆ Ioc a b := by
  refine Ioc_subset_Ioc ?_ ?_
  · simpa [cellPoint_zero] using cellPoint_mono (N := N) hab (Nat.zero_le k)
  · simpa [cellPoint_self hN] using cellPoint_mono (N := N) hab (Nat.succ_le_of_lt hk)

/-- The cells are measurable. -/
theorem measurableSet_cell : MeasurableSet (cell a b N k) := measurableSet_Ioc

/-- Each cell has length `(b - a) / N`. -/
theorem volume_cell : volume (cell a b N k) = ENNReal.ofReal ((b - a) / N) := by
  rw [cell, Real.volume_Ioc, cellPoint_succ_sub]

/-- The cell index of a point of the `k`-th cell is `k`. -/
theorem cellIndex_eq_of_mem (hab : a < b) (hN : N ≠ 0) {t : ℝ} (ht : t ∈ cell a b N k) :
    cellIndex a b N t = k := by
  have hδ : 0 < (b - a) / N :=
    div_pos (sub_pos.2 hab) (by exact_mod_cast Nat.pos_of_ne_zero hN)
  obtain ⟨h1, h2⟩ := ht
  simp only [cellPoint] at h1 h2
  have hc : ⌈(t - a) / ((b - a) / N)⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), Nat.succ_sub_one, lt_div_iff₀ hδ,
      div_le_iff₀ hδ]
    push_cast at h2 ⊢
    constructor <;> linarith
  simp [cellIndex, hc]

/-- Every `t ∈ (a, b]` lies in the cell of index `cellIndex a b N t < N`. -/
theorem cellIndex_lt_and_mem (hab : a < b) (hN : N ≠ 0) {t : ℝ} (ht : t ∈ Ioc a b) :
    cellIndex a b N t < N ∧ t ∈ cell a b N (cellIndex a b N t) := by
  set δ := (b - a) / N with hδdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hδ : 0 < δ := div_pos (sub_pos.2 hab) hNpos
  set x := (t - a) / δ with hx
  have hx0 : 0 < x := div_pos (sub_pos.2 ht.1) hδ
  have hxN : x ≤ N := by
    rw [hx, div_le_iff₀ hδ, hδdef, mul_div_cancel₀ _ hNpos.ne']
    linarith [ht.2]
  have hn1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
  have hidx : cellIndex a b N t = ⌈x⌉₊ - 1 := rfl
  refine ⟨by have := Nat.ceil_le.2 hxN; omega, ?_⟩
  have hc : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hc' : ((⌈x⌉₊ - 1 + 1 : ℕ) : ℝ) = ⌈x⌉₊ := by rw [Nat.sub_add_cancel hn1]
  have h1 : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hx0.le]
  have h2 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  rw [hidx, cell, cellPoint, cellPoint, hc, hc', ← hδdef]
  rw [hx, lt_div_iff₀ hδ] at h1
  rw [hx, div_le_iff₀ hδ] at h2
  constructor <;> linarith

/-- On a cell, the cell average is the mean over that cell. -/
theorem cellAverage_eq_of_mem (hab : a < b) (hN : N ≠ 0) (f : ℝ → E) {t : ℝ}
    (ht : t ∈ cell a b N k) : cellAverage a b N f t = cellMean a b N f k := by
  rw [cellAverage, cellIndex_eq_of_mem hab hN ht]

/-- The index of the cell that contains `t` is measurable in `t`. -/
theorem measurable_cellIndex : Measurable (cellIndex a b N) :=
  (measurable_of_countable fun n : ℕ ↦ n - 1).comp
    ((measurable_id.sub_const a).div_const _).nat_ceil

/-- The cell average is strongly measurable. -/
theorem stronglyMeasurable_cellAverage (f : ℝ → E) :
    StronglyMeasurable (cellAverage a b N f) :=
  (StronglyMeasurable.of_discrete (f := cellMean a b N f)).comp_measurable measurable_cellIndex

/-! ### Splitting integrals over the cells -/

/-- The lower Lebesgue integral over `(a, b]` is the sum of the integrals over the cells. -/
theorem lintegral_Ioc_eq_sum_cell (hab : a ≤ b) (hN : N ≠ 0) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioc a b, φ t = ∑ k ∈ Finset.range N, ∫⁻ t in cell a b N k, φ t := by
  have key : ∀ n : ℕ, ∫⁻ t in Ioc a (cellPoint a b N n), φ t =
      ∑ k ∈ Finset.range n, ∫⁻ t in cell a b N k, φ t := by
    intro n
    induction n with
    | zero => simp [cellPoint_zero]
    | succ n ih =>
      have h0 : a ≤ cellPoint a b N n := by
        simpa [cellPoint_zero] using cellPoint_mono (N := N) hab (Nat.zero_le n)
      rw [Finset.sum_range_succ, ← ih, cell, ← lintegral_union measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc h0
        (cellPoint_mono hab (Nat.le_succ n))]
  simpa [cellPoint_self hN] using key N

omit [NormedSpace ℝ E] in
/-- For `0 < p < ∞`, `‖h‖_{Lᵖ(a, b)}^p` is the sum over the cells of `‖h‖_{Lᵖ(cell)}^p`. -/
theorem eLpNorm_rpow_eq_sum_cell (hab : a ≤ b) (hN : N ≠ 0) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {h : ℝ → E} (hh : AEStronglyMeasurable h (volume.restrict (Ioo a b))) :
    eLpNorm h p (volume.restrict (Ioo a b)) ^ p.toReal =
      ∑ k ∈ Finset.range N, eLpNorm h p (volume.restrict (cell a b N k)) ^ p.toReal := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hh' : AEStronglyMeasurable h (volume.restrict (Ioc a b)) := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hh, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hq, ENNReal.rpow_one, restrict_Ioo_eq_restrict_Ioc,
    lintegral_Ioc_eq_sum_cell hab hN _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hh'.mono_measure (Measure.restrict_mono
      (cell_subset_Ioc hab hN (Finset.mem_range.1 hk)) le_rfl)), ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hq, ENNReal.rpow_one]

/-! ### Cell means -/

/-- A continuous linear map commutes with the mean over a cell. -/
theorem map_cellMean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [CompleteSpace E]
    (L : E →L[ℝ] F) {f : ℝ → E}
    (hf : IntervalIntegrable f volume (cellPoint a b N k) (cellPoint a b N (k + 1))) :
    L (cellMean a b N f k) = cellMean a b N (fun s ↦ L (f s)) k := by
  rw [cellMean, cellMean, L.map_smul, L.intervalIntegral_comp_comm hf]

/-- A continuous linear map commutes with the cell average on `(a, b]`. -/
theorem map_cellAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [CompleteSpace E]
    (hab : a < b) (hN : N ≠ 0) (L : E →L[ℝ] F) {f : ℝ → E} (hf : IntegrableOn f (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioc a b) :
    L (cellAverage a b N f t) = cellAverage a b N (fun s ↦ L (f s)) t := by
  obtain ⟨hlt, -⟩ := cellIndex_lt_and_mem hab hN ht
  refine map_cellMean L ?_
  have hf' : IntegrableOn f (Ioc a b) := by rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (cellPoint_mono hab.le (Nat.le_succ _))).2 (hf'.mono_set (cell_subset_Ioc hab.le hN hlt))

/-- The means over the cells are bounded by `δ⁻¹ ∫_a^b ‖f‖`. -/
theorem norm_cellMean_le (hab : a < b) (hN : N ≠ 0) (hk : k < N) {f : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) :
    ‖cellMean a b N f k‖ ≤ ((b - a) / N)⁻¹ * ∫ s in Ioo a b, ‖f s‖ := by
  have hδ : 0 ≤ ((b - a) / N)⁻¹ := inv_nonneg.2 (div_nonneg (sub_nonneg.2 hab.le) (by positivity))
  rw [cellMean, norm_smul, Real.norm_of_nonneg hδ]
  gcongr
  rw [intervalIntegral.integral_of_le (cellPoint_mono hab.le (Nat.le_succ _))]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo]
  have hf' : IntegrableOn f (Ioc a b) := by
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
  exact setIntegral_mono_set hf'.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (cell_subset_Ioc hab.le hN hk))

/-! ### The cell average is a contraction of `Lᵖ` -/

/-- The cell average is constant almost everywhere on each cell. -/
theorem cellAverage_ae_eq (hab : a < b) (hN : N ≠ 0) (f : ℝ → E) :
    cellAverage a b N f =ᵐ[volume.restrict (cell a b N k)] fun _ ↦ cellMean a b N f k :=
  (ae_restrict_mem measurableSet_cell).mono fun _ ht ↦ cellAverage_eq_of_mem hab hN f ht

omit [NormedSpace ℝ E] in
/-- A function that is almost everywhere strongly measurable on `(a, b)` is so on each cell. -/
theorem aestronglyMeasurable_restrict_cell (hab : a ≤ b) (hN : N ≠ 0) (hk : k < N) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable f (volume.restrict (cell a b N k)) := by
  rw [restrict_Ioo_eq_restrict_Ioc] at hf
  exact hf.mono_set (cell_subset_Ioc hab hN hk)

/-- On one cell, the constant function equal to the mean of `f` has `Lᵖ` norm at most that of
`f` (`1 ≤ p < ∞`; Hölder's inequality on the cell). -/
theorem eLpNorm_cellMean_le (hab : a < b) (hN : N ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (cell a b N k))) :
    eLpNorm (fun _ : ℝ ↦ cellMean a b N f k) p (volume.restrict (cell a b N k)) ≤
      eLpNorm f p (volume.restrict (cell a b N k)) := by
  set δ := (b - a) / N with hδdef
  have hδ : 0 < δ := div_pos (sub_pos.2 hab) (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hν : volume.restrict (cell a b N k) univ = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply_univ, volume_cell]
  have hδ0 : ENNReal.ofReal δ ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hδ
  have hδt : ENNReal.ofReal δ ≠ ∞ := ENNReal.ofReal_ne_top
  set ν := volume.restrict (cell a b N k)
  have h1 : ‖cellMean a b N f k‖ₑ ≤ ENNReal.ofReal δ⁻¹ * eLpNorm f 1 ν := by
    rw [cellMean, eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hδ.le),
      eLpNorm_one_eq_lintegral_eNorm (by fun_prop),
      intervalIntegral.integral_of_le (cellPoint_mono hab.le (Nat.le_succ _))]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hf
  rw [hν] at h2
  rw [eLpNorm_const' _ hp0 hp, hν]
  calc ‖cellMean a b N f k‖ₑ * ENNReal.ofReal δ ^ (1 / p.toReal)
      ≤ ENNReal.ofReal δ⁻¹ * (eLpNorm f p ν *
          ENNReal.ofReal δ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) *
          ENNReal.ofReal δ ^ (1 / p.toReal) := by
        gcongr; exact h1.trans (by gcongr)
    _ = eLpNorm f p ν * (ENNReal.ofReal δ⁻¹ *
          (ENNReal.ofReal δ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) *
            ENNReal.ofReal δ ^ (1 / p.toReal))) := by ring
    _ = eLpNorm f p ν := by
        rw [← ENNReal.rpow_add _ _ hδ0 hδt, ENNReal.toReal_one, sub_add_cancel, div_one,
          ENNReal.rpow_one, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), inv_mul_cancel₀ hδ.ne',
          ENNReal.ofReal_one, mul_one]

/-- **The cell average is a contraction of `Lᵖ(a, b; E)`**, `1 ≤ p < ∞`. -/
theorem eLpNorm_cellAverage_le (hab : a < b) (hN : N ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b))) :
    eLpNorm (cellAverage a b N f) p (volume.restrict (Ioo a b)) ≤
      eLpNorm f p (volume.restrict (Ioo a b)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.rpow_le_rpow_iff hq, eLpNorm_rpow_eq_sum_cell hab.le hN hp0 hp
      (stronglyMeasurable_cellAverage _).aestronglyMeasurable,
    eLpNorm_rpow_eq_sum_cell hab.le hN hp0 hp hf]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  gcongr
  rw [eLpNorm_congr_ae (cellAverage_ae_eq hab hN f)]
  exact eLpNorm_cellMean_le hab hN hp1 hp
    (aestronglyMeasurable_restrict_cell hab.le hN (Finset.mem_range.1 hk) hf)

/-! ### Poincaré inequality on the cells -/

/-- If `g ∈ L¹(a, b; E)` is a weak derivative of `u` on `(a, b)`, then
`‖u t - cellMean a b N u k‖ ≤ ∫ ‖g‖` (integral over the `k`-th cell) for a.e. `t` in that cell. -/
theorem ae_eNorm_sub_cellMean_le [CompleteSpace E] (hab : a < b) (hN : N ≠ 0) (hk : k < N)
    {u g : ℝ → E} (hu : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u 1 g)
    (hg : IntegrableOn g (Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (cell a b N k),
      ‖u t - cellMean a b N u k‖ₑ ≤ ∫⁻ s in cell a b N k, ‖g s‖ₑ := by
  obtain ⟨ũ, hcont, hae, hFTC⟩ := hu.exists_continuousOn_Icc hab hg
  have hδ : 0 < (b - a) / N :=
    div_pos (sub_pos.2 hab) (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hsub := cell_subset_Ioc hab.le hN hk
  have hxy : cellPoint a b N k ≤ cellPoint a b N (k + 1) := cellPoint_mono hab.le (Nat.le_succ _)
  rw [restrict_Ioo_eq_restrict_Ioc] at hae
  have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
  have hgk : IntegrableOn g (cell a b N k) :=
    IntegrableOn.mono_set (by rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]) hsub
  have hii : IntervalIntegrable u volume (cellPoint a b N k) (cellPoint a b N (k + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 <|
      (((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).mono_set hsub).congr hae'
  filter_upwards [hae', ae_restrict_mem measurableSet_cell] with t hut ht
  have hbound : ∀ᵐ s, s ∈ Ι (cellPoint a b N k) (cellPoint a b N (k + 1)) →
      ‖u t - u s‖ ≤ ∫ τ in cell a b N k, ‖g τ‖ := by
    rw [uIoc_of_le hxy]
    filter_upwards [(ae_restrict_iff' measurableSet_cell).1 hae'] with s hus hs
    rw [← hut, ← hus hs, hFTC s (Ioc_subset_Icc_self (hsub hs)) t (Ioc_subset_Icc_self (hsub ht))]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <|
      setIntegral_mono_set hgk.norm (.of_forall fun _ ↦ norm_nonneg _) <| .of_forall fun x hx ↦
        ⟨(le_inf hs.1.le ht.1.le).trans_lt hx.1, hx.2.trans (sup_le hs.2 ht.2)⟩
  have heq : u t - cellMean a b N u k = ((b - a) / N)⁻¹ •
      ∫ s in cellPoint a b N k..cellPoint a b N (k + 1), (u t - u s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hii, intervalIntegral.integral_const,
      cellPoint_succ_sub, smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul, cellMean]
  rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hgk, heq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
  refine ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hδ).2 ?_)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound).trans_eq ?_
  rw [cellPoint_succ_sub, abs_of_pos hδ, mul_comm]

/-- `∑ xₖ ^ r ≤ (∑ xₖ) ^ r` in `[0, ∞]` for `1 ≤ r`. -/
private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) : ∑ k ∈ s, x k ^ r ≤ (∑ k ∈ s, x k) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (by gcongr : _ ≤ _).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

/-- **Poincaré inequality on the cells**: if `g ∈ L¹(a, b; E)` is a weak derivative of `u` on
`(a, b)`, then for `1 ≤ p < ∞`,
`‖u - cellAverage a b N u‖_{Lᵖ(a, b)} ≤ ((b - a)/N)^{1/p} ∫_a^b ‖g‖`. -/
theorem eLpNorm_sub_cellAverage_le [CompleteSpace E] (hab : a < b) (hN : N ≠ 0) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) {u g : ℝ → E}
    (hu : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u 1 g) (hg : IntegrableOn g (Ioo a b)) :
    eLpNorm (u - cellAverage a b N u) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) / N) ^ p.toReal⁻¹ * ∫⁻ t in Ioo a b, ‖g t‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo a b)) := by
    obtain ⟨ũ, hcont, hae, -⟩ := hu.exists_continuousOn_Icc hab hg
    exact ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).congr hae
  have hm := hum.sub (stronglyMeasurable_cellAverage (a := a) (b := b) (N := N)
    u).aestronglyMeasurable
  rw [← ENNReal.rpow_le_rpow_iff hq, eLpNorm_rpow_eq_sum_cell hab.le hN hp0 hp hm,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne']
  calc ∑ k ∈ Finset.range N,
        eLpNorm (u - cellAverage a b N u) p (volume.restrict (cell a b N k)) ^ p.toReal
      ≤ ∑ k ∈ Finset.range N,
          ENNReal.ofReal ((b - a) / N) * (∫⁻ t in cell a b N k, ‖g t‖ₑ) ^ p.toReal := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_range.1 hk
        rw [mul_comm, ← ENNReal.rpow_inv_rpow hq.ne' (ENNReal.ofReal _),
          ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← volume_cell (k := k),
          ← Measure.restrict_apply_univ, ← smul_eq_mul]
        gcongr
        refine eLpNorm_le_of_ae_eNorm_bound
          (aestronglyMeasurable_restrict_cell hab.le hN hk' hm) ?_
        filter_upwards [ae_eNorm_sub_cellMean_le hab hN hk' hu hg, cellAverage_ae_eq hab hN u]
          with t h1 h2
        rwa [Pi.sub_apply, h2]
    _ ≤ ENNReal.ofReal ((b - a) / N) * (∫⁻ t in Ioo a b, ‖g t‖ₑ) ^ p.toReal := by
        rw [← Finset.mul_sum, restrict_Ioo_eq_restrict_Ioc, lintegral_Ioc_eq_sum_cell hab.le hN]
        gcongr
        exact sum_rpow_le_rpow_sum _ _ (by simpa using ENNReal.toReal_mono hp hp1)

end TimeDependent

end PDEResLib

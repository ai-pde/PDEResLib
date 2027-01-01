import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Duality of `L^p` spaces: every functional on `L^p` is an `L^q` pairing

For a finite measure `μ`, `1 < p < ∞` and `1/p + 1/q = 1`, every bounded linear functional
`Λ : L^p(μ) → ℝ` is of the form `Λ f = ∫ f g dμ` for a (unique) `g ∈ L^q(μ)` (Riesz
representation for `L^p`, Evans Appendix D / Brezis Theorem 4.11). The proof is the classical
Radon–Nikodym argument:

* `s ↦ Λ(1_s)` is a signed measure (`functionalMeasure`), absolutely continuous w.r.t. `μ`;
* its Radon–Nikodym derivative `g` (`repFun`) satisfies `Λ(1_s) = ∫_s g` for every measurable `s`,
  hence `Λ f = ∫ f g` for all bounded measurable `f` (`apply_eq_integral_of_bounded`);
* the **duality bound** `‖g‖_{L^q} ≤ ‖Λ‖` follows by testing against the bounded functions
  `sign(g)·min(|g|,N)^{q−1}` (`eLpNorm_le_of_forall_integral_mul_le`), so `g ∈ L^q`;
* density of bounded functions in `L^p` gives `Λ f = ∫ f g` for all `f ∈ L^p`
  (`apply_eq_integral`, `exists_Lq_rep`).

The duality-norm lemma `eLpNorm_le_of_forall_integral_mul_le` is independent of `Λ` and reusable:
an integrable `g` with `|∫ f g| ≤ C ‖f‖_{L^p}` for all bounded measurable `f` lies in `L^q` with
`‖g‖_{L^q} ≤ C`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LpDuality

variable {α : Type*}

/-! ### The duality-norm lemma -/

/-- The bounded test function `sign(g) · (min |g| N)^t` (with `sign(g) = g/|g|`, `0` at `g = 0`). -/
def dualTest (g : α → ℝ) (t N : ℝ) (x : α) : ℝ := (g x / |g x|) * (min |g x| N) ^ t

/-- The dual test function is measurable. -/
theorem measurable_dualTest [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) (t N : ℝ) :
    Measurable (dualTest g t N) :=
  (hg.div (continuous_abs.measurable.comp hg)).mul
    (((continuous_abs.measurable.comp hg).min measurable_const).pow_const t)

/-- The sign `a / |a|` is bounded by `1`. -/
theorem abs_div_abs_le_one (a : ℝ) : abs (a / abs a) ≤ 1 := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr h)]

/-- The truncated modulus is nonnegative. -/
theorem trunc_nonneg (g : α → ℝ) {N : ℝ} (hN : 0 ≤ N) (x : α) : 0 ≤ min |g x| N :=
  le_min (abs_nonneg _) hN

/-- The dual test function is bounded by a power of the truncated modulus. -/
theorem abs_dualTest_le_trunc_rpow (g : α → ℝ) (t : ℝ) {N : ℝ} (hN : 0 ≤ N) (x : α) :
    |dualTest g t N x| ≤ (min |g x| N) ^ t := by
  unfold dualTest
  rw [abs_mul]
  calc abs (g x / abs (g x)) * |(min |g x| N) ^ t| ≤ 1 * |(min |g x| N) ^ t| :=
        mul_le_mul_of_nonneg_right (abs_div_abs_le_one _) (abs_nonneg _)
    _ = (min |g x| N) ^ t := by
        rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (trunc_nonneg g hN x) _)]

/-- The dual test function is bounded by `N^t`. -/
theorem abs_dualTest_le (g : α → ℝ) {t N : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) (x : α) :
    |dualTest g t N x| ≤ N ^ t :=
  (abs_dualTest_le_trunc_rpow g t hN x).trans
    (Real.rpow_le_rpow (trunc_nonneg g hN x) (min_le_right _ _) ht)

/-- `dualTest g t N · g = |g| · (min |g| N)^t`. -/
theorem dualTest_mul (g : α → ℝ) (t N : ℝ) (x : α) :
    dualTest g t N x * g x = |g x| * (min |g x| N) ^ t := by
  unfold dualTest
  rcases eq_or_ne (g x) 0 with h | h
  · simp [h]
  · have : g x / |g x| * g x = |g x| := by
      rw [div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.mpr h), abs_mul_abs_self]
    rw [mul_right_comm, this]

/-- `(min |g| N)^q ≤ |g| · (min |g| N)^(q-1)` for `q ≥ 1`. -/
theorem trunc_rpow_le (g : α → ℝ) {q : ℝ} (hq : 1 ≤ q) {N : ℝ} (hN : 0 ≤ N) (x : α) :
    (min |g x| N) ^ q ≤ |g x| * (min |g x| N) ^ (q - 1) := by
  have hm := trunc_nonneg g hN x
  rcases eq_or_lt_of_le hm with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg le_rfl _)
  · calc (min |g x| N) ^ q = (min |g x| N) * (min |g x| N) ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring]
          rw [Real.rpow_add_one hpos.ne', mul_comm]
      _ ≤ |g x| * (min |g x| N) ^ (q - 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hm _)

/-- `|dualTest g t N|^p ≤ (min |g| N)^(t p)`. -/
theorem abs_dualTest_rpow_le (g : α → ℝ) {t p : ℝ} (hp : 0 ≤ p) {N : ℝ}
    (hN : 0 ≤ N) (x : α) :
    |dualTest g t N x| ^ p ≤ (min |g x| N) ^ (t * p) := by
  rw [Real.rpow_mul (trunc_nonneg g hN x)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_dualTest_le_trunc_rpow g t hN x) hp


section DualityNorm

variable [MeasurableSpace α] {μ : Measure α}

/-- Bounded measurable functions are integrable on a finite measure space. -/
theorem integrable_of_bounded_measurable [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (memLp_top_of_bound hf B (Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using hB x)).integrable le_top

/-- Bounded measurable functions are in every `L^p` on a finite measure space. -/
theorem memLp_of_bounded_measurable [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (p : ℝ≥0∞) : MemLp f p μ :=
  MemLp.of_bound hf B (Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using hB x)

/-- **Duality-norm lemma.** If `g` is integrable and `|∫ f g| ≤ C ‖f‖_{L^p}` for every bounded
measurable `f`, then `‖g‖_{L^q} ≤ C` (`1 < p < ∞`, `1/p + 1/q = 1`, `μ` finite). The test functions
are `sign(g) · min(|g|, N)^{q−1}`, `N → ∞`. -/
theorem eLpNorm_le_of_forall_integral_mul_le [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] (hp : 1 < p.toReal) {g : α → ℝ} (hg : Measurable g)
    (hgi : Integrable g μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : α → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      |∫ x, f x * g x ∂μ| ≤ C * (eLpNorm f p μ).toReal) :
    eLpNorm g q μ ≤ ENNReal.ofReal C := by
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp
  have hq1 : 1 < q.toReal := hpq.symm.lt
  have hqr0 : 0 < q.toReal := by linarith
  have hpr0 : 0 < p.toReal := by linarith
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq1
  have hqt : q ≠ ⊤ := by rintro rfl; norm_num at hq1
  have hp0 : p ≠ 0 := by rintro rfl; norm_num at hp
  have hpt : p ≠ ⊤ := by rintro rfl; norm_num at hp
  -- the exponent identity `(q − 1) p = q`
  have hexp : (q.toReal - 1) * p.toReal = q.toReal := hpq.symm.sub_one_mul_conj
  have ht0 : 0 ≤ q.toReal - 1 := by linarith
  -- truncated integrands `min(|g|, N)^q`
  have hmeas : ∀ N : ℕ, Measurable fun x ↦ (min |g x| (N : ℝ)) ^ q.toReal := fun N ↦
    ((continuous_abs.measurable.comp hg).min measurable_const).pow_const _
  have hnn : ∀ (N : ℕ) x, 0 ≤ (min |g x| (N : ℝ)) ^ q.toReal := fun N x ↦
    Real.rpow_nonneg (trunc_nonneg g (Nat.cast_nonneg N) x) _
  have hbdd : ∀ (N : ℕ) x, |(min |g x| (N : ℝ)) ^ q.toReal| ≤ (N : ℝ) ^ q.toReal := fun N x ↦ by
    rw [abs_of_nonneg (hnn N x)]
    exact Real.rpow_le_rpow (trunc_nonneg g (Nat.cast_nonneg N) x) (min_le_right _ _) hqr0.le
  have hint : ∀ N : ℕ, Integrable (fun x ↦ (min |g x| (N : ℝ)) ^ q.toReal) μ := fun N ↦
    integrable_of_bounded_measurable (hmeas N).aestronglyMeasurable (hbdd N)
  -- the key estimate `I_N ≤ C^q`
  have hIN : ∀ N : ℕ, ∫ x, (min |g x| (N : ℝ)) ^ q.toReal ∂μ ≤ C ^ q.toReal := by
    intro N
    set I := ∫ x, (min |g x| (N : ℝ)) ^ q.toReal ∂μ with hI
    have hI0 : 0 ≤ I := integral_nonneg fun x ↦ hnn N x
    set f := dualTest g (q.toReal - 1) N with hf
    have hfm : Measurable f := measurable_dualTest hg _ _
    have hfB : ∀ x, |f x| ≤ (N : ℝ) ^ (q.toReal - 1) := fun x ↦
      abs_dualTest_le g ht0 (Nat.cast_nonneg N) x
    have hfg : Integrable (fun x ↦ f x * g x) μ :=
      hgi.bdd_mul hfm.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hfB x)
    -- `I ≤ ∫ f g`
    have h1 : I ≤ ∫ x, f x * g x ∂μ := by
      refine integral_mono (hint N) hfg fun x ↦ ?_
      simp only [hf, dualTest_mul]
      exact trunc_rpow_le g hq1.le (Nat.cast_nonneg N) x
    -- `∫ f g ≤ C ‖f‖_p`
    have h2 : ∫ x, f x * g x ∂μ ≤ C * (eLpNorm f p μ).toReal :=
      (le_abs_self _).trans (h f hfm ⟨_, hfB⟩)
    -- `‖f‖_p ≤ I^{1/p}`
    have h3 : (eLpNorm f p μ).toReal ≤ I ^ (1 / p.toReal) := by
      have hfp : MemLp f p μ := memLp_of_bounded_measurable hfm.aestronglyMeasurable hfB p
      rw [hfp.eLpNorm_eq_integral_rpow_norm hp0 hpt, ENNReal.toReal_ofReal (by positivity),
        one_div]
      refine Real.rpow_le_rpow (integral_nonneg fun x ↦ by positivity) ?_
        (inv_nonneg.mpr hpr0.le)
      refine integral_mono ?_ (hint N) fun x ↦ ?_
      · refine integrable_of_bounded_measurable (hfm.norm.pow_const _).aestronglyMeasurable
          (B := ((N : ℝ) ^ (q.toReal - 1)) ^ p.toReal) fun x ↦ ?_
        rw [abs_of_nonneg (by positivity), Real.norm_eq_abs]
        exact Real.rpow_le_rpow (abs_nonneg _) (hfB x) hpr0.le
      · simp only [Real.norm_eq_abs]
        calc |f x| ^ p.toReal ≤ (min |g x| (N : ℝ)) ^ ((q.toReal - 1) * p.toReal) :=
              abs_dualTest_rpow_le g hpr0.le (Nat.cast_nonneg N) x
          _ = (min |g x| (N : ℝ)) ^ q.toReal := by rw [hexp]
    have h4 : I ≤ C * I ^ (1 / p.toReal) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC))
    rcases eq_or_lt_of_le hI0 with hI0' | hIpos
    · rw [← hI0']; positivity
    · have hsplit : I = I ^ (1 / p.toReal) * I ^ (1 / q.toReal) := by
        rw [← Real.rpow_add hIpos]
        have : 1 / p.toReal + 1 / q.toReal = 1 := by
          simpa [one_div] using hpq.inv_add_inv_eq_one
        rw [this, Real.rpow_one]
      have h5 : I ^ (1 / q.toReal) ≤ C := by
        have hpos' : 0 < I ^ (1 / p.toReal) := Real.rpow_pos_of_pos hIpos _
        have h6 : I ^ (1 / p.toReal) * I ^ (1 / q.toReal) ≤ C * I ^ (1 / p.toReal) := by
          rw [← hsplit]; exact h4
        rw [mul_comm] at h6
        exact le_of_mul_le_mul_right h6 hpos'
      calc I = (I ^ (1 / q.toReal)) ^ q.toReal := by
            rw [← Real.rpow_mul hI0, one_div, inv_mul_cancel₀ hqr0.ne', Real.rpow_one]
        _ ≤ C ^ q.toReal := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) h5 hqr0.le
  -- monotone convergence: `∫ |g|^q = sup_N I_N ≤ C^q`
  have hlim : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ ≤ ENNReal.ofReal (C ^ q.toReal) := by
    have hmono : Monotone fun N : ℕ ↦ fun x ↦ ENNReal.ofReal ((min |g x| (N : ℝ)) ^ q.toReal) := by
      intro N M hNM x
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (trunc_nonneg g (Nat.cast_nonneg N) x)
        (min_le_min le_rfl (Nat.cast_le.mpr hNM)) hqr0.le)
    have hsup : ∀ x, (⨆ N : ℕ, ENNReal.ofReal ((min |g x| (N : ℝ)) ^ q.toReal))
        = ‖g x‖ₑ ^ q.toReal := by
      intro x
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |g x|
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr0.le]
      apply le_antisymm
      · refine iSup_le fun N ↦ ?_
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (trunc_nonneg g (Nat.cast_nonneg N) x)
          (min_le_left _ _) hqr0.le)
      · refine le_trans (le_of_eq ?_) (le_iSup _ N₀)
        rw [min_eq_left hN₀]
    calc ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ
        = ∫⁻ x, ⨆ N : ℕ, ENNReal.ofReal ((min |g x| (N : ℝ)) ^ q.toReal) ∂μ := by
          congr 1; ext x; rw [hsup x]
      _ = ⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal ((min |g x| (N : ℝ)) ^ q.toReal) ∂μ :=
          lintegral_iSup (fun N ↦ ENNReal.measurable_ofReal.comp (hmeas N)) hmono
      _ ≤ ENNReal.ofReal (C ^ q.toReal) := by
          refine iSup_le fun N ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hint N)
            (Eventually.of_forall fun x ↦ hnn N x)]
          exact ENNReal.ofReal_le_ofReal (hIN N)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt (by fun_prop)]
  calc (∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal (C ^ q.toReal)) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hlim (by positivity)
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hC hqr0.le, ← ENNReal.rpow_mul, one_div,
          mul_inv_cancel₀ hqr0.ne', ENNReal.rpow_one]

end DualityNorm

/-! ### The signed measure `s ↦ Λ(1_s)` of a functional on `L^p` -/

section FunctionalMeasure

variable [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `L^p(μ)` class of the indicator function of a measurable set (`μ` finite). -/
def indLp (μ : Measure α) [IsFiniteMeasure μ] (p : ℝ≥0∞) {s : Set α}
    (hs : MeasurableSet s) : Lp ℝ p μ :=
  indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)

omit [Fact (1 ≤ p)] in
/-- The indicator in `L^p` is represented by the indicator function. -/
theorem indLp_coeFn {s : Set α} (hs : MeasurableSet s) :
    ⇑(indLp μ p hs) =ᵐ[μ] s.indicator fun _ ↦ (1 : ℝ) :=
  indicatorConstLp_coeFn

omit [Fact (1 ≤ p)] in
/-- The indicator in `L^p` depends only on the set. -/
theorem indLp_congr {s t : Set α} (h : s = t) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    indLp μ p hs = indLp μ p ht := by
  subst h; rfl

omit [Fact (1 ≤ p)] in
/-- The norm of the indicator of `s` in `L^p` is `μ(s)^{1/p}`. -/
theorem norm_indLp (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {s : Set α} (hs : MeasurableSet s) :
    ‖indLp μ p hs‖ = μ.real s ^ (1 / p.toReal) := by
  rw [indLp, norm_indicatorConstLp hp0 hpt, norm_one, one_mul]

omit [Fact (1 ≤ p)] in
/-- The indicator of the empty set is zero. -/
theorem indLp_empty : indLp μ p (MeasurableSet.empty : MeasurableSet (∅ : Set α)) = 0 := by
  rw [indLp, indicatorConstLp_empty]

omit [Fact (1 ≤ p)] in
/-- The indicator of a disjoint union is the sum of the indicators. -/
theorem indLp_union {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) : indLp μ p (hs.union ht) = indLp μ p hs + indLp μ p ht := by
  unfold indLp
  rw [indicatorConstLp_disjoint_union hs ht (measure_ne_top μ s) (measure_ne_top μ t) hst]

omit [Fact (1 ≤ p)] in
/-- The indicator of a null set is zero in `L^p`. -/
theorem indLp_of_measure_eq_zero {s : Set α} (hs : MeasurableSet s) (h0 : μ s = 0) :
    indLp μ p hs = 0 := by
  apply Lp.ext
  refine (indLp_coeFn hs).trans ?_
  have : (s.indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] (0 : α → ℝ) := by
    have hs0 : ∀ᵐ x ∂μ, x ∉ s := by
      rw [ae_iff]; simpa using h0
    filter_upwards [hs0] with x hx
    simp [Set.indicator_of_notMem hx]
  exact this.trans (Lp.coeFn_zero (E := ℝ) (p := p) (μ := μ)).symm

omit [Fact (1 ≤ p)] in
/-- The indicator of a finite disjoint union is the sum of the indicators (in `L^p`). -/
theorem indLp_biUnion (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (t : Finset ℕ) :
    indLp μ p (Finset.measurableSet_biUnion t fun i _ ↦ hf i) = ∑ i ∈ t, indLp μ p (hf i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    rw [indLp_congr (by simp) _ MeasurableSet.empty, indLp_empty]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, ← ih]
    have hdisj : Disjoint (f a) (⋃ i ∈ t, f i) := by
      refine Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd ?_
      rintro rfl; exact hat hi
    rw [← indLp_union (hf a) (Finset.measurableSet_biUnion t fun i _ ↦ hf i) hdisj]
    apply indLp_congr
    simp

variable (Λ : Lp ℝ p μ →L[ℝ] ℝ)

open scoped Classical in
/-- The set function `s ↦ Λ(1_s)` (and `0` on non-measurable sets). -/
def functionalSetFun (s : Set α) : ℝ :=
  if hs : MeasurableSet s then Λ (indLp μ p hs) else 0

/-- The set function of `Λ` on a measurable set is `Λ` of its indicator. -/
theorem functionalSetFun_apply {s : Set α} (hs : MeasurableSet s) :
    functionalSetFun Λ s = Λ (indLp μ p hs) := by
  unfold functionalSetFun; rw [dite_eq_left hs]

/-- Countable additivity of `s ↦ Λ(1_s)`. -/
theorem functionalSetFun_hasSum (hpt : p ≠ ⊤) (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i ↦ functionalSetFun Λ (f i)) (functionalSetFun Λ (⋃ i, f i)) := by
  have hsum (t : Finset ℕ) : ∑ i ∈ t, functionalSetFun Λ (f i) =
      Λ (indLp μ p (Finset.measurableSet_biUnion t fun i _ ↦ hf i)) := by
    rw [indLp_biUnion f hf hd t, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ functionalSetFun_apply Λ (hf i)
  rw [functionalSetFun_apply Λ (MeasurableSet.iUnion hf)]
  change Tendsto (fun t : Finset ℕ ↦ ∑ i ∈ t, functionalSetFun Λ (f i)) atTop _
  simp_rw [hsum]
  refine (Λ.continuous.tendsto _).comp (tendsto_indicatorConstLp_set hpt ?_)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1
    (tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := μ)
      (fun i ↦ (hf i).nullMeasurableSet) hd) ε hε).exists
  filter_upwards [eventually_ge_atTop (Finset.range n)] with t ht
  refine (measure_mono ?_).trans hn
  rintro x (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
  · exact (hx' (iUnion₂_subset_iUnion _ _ hx)).elim
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine mem_iUnion₂.2 ⟨i, not_lt.1 fun h ↦ hx' ?_, hi⟩
    exact mem_iUnion₂.2 ⟨i, ht (Finset.mem_range.2 h), hi⟩

end FunctionalMeasure

/-! ### The Radon–Nikodym representative and the representation theorem -/

section Representation

variable [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The pairing `f ↦ ∫ f g` with a fixed `g ∈ L^q` as a bounded linear functional on `L^p`. -/
def pairingCLM {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] (g : Lp ℝ q μ) :
    Lp ℝ p μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).flip g

omit [IsFiniteMeasure μ] in
/-- The pairing of `L^q` with `L^p` is `∫ f g`. -/
theorem pairingCLM_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] (g : Lp ℝ q μ)
    (f : Lp ℝ p μ) : pairingCLM g f = ∫ x, f x * g x ∂μ := by
  unfold pairingCLM
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  simp [ContinuousLinearMap.mul_apply']

variable (hpt : p ≠ ⊤) (Λ : Lp ℝ p μ →L[ℝ] ℝ)
include hpt Λ

/-- The signed measure `s ↦ Λ(1_s)` of a bounded linear functional `Λ` on `L^p(μ)`. -/
def functionalMeasure : SignedMeasure α where
  measureOf' := functionalSetFun Λ
  empty' := by rw [functionalSetFun_apply Λ MeasurableSet.empty, indLp_empty, map_zero]
  not_measurable' := fun _ hi ↦ by unfold functionalSetFun; rw [dite_eq_right hi]
  m_iUnion' := fun _ hf hd ↦ functionalSetFun_hasSum Λ hpt _ hf hd

/-- The vector measure of `Λ` on a measurable set is `Λ` of its indicator. -/
theorem functionalMeasure_apply {s : Set α} (hs : MeasurableSet s) :
    functionalMeasure hpt Λ s = Λ (indLp μ p hs) :=
  functionalSetFun_apply Λ hs

/-- The vector measure of `Λ` is absolutely continuous with respect to `μ`. -/
theorem functionalMeasure_absolutelyContinuous :
    functionalMeasure hpt Λ ≪ᵥ μ.toENNRealVectorMeasure := by
  intro s hs
  by_cases hms : MeasurableSet s
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hms] at hs
    rw [functionalMeasure_apply hpt Λ hms, indLp_of_measure_eq_zero hms hs, map_zero]
  · exact (functionalMeasure hpt Λ).not_measurable hms

/-- The representing function of `Λ`: the Radon–Nikodym derivative of `s ↦ Λ(1_s)`. -/
def repFun : α → ℝ := (functionalMeasure hpt Λ).rnDeriv μ

/-- The representing function is measurable. -/
theorem measurable_repFun : Measurable (repFun hpt Λ) :=
  SignedMeasure.measurable_rnDeriv _ _

/-- The representing function is integrable. -/
theorem integrable_repFun : Integrable (repFun hpt Λ) μ :=
  SignedMeasure.integrable_rnDeriv _ _

/-- `Λ(1_s) = ∫_s g` for every measurable `s`. -/
theorem setIntegral_repFun {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, repFun hpt Λ x ∂μ = Λ (indLp μ p hs) := by
  have h := SignedMeasure.withDensityᵥ_rnDeriv_eq (functionalMeasure hpt Λ) μ
    (functionalMeasure_absolutelyContinuous hpt Λ)
  have h2 : μ.withDensityᵥ (repFun hpt Λ) s = functionalMeasure hpt Λ s := by
    unfold repFun; rw [h]
  rw [withDensityᵥ_apply (integrable_repFun hpt Λ) hs] at h2
  rw [h2, functionalMeasure_apply]

/-- `Λ s = ∫ s g` for every `L^p` simple function `s`. -/
theorem apply_eq_integral_simpleFunc (s : Lp.simpleFunc ℝ p μ) :
    Λ (s : Lp ℝ p μ) = ∫ x, (s : Lp ℝ p μ) x * repFun hpt Λ x ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  refine Lp.simpleFunc.induction hpt
    (P := fun s : Lp.simpleFunc ℝ p μ ↦
      Λ (s : Lp ℝ p μ) = ∫ x, (s : Lp ℝ p μ) x * repFun hpt Λ x ∂μ) ?_ ?_ s
  · intro c t ht hμt
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : indicatorConstLp p ht hμt.ne c = c • indLp μ p ht := by
      apply Lp.ext
      refine indicatorConstLp_coeFn.trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
      filter_upwards [indLp_coeFn (μ := μ) (p := p) ht] with x hx
      rw [Pi.smul_apply, hx, smul_eq_mul]
      by_cases hxt : x ∈ t <;> simp [hxt]
    have hae : (fun x ↦ (c • indLp μ p ht : Lp ℝ p μ) x * repFun hpt Λ x)
        =ᵐ[μ] fun x ↦ t.indicator (fun x ↦ c * repFun hpt Λ x) x := by
      filter_upwards [Lp.coeFn_smul c (indLp μ p ht), indLp_coeFn (μ := μ) (p := p) ht]
        with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      by_cases hxt : x ∈ t <;> simp [hxt]
    rw [hc, map_smul, smul_eq_mul, ← setIntegral_repFun hpt Λ ht, integral_congr_ae hae,
      integral_indicator ht, integral_const_mul]
  · intro f g hf hg _ hPf hPg
    have hfb := SimpleFunc.exists_forall_norm_le f
    have hgb := SimpleFunc.exists_forall_norm_le g
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cg, hCg⟩ := hgb
    have hfi : Integrable (fun x ↦ (SimpleFunc.toLp f hf : Lp ℝ p μ) x * repFun hpt Λ x) μ := by
      refine (integrable_repFun hpt Λ).bdd_mul (Lp.aestronglyMeasurable _) (c := Cf) ?_
      filter_upwards [Lp.simpleFunc.toLp_eq_toLp f hf ▸ MemLp.coeFn_toLp hf] with x hx
      rw [hx]; exact hCf x
    have hgi : Integrable (fun x ↦ (SimpleFunc.toLp g hg : Lp ℝ p μ) x * repFun hpt Λ x) μ := by
      refine (integrable_repFun hpt Λ).bdd_mul (Lp.aestronglyMeasurable _) (c := Cg) ?_
      filter_upwards [Lp.simpleFunc.toLp_eq_toLp g hg ▸ MemLp.coeFn_toLp hg] with x hx
      rw [hx]; exact hCg x
    rw [AddSubgroup.coe_add, map_add, hPf, hPg, ← integral_add hfi hgi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (SimpleFunc.toLp f hf : Lp ℝ p μ) (SimpleFunc.toLp g hg)]
      with x hx
    rw [hx, Pi.add_apply, add_mul]

/-- `Λ f = ∫ f g` for every bounded measurable `f`. -/
theorem apply_eq_integral_of_bounded {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |f x| ≤ B) :
    Λ ((memLp_of_bounded_measurable hf.aestronglyMeasurable hB p).toLp f) =
        ∫ x, f x * repFun hpt Λ x ∂μ := by
  set hfp : MemLp f p μ := memLp_of_bounded_measurable hf.aestronglyMeasurable hB p
  set sf : ℕ → SimpleFunc α ℝ := hf.stronglyMeasurable.approxBounded B
  have hbound (n x) : ‖sf n x‖ ≤ B := hf.stronglyMeasurable.norm_approxBounded_le hB0 n x
  have htend (x) : Tendsto (fun n ↦ sf n x) atTop (𝓝 (f x)) :=
    hf.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hB x)
  have hmem (n) : MemLp (sf n) p μ :=
    .of_bound (sf n).aestronglyMeasurable B (.of_forall (hbound n))
  have h1 : Tendsto (fun n ↦ Λ ((hmem n).toLp (sf n))) atTop (𝓝 (Λ (hfp.toLp f))) := by
    refine (Λ.continuous.tendsto _).comp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ ⇑(sf n)) hmem f hfp).2 ?_)
    refine tendsto_Lp_finite_of_tendsto_ae Fact.out hpt
      (fun n ↦ (hmem n).aestronglyMeasurable) hfp ?_ (.of_forall htend)
    refine unifIntegrable_of Fact.out hpt (fun n ↦ (hmem n).aestronglyMeasurable) fun ε _ ↦
      ⟨B.toNNReal + 1, fun n ↦ ?_⟩
    have : {x | B.toNNReal + 1 ≤ ‖sf n x‖₊} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h : (B.toNNReal + 1 : ℝ) ≤ ‖sf n x‖ := by exact_mod_cast hx
      rw [Real.coe_toNNReal _ hB0] at h
      linarith [hbound n x]
    simp [this]
  have h2 : Tendsto (fun n ↦ ∫ x, sf n x * repFun hpt Λ x ∂μ) atTop
      (𝓝 (∫ x, f x * repFun hpt Λ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ B * |repFun hpt Λ x|)
      (fun n ↦ ((sf n).measurable.mul (measurable_repFun hpt Λ)).aestronglyMeasurable)
      ((integrable_repFun hpt Λ).norm.const_mul B) (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ (htend x).mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound n x) (abs_nonneg _)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  rw [← Lp.simpleFunc.toLp_eq_toLp, apply_eq_integral_simpleFunc hpt, Lp.simpleFunc.toLp_eq_toLp]
  refine integral_congr_ae ?_
  filter_upwards [(hmem n).coeFn_toLp] with x hx
  rw [hx]

/-- The representing function lies in `L^q` with `‖g‖_{L^q} ≤ ‖Λ‖` (`1 < p < ∞`). -/
theorem memLp_repFun {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) :
    MemLp (repFun hpt Λ) q μ ∧ eLpNorm (repFun hpt Λ) q μ ≤ ENNReal.ofReal ‖Λ‖ := by
  have hpr : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hpt hp1
    simpa using this
  have hbound := eLpNorm_le_of_forall_integral_mul_le (p := p) (q := q) hpr
    (measurable_repFun hpt Λ) (integrable_repFun hpt Λ) (norm_nonneg Λ) ?_
  · exact ⟨(memLp_iff_eLpNorm_of_ne_zero
      (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne').2
        (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top), hbound⟩
  rintro f hf ⟨B, hB⟩
  have hB' : ∀ x, |f x| ≤ max B 0 := fun x ↦ (hB x).trans (le_max_left _ _)
  rw [← apply_eq_integral_of_bounded hpt Λ hf (le_max_right _ _) hB']
  calc |Λ ((memLp_of_bounded_measurable hf.aestronglyMeasurable hB' p).toLp f)|
      = ‖Λ ((memLp_of_bounded_measurable hf.aestronglyMeasurable hB' p).toLp f)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖Λ‖ * ‖(memLp_of_bounded_measurable hf.aestronglyMeasurable hB' p).toLp f‖ := Λ.le_opNorm _
    _ = ‖Λ‖ * (eLpNorm f p μ).toReal := by rw [Lp.norm_toLp]

/-- The representing element `g ∈ L^q` of `Λ`. -/
def rep {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) : Lp ℝ q μ :=
  (memLp_repFun hpt Λ hp1).1.toLp _

/-- The representative in `L^q` agrees with the representing function almost everywhere. -/
theorem rep_coeFn {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) :
    ⇑(rep (q := q) hpt Λ hp1) =ᵐ[μ] repFun hpt Λ :=
  MemLp.coeFn_toLp _

/-- The representative in `L^q` has norm at most `‖Λ‖`. -/
theorem norm_rep_le {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) :
    ‖rep (q := q) hpt Λ hp1‖ ≤ ‖Λ‖ := by
  rw [rep, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (memLp_repFun hpt Λ hp1).2

/-- **Riesz representation for `L^p`**: `Λ f = ∫ f g` for every `f ∈ L^p`. -/
theorem apply_eq_integral {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) (f : Lp ℝ p μ) :
    Λ f = ∫ x, f x * rep (q := q) hpt Λ hp1 x ∂μ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  rw [← pairingCLM_apply]
  have hΛ : (⇑Λ : Lp ℝ p μ → ℝ) = ⇑(pairingCLM (rep (q := q) hpt Λ hp1)) := by
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) hpt).equalizer Λ.continuous
      (pairingCLM _).continuous (funext fun s ↦ ?_)
    simp only [Function.comp_apply]
    rw [pairingCLM_apply, apply_eq_integral_simpleFunc hpt Λ s]
    apply integral_congr_ae
    filter_upwards [rep_coeFn (q := q) hpt Λ hp1] with x hx
    rw [hx]
  exact congrFun hΛ f

/-- **Duality `(L^p)* = L^q`**: every bounded linear functional on `L^p(μ)` (`μ` finite,
`1 < p < ∞`, `1/p + 1/q = 1`) is the pairing with some `g ∈ L^q(μ)`. -/
theorem exists_Lq_rep {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) :
    ∃ g : Lp ℝ q μ, ∀ f : Lp ℝ p μ, Λ f = ∫ x, f x * g x ∂μ :=
  ⟨rep (q := q) hpt Λ hp1, apply_eq_integral hpt Λ hp1⟩

end Representation

end LpDuality

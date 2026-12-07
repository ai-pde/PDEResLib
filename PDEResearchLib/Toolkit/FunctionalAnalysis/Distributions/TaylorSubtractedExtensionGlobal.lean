import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TaylorSubtractedExtension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The global Taylor-subtracted extension of `|x|^{-λ}` and differences of extensions

Continuation of `TaylorSubtractedExtension`. For `λ > d`, `λ ∉ ℤ` and `k = ⌊λ − d⌋` (so that
`k < λ − d < k + 1`) the integral

  `⟨F, φ⟩ = ∫_{ℝᵈ} (φ(x) − P^k_φ(x)) ‖x‖^{-λ} dx`

converges absolutely for every test function `φ` (`integrable_taylorSub`): near `0` by Taylor's
bound (`k + 1 > λ − d`), and at infinity because outside the support of `φ` the integrand is
`−P^k_φ ‖x‖^{-λ}`, a sum of terms `O(‖x‖^{j−λ})`, `j ≤ k < λ − d`, which are integrable on
`{‖x‖ > a}` (`integrableOn_norm_rpow_compl_closedBall`, `integrableOn_taylorPoly_mul_compl`).

## Main declarations

* `not_integrableOn_norm_rpow_ball` — `‖x‖^{-λ}` is not integrable near `0` when `λ ≥ d`;
* `integrableOn_norm_rpow_compl_closedBall` — `‖x‖^μ` is integrable on `{‖x‖ > a}` for `μ < −d`;
* `integrable_taylorSub` — absolute convergence of the integral defining `F`;
* `tendsto_taylorExt_atTop` — `⟨F_a^k, φ⟩ → ⟨F, φ⟩` as `a → ∞` (the source's "letting `a → ∞`");
* `integral_taylorSub_sub_taylorExt` — the source's (8):
  `⟨F − F_a^k, φ⟩ = −∫_{‖x‖ > a} P^k_φ ‖x‖^{-λ}` when `supp φ ⊆ {‖x‖ ≤ a}`;
* `integral_taylorSub_eq_taylorExt_sub` and `abs_integral_taylorSub_le` — the continuity estimate
  for `F` in terms of `sup ‖D^{k+1}φ‖`, `sup |φ|` and `‖D^jφ(0)‖`, `j ≤ k`;
* `taylorExt_sub_taylorExt_order` — the source's (13): for `m ≤ n`,
  `⟨F_a^n − F_a^m, φ⟩ = −Σ_{m < j ≤ n} (1/j!) ∫_{‖x‖ ≤ a} D^jφ(0)[x,…,x] ‖x‖^{-λ}`;
* `taylorExt_sub_taylorExt_radius` — the source's (14): for `0 < a < b`,
  `⟨F_b^n − F_a^n, φ⟩ = −Σ_{j ≤ n} (1/j!) ∫_{a < ‖x‖ ≤ b} D^jφ(0)[x,…,x] ‖x‖^{-λ}`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PDEResLib.TaylorSubtractedExtension

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Integrability of powers of the norm -/

/-- If `1 ≤ d`, then `E` contains at least two distinct elements. -/
theorem nontrivial_euclideanSpace (hd : 1 ≤ d) : Nontrivial E := by
  refine nontrivial_of_ne (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) 0 ?_
  intro h
  have := congrArg (fun v : E => v ⟨0, hd⟩) h
  simp at this

/-- **Non-integrability at the origin**: `‖x‖^{-λ}` is not integrable on the unit ball of `ℝᵈ`
when `λ ≥ d` (polar coordinates: `∫_0^1 r^{d-1-λ} dr = ∞`). -/
theorem not_integrableOn_norm_rpow_ball (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) ≤ lam) :
    ¬ IntegrableOn (fun x : E => ‖x‖ ^ (-lam)) (Metric.ball (0 : E) 1) := by
  haveI : Nontrivial E := nontrivial_euclideanSpace hd
  intro h
  have key := (MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure E)
    (f := fun s : ℝ => s ^ (-lam)) (r := 1)).mp h
  have hinv : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 1) := by
    refine Integrable.mono' key measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy.1), ← Real.rpow_natCast, Nat.cast_pred hd,
      ← Real.rpow_add hy.1, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith)
  have := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv
  rw [intervalIntegrable_inv_iff] at this
  rcases this with h | h
  · exact zero_ne_one h
  · exact h (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

/-- `‖x‖^μ` is integrable on `{‖x‖ > a}` (`a > 0`) when `μ < −d`. -/
theorem integrableOn_norm_rpow_compl_closedBall (hd : 1 ≤ d) {μ : ℝ} (hμ : μ < -(d : ℝ))
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E => ‖x‖ ^ μ) (Metric.closedBall (0 : E) a)ᶜ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfin : (Module.finrank ℝ E : ℝ) < -μ := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hint : Integrable (fun x : E => (1 + ‖x‖) ^ (-(-μ))) := integrable_one_add_norm hfin
  set c : ℝ := ((a + 1) / a) ^ (-μ) with hc_def
  have hq : 0 < (a + 1) / a := by positivity
  refine Integrable.mono' (hint.const_mul c).integrableOn
    (measurable_norm.pow_const _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_closedBall.compl).mpr (ae_of_all _ fun x hx => ?_)
  have hxa : a < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hx0 : 0 < ‖x‖ := ha.trans hxa
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), neg_neg]
  have h1 : 1 + ‖x‖ ≤ (a + 1) / a * ‖x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  have h2 : ((a + 1) / a * ‖x‖) ^ μ ≤ (1 + ‖x‖) ^ μ :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  rw [Real.mul_rpow hq.le hx0.le] at h2
  have hc : ((a + 1) / a) ^ μ * c = 1 := by
    rw [hc_def, ← Real.rpow_add hq]; simp
  calc ‖x‖ ^ μ = c * (((a + 1) / a) ^ μ * ‖x‖ ^ μ) := by
        rw [← mul_assoc, mul_comm c, hc, one_mul]
    _ ≤ c * (1 + ‖x‖) ^ μ :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hq.le _)

/-! ## The Taylor terms `D^jφ(0)[x,…,x] ‖x‖^{-λ}` -/

/-- Pointwise bound `‖D^jφ(0)[x,…,x] ‖x‖^{-λ}‖ ≤ ‖D^jφ(0)‖ ‖x‖^{j−λ}` (`λ ≠ 0`). -/
theorem norm_taylorTerm_mul_le {lam : ℝ} (hlam : lam ≠ 0) (j : ℕ) (φ : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)‖ ≤
      ‖iteratedFDeriv ℝ j φ 0‖ * ‖x‖ ^ ((j : ℝ) - lam) := by
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, Real.zero_rpow (neg_ne_zero.mpr hlam), mul_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg le_rfl _)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_mul, Real.norm_eq_abs (‖x‖ ^ (-lam)),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    calc ‖iteratedFDeriv ℝ j φ 0 (fun _ => x)‖ * ‖x‖ ^ (-lam)
        ≤ (‖iteratedFDeriv ℝ j φ 0‖ * ‖x‖ ^ j) * ‖x‖ ^ (-lam) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg x) _)
          calc ‖iteratedFDeriv ℝ j φ 0 (fun _ => x)‖
              ≤ ‖iteratedFDeriv ℝ j φ 0‖ * ∏ _i : Fin j, ‖x‖ :=
                ContinuousMultilinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ j φ 0‖ * ‖x‖ ^ j := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ‖iteratedFDeriv ℝ j φ 0‖ * ‖x‖ ^ ((j : ℝ) - lam) := by
          rw [mul_assoc, sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_natCast]

/-- `(fun x : E => iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam))` is measurable. -/
theorem continuous_taylorTerm_mul {lam : ℝ} (j : ℕ) (φ : E → ℝ) :
    Measurable (fun x : E => iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)) :=
  (((iteratedFDeriv ℝ j φ 0).coe_continuous.comp
    (continuous_pi fun _ => continuous_id)).measurable.mul (measurable_norm.pow_const _))

/-- `D^jφ(0)[x,…,x] ‖x‖^{-λ}` is integrable on `{‖x‖ > a}` when `j < λ − d`. -/
theorem integrableOn_taylorTerm_mul_compl (hd : 1 ≤ d) {lam : ℝ} {j : ℕ}
    (hj : (j : ℝ) < lam - d) (φ : E → ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E => iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam))
      (Metric.closedBall (0 : E) a)ᶜ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hker := integrableOn_norm_rpow_compl_closedBall hd (μ := (j : ℝ) - lam) (by linarith) ha
  exact Integrable.mono' (hker.const_mul ‖iteratedFDeriv ℝ j φ 0‖)
    (continuous_taylorTerm_mul j φ).aestronglyMeasurable
    (ae_of_all _ fun x => norm_taylorTerm_mul_le (show (0 : ℝ) < lam by linarith).ne' j φ x)

/-- `D^jφ(0)[x,…,x] ‖x‖^{-λ}` is integrable on `{‖x‖ ≤ a}` when `j > λ − d`. -/
theorem integrableOn_taylorTerm_mul_closedBall (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) {j : ℕ}
    (hj : lam - d < j) (φ : E → ℝ) (a : ℝ) :
    IntegrableOn (fun x : E => iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam))
      (Metric.closedBall (0 : E) a) := by
  have hker : IntegrableOn (fun x : E => ‖x‖ ^ ((j : ℝ) - lam)) (Metric.closedBall (0 : E) a) :=
    (integrableOn_norm_rpow_ball hd (by linarith) (a + 1)).mono_set
      (Metric.closedBall_subset_ball (lt_add_one a))
  exact Integrable.mono' (hker.const_mul ‖iteratedFDeriv ℝ j φ 0‖)
    (continuous_taylorTerm_mul j φ).aestronglyMeasurable
    (ae_of_all _ fun x => norm_taylorTerm_mul_le hlam.ne' j φ x)

/-- `D^jφ(0)[x,…,x] ‖x‖^{-λ}` is integrable on the annulus `{a < ‖x‖ ≤ b}` (`a > 0`). -/
theorem integrableOn_taylorTerm_mul_annulus {lam : ℝ} (hlam : 0 ≤ lam) (j : ℕ) (φ : E → ℝ)
    {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E => iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam))
      (Metric.closedBall (0 : E) b \ Metric.closedBall (0 : E) a) := by
  apply Measure.integrableOn_of_bounded (M := ‖iteratedFDeriv ℝ j φ 0‖ * |b| ^ j * a ^ (-lam))
  · exact (lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top).ne
  · exact (continuous_taylorTerm_mul j φ).aestronglyMeasurable
  · refine (ae_restrict_iff' (measurableSet_closedBall.diff measurableSet_closedBall)).mpr
      (ae_of_all _ fun x hx => ?_)
    have hxb : ‖x‖ ≤ b := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hxa : a < ‖x‖ := by
      have := hx.2
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using this
    rw [norm_mul, Real.norm_eq_abs (‖x‖ ^ (-lam)),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos ha hxa.le (by linarith))
      (Real.rpow_nonneg (norm_nonneg x) _) (by positivity)
    calc ‖iteratedFDeriv ℝ j φ 0 (fun _ => x)‖
        ≤ ‖iteratedFDeriv ℝ j φ 0‖ * ∏ _i : Fin j, ‖x‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ j φ 0‖ * ‖x‖ ^ j := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ‖iteratedFDeriv ℝ j φ 0‖ * |b| ^ j := by
          gcongr
          exact hxb.trans (le_abs_self b)

/-- `P^k_φ ‖x‖^{-λ}` as a finite sum of Taylor terms. -/
theorem taylorPoly_mul_eq_sum {lam : ℝ} (k : ℕ) (φ : E → ℝ) :
    (fun x : E => taylorPoly k φ x * ‖x‖ ^ (-lam)) = fun x => ∑ j ∈ Finset.range (k + 1),
      ((j.factorial : ℝ)⁻¹) * (iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)) := by
  funext x
  unfold taylorPoly
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `P^k_φ ‖x‖^{-λ}` is integrable on `{‖x‖ > a}` when `k < λ − d`. -/
theorem integrableOn_taylorPoly_mul_compl (hd : 1 ≤ d) {lam : ℝ} {k : ℕ}
    (hk : (k : ℝ) < lam - d) (φ : E → ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : E => taylorPoly k φ x * ‖x‖ ^ (-lam)) (Metric.closedBall (0 : E) a)ᶜ := by
  rw [taylorPoly_mul_eq_sum]
  refine integrable_finsetSum _ fun j hj => ?_
  have hj' : (j : ℝ) < lam - d := by
    have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    linarith
  exact (integrableOn_taylorTerm_mul_compl hd hj' φ ha).const_mul _

/-! ## The global extension `F` -/

/-- **Absolute convergence of `⟨F, φ⟩ = ∫ (φ − P^k_φ) ‖x‖^{-λ}`** for `k < λ − d < k + 1`. -/
theorem integrable_taylorSub (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk1 : lam - d < k + 1) (hk2 : (k : ℝ) < lam - d) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    Integrable (fun x : E => (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E)
  have hR1 : tsupport φ ⊆ Metric.closedBall (0 : E) (max R 1) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hpos : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall (0 : E) (max R 1))]
  refine (integrableOn_taylorSub hd hlam hk1 hφ hsupp _).union ?_
  refine ((integrableOn_taylorPoly_mul_compl hd hk2 φ hpos).neg).congr_fun (fun x hx => ?_)
    measurableSet_closedBall.compl
  have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hR1 h)
  simp [this]

/-- When `supp φ ⊆ {‖x‖ ≤ a}`, the outer integral of `F_a^k` vanishes. -/
theorem taylorExt_eq_setIntegral_of_tsupport_subset {lam : ℝ} (k : ℕ) {φ : E → ℝ} {a : ℝ}
    (hR : tsupport φ ⊆ Metric.closedBall (0 : E) a) :
    taylorExt lam k a φ =
      ∫ x in Metric.closedBall (0 : E) a, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam) := by
  unfold taylorExt
  have h0 : ∫ x in (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hR h), zero_mul]
  rw [h0, add_zero]

/-- **`F_a^k → F` as `a → ∞`** on every test function (the source's "letting `a → ∞`"). -/
theorem tendsto_taylorExt_atTop (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk1 : lam - d < k + 1) (hk2 : (k : ℝ) < lam - d) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    Tendsto (fun a : ℝ => taylorExt lam k a φ) atTop
      (𝓝 (∫ x, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam))) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E)
  have hint := integrable_taylorSub hd hlam hk1 hk2 hφ hsupp
  have hU : (⋃ a : ℝ, Metric.closedBall (0 : E) a) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨‖x‖, ?_⟩
    simp
  have h := tendsto_setIntegral_of_monotone (μ := (volume : Measure E))
    (f := fun x : E => (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam))
    (s := fun a : ℝ => Metric.closedBall (0 : E) a) (fun _ => measurableSet_closedBall)
    (fun _ _ hab => Metric.closedBall_subset_closedBall hab) (by rw [hU]; exact hint.integrableOn)
  rw [hU, setIntegral_univ] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop R] with a ha
  exact (taylorExt_eq_setIntegral_of_tsupport_subset k
    (hR.trans (Metric.closedBall_subset_closedBall ha))).symm

/-- **The source's (8)**: for `supp φ ⊆ {‖x‖ ≤ a}`,
`⟨F − F_a^k, φ⟩ = −∫_{‖x‖ > a} P^k_φ(x) ‖x‖^{-λ} dx`. -/
theorem integral_taylorSub_sub_taylorExt (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk1 : lam - d < k + 1) (hk2 : (k : ℝ) < lam - d) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) {a : ℝ} (hR : tsupport φ ⊆ Metric.closedBall (0 : E) a) :
    (∫ x, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)) - taylorExt lam k a φ =
      -∫ x in (Metric.closedBall (0 : E) a)ᶜ, taylorPoly k φ x * ‖x‖ ^ (-lam) := by
  have hint := integrable_taylorSub hd hlam hk1 hk2 hφ hsupp
  rw [taylorExt_eq_setIntegral_of_tsupport_subset k hR,
    ← integral_add_compl measurableSet_closedBall hint, add_sub_cancel_left, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_closedBall.compl fun x hx => ?_
  have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  simp [this]

/-- `⟨F, φ⟩ = ⟨F_a^k, φ⟩ − ∫_{‖x‖ > a} P^k_φ ‖x‖^{-λ}` for every test function (no support
condition). -/
theorem integral_taylorSub_eq_taylorExt_sub (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk1 : lam - d < k + 1) (hk2 : (k : ℝ) < lam - d) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) {a : ℝ} (ha : 0 < a) :
    ∫ x, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam) =
      taylorExt lam k a φ -
        ∫ x in (Metric.closedBall (0 : E) a)ᶜ, taylorPoly k φ x * ‖x‖ ^ (-lam) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hint := integrable_taylorSub hd hlam hk1 hk2 hφ hsupp
  have h1 := integrableOn_outer (lam := lam) (by linarith) hφ.continuous hsupp ha
  have h2 := integrableOn_taylorPoly_mul_compl hd hk2 φ ha
  rw [← integral_add_compl measurableSet_closedBall hint]
  unfold taylorExt
  have : ∫ x in (Metric.closedBall (0 : E) a)ᶜ, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam) =
      (∫ x in (Metric.closedBall (0 : E) a)ᶜ, φ x * ‖x‖ ^ (-lam)) -
        ∫ x in (Metric.closedBall (0 : E) a)ᶜ, taylorPoly k φ x * ‖x‖ ^ (-lam) := by
    rw [← integral_sub h1 h2]
    exact setIntegral_congr_fun measurableSet_closedBall.compl fun x _ => by ring
  rw [this]
  ring

/-- Bound for the tail
`|∫_{‖x‖ > a} P^k_φ ‖x‖^{-λ}| ≤ Σ_{j ≤ k} (1/j!) (∫_{‖x‖>a} ‖x‖^{j−λ}) ‖D^jφ(0)‖`. -/
theorem abs_setIntegral_taylorPoly_mul_compl_le (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam)
    {k : ℕ} (hk2 : (k : ℝ) < lam - d) (φ : E → ℝ) {a : ℝ} (ha : 0 < a) {M₁ : ℝ}
    (hM₁ : ∀ j ≤ k, ‖iteratedFDeriv ℝ j φ 0‖ ≤ M₁) :
    |∫ x in (Metric.closedBall (0 : E) a)ᶜ, taylorPoly k φ x * ‖x‖ ^ (-lam)| ≤
      (∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹ *
        ∫ x in (Metric.closedBall (0 : E) a)ᶜ, ‖x‖ ^ ((j : ℝ) - lam))) * M₁ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hjlt : ∀ j ∈ Finset.range (k + 1), (j : ℝ) < lam - d := fun j hj => by
    have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    linarith
  rw [taylorPoly_mul_eq_sum, integral_finsetSum _ fun j hj =>
    ((integrableOn_taylorTerm_mul_compl hd (hjlt j hj) φ ha).const_mul _), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [integral_const_mul, abs_mul, abs_inv, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hker :=
    integrableOn_norm_rpow_compl_closedBall hd (μ := (j : ℝ) - lam) (by linarith [hjlt j hj]) ha
  have h := norm_integral_le_of_norm_le (hker.const_mul ‖iteratedFDeriv ℝ j φ 0‖)
    (ae_of_all _ fun x => norm_taylorTerm_mul_le (show (0 : ℝ) < lam by linarith).ne' j φ x)
  rw [integral_const_mul, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (hM₁ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) ?_
  exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) _

/-- **Continuity estimate for `F`**: with `‖D^{k+1}φ‖ ≤ M`, `|φ| ≤ M₀` and `‖D^jφ(0)‖ ≤ M₁`
(`j ≤ k`),
`|⟨F, φ⟩| ≤ (∫_{‖x‖≤1} ‖x‖^{k+1−λ}/(k+1)!) M + (∫_{supp φ ∩ {‖x‖>1}} ‖x‖^{-λ}) M₀
  + (Σ_{j≤k} (1/j!) ∫_{‖x‖>1} ‖x‖^{j−λ}) M₁`. -/
theorem abs_integral_taylorSub_le (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {k : ℕ}
    (hk1 : lam - d < k + 1) (hk2 : (k : ℝ) < lam - d) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) {M M₀ M₁ : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ (k + 1) φ y‖ ≤ M) (hM₀ : ∀ y, |φ y| ≤ M₀)
    (hM₁ : ∀ j ≤ k, ‖iteratedFDeriv ℝ j φ 0‖ ≤ M₁) :
    |∫ x, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam)| ≤
      (∫ x in Metric.closedBall (0 : E) 1, ‖x‖ ^ ((k + 1 : ℝ) - lam)) / (k + 1).factorial * M +
        (∫ x in tsupport φ ∩ (Metric.closedBall (0 : E) 1)ᶜ, ‖x‖ ^ (-lam)) * M₀ +
        (∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹ *
          ∫ x in (Metric.closedBall (0 : E) 1)ᶜ, ‖x‖ ^ ((j : ℝ) - lam))) * M₁ := by
  rw [integral_taylorSub_eq_taylorExt_sub hd hlam hk1 hk2 hφ hsupp one_pos]
  refine (abs_sub _ _).trans (add_le_add (abs_taylorExt_le hd hlam hk1 hφ hsupp one_pos hM hM₀)
    (abs_setIntegral_taylorPoly_mul_compl_le hd hlam hk2 φ one_pos hM₁))

/-! ## Differences of the finite-cutoff extensions -/

/-- `P^n_φ − P^m_φ = Σ_{m < j ≤ n} (1/j!) D^jφ(0)[x,…,x]` for `m ≤ n`. -/
theorem taylorPoly_sub_taylorPoly {m n : ℕ} (hmn : m ≤ n) (φ : E → ℝ) (x : E) :
    taylorPoly n φ x - taylorPoly m φ x =
      ∑ j ∈ Finset.Ioc m n, ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j φ 0 (fun _ => x) := by
  unfold taylorPoly
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hmn), add_sub_cancel_left]
  congr 1
  ext j
  simp only [Finset.mem_Ico, Finset.mem_Ioc]
  omega

/-- **The source's (13)**: for `m ≤ n` (`m > λ − d − 1`) and `a > 0`,
`⟨F_a^n − F_a^m, φ⟩ = −Σ_{m < j ≤ n} (1/j!) ∫_{‖x‖ ≤ a} D^jφ(0)[x,…,x] ‖x‖^{-λ} dx`. -/
theorem taylorExt_sub_taylorExt_order (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {m n : ℕ}
    (hm : lam - d - 1 < m) (hmn : m ≤ n) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (a : ℝ) :
    taylorExt lam n a φ - taylorExt lam m a φ =
      -∑ j ∈ Finset.Ioc m n, ((j.factorial : ℝ)⁻¹ *
        ∫ x in Metric.closedBall (0 : E) a,
          iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : lam - d < n + 1 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hIn := integrableOn_taylorSub hd hlam hn hφ hsupp a
  have hIm := integrableOn_taylorSub hd hlam (k := m) (by linarith) hφ hsupp a
  have hterm : ∀ j ∈ Finset.Ioc m n, IntegrableOn
      (fun x : E => (j.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)))
      (Metric.closedBall (0 : E) a) := fun j hj => by
    have hj' : lam - d < j := by
      have : (m : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ioc.mp hj).1
      linarith
    exact (integrableOn_taylorTerm_mul_closedBall hd (by linarith) hj' φ a).const_mul _
  have hsum : ∑ j ∈ Finset.Ioc m n, ((j.factorial : ℝ)⁻¹ *
      ∫ x in Metric.closedBall (0 : E) a, iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)) =
      ∫ x in Metric.closedBall (0 : E) a, ∑ j ∈ Finset.Ioc m n,
        (j.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)) := by
    rw [integral_finsetSum _ hterm]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  unfold taylorExt
  rw [add_sub_add_right_eq_sub, ← integral_sub hIn hIm, hsum, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  have e : (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam) - (φ x - taylorPoly m φ x) * ‖x‖ ^ (-lam) =
      -((taylorPoly n φ x - taylorPoly m φ x) * ‖x‖ ^ (-lam)) := by ring
  rw [e, taylorPoly_sub_taylorPoly hmn φ x, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- **The source's (14)**: for `0 < a < b`,
`⟨F_b^n − F_a^n, φ⟩ = −Σ_{j ≤ n} (1/j!) ∫_{a < ‖x‖ ≤ b} D^jφ(0)[x,…,x] ‖x‖^{-λ} dx`. -/
theorem taylorExt_sub_taylorExt_radius (hd : 1 ≤ d) {lam : ℝ} (hlam : (d : ℝ) < lam) {n : ℕ}
    (hn : lam - d - 1 < n) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    taylorExt lam n b φ - taylorExt lam n a φ =
      -∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ *
        ∫ x in Metric.closedBall (0 : E) b \ Metric.closedBall (0 : E) a,
          iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Ba := Metric.closedBall (0 : E) a with hBa
  set Bb := Metric.closedBall (0 : E) b with hBb
  have hsub : Ba ⊆ Bb := Metric.closedBall_subset_closedBall hab.le
  have hIb := integrableOn_taylorSub hd hlam (by linarith) hφ hsupp b
  have hOa := integrableOn_outer (lam := lam) (by linarith) hφ.continuous hsupp ha
  -- inner integrals: `∫_{Bb} g = ∫_{Ba} g + ∫_{Bb \ Ba} g`
  have h1 : (∫ x in Bb, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) -
      ∫ x in Ba, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam) =
      ∫ x in Bb \ Ba, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam) :=
    (setIntegral_sdiff measurableSet_closedBall hIb hsub).symm
  -- outer integrals: `∫_{Baᶜ} φ w − ∫_{Bbᶜ} φ w = ∫_{Bb \ Ba} φ w`
  have hset : Baᶜ \ Bbᶜ = Bb \ Ba := by
    ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff, not_not]; tauto
  have h2 : (∫ x in Baᶜ, φ x * ‖x‖ ^ (-lam)) - ∫ x in Bbᶜ, φ x * ‖x‖ ^ (-lam) =
      ∫ x in Bb \ Ba, φ x * ‖x‖ ^ (-lam) := by
    rw [← hset]
    exact (setIntegral_sdiff measurableSet_closedBall.compl hOa (compl_subset_compl.mpr hsub)).symm
  have hterm : ∀ j ∈ Finset.range (n + 1), IntegrableOn
      (fun x : E => (j.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam)))
      (Bb \ Ba) := fun j _ => (integrableOn_taylorTerm_mul_annulus (by linarith) j φ ha).const_mul _
  have hg : IntegrableOn (fun x : E => (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) (Bb \ Ba) :=
    hIb.mono_set sdiff_subset
  have hf : IntegrableOn (fun x : E => φ x * ‖x‖ ^ (-lam)) (Bb \ Ba) :=
    hOa.mono_set (by rw [← hset]; exact sdiff_subset)
  unfold taylorExt
  rw [← hBa, ← hBb]
  calc (∫ x in Bb, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) + (∫ x in Bbᶜ, φ x * ‖x‖ ^ (-lam)) -
        ((∫ x in Ba, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) + ∫ x in Baᶜ, φ x * ‖x‖ ^ (-lam))
      = ((∫ x in Bb, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) -
          ∫ x in Ba, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) -
        ((∫ x in Baᶜ, φ x * ‖x‖ ^ (-lam)) - ∫ x in Bbᶜ, φ x * ‖x‖ ^ (-lam)) := by ring
    _ = (∫ x in Bb \ Ba, (φ x - taylorPoly n φ x) * ‖x‖ ^ (-lam)) -
          ∫ x in Bb \ Ba, φ x * ‖x‖ ^ (-lam) := by rw [h1, h2]
    _ = -∫ x in Bb \ Ba, ∑ j ∈ Finset.range (n + 1),
          ((j.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ j φ 0 (fun _ => x) * ‖x‖ ^ (-lam))) := by
        rw [← integral_sub hg hf, ← integral_neg]
        refine setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_closedBall)
          fun x _ => ?_
        have := congrFun (taylorPoly_mul_eq_sum (lam := lam) n φ) x
        rw [← this]
        ring
    _ = _ := by
        rw [integral_finsetSum _ hterm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end PDEResLib.TaylorSubtractedExtension

namespace PDEResLib.TaylorSubtractedExtension

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Test functions supported away from the origin -/

/-- For a test function vanishing near `0`, all derivatives at `0` vanish and `P^k_φ = 0`. -/
theorem taylorPoly_eq_zero_of_notMem_tsupport (k : ℕ) {φ : E → ℝ} (h0 : (0 : E) ∉ tsupport φ)
    (x : E) : taylorPoly k φ x = 0 := by
  unfold taylorPoly
  refine Finset.sum_eq_zero fun j _ => ?_
  have : iteratedFDeriv ℝ j φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => h0 (tsupport_iteratedFDeriv_subset j h)
  rw [this]
  simp

/-- **`F` extends `‖x‖^{-λ}`**: for a test function `φ` vanishing near `0`,
`⟨F, φ⟩ = ∫ φ ‖x‖^{-λ}`. -/
theorem integral_taylorSub_eq_of_notMem_tsupport {lam : ℝ} (k : ℕ) {φ : E → ℝ}
    (h0 : (0 : E) ∉ tsupport φ) :
    ∫ x, (φ x - taylorPoly k φ x) * ‖x‖ ^ (-lam) = ∫ x, φ x * ‖x‖ ^ (-lam) := by
  simp_rw [taylorPoly_eq_zero_of_notMem_tsupport k h0, sub_zero]

end PDEResLib.TaylorSubtractedExtension

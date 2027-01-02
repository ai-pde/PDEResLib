import PDEResLib.EllipticRegularity.Kinetic.Geometry.MaximalInequality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Average

/-!
# Lebesgue's differentiation theorem with kinetic cylinders

Imbert, *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations*,
Theorem 4.10.3. For `f ∈ L¹(ℝ^{1+2d})` and almost every `z`,

  `lim_{r → 0⁺} ⨍_{Q_r(z)} |f − f(z)| = 0`,

where `Q_r(z) = {(s, y, w) : t − r² < s ≤ t, |y − x − (s − t) v| < r³, |w − v| < r}` is the kinetic
cylinder with `z = (t, x, v)` at its top (`ae_tendsto_average`). The average is written
`(∫⁻_{Q_r(z)} |f − f(z)|) / |Q_r(z)|` (`kineticAverage`). The real-valued form
`⨍ y in Q_r(z), |f y − f z| → 0` is `ae_tendsto_setAverage`.

## Proof (the book's)

* `kineticAverage_le` — for any `h`, `z` and `r > 0`, by the triangle inequality,
  `⨍_{Q_r(z)} |f − f(z)| ≤ M(f − h)(z) + ⨍_{Q_r(z)} |h − h(z)| + |f(z) − h(z)|`, with `M` the
  kinetic maximal function (`MaximalInequality.lean`);
* `eventually_kineticAverage_le` — for continuous `h`, `⨍_{Q_r(z)} |h − h(z)| → 0`: the cylinders
  `Q_r(z)` shrink to `z` (`Q_r(z) ⊆ B(z, r (2 + |v|))` for `r < 1`);
* `volume_badSet_eq_zero` — the set where `⨍_{Q_r(z)} |f − f(z)| > κ` for arbitrarily small `r` is
  contained in `{M(f − h) > κ/3} ∪ {|f − h| ≥ κ/3}`, whose measure is at most
  `(3/κ)(5^{4d+2} + 1) ‖f − h‖_{L¹}` (maximal inequality and Markov); continuous `h` are dense in
  `L¹` (`Integrable.exists_hasCompactSupport_lintegral_sub_le`), so it is null.

## References

* C. Imbert, *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations*,
  arXiv:2601.15238, Theorem 4.10.3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The kinetic average `⨍_{Q_r(z)} |f − f(z)| = (∫⁻_{Q_r(z)} |f − f(z)|) / |Q_r(z)|`. -/
def kineticAverage (f : Phase d → ℝ) (z : Phase d) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in cyl z r, ‖f y - f z‖ₑ) / volume (cyl z r)

/-- `⨍_{Q_r(z)} |f − f(z)| ≤ M(f − h)(z) + ⨍_{Q_r(z)} |h − h(z)| + |f(z) − h(z)|` for continuous
`h`. -/
theorem kineticAverage_le (f : Phase d → ℝ) {h : Phase d → ℝ} (hh : Continuous h) (z : Phase d)
    {r : ℝ} (hr : 0 < r) :
    kineticAverage f z r ≤
      maximalFunction (fun y ↦ f y - h y) z + kineticAverage h z r + ‖f z - h z‖ₑ := by
  have hpt (y) : ‖f y - f z‖ₑ ≤ ‖f y - h y‖ₑ + ‖h y - h z‖ₑ + ‖f z - h z‖ₑ := by
    simpa only [eDist_eq_eNorm_sub, eNorm_sub_rev (h z)] using
      edist_triangle4 (f y) (h y) (h z) (f z)
  calc kineticAverage f z r
      ≤ (∫⁻ y in cyl z r, (‖f y - h y‖ₑ + ‖h y - h z‖ₑ + ‖f z - h z‖ₑ)) / volume (cyl z r) := by
        unfold kineticAverage; gcongr; exact hpt _
    _ = (∫⁻ y in cyl z r, ‖f y - h y‖ₑ) / volume (cyl z r) + kineticAverage h z r +
          ‖f z - h z‖ₑ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_add_right _ (by fun_prop : Measurable fun y ↦ ‖h y - h z‖ₑ), setLIntegral_const,
          ENNReal.add_div, ENNReal.add_div, ENNReal.mul_div_cancel_right (volume_cyl_pos z hr).ne'
          (volume_cyl_lt_top z hr).ne, kineticAverage]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le z r (le_iSup₂_of_le hr (self_mem_cyl z hr) le_rfl)

/-- For continuous `h`, `⨍_{Q_r(z)} |h − h(z)| ≤ ε` for all small `r > 0`. -/
theorem eventually_kineticAverage_le {h : Phase d → ℝ} (hh : Continuous h) (z : Phase d)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), kineticAverage h z r ≤ ε := by
  -- in the coordinates `q = z⁻¹ ∘ y` the cylinder `Q_r(z)` is contained in the ball `B(0, r)`
  have hc : Continuous fun q : Phase d ↦
      h (z.1 + q.1, z.2.1 + q.2.1 + q.1 • z.2.2, z.2.2 + q.2.2) := by fun_prop
  have hev := (hc.tendsto 0).eventually (Metric.closedEBall_mem_nhds _ (pos_iff_ne_zero.2 hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hδ)] with r ⟨hr0, hrρ⟩
  obtain ⟨hr1, hrδ⟩ := lt_min_iff.1 hrρ
  refine ENNReal.div_le_of_le_mul ((setLIntegral_mono' (measurableSet_cyl _ _)
    fun y hy ↦ ?_).trans_eq (setLIntegral_const _ _))
  obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hy
  have hq : dist (y.1 - z.1, y.2.1 - z.2.1 - (y.1 - z.1) • z.2.2, y.2.2 - z.2.2) 0 < δ := by
    simp only [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨⟨by nlinarith, by linarith⟩, h3.trans (by nlinarith), h4.trans hrδ⟩
  have he : z.2.1 + (y.2.1 - z.2.1 - (y.1 - z.1) • z.2.2) + (y.1 - z.1) • z.2.2 = y.2.1 := by
    abel
  simpa [eDist_eq_eNorm_sub, he] using hball hq

/-- The **bad set** at level `κ`: points where `⨍_{Q_r(z)} |f − f(z)| > κ` for arbitrarily small
`r > 0`. -/
def badSet (f : Phase d → ℝ) (κ : ℝ≥0∞) : Set (Phase d) :=
  {z | ∃ᶠ r in 𝓝[>] (0 : ℝ), κ < kineticAverage f z r}

/-- For continuous `h`, the bad set at level `κ` lies in `{M(f − h) > κ/3} ∪ {|f − h| ≥ κ/3}`. -/
theorem badSet_subset (f : Phase d → ℝ) {h : Phase d → ℝ} (hh : Continuous h) {κ : ℝ≥0∞}
    (hκ0 : κ ≠ 0) :
    badSet f κ ⊆ {z | κ / 3 < maximalFunction (fun y ↦ f y - h y) z} ∪
      {z | κ / 3 ≤ ‖f z - h z‖ₑ} := by
  intro z hz
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hcon
  have hκ3 : κ / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hκ0, ENNReal.ofNat_ne_top⟩
  obtain ⟨r, ⟨hlt, hle⟩, hr⟩ := ((hz.and_eventually
    (eventually_kineticAverage_le hh z hκ3)).and_eventually self_mem_nhdsWithin).exists
  refine hlt.not_ge ((kineticAverage_le f hh z hr).trans ?_)
  exact (add_le_add (add_le_add hcon.1 hle) hcon.2.le).trans_eq (ENNReal.add_thirds κ)

/-- The bad sets of an integrable function are null. -/
theorem volume_badSet_eq_zero {f : Phase d → ℝ} (hf : Integrable f) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκt : κ ≠ ⊤) : volume (badSet f κ) = 0 := by
  have hκ30 : κ / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hκ0, ENNReal.ofNat_ne_top⟩
  have hκ3t : κ / 3 ≠ ⊤ := ENNReal.div_ne_top hκt (by norm_num)
  set C : ℝ≥0∞ := 5 ^ (4 * d + 2) / (κ / 3) + (κ / 3)⁻¹
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hκ30, ENNReal.inv_ne_top.2 hκ30⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  have hη : (ε : ℝ≥0∞) / C ≠ 0 := ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hε.ne', hCt⟩
  obtain ⟨h, -, hfh, hcont, -⟩ := hf.exists_hasCompactSupport_lintegral_sub_le hη
  calc volume (badSet f κ)
      ≤ volume {z | κ / 3 < maximalFunction (fun y ↦ f y - h y) z} +
          volume {z | κ / 3 ≤ ‖f z - h z‖ₑ} :=
        (measure_mono (badSet_subset f hcont hκ0)).trans (measure_union_le _ _)
    _ ≤ 5 ^ (4 * d + 2) / (κ / 3) * (∫⁻ z, ‖f z - h z‖ₑ) + (∫⁻ z, ‖f z - h z‖ₑ) / (κ / 3) :=
        add_le_add (volume_lt_maximalFunction_le _ hκ30)
          (meas_ge_le_lintegral_div (hf.aemeasurable.sub hcont.aemeasurable).eNorm hκ30 hκ3t)
    _ = C * ∫⁻ z, ‖f z - h z‖ₑ := by rw [ENNReal.div_eq_inv_mul (a := ∫⁻ _, _), ← add_mul]
    _ ≤ 0 + ε := by rw [zero_add]; exact (mul_le_mul_right hfh C).trans ENNReal.mul_div_le

/-- **Lebesgue's differentiation theorem with kinetic cylinders** (Imbert, Theorem 4.10.3): for
`f ∈ L¹(ℝ^{1+2d})`, almost every `z` satisfies `⨍_{Q_r(z)} |f − f(z)| → 0` as `r → 0⁺`. -/
theorem ae_tendsto_average {f : Phase d → ℝ} (hf : Integrable f) :
    ∀ᵐ z, Tendsto (fun r ↦ kineticAverage f z r) (𝓝[>] 0) (𝓝 0) := by
  have hnull : ∀ n : ℕ, volume (badSet f ((n : ℝ≥0∞) + 1)⁻¹) = 0 := fun n ↦
    volume_badSet_eq_zero hf (ENNReal.inv_ne_zero.2 (by simp)) (ENNReal.inv_ne_top.2 (by simp))
  have hae : ∀ᵐ z, ∀ n : ℕ, z ∉ badSet f ((n : ℝ≥0∞) + 1)⁻¹ :=
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hnull n)
  filter_upwards [hae] with z hz
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  have := hz n
  simp only [badSet, mem_ofPred_eq, not_frequently, not_lt] at this
  refine this.mono fun r hr ↦ hr.trans (le_trans ?_ hn.le)
  exact ENNReal.inv_le_inv.2 le_self_add

/-- The real-valued form of `ae_tendsto_average`: `⨍ y in Q_r(z), |f y − f z| → 0` for a.e. `z`. -/
theorem ae_tendsto_setAverage {f : Phase d → ℝ} (hf : Integrable f) :
    ∀ᵐ z, Tendsto (fun r ↦ ⨍ y in cyl z r, |f y - f z|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_average hf] with z hz
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hint := (hf.integrableOn.sub (integrableOn_const (C := f z) (volume_cyl_lt_top z hr).ne))
  simp only [Function.comp_apply, kineticAverage, setAverage_eq, smul_eq_mul, ENNReal.toReal_div,
    measureReal_def, div_eq_inv_mul, ← Real.norm_eq_abs]
  exact congrArg _ (integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable).symm

end EllipticRegularity.Kinetic

import PDEResLib.EllipticRegularity.Kinetic.MaximalInequality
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
  set V := volume (cyl z r)
  have hV0 : V ≠ 0 := (volume_cyl_pos z hr).ne'
  have hVt : V ≠ ⊤ := (volume_cyl_lt_top z hr).ne
  have hpt : ∀ y, ‖f y - f z‖ₑ ≤ ‖f y - h y‖ₑ + (‖h y - h z‖ₑ + ‖f z - h z‖ₑ) := fun y ↦ by
    calc ‖f y - f z‖ₑ = ‖(f y - h y) + ((h y - h z) - (f z - h z))‖ₑ := by congr 1; ring
      _ ≤ ‖f y - h y‖ₑ + ‖(h y - h z) - (f z - h z)‖ₑ := eNorm_add_le _ _
      _ ≤ _ := add_le_add le_rfl eNorm_sub_le
  have hint : ∫⁻ y in cyl z r, ‖f y - f z‖ₑ ≤ (∫⁻ y in cyl z r, ‖f y - h y‖ₑ) +
      ((∫⁻ y in cyl z r, ‖h y - h z‖ₑ) + ‖f z - h z‖ₑ * V) := by
    calc _ ≤ ∫⁻ y in cyl z r, (‖f y - h y‖ₑ + (‖h y - h z‖ₑ + ‖f z - h z‖ₑ)) := lintegral_mono hpt
      _ = _ := by
        have hm : Measurable fun y ↦ ‖h y - h z‖ₑ + ‖f z - h z‖ₑ :=
          ((hh.sub continuous_const).eNorm.measurable).add_const _
        rw [lintegral_add_right _ hm, lintegral_add_right _ measurable_const, setLIntegral_const]
  have hM : (∫⁻ y in cyl z r, ‖f y - h y‖ₑ) / V ≤ maximalFunction (fun y ↦ f y - h y) z := by
    unfold maximalFunction
    exact le_iSup₂_of_le z r (le_iSup₂_of_le hr (self_mem_cyl z hr) le_rfl)
  calc kineticAverage f z r ≤ ((∫⁻ y in cyl z r, ‖f y - h y‖ₑ) +
        ((∫⁻ y in cyl z r, ‖h y - h z‖ₑ) + ‖f z - h z‖ₑ * V)) / V := by
        unfold kineticAverage; gcongr
    _ = (∫⁻ y in cyl z r, ‖f y - h y‖ₑ) / V + kineticAverage h z r + ‖f z - h z‖ₑ := by
        rw [ENNReal.add_div, ENNReal.add_div, ENNReal.mul_div_cancel_right hV0 hVt, add_assoc]
        rfl
    _ ≤ _ := by gcongr

/-- For continuous `h`, `⨍_{Q_r(z)} |h − h(z)| ≤ ε` for all small `r > 0`. -/
theorem eventually_kineticAverage_le {h : Phase d → ℝ} (hh : Continuous h) (z : Phase d)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), kineticAverage h z r ≤ ε := by
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hε)
  have hepos : 0 < e := ENNReal.ofReal_pos.1 he
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hh z e hepos
  have hc : 0 < 2 + ‖z.2.2‖ := by positivity
  set ρ := min 1 (δ / (2 + ‖z.2.2‖))
  have hρ : 0 < ρ := lt_min one_pos (div_pos hδ hc)
  filter_upwards [Ioo_mem_nhdsGT hρ] with r ⟨hr0, hrρ⟩
  have hr1 : r < 1 := hrρ.trans_le (min_le_left _ _)
  have hrδ : r * (2 + ‖z.2.2‖) < δ := by
    have := hrρ.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hc] at this
  have hv := norm_nonneg z.2.2
  have hsub : ∀ y ∈ cyl z r, ‖h y - h z‖ₑ ≤ ENNReal.ofReal e := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hy
    have ht : |y.1 - z.1| ≤ r := abs_le.2 ⟨by nlinarith, by linarith⟩
    have h3' : ‖y.2.1 - z.2.1 - (y.1 - z.1) • z.2.2‖ < r := h3.trans_le (by nlinarith)
    have hx : ‖y.2.1 - z.2.1‖ < δ := by
      calc ‖y.2.1 - z.2.1‖ = ‖(y.2.1 - z.2.1 - (y.1 - z.1) • z.2.2) + (y.1 - z.1) • z.2.2‖ := by
            congr 1; abel
        _ ≤ ‖y.2.1 - z.2.1 - (y.1 - z.1) • z.2.2‖ + |y.1 - z.1| * ‖z.2.2‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ < r + r * ‖z.2.2‖ := add_lt_add_of_lt_of_le h3' (mul_le_mul_of_nonneg_right ht hv)
        _ < δ := by nlinarith
    have hd : dist y z < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (ht.trans_lt (by nlinarith)) (max_lt hx (h4.trans (by nlinarith)))
    have := hcont y hd
    rw [Real.dist_eq] at this
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal this.le
  calc kineticAverage h z r ≤ (ENNReal.ofReal e * volume (cyl z r)) / volume (cyl z r) := by
        unfold kineticAverage
        gcongr
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (measurableSet_cyl _ _) hsub
    _ = ENNReal.ofReal e :=
        ENNReal.mul_div_cancel_right (volume_cyl_pos z hr0).ne' (volume_cyl_lt_top z hr0).ne
    _ ≤ ε := heε.le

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
  obtain ⟨hM, hc⟩ := hcon
  have hκ3 : κ / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hκ0, ENNReal.ofNat_ne_top⟩
  obtain ⟨r, ⟨hlt, hle⟩, hr⟩ :=
    ((hz.and_eventually (eventually_kineticAverage_le hh z hκ3)).and_eventually
    self_mem_nhdsWithin).exists
  have : κ < κ := by
    calc κ < kineticAverage f z r := hlt
      _ ≤ maximalFunction (fun y ↦ f y - h y) z + kineticAverage h z r + ‖f z - h z‖ₑ :=
          kineticAverage_le f hh z hr
      _ ≤ κ / 3 + κ / 3 + κ / 3 := add_le_add (add_le_add hM hle) hc.le
      _ = κ := ENNReal.add_thirds κ
  exact lt_irrefl κ this

/-- The bad sets of an integrable function are null. -/
theorem volume_badSet_eq_zero {f : Phase d → ℝ} (hf : Integrable f) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκt : κ ≠ ⊤) : volume (badSet f κ) = 0 := by
  set κ3 := κ / 3
  have hκ30 : κ3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hκ0, ENNReal.ofNat_ne_top⟩
  have hκ3t : κ3 ≠ ⊤ := ENNReal.div_ne_top hκt (by norm_num)
  set C : ℝ≥0∞ := 5 ^ (4 * d + 2) / κ3 + κ3⁻¹
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hκ30, ENNReal.inv_ne_top.2 hκ30⟩
  have hC0 : C ≠ 0 := by
    simp only [C, ne_eq, add_eq_zero, ENNReal.inv_eq_zero, not_and_or]
    exact Or.inr hκ3t
  -- the bound for every approximation level `η`
  have key : ∀ η : ℝ≥0∞, η ≠ 0 → volume (badSet f κ) ≤ C * η := by
    intro η hη
    obtain ⟨h, -, hfh, hcont, -⟩ := hf.exists_hasCompactSupport_lintegral_sub_le hη
    have hmeas : AEMeasurable (fun z ↦ ‖f z - h z‖ₑ) volume :=
      (hf.aemeasurable.sub hcont.aemeasurable).eNorm
    calc volume (badSet f κ)
        ≤ volume {z | κ3 < maximalFunction (fun y ↦ f y - h y) z} +
            volume {z | κ3 ≤ ‖f z - h z‖ₑ} :=
          (measure_mono (badSet_subset f hcont hκ0)).trans (measure_union_le _ _)
      _ ≤ 5 ^ (4 * d + 2) / κ3 * (∫⁻ z, ‖f z - h z‖ₑ) + (∫⁻ z, ‖f z - h z‖ₑ) / κ3 :=
          add_le_add (volume_lt_maximalFunction_le _ hκ30)
            (meas_ge_le_lintegral_div hmeas hκ30 hκ3t)
      _ ≤ 5 ^ (4 * d + 2) / κ3 * η + κ3⁻¹ * η := by
          rw [ENNReal.div_eq_inv_mul (a := ∫⁻ z, ‖f z - h z‖ₑ)]
          gcongr
      _ = C * η := (add_mul _ _ _).symm
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  have hη : (ε : ℝ≥0∞) / C ≠ 0 := ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hε.ne', hCt⟩
  calc volume (badSet f κ) ≤ C * ((ε : ℝ≥0∞) / C) := key _ hη
    _ = ε := ENNReal.mul_div_cancel hC0 hCt
    _ = 0 + ε := (zero_add _).symm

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
  have hreal : Tendsto (fun r ↦ (kineticAverage f z r).toReal) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
    rwa [ENNReal.toReal_zero] at this
  refine hreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hint : IntegrableOn (fun y ↦ |f y - f z|) (cyl z r) :=
    (hf.integrableOn.sub (integrableOn_const (volume_cyl_lt_top z hr).ne)).abs
  rw [setAverage_eq, smul_eq_mul, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y ↦ abs_nonneg _) hint.aestronglyMeasurable, kineticAverage,
    ENNReal.toReal_div, measureReal_def, div_eq_inv_mul]
  simp only [Real.eNorm_eq_ofReal_abs]

end EllipticRegularity.Kinetic

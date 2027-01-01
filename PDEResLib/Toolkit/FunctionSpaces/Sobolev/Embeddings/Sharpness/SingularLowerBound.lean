import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Sharpness.RadialPower
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.HigherOrder

/-!
# Sobolev functions cannot dominate strong point singularities

Let `E` be a real inner-product space of dimension `n ≥ 1` with an additive Haar measure `μ`,
`Ω ⊆ E` open and `y ∈ Ω`. If `w` dominates `c ‖x - y‖^{-a}` (`c > 0`) a.e. on `Ω`, then:

* `w ∈ L^q(Ω)` forces `a q < n` (`PDEResLib.mul_lt_of_memLp_of_ae_le`);
* `w` has no representative continuous at `y` if `a > 0`
  (`PDEResLib.not_ae_le_of_continuousAt`);
* `w ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, forces `a < n/p - 1` (`PDEResLib.MemWkp.lt_of_ae_le`), for any
  open `Ω` (only a ball around `y` is used). This is sharp: `‖x - y‖^{-a} ∈ W^{1,p}` near `y` for
  `a < n/p - 1`.

The second-difference inequality `‖y + h‖^b + ‖y - h‖^b - 2‖y‖^b ≥ (2^b - 2)‖h‖^b` (`0 < b ≤ 1`),
used with these bounds in exercises, is `SecondDifference.norm_secondDiff_ge`
(`Toolkit/Calculus/Differentiation/SecondDifferenceRpow.lean`), valid in any real normed space.

## Implementation notes

* `MemWkp.lt_of_ae_le` restricts `w` to a ball `B(y, r) ⊆ Ω` (which has the cone condition) and
  uses the Sobolev embeddings on the ball: for `p < n`, `w ∈ L^{p*}` (critical embedding) and
  `a p* < n ⟺ a < n/p - 1`; for `p ≥ n`, `w ∈ L^q` for every `q < ∞` (subcritical embedding), which
  contradicts `a q < n` for `q ≥ n/a`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **A function in `L^q(Ω)` dominating `c ‖x - y‖^{-a}` near `y ∈ Ω`**: `a q < n`,
`n = dim E ≥ 1`. -/
theorem mul_lt_of_memLp_of_ae_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : 0 < finrank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Ω) {q : ℝ} (hq : 0 < q) {a c : ℝ} (hc : 0 < c) {w : E → ℝ}
    (hw : MemLp w (ENNReal.ofReal q) (μ.restrict Ω))
    (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    a * q < finrank ℝ E := by
  have hT := (measurePreserving_add_right μ y).restrict_preimage hΩ.measurableSet
  have hv : MemLp (fun z : E ↦ ‖z‖ ^ (-a)) (ENNReal.ofReal q) (μ.restrict ((· + y) ⁻¹' Ω)) := by
    refine (hw.comp_measurePreserving hT).of_le_mul (c := c⁻¹)
      (measurable_norm.pow_const _).aestronglyMeasurable
      ((hT.quasiMeasurePreserving.ae hle).mono fun z hz ↦ ?_)
    rw [add_sub_cancel_right] at hz
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, le_div_iff₀' hc]
    exact hz.trans (le_abs_self _)
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 (hΩ.preimage (continuous_add_const y)) 0 (by simpa)
  have h := (memLp_norm_rpow_iff μ hn hr (-a) (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top).1 (hv.mono_measure (Measure.restrict_mono hrΩ le_rfl))
  rw [ENNReal.toReal_ofReal hq.le] at h
  linarith

omit [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- **No representative continuous at the singularity**: if `w` dominates `c ‖x - y‖^{-a}`
(`a > 0`, `c > 0`) a.e. on the open set `Ω ∋ y`, then no `g` continuous at `y` agrees with `w`
a.e. on `Ω`. -/
theorem not_ae_le_of_continuousAt [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Ω) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {g w : E → ℝ} (hg : ContinuousAt g y)
    (hgw : g =ᵐ[μ.restrict Ω] w) (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    False := by
  have hT : Tendsto (fun z ↦ c * ‖z - y‖ ^ (-a)) (𝓝[≠] y) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 ha)).comp
      (tendsto_norm_sub_self_nhdsNE y)).const_mul_atTop hc
  have hs : ∀ᶠ z in 𝓝[≠] y, z ∈ Ω ∧ g z < c * ‖z - y‖ ^ (-a) := by
    refine .and (nhdsWithin_le_nhds (hΩ.mem_nhds hy)) ?_
    filter_upwards [hT.eventually_gt_atTop (g y + 1),
      nhdsWithin_le_nhds (hg.eventually (gt_mem_nhds (lt_add_one (g y))))] with z h1 h2
    exact h2.trans h1
  refine (Measure.measure_pos_of_mem_nhds μ (eventually_nhdsWithin_iff.1 hs)).ne'
    (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 (hgw.and hle),
    compl_mem_ae_iff.2 (measure_singleton (μ := μ) y)] with z hz hzy h
  obtain ⟨hzΩ, hlt⟩ := h hzy
  exact ((hz hzΩ).2.trans_eq (hz hzΩ).1.symm).not_gt hlt

/-- **Sobolev functions cannot dominate strong point singularities**: if `w ∈ W^{1,p}(Ω)`,
`1 ≤ p < ∞`, `Ω` open, dominates `c ‖x - y‖^{-a}` a.e. on `Ω` for some `y ∈ Ω`, `a > 0`, `c > 0`,
then `a < n/p - 1`, `n = dim E ≥ 1`. -/
theorem MemWkp.lt_of_ae_le (hn : 0 < finrank ℝ E) {Ω : Opens E} {y : E} (hy : y ∈ Ω) {p : ℝ}
    (hp : 1 ≤ p) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {w : E → ℝ}
    (hw : MemWkp μ Ω (ENNReal.ofReal p) 1 w)
    (hle : ∀ᵐ z ∂μ.restrict Ω, c * ‖z - y‖ ^ (-a) ≤ w z) :
    a < finrank ℝ E / p - 1 := by
  have := Module.nontrivial_of_finrank_pos hn
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen y hy
  set B : Opens E := ⟨ball y r, isOpen_ball⟩
  have hwB : MemWkp μ B (ENNReal.ofReal p) 1 w := hw.mono_set (show B ≤ Ω from hrΩ)
  have hcone : HasConeCondition (B : Set E) := hasConeCondition_ball y hr
  have hmul {q : ℝ} (hq : 0 < q) (h : MemLp w (ENNReal.ofReal q) (μ.restrict B)) :
      a * q < finrank ℝ E :=
    mul_lt_of_memLp_of_ae_le hn isOpen_ball (mem_ball_self hr) hq hc h
      (ae_restrict_of_ae_restrict_of_subset hrΩ hle)
  have hp0 : 0 < p := one_pos.trans_le hp
  have hn0 : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn
  rcases lt_or_ge p (finrank ℝ E) with hpn | hpn
  · -- `w ∈ L^q(B)`, `1/q = 1/p - 1/n`
    have hpos : 0 < p⁻¹ - 1 / (finrank ℝ E : ℝ) := by
      rw [one_div]; exact sub_pos.2 (inv_strictAnti₀ hp0 hpn)
    have hL : MemLp w (ENNReal.ofReal (p⁻¹ - 1 / (finrank ℝ E : ℝ))⁻¹) (μ.restrict B) := by
      have hq : ((p⁻¹ - 1 / (finrank ℝ E : ℝ))⁻¹.toNNReal : ℝ)⁻¹ =
          p⁻¹ - (1 : ℕ) / finrank ℝ E := by
        rw [Real.coe_toNNReal _ (inv_pos.2 hpos).le, inv_inv, Nat.cast_one]
      rcases hp.eq_or_lt with rfl | hp1
      · rw [ENNReal.ofReal_one] at hwB
        exact (MemWkp.memWkp_of_hasConeCondition_critical_one (j := 0) hcone
          (by exact_mod_cast hpn) le_rfl (by exact_mod_cast hpn) (by simpa using hq) hwB).memLp
      · exact (MemWkp.memWkp_of_hasConeCondition_critical (j := 0) (m := 1) (p := p.toNNReal) hcone
          (by simpa using hp1) (by simpa [hp0.le] using hpn)
          (by rwa [Real.coe_toNNReal _ hp0.le]) hwB).memLp
    have h := hmul (inv_pos.2 hpos) hL
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos] at h
    convert h using 1
    field_simp
  · -- `w ∈ L^q(B)` for every `q < ∞`
    have hq1 : 1 ≤ Max.max 1 (finrank ℝ E / a) := le_max_left _ _
    have h := hmul (one_pos.trans_le hq1) (hwB.memLp_of_hasConeCondition hcone isBounded_ball
      (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.2 hq1) (.inr ?_))
    · exact absurd h (not_lt.2 ((div_le_iff₀' ha).1 (le_max_right _ _)))
    · rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by positivity), Nat.cast_one,
        one_div]
      exact (sub_nonpos.2 (inv_anti₀ hn0 hpn)).trans_lt (by positivity)

end PDEResLib

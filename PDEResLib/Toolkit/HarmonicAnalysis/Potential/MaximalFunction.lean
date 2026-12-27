import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# The centred maximal function on a finite-dimensional normed space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`. For `f : E → ℝ≥0∞` the **centred maximal function** is
`M f (x) = sup_{r > 0} μ(B(x, r))⁻¹ ∫_{B(x, r)} f dμ` (`PDEResLib.maximalFunction`), with the open
balls of the norm of `E`. This file proves its weak type `(1, 1)` and its strong type `(p, p)`,
`1 < p ≤ ∞`, with explicit constants depending only on `n` and `p`.

## Main results

* `PDEResLib.lowerSemicontinuous_maximalFunction`: `M f` is lower semicontinuous (for every `f`),
  hence measurable (`PDEResLib.measurable_maximalFunction`).
* `PDEResLib.mul_measure_lt_maximalFunction_le`: **weak type `(1, 1)`**,
  `t · μ{M f > t} ≤ 3ⁿ ∫ f` for every `f` and every `t` (Vitali covering lemma).
* `PDEResLib.lintegral_maximalFunction_rpow_le`: **strong type `(p, p)`** (the maximal theorem of
  Hardy–Littlewood and Wiener), `∫ (M f)ᵖ ≤ 2ᵖ 3ⁿ p/(p-1) ∫ fᵖ` for `1 < p < ∞` and
  a.e.-measurable `f`; `PDEResLib.eLpNorm_maximalFunction_le` is the norm form
  `‖M f‖_{Lᵖ} ≤ 2 (3ⁿ p/(p-1))^{1/p} ‖f‖_{Lᵖ}`, and `PDEResLib.eLpNorm_maximalFunction_top_le`
  the case `p = ∞` with constant `1`.
* `PDEResLib.lintegral_rpow_eq_lintegral_meas_lt`: the **layer-cake formula** for
  `ℝ≥0∞`-valued functions, `∫ Gᵖ = ∫_{(0,∞)} μ{G > s} p s^{p-1} ds` (`G` may take the value `∞`).

Auxiliary: `PDEResLib.lintegral_ball_le_measure_mul_maximalFunction`
(`∫_{B(x,r)} f ≤ μ(B(x,r)) M f (x)`), `PDEResLib.maximalFunction_le_of_forall`,
`PDEResLib.maximalFunction_congr_ae`, `PDEResLib.maximalFunction_le_add`,
`PDEResLib.lintegral_Ioi_indicator_rpow` (`∫_{(0,∞)} 1_{s < a} p s^{p-1} ds = aᵖ`).

## Implementation notes

* Weak type: by inner regularity it suffices to bound `μ(K)` for compact `K ⊆ {M f > t}`. A finite
  subfamily of the balls with mean `> t` covers `K`, and Mathlib's Vitali lemma
  (`Vitali.exists_disjoint_subfamily_covering_enlargement_ball`) extracts a disjoint subfamily
  whose `τ`-fold enlargements cover, for every `τ > 3`; letting `τ → 3` gives the constant `3ⁿ`.
  No measurability of `f` is needed.
* Strong type: `M f ≤ M (f 1_{f > s}) + s`, so `μ{M f > 2s} ≤ 3ⁿ s⁻¹ ∫_{f > s} f`; the
  layer-cake formula and Tonelli give the bound (Stein, *Singular integrals*, I.1.3).
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### The layer-cake formula for `ℝ≥0∞`-valued functions -/

section LayerCake

/-- `∫_{(0,∞)} 1_{s < a} p s^{p-1} ds = aᵖ` for every `a ∈ [0, ∞]` and `p > 0`. -/
theorem lintegral_Ioi_indicator_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < a}.indicator
      (fun s => ENNReal.ofReal (p * s ^ (p - 1))) s = a ^ p := by
  have key : ∀ g : ℝ, 0 < g →
      ∫⁻ s in Ioo 0 g, ENNReal.ofReal (p * s ^ (p - 1)) = ENNReal.ofReal (g ^ p) := by
    intro g hg
    simp_rw [ENNReal.ofReal_mul hp.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow (by linarith) hg,
      ← ENNReal.ofReal_mul hp.le, sub_add_cancel, mul_div_cancel₀ _ hp.ne']
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp only [ENNReal.ofReal_lt_top, setOf_true, indicator_univ, ENNReal.top_rpow_of_pos hp]
    refine ENNReal.eq_top_of_forall_nnreal_le fun N => ?_
    set g : ℝ := ((N : ℝ) + 1) ^ (1 / p)
    have hg : 0 < g := Real.rpow_pos_of_pos (by positivity) _
    calc (N : ℝ≥0∞) ≤ ENNReal.ofReal (g ^ p) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one,
            ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal]
          exact le_self_add
      _ = ∫⁻ s in Ioo 0 g, ENNReal.ofReal (p * s ^ (p - 1)) := (key g hg).symm
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  obtain ⟨g, hg0, rfl⟩ : ∃ g : ℝ, 0 ≤ g ∧ ENNReal.ofReal g = a :=
    ⟨a.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha⟩
  rcases hg0.eq_or_lt with rfl | hg
  · simp [ENNReal.zero_rpow_of_pos hp]
  have hset : {s : ℝ | ENNReal.ofReal s < ENNReal.ofReal g} = Iio g := by
    ext s; simp [ENNReal.ofReal_lt_ofReal_iff hg]
  rw [hset, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio, key g hg,
    ENNReal.ofReal_rpow_of_nonneg hg.le hp.le]

variable {α : Type*} [MeasurableSpace α]

/-- **The layer-cake formula** for an a.e.-measurable `G : α → ℝ≥0∞` (which may take the value `∞`)
and `p > 0`: `∫ Gᵖ dν = ∫_{(0,∞)} ν{G > s} p s^{p-1} ds`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {ν : Measure α} [SFinite ν] {G : α → ℝ≥0∞}
    (hG : AEMeasurable G ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, G x ^ p ∂ν =
      ∫⁻ s in Ioi (0 : ℝ), ν {x | ENNReal.ofReal s < G x} * ENNReal.ofReal (p * s ^ (p - 1)) := by
  set G' := hG.mk G
  have hGG : G =ᵐ[ν] G' := hG.ae_eq_mk
  have hset : ∀ s : ℝ, ν {x | ENNReal.ofReal s < G x} = ν {x | ENNReal.ofReal s < G' x} :=
    fun s => measure_congr (hGG.mono fun x hx => by
      show (ENNReal.ofReal s < G x) ↔ (ENNReal.ofReal s < G' x); rw [hx])
  simp_rw [hset]
  rw [lintegral_congr_ae (hGG.mono fun x hx => show G x ^ p = G' x ^ p by rw [hx])]
  have hG' : Measurable G' := hG.measurable_mk
  set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (p * s ^ (p - 1))
  have hφ : Measurable φ := by fun_prop
  calc ∫⁻ x, G' x ^ p ∂ν
      = ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < G' x}.indicator φ s) ∂ν := by
        simp_rw [φ, lintegral_Ioi_indicator_rpow _ hp]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, {s : ℝ | ENNReal.ofReal s < G' x}.indicator φ s ∂ν := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have hm : MeasurableSet {q : α × ℝ | ENNReal.ofReal q.2 < G' q.1} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            (hG'.comp measurable_fst)
        exact (hφ.comp measurable_snd).indicator hm
    _ = _ := by
        refine lintegral_congr fun s => ?_
        have h : (fun x => {s : ℝ | ENNReal.ofReal s < G' x}.indicator φ s) =
            {x | ENNReal.ofReal s < G' x}.indicator fun _ => φ s := by
          ext x; simp [indicator_apply]
        rw [h, lintegral_indicator_const (measurableSet_lt measurable_const hG'), mul_comm]

end LayerCake

/-! ### The maximal function -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The **centred maximal function** `M f (x) = sup_{r > 0} μ(B(x, r))⁻¹ ∫_{B(x, r)} f dμ` of
`f : E → ℝ≥0∞`, over the open balls of the norm of `E`. -/
def maximalFunction (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ

variable {μ}

omit [BorelSpace E] in
/-- `∫_{B(x,r)} f ≤ μ(B(x,r)) M f (x)` for `r > 0`. -/
theorem lintegral_ball_le_measure_mul_maximalFunction (f : E → ℝ≥0∞) (x : E) {r : ℝ}
    (hr : 0 < r) : ∫⁻ y in ball x r, f y ∂μ ≤ μ (ball x r) * maximalFunction μ f x := by
  have h0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have ht : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ y in ball x r, f y ∂μ
      = μ (ball x r) * ((μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun r (_ : 0 < r) => (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ)
          r hr

omit [BorelSpace E] in
/-- If `∫_{B(x,r)} f ≤ c μ(B(x,r))` for every `r > 0`, then `M f (x) ≤ c`. -/
theorem maximalFunction_le_of_forall {f : E → ℝ≥0∞} {x : E} {c : ℝ≥0∞}
    (h : ∀ r > 0, ∫⁻ y in ball x r, f y ∂μ ≤ c * μ (ball x r)) : maximalFunction μ f x ≤ c := by
  refine iSup₂_le fun r hr => ?_
  have h0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have ht : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ ≤ (μ (ball x r))⁻¹ * (c * μ (ball x r)) := by
        gcongr; exact h r hr
    _ = c := by rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The maximal function only depends on the a.e. class of `f`. -/
theorem maximalFunction_congr_ae {f g : E → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    maximalFunction μ f = maximalFunction μ g := by
  ext x
  simp only [maximalFunction]
  congr! 4 with r hr
  exact lintegral_congr_ae (ae_restrict_of_ae h)

/-- **Lower semicontinuity** of the maximal function (for every `f`). -/
theorem lowerSemicontinuous_maximalFunction (f : E → ℝ≥0∞) :
    LowerSemicontinuous (maximalFunction μ f) := by
  intro x t ht
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ht
  obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
  set I := ∫⁻ y in ball x r, f y ∂μ
  set ω := μ (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  -- the mean of `f` over `B(x, r)`, with the measure of a larger ball in the denominator
  set m : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal (s ^ finrank ℝ E) * ω)⁻¹ * I
  have hm : Tendsto m (𝓝 r) (𝓝 (m r)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ?_)
    · refine Tendsto.inv (ENNReal.Tendsto.mul_const ?_ (Or.inr hωt))
      exact ENNReal.tendsto_ofReal ((continuous_pow _).tendsto r)
    · rw [Ne, ENNReal.inv_eq_zero]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt
  have hmr : t < m r := by
    simpa [m, Measure.addHaar_ball_of_pos μ x hr0] using hr
  obtain ⟨s, hst, hrs⟩ := ((hm.eventually (lt_mem_nhds hmr)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] r)
  have hs0 : 0 < s := hr0.trans hrs
  filter_upwards [ball_mem_nhds x (sub_pos.2 hrs)] with x' hx'
  have hsub : ball x r ⊆ ball x' s := by
    intro y hy
    rw [mem_ball] at hy hx' ⊢
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
      _ < r + (s - r) := add_lt_add hy (by rwa [dist_comm])
      _ = s := by ring
  refine hst.trans_le ?_
  calc m s ≤ (μ (ball x' s))⁻¹ * ∫⁻ y in ball x' s, f y ∂μ := by
        rw [Measure.addHaar_ball_of_pos μ x' hs0]
        exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
    _ ≤ maximalFunction μ f x' :=
        le_iSup₂ (f := fun r (_ : 0 < r) => (μ (ball x' r))⁻¹ * ∫⁻ y in ball x' r, f y ∂μ) s hs0

/-- The maximal function is measurable (for every `f`). -/
@[fun_prop]
theorem measurable_maximalFunction (f : E → ℝ≥0∞) : Measurable (maximalFunction μ f) :=
  (lowerSemicontinuous_maximalFunction f).measurable

/-! ### Weak type `(1, 1)` -/

/-- Weak type `(1, 1)` with the constant `τⁿ`, for every `τ > 3`. -/
private theorem mul_measure_lt_maximalFunction_le_of_three_lt (f : E → ℝ≥0∞) (t : ℝ≥0∞) {τ : ℝ}
    (hτ : 3 < τ) :
    t * μ {x | t < maximalFunction μ f x} ≤
      ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ x, f x ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  set U := {x | t < maximalFunction μ f x}
  have hU : IsOpen U := (lowerSemicontinuous_maximalFunction f).isOpen_preimage t
  rw [hU.measure_eq_iSup_isCompact μ, ENNReal.mul_iSup]
  refine iSup_le fun K => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hKU => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hK => ?_
  -- every point of `U` is the centre of a ball on which the mean of `f` exceeds `t`
  have hball : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ t * μ (ball x r) < ∫⁻ y in ball x r, f y ∂μ := by
    intro x hx
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 (show t < maximalFunction μ f x from hx)
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    refine ⟨r, hr0, ?_⟩
    rw [← ENNReal.div_eq_inv_mul, ENNReal.lt_div_iff_mul_lt (Or.inl (measure_ball_pos μ x hr0).ne')
      (Or.inl measure_ball_lt_top.ne)] at hr
    exact hr
  choose! r hr0 hr using hball
  obtain ⟨s, hsK, hKs⟩ := hK.elim_nhds_subcover (fun x => ball x (r x))
    fun x hx => ball_mem_nhds x (hr0 x (hKU hx))
  have hrR : ∀ a ∈ (s : Set E), r a ≤ ∑ x ∈ s, r x := fun a ha =>
    Finset.single_le_sum (fun x hx => (hr0 x (hKU (hsK x hx))).le) ha
  obtain ⟨u, hus, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (s : Set E) id r _ hrR τ hτ
  have hufin : u.Finite := s.finite_toSet.subset hus
  set u' := hufin.toFinset
  have hu' : ∀ b ∈ u', b ∈ s := fun b hb => hus (hufin.mem_toFinset.1 hb)
  have hτ0 : 0 ≤ τ := by linarith
  -- the enlarged balls have measure `τⁿ μ(B)`
  have hmeas : ∀ b ∈ u', μ (ball b (τ * r b)) =
      ENNReal.ofReal (τ ^ finrank ℝ E) * μ (ball b (r b)) :=
    fun b hb => by
      have hrb := hr0 b (hKU (hsK b (hu' b hb)))
      rw [Measure.addHaar_ball_of_pos μ b (mul_pos (by linarith) hrb),
        Measure.addHaar_ball_of_pos μ b hrb, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  calc t * μ K ≤ t * μ (⋃ b ∈ u', ball b (τ * r b)) := by
        gcongr
        intro y hy
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hKs hy)
        obtain ⟨b, hbu, hab⟩ := hcov a ha
        exact mem_iUnion₂.2 ⟨b, hufin.mem_toFinset.2 hbu, hab hya⟩
    _ ≤ t * ∑ b ∈ u', μ (ball b (τ * r b)) := by gcongr; exact measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (τ ^ finrank ℝ E) * ∑ b ∈ u', t * μ (ball b (r b)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hmeas b hb]; ring
    _ ≤ ENNReal.ofReal (τ ^ finrank ℝ E) * ∑ b ∈ u', ∫⁻ y in ball b (r b), f y ∂μ := by
        gcongr with b hb
        exact (hr b (hKU (hsK b (hu' b hb)))).le
    _ = ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ y in ⋃ b ∈ u', ball b (r b), f y ∂μ := by
        rw [lintegral_biUnion_finset _ (fun b _ => measurableSet_ball)]
        intro a ha b hb hab
        exact hdisj (hufin.mem_toFinset.1 ha) (hufin.mem_toFinset.1 hb) hab
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- **Weak type `(1, 1)` of the maximal function**: `t · μ{M f > t} ≤ 3ⁿ ∫ f` for every
`f : E → ℝ≥0∞` (not necessarily measurable) and every `t`, `n = dim E`. -/
theorem mul_measure_lt_maximalFunction_le (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < maximalFunction μ f x} ≤ 3 ^ finrank ℝ E * ∫⁻ x, f x ∂μ := by
  have hlim : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ x, f x ∂μ) (𝓝[>] 3)
      (𝓝 (ENNReal.ofReal (3 ^ finrank ℝ E) * ∫⁻ x, f x ∂μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
    exact (ENNReal.tendsto_ofReal ((continuous_pow _).tendsto 3)).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ =>
    mul_measure_lt_maximalFunction_le_of_three_lt f t (μ := μ) hτ)
  rwa [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h

/-! ### Strong type `(p, p)` -/

omit [BorelSpace E] in
/-- `M f ≤ M (f 1_{f > s}) + s`. -/
theorem maximalFunction_le_add {f : E → ℝ≥0∞} (s : ℝ≥0∞) (x : E) :
    maximalFunction μ f x ≤ maximalFunction μ ({y | s < f y}.indicator f) x + s := by
  refine maximalFunction_le_of_forall fun r hr => ?_
  calc ∫⁻ y in ball x r, f y ∂μ ≤ ∫⁻ y in ball x r, ({y | s < f y}.indicator f y + s) ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : s < f y
        · rw [indicator_of_mem (show y ∈ {y | s < f y} from hy)]; exact le_self_add
        · exact (not_lt.1 hy).trans le_add_self
    _ = ∫⁻ y in ball x r, {y | s < f y}.indicator f y ∂μ + s * μ (ball x r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ maximalFunction μ ({y | s < f y}.indicator f) x * μ (ball x r) + s * μ (ball x r) := by
        gcongr
        rw [mul_comm]
        exact lintegral_ball_le_measure_mul_maximalFunction _ x hr
    _ = _ := by ring

/-- The good-λ form of the weak type: `μ{M f > 2s} ≤ 3ⁿ s⁻¹ ∫_{f > s} f`. -/
private theorem measure_lt_maximalFunction_div_two_le (f : E → ℝ≥0∞) (s : ℝ≥0∞) :
    s * μ {x | s < maximalFunction μ f x / 2} ≤
      3 ^ finrank ℝ E * ∫⁻ x, {y | s < f y}.indicator f x ∂μ := by
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) (mul_measure_lt_maximalFunction_le _ s)
  intro x hx
  simp only [mem_setOf_eq] at hx ⊢
  have h2 : s * 2 < maximalFunction μ f x := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at hx
  by_contra hle
  have := (maximalFunction_le_add (μ := μ) (f := f) s x).trans (add_le_add (not_lt.1 hle) le_rfl)
  rw [← two_mul, mul_comm] at this
  exact absurd (h2.trans_le this) (lt_irrefl _)

omit [BorelSpace E] in
/-- Tonelli for the strong-type bound: `∫_{(0,∞)} (∫_{g > s} g) p s^{p-2} ds = p/(p-1) ∫ gᵖ`. -/
private theorem lintegral_Ioi_lintegral_indicator_mul {g : E → ℝ≥0∞} (hg : Measurable g) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) *
      ENNReal.ofReal (p * s ^ (p - 2)) = ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ := by
  have hp1 : 0 < p - 1 := by linarith
  set c : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (p * s ^ (p - 2))
  have hc : Measurable c := by fun_prop
  have hm : MeasurableSet {q : E × ℝ | ENNReal.ofReal q.2 < g q.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
  calc ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) * c s
      = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, g x * {s : ℝ | ENNReal.ofReal s < g x}.indicator c s ∂μ := by
        refine lintegral_congr fun s => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        by_cases h : ENNReal.ofReal s < g x <;> simp [indicator, h, c]
    _ = ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ), g x * {s : ℝ | ENNReal.ofReal s < g x}.indicator c s) ∂μ := by
        refine (lintegral_lintegral_swap (Measurable.aemeasurable ?_)).symm
        exact (hg.comp measurable_fst).mul ((hc.comp measurable_snd).indicator hm)
    _ = ∫⁻ x, g x * (ENNReal.ofReal (p / (p - 1)) * g x ^ (p - 1)) ∂μ := by
        refine lintegral_congr fun x => ?_
        have hind : ∀ s : ℝ, {s : ℝ | ENNReal.ofReal s < g x}.indicator c s =
            ENNReal.ofReal (p / (p - 1)) * {s : ℝ | ENNReal.ofReal s < g x}.indicator
              (fun s => ENNReal.ofReal ((p - 1) * s ^ (p - 1 - 1))) s := fun s => by
          by_cases h : ENNReal.ofReal s < g x
          · simp only [indicator, mem_setOf_eq, h, if_true, c]
            rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hp1.le), ← mul_assoc,
              div_mul_cancel₀ _ hp1.ne', show p - 1 - 1 = p - 2 by ring]
          · simp [indicator, h]
        rw [lintegral_const_mul _ (hc.indicator (measurableSet_lt ENNReal.measurable_ofReal
          measurable_const))]
        simp_rw [hind]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_indicator_rpow _ hp1]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have h : g x ^ p = g x * g x ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one]
        rw [h]; ring

/-- **Strong type `(p, p)` of the maximal function** (maximal theorem): for `1 < p < ∞` and
a.e.-measurable `f : E → ℝ≥0∞`, `∫ (M f)ᵖ ≤ 2ᵖ 3ⁿ p/(p-1) ∫ fᵖ`, `n = dim E`. -/
theorem lintegral_maximalFunction_rpow_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, maximalFunction μ f x ^ p ∂μ ≤
      2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, f x ^ p ∂μ := by
  rw [maximalFunction_congr_ae hf.ae_eq_mk,
    lintegral_congr_ae (hf.ae_eq_mk.mono fun x hx => show f x ^ p = hf.mk f x ^ p by rw [hx])]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hp0 : 0 < p := by linarith
  set G : E → ℝ≥0∞ := fun x => maximalFunction μ g x / 2
  have hG : Measurable G := (measurable_maximalFunction g).div_const 2
  have hMG : ∀ x, maximalFunction μ g x ^ p = 2 ^ p * G x ^ p := fun x => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_div_cancel two_ne_zero
      ENNReal.ofNat_ne_top]
  simp_rw [hMG]
  rw [lintegral_const_mul _ (hG.pow_const p), mul_assoc, mul_assoc]
  gcongr
  rw [lintegral_rpow_eq_lintegral_meas_lt hG.aemeasurable hp0]
  set c : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (p * s ^ (p - 2))
  -- the level sets of `M g / 2`
  have hlevel : ∀ s ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal s < G x} * ENNReal.ofReal
      (p * s ^ (p - 1)) ≤ 3 ^ finrank ℝ E *
        ((∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) * c s) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have hsplit : ENNReal.ofReal (p * s ^ (p - 1)) = ENNReal.ofReal s * c s := by
      rw [← ENNReal.ofReal_mul hs0.le]
      congr 1
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hs0.ne']
      ring
    rw [hsplit]
    calc μ {x | ENNReal.ofReal s < G x} * (ENNReal.ofReal s * c s)
        = ENNReal.ofReal s * μ {x | ENNReal.ofReal s < G x} * c s := by ring
      _ ≤ 3 ^ finrank ℝ E * (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) * c s :=
          mul_le_mul' (measure_lt_maximalFunction_div_two_le (μ := μ) g _) le_rfl
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_Ioi hlevel).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_Ioi_lintegral_indicator_mul hg hp]

/-- **Strong type `(p, p)` of the maximal function, norm form**: for `1 < p < ∞` and
a.e.-measurable `f : E → ℝ≥0∞`, `‖M f‖_{Lᵖ} ≤ 2 (3ⁿ p/(p-1))^{1/p} ‖f‖_{Lᵖ}`, `n = dim E`. -/
theorem eLpNorm_maximalFunction_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ⊤) :
    eLpNorm (maximalFunction μ f) p μ ≤ 2 * (3 ^ finrank ℝ E *
      ENNReal.ofReal (p.toReal / (p.toReal - 1))) ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hP : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
      (measurable_maximalFunction f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable]
  simp only [enorm_eq_self]
  calc (∫⁻ x, maximalFunction μ f x ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (2 ^ p.toReal * 3 ^ finrank ℝ E * ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          ∫⁻ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_maximalFunction_rpow_le hf hP) (by positivity)
    _ = _ := by
        rw [mul_assoc (2 ^ p.toReal), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hP0.ne', ENNReal.rpow_one, mul_assoc]

/-- **The maximal function on `L^∞`**: `‖M f‖_{L^∞} ≤ ‖f‖_{L^∞}` for a.e.-measurable
`f : E → ℝ≥0∞`. -/
theorem eLpNorm_maximalFunction_top_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm (maximalFunction μ f) ⊤ μ ≤ eLpNorm f ⊤ μ := by
  rw [eLpNorm_exponent_top (measurable_maximalFunction f).aestronglyMeasurable,
    eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
  rw [enorm_eq_self]
  refine maximalFunction_le_of_forall fun r _ => ?_
  rw [← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
  rwa [enorm_eq_self] at hy

end PDEResLib

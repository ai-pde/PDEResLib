import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp

/-!
# Piecewise discretization and equicontinuity of cone averages

This file contains the two compactness ingredients of the Rellich–Kondrachov theorem on domains
with the cone condition (`Sobolev/Compactness/Cone/Rellich.lean`).

## Main results

* `PDEResLib.totallyBounded_of_forall_exists_finite_code`: a subset of a pseudometric space is
  totally bounded if, for every `ε > 0`, it has a coding into a finite type such that points with
  the same code are `ε`-close.
* `PDEResLib.totallyBounded_of_forall_exists_equicontinuousOn`: **a piecewise discrete
  Arzelà–Ascoli lemma in `Lᵖ`**. Let `Ω` have finite measure and be covered by finitely many
  totally bounded measurable pieces `Bᵢ ⊆ Ω`. A set `S ⊆ Lᵖ(Ω; F)`, `F` proper, is totally
  bounded if for every `ε > 0` each `u ∈ S` is `ε`-close in every `Lᵖ(Bᵢ)` to a function `aᵢ`,
  where the `aᵢ` are uniformly bounded and uniformly equicontinuous on `Bᵢ` (with bounds and
  moduli independent of `u`). The approximants need not agree on the overlaps of the pieces.
* `PDEResLib.tendsto_measure_ball_diff_ball`: `μ(B(0, R) \ B(0, R - t)) → 0` as `t → 0⁺`.
* `PDEResLib.enorm_coneAverage_sub_le`: **modulus of continuity of cone averages**: if
  `x + B_ρ, x' + B_ρ ⊆ U` and `dist x x' ≤ t`, then
  `‖A_ρ g (x) - A_ρ g (x')‖ ≤ μ(B_ρ)⁻¹ · 2 ‖g‖_{L^q(U)} · μ(B(0, ρr) \ B(0, ρr - t))^{1 - 1/q}`,
  `1 ≤ q ≤ ∞`.

## Implementation notes

* For `q > 1` the right-hand side of the modulus tends to `0` with `t`, uniformly over bounded
  sets of `L^q(U)`. For `W^{1,p}` functions, `1 ≤ p < ∞`, such a bound in `L^q`, `q > p ≥ 1`, comes
  from the Sobolev embedding on cone-condition domains, so the case `p = 1` is included.
* The piecewise lemma avoids gluing the approximants of different pieces into one function: two
  elements of `S` with the same discrete code are close in each `Lᵖ(Bᵢ)`, and the `Lᵖ(Ω)` norm is
  at most the sum of these (`PDEResLib.eLpNorm_restrict_le_sum`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Total boundedness from finite codings -/

/-- **Total boundedness from finite codings**: a subset `s` of a pseudometric space is totally
bounded if, for every `ε > 0`, there is a map from `s` to a finite type such that points of `s`
with the same image are at distance `< ε`. -/
theorem totallyBounded_of_forall_exists_finite_code {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (h : ∀ ε > 0, ∃ (β : Type*) (_ : Finite β) (c : s → β),
      ∀ x y : s, c x = c y → dist (x : X) y < ε) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨β, hβ, c, hc⟩ := h ε hε
  have hrep : ∀ b : range c, ∃ x : s, c x = b := fun b => b.2
  choose rep hrep using hrep
  refine ⟨range fun b : range c => (rep b : X), finite_range _, fun x hx => ?_⟩
  refine mem_iUnion₂.2 ⟨_, mem_range_self ⟨c ⟨x, hx⟩, mem_range_self _⟩, ?_⟩
  rw [mem_ball]
  exact hc ⟨x, hx⟩ _ (hrep ⟨c ⟨x, hx⟩, mem_range_self _⟩).symm

/-! ### A piecewise discrete Arzelà–Ascoli lemma -/

section Discretization

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  {F : Type*} [NormedAddCommGroup F] [ProperSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Piecewise discrete Arzelà–Ascoli in `Lᵖ`**: let `μ Ω < ∞`, and let `Ω` be covered by
finitely many measurable totally bounded pieces `B i ⊆ Ω`, `i ∈ s`. A set `S ⊆ Lᵖ(Ω; F)`, `F`
proper, `1 ≤ p`, is totally bounded if for every `ε > 0` there are `K` and `δ > 0` such that each
`u ∈ S` admits functions `a i`, `i ∈ s`, which are a.e. strongly measurable on `B i`, bounded by
`K` on `B i`, satisfy `dist (a i x) (a i y) ≤ ε` for `x, y ∈ B i` with `dist x y < δ`, and
`‖u - a i‖_{Lᵖ(B i)} ≤ ε`. -/
theorem totallyBounded_of_forall_exists_equicontinuousOn {ι : Type*} {Ω : Set α}
    (hμ : μ Ω ≠ ∞) (s : Finset ι) {B : ι → Set α} (hBm : ∀ i ∈ s, MeasurableSet (B i))
    (hBt : ∀ i ∈ s, TotallyBounded (B i)) (hBΩ : ∀ i ∈ s, B i ⊆ Ω)
    (hΩB : Ω ⊆ ⋃ i ∈ s, B i) {S : Set (Lp F p (μ.restrict Ω))}
    (h : ∀ ε > 0, ∃ K δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∃ a : ι → α → F, ∀ i ∈ s,
      AEStronglyMeasurable (a i) (μ.restrict (B i)) ∧ (∀ x ∈ B i, ‖a i x‖ ≤ K) ∧
      (∀ x ∈ B i, ∀ y ∈ B i, dist x y < δ → dist (a i x) (a i y) ≤ ε) ∧
      eLpNorm (⇑u - a i) p (μ.restrict (B i)) ≤ ENNReal.ofReal ε) :
    TotallyBounded S := by
  have hp1 : 1 ≤ p := Fact.out
  refine totallyBounded_of_forall_exists_finite_code fun ε₀ hε₀ => ?_
  set m : ℝ := (μ Ω ^ p.toReal⁻¹).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hmt : μ Ω ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hμ
  set N : ℝ := (s.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := ε₀ / (2 * (N * (2 + 4 * m) + 1))
  have hε : 0 < ε := by positivity
  have hNε : N * (2 * ε + 4 * ε * m) < ε₀ := by
    have e : N * (2 * ε + 4 * ε * m) = ε₀ * (N * (2 + 4 * m)) / (2 * (N * (2 + 4 * m) + 1)) := by
      simp only [ε]; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hN (by positivity : (0 : ℝ) ≤ 2 + 4 * m)]
  obtain ⟨K, δ, hδ, hS⟩ := h ε hε
  -- finite `δ`-nets of the pieces and an `ε`-net of `closedBall 0 K`
  have hnet : ∀ i : s, ∃ t ⊆ B i, t.Finite ∧ B i ⊆ ⋃ y ∈ t, ball y δ := fun i =>
    finite_approx_of_totallyBounded (hBt i i.2) δ hδ
  choose t htB htf hcov using hnet
  obtain ⟨tF, -, htFf, hFcov⟩ :=
    finite_approx_of_totallyBounded (isCompact_closedBall (0 : F) K).totallyBounded ε hε
  choose a ha using fun u : S => hS u u.2
  have hcode : ∀ (u : S) (i : s) (y : t i), ∃ b : tF, dist (a u i y) b < ε := by
    intro u i y
    have hm : a u i y ∈ closedBall (0 : F) K :=
      mem_closedBall_zero_iff.2 ((ha u i i.2).2.1 y (htB i y.2))
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hFcov hm)
    exact ⟨⟨b, hb⟩, hab⟩
  choose code hcode using hcode
  haveI : ∀ i : s, Finite (t i) := fun i => (htf i).to_subtype
  haveI := htFf.to_subtype
  refine ⟨(i : s) → t i → tF, inferInstance, code, fun u v huv => ?_⟩
  -- two elements with the same code are close on every piece
  have hclose : ∀ i ∈ s, ∀ x ∈ B i, ‖a u i x - a v i x‖ ≤ 4 * ε := by
    intro i hi x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨i, hi⟩ hx)
    rw [mem_ball] at hxy
    have hyB : y ∈ B i := htB ⟨i, hi⟩ hy
    have h1 := (ha u i hi).2.2.1 x hx y hyB hxy
    have h2 := (ha v i hi).2.2.1 x hx y hyB hxy
    have h3 := hcode u ⟨i, hi⟩ ⟨y, hy⟩
    have h4 := hcode v ⟨i, hi⟩ ⟨y, hy⟩
    rw [huv] at h3
    rw [← dist_eq_norm]
    calc dist (a u i x) (a v i x)
        ≤ dist (a u i x) (a u i y) + dist (a u i y) (code v ⟨i, hi⟩ ⟨y, hy⟩) +
            dist ((code v ⟨i, hi⟩ ⟨y, hy⟩ : tF) : F) (a v i y) + dist (a v i y) (a v i x) := by
          linarith [dist_triangle (a u i x) (a u i y) (code v ⟨i, hi⟩ ⟨y, hy⟩),
            dist_triangle (a u i x) (code v ⟨i, hi⟩ ⟨y, hy⟩ : F) (a v i y),
            dist_triangle (a u i x) (a v i y) (a v i x)]
      _ ≤ ε + ε + ε + ε := by
          rw [dist_comm ((code v ⟨i, hi⟩ ⟨y, hy⟩ : tF) : F), dist_comm (a v i y) (a v i x)]
          linarith
      _ = 4 * ε := by ring
  set T : ℝ≥0∞ := ENNReal.ofReal ε + μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (4 * ε) +
    ENNReal.ofReal ε
  have hpiece : ∀ i ∈ s, eLpNorm (⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω))) p
      (μ.restrict (B i)) ≤ T := by
    intro i hi
    have hle : μ.restrict (B i) ≤ μ.restrict Ω := Measure.restrict_mono (hBΩ i hi) le_rfl
    have hau := (ha u i hi).1
    have hav := (ha v i hi).1
    have e : ⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω)) =
        (⇑(u : Lp F p (μ.restrict Ω)) - a u i) + ((a u i - a v i) +
          (a v i - ⇑(v : Lp F p (μ.restrict Ω)))) := by abel
    have hmid : eLpNorm (a u i - a v i) p (μ.restrict (B i)) ≤
        μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (4 * ε) := by
      refine (eLpNorm_le_of_ae_bound (hau.sub hav) (ae_restrict_of_forall_mem (hBm i hi) fun x hx =>
        hclose i hi x hx)).trans ?_
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono (μ := μ) (hBΩ i hi))
        (inv_nonneg.2 ENNReal.toReal_nonneg)) le_rfl
    have hlast : eLpNorm (a v i - ⇑(v : Lp F p (μ.restrict Ω))) p (μ.restrict (B i)) ≤
        ENNReal.ofReal ε := by
      rw [eLpNorm_sub_comm]; exact (ha v i hi).2.2.2
    rw [e]
    refine (eLpNorm_add_le (μ := μ.restrict (B i)) hp1).trans ?_
    refine (add_le_add (ha u i hi).2.2.2
      (eLpNorm_add_le (μ := μ.restrict (B i)) hp1)).trans ?_
    rw [← add_assoc]
    exact add_le_add (add_le_add le_rfl hmid) hlast
  have hsum := eLpNorm_restrict_le_sum (ν := μ) s B hΩB
    (⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω))) hp1
  rw [eLpNormWithoutMeasurability_eq
    ((Lp.aestronglyMeasurable (u : Lp F p (μ.restrict Ω))).sub (Lp.aestronglyMeasurable
      (v : Lp F p (μ.restrict Ω))))] at hsum
  have htot := hsum.trans (Finset.sum_le_sum fun i hi =>
    eLpNormWithoutMeasurability_le.trans (hpiece i hi))
  rw [Finset.sum_const, nsmul_eq_mul] at htot
  have hTt : T ≠ ∞ := by finiteness
  rw [Lp.dist_def]
  calc (eLpNorm (⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω))) p
        (μ.restrict Ω)).toReal
      ≤ ((s.card : ℝ≥0∞) * T).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hTt) htot
    _ = N * (2 * ε + 4 * ε * m) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
        simp only [T]
        rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
          ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity)]
        ring
    _ < ε₀ := hNε

end Discretization

/-! ### Shells of balls -/

section Shell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Thin shells have small measure**: `μ(B(0, R) \ B(0, R - t)) → 0` as `t → 0⁺`. -/
theorem tendsto_measure_ball_diff_ball (R : ℝ) :
    Tendsto (fun t => μ (ball (0 : E) R \ ball 0 (R - t))) (𝓝[>] 0) (𝓝 0) := by
  set S : ℕ → Set E := fun k => ball (0 : E) R \ ball 0 (R - 1 / ((k : ℝ) + 1))
  have hanti : Antitone S := by
    intro k l hkl
    refine sdiff_subset_sdiff_right (ball_subset_ball ?_)
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hinter : (⋂ k, S k) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h0 := (mem_iInter.1 hz 0).1
    rw [mem_ball, dist_zero_right] at h0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
    have := (mem_iInter.1 hz k).2
    rw [mem_ball, dist_zero_right] at this
    exact this (by linarith)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet) hanti
    ⟨0, (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne⟩
  rw [hinter, measure_empty] at hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) η hη).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)] with t ht
  refine (measure_mono (sdiff_subset_sdiff_right (ball_subset_ball ?_))).trans hk
  linarith [ht.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Shells of balls are translation invariant:
`μ(B(z, R) \ B(z, R')) = μ(B(0, R) \ B(0, R'))`. -/
theorem measure_ball_diff_ball_eq (z : E) (R R' : ℝ) :
    μ (ball z R \ ball z R') = μ (ball (0 : E) R \ ball 0 R') := by
  have e : ball z R \ ball z R' = (fun w => -z + w) ⁻¹' (ball (0 : E) R \ ball 0 R') := by
    ext w
    simp [mem_ball, dist_eq_norm, neg_add_eq_sub]
  rw [e, measure_preimage_add]

end Shell

/-! ### Modulus of continuity of cone averages -/

section Modulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- A cone average is the average over the translated ball:
`∫_{B_ρ} g (x + y) dy = ∫_{B(x + ρ c, ρ r)} g`. -/
theorem setIntegral_coneBall_comp_add (g : E → F) (c : E) (r ρ : ℝ) (x : E) :
    ∫ y in coneBall c r ρ, g (x + y) ∂μ = ∫ z in ball (x + ρ • c) (ρ * r), g z ∂μ := by
  rw [← integral_indicator (isOpen_coneBall c r ρ).measurableSet,
    ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (μ := μ) ((ball (x + ρ • c) (ρ * r)).indicator g) x]
  congr 1
  funext y
  have hiff : y ∈ coneBall c r ρ ↔ x + y ∈ ball (x + ρ • c) (ρ * r) := by
    rw [coneBall, mem_ball, mem_ball, dist_add_left]
  by_cases hy : y ∈ coneBall c r ρ
  · rw [indicator_of_mem hy, indicator_of_mem (hiff.1 hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.2 hy)]

omit [CompleteSpace F] in
/-- **Modulus of continuity of cone averages**: let `g` be strongly measurable with
`g ∈ L^q(U)`, `1 ≤ q ≤ ∞`, and let `x + B_ρ ⊆ U`, `x' + B_ρ ⊆ U`, `B_ρ = coneBall c r ρ`,
`dist x x' ≤ t`. Then
`‖A_ρ g (x) - A_ρ g (x')‖ ≤ μ(B_ρ)⁻¹ · 2 ‖g‖_{L^q(U)} · μ(B(0, ρr) \ B(0, ρr - t))^{1 - 1/q}`. -/
theorem enorm_coneAverage_sub_le {g : E → F} (hg : StronglyMeasurable g) {c : E} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) {U : Set E} {x x' : E}
    (hxU : ∀ y ∈ coneBall c r ρ, x + y ∈ U) (hx'U : ∀ y ∈ coneBall c r ρ, x' + y ∈ U)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hgq : MemLp g q (μ.restrict U)) {t : ℝ} (ht : dist x x' ≤ t) :
    ‖coneAverage μ g c r ρ x - coneAverage μ g c r ρ x'‖ₑ ≤
      (μ (coneBall c r ρ))⁻¹ * (2 * eLpNorm g q (μ.restrict U) *
        μ (ball (0 : E) (ρ * r) \ ball 0 (ρ * r - t)) ^ (1 - 1 / q.toReal)) := by
  set B := coneBall c r ρ
  set R := ρ * r
  have hB0 := measure_coneBall_ne_zero μ c hr hρ
  have hBt := measure_coneBall_ne_top μ c r ρ
  have hreal : μ.real B ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hB0, hBt⟩
  have hinv : ‖(μ.real B)⁻¹‖ₑ = (μ B)⁻¹ := by
    rw [Real.enorm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
      ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hreal)),
      ofReal_measureReal hBt]
  -- the translated balls lie in `U`
  have hsub : ∀ w : E, (∀ y ∈ B, w + y ∈ U) → ball (w + ρ • c) R ⊆ U := by
    intro w hw z hz
    have hz' : z - w ∈ B := by
      simp only [B, coneBall, mem_ball, dist_eq_norm] at hz ⊢
      rwa [show z - w - ρ • c = z - (w + ρ • c) by abel]
    simpa using hw _ hz'
  have hint : ∀ w : E, (∀ y ∈ B, w + y ∈ U) → IntegrableOn g (ball (w + ρ • c) R) μ := by
    intro w hw
    haveI : IsFiniteMeasure (μ.restrict (ball (w + ρ • c) R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (hgq.mono_measure (Measure.restrict_mono (hsub w hw) le_rfl)).integrable hq
  set X := ball (x + ρ • c) R
  set X' := ball (x' + ρ • c) R
  set Sh := X \ ball (x + ρ • c) (R - t)
  set Sh' := X' \ ball (x' + ρ • c) (R - t)
  -- the difference of the averages
  have hdiff : coneAverage μ g c r ρ x - coneAverage μ g c r ρ x' =
      (μ.real B)⁻¹ • ∫ z, (X.indicator g z - X'.indicator g z) ∂μ := by
    simp only [coneAverage, setAverage_eq]
    rw [setIntegral_coneBall_comp_add, setIntegral_coneBall_comp_add, ← smul_sub,
      integral_sub ((integrable_indicator_iff measurableSet_ball).2 (hint x hxU))
        ((integrable_indicator_iff measurableSet_ball).2 (hint x' hx'U)),
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
  -- pointwise, the difference of the indicators is carried by two shells
  have hptw : ∀ z, ‖X.indicator g z - X'.indicator g z‖ₑ ≤
      Sh.indicator (fun z => ‖g z‖ₑ) z + Sh'.indicator (fun z => ‖g z‖ₑ) z := by
    intro z
    have hd : dist (x + ρ • c) (x' + ρ • c) ≤ t := by rwa [dist_add_right]
    by_cases hX : z ∈ X <;> by_cases hX' : z ∈ X'
    · simp [indicator_of_mem hX, indicator_of_mem hX']
    · have hSh : z ∈ Sh := ⟨hX, fun h => hX' (by
        rw [mem_ball] at h ⊢
        linarith [dist_triangle z (x + ρ • c) (x' + ρ • c)])⟩
      rw [indicator_of_mem hX, indicator_of_notMem hX', sub_zero, indicator_of_mem hSh]
      exact le_self_add
    · have hSh : z ∈ Sh' := ⟨hX', fun h => hX (by
        rw [mem_ball] at h ⊢
        linarith [dist_triangle z (x' + ρ • c) (x + ρ • c), dist_comm (x + ρ • c) (x' + ρ • c)])⟩
      rw [indicator_of_notMem hX, indicator_of_mem hX', zero_sub, enorm_neg,
        indicator_of_mem hSh]
      exact le_add_self
    · simp [indicator_of_notMem hX, indicator_of_notMem hX']
  -- each shell contributes `‖g‖_{L^q(U)} μ(shell)^{1 - 1/q}`
  have hshell : ∀ w : E, (∀ y ∈ B, w + y ∈ U) →
      ∫⁻ z in ball (w + ρ • c) R \ ball (w + ρ • c) (R - t), ‖g z‖ₑ ∂μ ≤
        eLpNorm g q (μ.restrict U) *
          μ (ball (0 : E) R \ ball 0 (R - t)) ^ (1 - 1 / q.toReal) := by
    intro w hw
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict
      (ball (w + ρ • c) R \ ball (w + ρ • c) (R - t))) hq hg.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, Measure.restrict_apply_univ,
      measure_ball_diff_ball_eq, ENNReal.toReal_one, div_one] at h
    refine h.trans (mul_le_mul' ?_ le_rfl)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (sdiff_subset.trans (hsub w hw)) le_rfl)
  have hmeas : Measurable (Sh.indicator fun z => ‖g z‖ₑ) :=
    hg.enorm.indicator (measurableSet_ball.diff measurableSet_ball)
  rw [hdiff, enorm_smul, hinv]
  refine mul_le_mul' le_rfl ?_
  calc ‖∫ z, (X.indicator g z - X'.indicator g z) ∂μ‖ₑ
      ≤ ∫⁻ z, ‖X.indicator g z - X'.indicator g z‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, (Sh.indicator (fun z => ‖g z‖ₑ) z + Sh'.indicator (fun z => ‖g z‖ₑ) z) ∂μ :=
        lintegral_mono hptw
    _ = ∫⁻ z in Sh, ‖g z‖ₑ ∂μ + ∫⁻ z in Sh', ‖g z‖ₑ ∂μ := by
        rw [lintegral_add_left hmeas, lintegral_indicator (measurableSet_ball.diff
          measurableSet_ball), lintegral_indicator (measurableSet_ball.diff measurableSet_ball)]
    _ ≤ _ := by
        rw [mul_assoc, two_mul]
        exact add_le_add (hshell x hxU) (hshell x' hx'U)

end Modulus

end PDEResLib

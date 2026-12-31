import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareFunction

/-!
# Failure of the `L^∞` bound for the Littlewood–Paley square function

Let `ψ ∈ 𝓢(V, ℂ)`, `ψ ≠ 0`, on a nontrivial finite-dimensional real inner product space `V`
(`d = dim V ≥ 1`), with pieces `P_k f = ψ_k ⋆ f`, `ψ_k(x) = 2^{kd} ψ(2^k x)`, and square function
`Sf = (Σ_k |P_k f|²)^{1/2}` (`LittlewoodPaleySquare.squareFunction`). We construct a measurable
`f` with `‖f‖_∞ = 1` and `‖Sf‖_∞ = ∞` (`exists_eLpNorm_top_eq_one_essSup_squareFunction_eq_top`),
following the source's lacunary construction:

* **the chunk** (`exists_chunk`): a ball `Q = B(w, δ)`, `0 < δ < ‖w‖` (so `Q` stays away from the
  origin), with `A = ∫_Q ψ(−z) dz ≠ 0` (continuity of `ψ` at a point where it does not vanish);
* **the dyadic chunk integrals** `a(m) = ∫_{2^m Q} ψ(−z) dz` (`chunkIntegral`) satisfy
  `‖a(m)‖ ≤ K 2^{−|m|}` (`norm_chunkIntegral_le`): for `m ≤ 0` by the size of `2^m Q`, for
  `m ≥ 0` by the Schwartz decay `‖ψ(z)‖ ≤ S ‖z‖^{−(d+1)}` on `2^m Q ⊆ {‖z‖ ≥ 2^m (‖w‖ − δ)}`;
* **the counterexample** `f = 𝟙_{⋃_{j ≥ 0} Q_j}`, `Q_j = 2^{−Lj} Q`, with `L` so large that the
  `Q_j` are pairwise disjoint and `6K 2^{−L} ≤ ‖A‖/2`: then
  `P_{Lj} f(0) = Σ_i a(L(j − i)) = A + (error of norm ≤ ‖A‖/2)`, so `‖P_{Lj} f(0)‖ ≥ ‖A‖/2`
  for every `j` (`norm_proj_counterexample_zero_ge`);
* **continuity** of `P_k f` (`f ∈ L¹`, `ψ_k` bounded continuous; `continuous_proj_of_integrable`)
  gives `‖P_{Lj} f‖ > ‖A‖/4` on a ball about `0` simultaneously for `j < N`, where therefore
  `Sf ≥ √N ‖A‖/4`; as `N` is arbitrary, `essSup Sf = ∞` (`essSup_eq_top_of_forall_measure_pos`).
-/

open MeasureTheory SchwartzMap FourierTransform Filter Topology Metric
open scoped ENNReal Convolution Pointwise

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The chunk `Q = B(w, δ)` with `∫_Q ψ(−z) dz ≠ 0` -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- A nonzero Schwartz function on a nontrivial space is nonzero at some nonzero point. -/
theorem exists_ne_zero_apply_ne_zero [NormedSpace ℝ V] [Nontrivial V] (ψ : 𝓢(V, ℂ)) (hψ : ψ ≠ 0) :
    ∃ x : V, x ≠ 0 ∧ ψ x ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra h
    exact hψ (SchwartzMap.ext fun x ↦ by simpa using not_exists.mp h x)
  by_cases hx0 : x = 0
  · subst hx0
    have hcont : ContinuousAt ψ 0 := ψ.continuous.continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont ‖ψ 0‖ (norm_pos_iff.mpr hx)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨(ε / 2 / ‖v‖) • v, smul_ne_zero (by positivity) hv, fun h0 ↦ ?_⟩
    have hdist : dist ((ε / 2 / ‖v‖) • v) 0 < ε := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hvn.ne']
      linarith
    have := hball hdist
    rw [h0, dist_zero_left] at this
    exact lt_irrefl _ this
  · exact ⟨x, hx0, hx⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖w‖ − δ < ‖q‖` on `B(w, δ)`. -/
theorem norm_sub_lt_norm_of_mem_ball {w q : V} {δ : ℝ} (hq : q ∈ ball w δ) : ‖w‖ - δ < ‖q‖ := by
  rw [mem_ball, dist_eq_norm] at hq
  have := norm_sub_norm_le w q
  rw [← norm_neg (w - q), neg_sub] at this
  linarith

/-- **The chunk**: a ball `Q = B(w, δ)` with `0 < δ < ‖w‖` and `∫_Q ψ(−z) dz ≠ 0`. -/
theorem exists_chunk [Nontrivial V] (ψ : 𝓢(V, ℂ)) (hψ : ψ ≠ 0) :
    ∃ (w : V) (δ : ℝ), 0 < δ ∧ δ < ‖w‖ ∧ ∫ z in ball w δ, ψ (-z) ≠ 0 := by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_apply_ne_zero ψ hψ
  have hcont : ContinuousAt ψ x := ψ.continuous.continuousAt
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hψx : 0 < ‖ψ x‖ := norm_pos_iff.mpr hx
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont (‖ψ x‖ / 2) (by positivity)
  have hδ : 0 < min ε (‖x‖ / 2) := lt_min hε (by positivity)
  refine ⟨-x, min ε (‖x‖ / 2), hδ, ?_, ?_⟩
  · rw [norm_neg]; exact (min_le_right _ _).trans_lt (by linarith)
  · set δ := min ε (‖x‖ / 2)
    set Q := ball (-x) δ
    have hQfin : volume Q < ∞ := measure_ball_lt_top
    have hQpos : 0 < volume.real Q := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume _ hδ).ne' hQfin.ne
    have hbound : ‖∫ z in Q, (ψ (-z) - ψ x)‖ ≤ ‖ψ x‖ / 2 * volume.real Q := by
      refine norm_setIntegral_le_of_norm_le_const hQfin fun z hz ↦ ?_
      have hd : dist (-z) x < ε := by
        calc dist (-z) x = dist z (-x) := by rw [← dist_neg_neg, neg_neg]
          _ < δ := mem_ball.mp hz
          _ ≤ ε := min_le_left _ _
      rw [← dist_eq_norm]
      exact (hball hd).le
    intro hzero
    have hint : ∫ z in Q, (ψ (-z) - ψ x) = (∫ z in Q, ψ (-z)) - ∫ z in Q, ψ x :=
      integral_sub (ψ.integrable.comp_neg).integrableOn (integrableOn_const hQfin.ne)
    rw [hint, hzero, zero_sub, norm_neg, setIntegral_const, norm_smul, Real.norm_eq_abs,
      abs_of_pos hQpos] at hbound
    nlinarith

/-! ### The dyadic chunk integrals `a(m) = ∫_{2^m Q} ψ(−z) dz` -/

/-- `a(m) = ∫_{2^m Q} ψ(−z) dz`. -/
def chunkIntegral (ψ : 𝓢(V, ℂ)) (Q : Set V) (m : ℤ) : ℂ :=
  ∫ z in (2 : ℝ) ^ m • Q, ψ (-z)

/-- The chunk integral at scale `0`. -/
theorem chunkIntegral_zero (ψ : 𝓢(V, ℂ)) (Q : Set V) :
    chunkIntegral ψ Q 0 = ∫ z in Q, ψ (-z) := by
  simp [chunkIntegral]

/-- `|2^m Q| = (2^m)^d |Q|` (real form). -/
theorem measureReal_two_zpow_smul (Q : Set V) (m : ℤ) :
    volume.real ((2 : ℝ) ^ m • Q) = ((2 : ℝ) ^ m) ^ Module.finrank ℝ V * volume.real Q := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (zpow_pos (by norm_num) m).le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- A dyadic dilate of a set of finite measure has finite measure. -/
theorem measure_two_zpow_smul_lt_top {Q : Set V} (hQ : volume Q < ∞) (m : ℤ) :
    volume ((2 : ℝ) ^ m • Q) < ∞ := by
  rw [Measure.addHaar_smul_of_nonneg volume (zpow_pos (by norm_num) m).le]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ

/-- Small scales `m = −n ≤ 0`: `‖a(−n)‖ ≤ M |Q| (1/2)^n`, `M = sup ‖ψ‖` (uses `d ≥ 1`). -/
theorem norm_chunkIntegral_neg_le (hd : Module.finrank ℝ V ≠ 0) (ψ : 𝓢(V, ℂ)) {Q : Set V}
    (hQ : volume Q < ∞) (n : ℕ) :
    ‖chunkIntegral ψ Q (-(n : ℤ))‖ ≤
      SchwartzMap.seminorm ℂ 0 0 ψ * volume.real Q * (1 / 2 : ℝ) ^ n := by
  have h1 : ‖chunkIntegral ψ Q (-(n : ℤ))‖ ≤
      SchwartzMap.seminorm ℂ 0 0 ψ * volume.real ((2 : ℝ) ^ (-(n : ℤ)) • Q) :=
    norm_setIntegral_le_of_norm_le_const (measure_two_zpow_smul_lt_top hQ _)
      fun z _ ↦ SchwartzMap.norm_le_seminorm ℂ ψ (-z)
  rw [measureReal_two_zpow_smul, zpow_neg, zpow_natCast, inv_eq_one_div, ← one_div_pow] at h1
  have h2 : ((1 / 2 : ℝ) ^ n) ^ Module.finrank ℝ V ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hd
  have hM : 0 ≤ SchwartzMap.seminorm ℂ 0 0 ψ := apply_nonneg _ _
  have hQ0 : 0 ≤ volume.real Q := measureReal_nonneg
  calc ‖chunkIntegral ψ Q (-(n : ℤ))‖
      ≤ SchwartzMap.seminorm ℂ 0 0 ψ * (((1 / 2 : ℝ) ^ n) ^ Module.finrank ℝ V * volume.real Q) :=
        h1
    _ ≤ SchwartzMap.seminorm ℂ 0 0 ψ * ((1 / 2 : ℝ) ^ n * volume.real Q) := by gcongr
    _ = _ := by ring

/-- Large scales `m = n ≥ 0`, `Q = B(w, δ)` with `0 < δ < ‖w‖`:
`‖a(n)‖ ≤ S (‖w‖−δ)^{−(d+1)} |Q| (1/2)^n`, `S = sup ‖z‖^{d+1} ‖ψ(z)‖` (Schwartz decay on
`2^n Q ⊆ {‖z‖ ≥ 2^n (‖w‖ − δ)}`). -/
theorem norm_chunkIntegral_nat_le (ψ : 𝓢(V, ℂ)) {w : V} {δ : ℝ} (hδw : δ < ‖w‖)
    (n : ℕ) :
    ‖chunkIntegral ψ (ball w δ) (n : ℤ)‖ ≤
      SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ / (‖w‖ - δ) ^ (Module.finrank ℝ V + 1) *
        volume.real (ball w δ) * (1 / 2 : ℝ) ^ n := by
  set d := Module.finrank ℝ V
  set S := SchwartzMap.seminorm ℂ (d + 1) 0 ψ
  set a₀ := ‖w‖ - δ
  have ha₀ : 0 < a₀ := by simp only [a₀]; linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hS : 0 ≤ S := apply_nonneg _ _
  -- pointwise decay bound on `2^n Q`
  have hpt : ∀ z ∈ (2 : ℝ) ^ (n : ℤ) • ball w δ, ‖ψ (-z)‖ ≤ S / (2 ^ n * a₀) ^ (d + 1) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hz
    have hqn : a₀ < ‖q‖ := norm_sub_lt_norm_of_mem_ball hq
    have hzn : 2 ^ n * a₀ ≤ ‖(2 : ℝ) ^ (n : ℤ) • q‖ := by
      rw [norm_smul, Real.norm_eq_abs, zpow_natCast, abs_of_pos h2n]
      exact mul_le_mul_of_nonneg_left hqn.le h2n.le
    have hdecay := SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ (d + 1) (-((2 : ℝ) ^ (n : ℤ) • q))
    rw [norm_neg] at hdecay
    have hpos : 0 < (2 ^ n * a₀) ^ (d + 1) := by positivity
    rw [le_div_iff₀ hpos]
    calc ‖ψ (-((2 : ℝ) ^ (n : ℤ) • q))‖ * (2 ^ n * a₀) ^ (d + 1)
        ≤ ‖ψ (-((2 : ℝ) ^ (n : ℤ) • q))‖ * ‖(2 : ℝ) ^ (n : ℤ) • q‖ ^ (d + 1) := by
          gcongr
      _ = ‖(2 : ℝ) ^ (n : ℤ) • q‖ ^ (d + 1) * ‖ψ (-((2 : ℝ) ^ (n : ℤ) • q))‖ := mul_comm _ _
      _ ≤ S := hdecay
  have h1 := norm_setIntegral_le_of_norm_le_const
    (measure_two_zpow_smul_lt_top (measure_ball_lt_top (x := w) (r := δ)) (n : ℤ)) hpt
  rw [measureReal_two_zpow_smul, zpow_natCast] at h1
  refine h1.trans (le_of_eq ?_)
  have hQ0 : 0 ≤ volume.real (ball w δ) := measureReal_nonneg
  rw [mul_pow, pow_succ (2 ^ n : ℝ) d, one_div_pow]
  field_simp
  ring

/-- **Uniform bound** `‖a(m)‖ ≤ K (1/2)^{|m|}` for all `m ∈ ℤ`, with
`K = (M + S (‖w‖−δ)^{−(d+1)}) |Q|`. -/
theorem norm_chunkIntegral_le (hd : Module.finrank ℝ V ≠ 0) (ψ : 𝓢(V, ℂ)) {w : V} {δ : ℝ}
    (hδw : δ < ‖w‖) (m : ℤ) :
    ‖chunkIntegral ψ (ball w δ) m‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 ψ +
        SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ /
          (‖w‖ - δ) ^ (Module.finrank ℝ V + 1)) * volume.real (ball w δ) *
        (1 / 2 : ℝ) ^ m.natAbs := by
  have hQ0 : 0 ≤ volume.real (ball w δ) := measureReal_nonneg
  have hM : 0 ≤ SchwartzMap.seminorm ℂ 0 0 ψ := apply_nonneg _ _
  have hS : 0 ≤ SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ /
      (‖w‖ - δ) ^ (Module.finrank ℝ V + 1) := by
    have : 0 < ‖w‖ - δ := by linarith
    positivity
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.natAbs_natCast]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    refine (norm_chunkIntegral_nat_le ψ hδw n).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hM hQ0) hp]
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    refine (norm_chunkIntegral_neg_le hd ψ measure_ball_lt_top n).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hS hQ0) hp]

/-! ### The counterexample `f = 𝟙_{⋃_j 2^{−Lj} Q}` -/

/-- The dyadic copies `Q_j = 2^{−Lj} Q`, `j ∈ ℕ`. -/
def dyadicCopy (Q : Set V) (L : ℕ) (j : ℕ) : Set V := (2 : ℝ) ^ (-((L : ℤ) * j)) • Q

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The first dyadic copy of `Q` is `Q` itself. -/
theorem dyadicCopy_zero (Q : Set V) (L : ℕ) : dyadicCopy Q L 0 = Q := by
  simp [dyadicCopy]

/-- The dyadic copies of a measurable set are measurable. -/
theorem measurableSet_dyadicCopy {Q : Set V} (hQ : MeasurableSet Q) (L j : ℕ) :
    MeasurableSet (dyadicCopy Q L j) :=
  hQ.const_smul₀ _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `Q ⊆ B(0, b₀)` then every `Q_j ⊆ B(0, b₀)`. -/
theorem dyadicCopy_subset_ball {Q : Set V} {b₀ : ℝ} (hQ : Q ⊆ ball 0 b₀) (L j : ℕ) :
    dyadicCopy Q L j ⊆ ball 0 b₀ := by
  rintro z ⟨q, hq, rfl⟩
  have hq' := mem_ball_zero_iff.mp (hQ hq)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]
  have h1 : (2 : ℝ) ^ (-((L : ℤ) * j)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr (by positivity))
  calc (2 : ℝ) ^ (-((L : ℤ) * j)) * ‖q‖ ≤ 1 * ‖q‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ < b₀ := by linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The copies `Q_j` are pairwise disjoint when `Q ⊆ {a₀ < ‖q‖ < b₀}` and `b₀ ≤ 2^L a₀`. -/
theorem pairwise_disjoint_dyadicCopy {Q : Set V} {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hQ : ∀ q ∈ Q, a₀ < ‖q‖ ∧ ‖q‖ < b₀) {L : ℕ} (hL : b₀ ≤ 2 ^ L * a₀) :
    Pairwise (Function.onFun Disjoint (dyadicCopy Q L)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (dyadicCopy Q L i) (dyadicCopy Q L j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨q, hq, rfl⟩ ⟨q', hq', hz⟩
    have h1 : (2 : ℝ) ^ (-((L : ℤ) * i)) * a₀ < ‖(2 : ℝ) ^ (-((L : ℤ) * i)) • q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]
      exact mul_lt_mul_of_pos_left (hQ q hq).1 (zpow_pos (by norm_num) _)
    have h2 : ‖(2 : ℝ) ^ (-((L : ℤ) * j)) • q'‖ < (2 : ℝ) ^ (-((L : ℤ) * j)) * b₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]
      exact mul_lt_mul_of_pos_left (hQ q' hq').2 (zpow_pos (by norm_num) _)
    have h3 : (2 : ℝ) ^ (-((L : ℤ) * j)) * b₀ ≤ (2 : ℝ) ^ (-((L : ℤ) * i)) * a₀ := by
      have hexp : -((L : ℤ) * j) + L ≤ -((L : ℤ) * i) := by
        have : (L : ℤ) * (i + 1) ≤ (L : ℤ) * j :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
        linarith
      calc (2 : ℝ) ^ (-((L : ℤ) * j)) * b₀ ≤ (2 : ℝ) ^ (-((L : ℤ) * j)) * (2 ^ L * a₀) :=
            mul_le_mul_of_nonneg_left hL (zpow_pos (by norm_num) _).le
        _ = (2 : ℝ) ^ (-((L : ℤ) * j) + L) * a₀ := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; ring
        _ ≤ (2 : ℝ) ^ (-((L : ℤ) * i)) * a₀ :=
            mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hexp) ha₀
    have hz' : (2 : ℝ) ^ (-((L : ℤ) * j)) • q' = (2 : ℝ) ^ (-((L : ℤ) * i)) • q := hz
    rw [hz'] at h2
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- The counterexample `f = 𝟙_{⋃_j Q_j}`. -/
def counterexample (Q : Set V) (L : ℕ) : V → ℂ :=
  (⋃ j, dyadicCopy Q L j).indicator fun _ ↦ (1 : ℂ)

/-- The counterexample function is measurable. -/
theorem measurable_counterexample {Q : Set V} (hQ : MeasurableSet Q) (L : ℕ) :
    Measurable (counterexample Q L) :=
  measurable_const.indicator (MeasurableSet.iUnion fun j ↦ measurableSet_dyadicCopy hQ L j)

/-- `f ∈ L¹` (its support `⋃ Q_j` is bounded). -/
theorem integrable_counterexample {Q : Set V} (hQ : MeasurableSet Q) {b₀ : ℝ}
    (hQb : Q ⊆ ball 0 b₀) (L : ℕ) : Integrable (counterexample Q L) := by
  have hmeasU : MeasurableSet (⋃ j, dyadicCopy Q L j) :=
    MeasurableSet.iUnion fun j ↦ measurableSet_dyadicCopy hQ L j
  have hfin : volume (⋃ j, dyadicCopy Q L j) ≠ ∞ :=
    ((measure_mono (Set.iUnion_subset fun j ↦ dyadicCopy_subset_ball hQb L j)).trans_lt
      measure_ball_lt_top).ne
  exact IntegrableOn.integrable_indicator (integrableOn_const hfin) hmeasU

/-- `‖f‖_∞ = 1`. -/
theorem eLpNorm_top_counterexample {Q : Set V} (hQm : MeasurableSet Q) (hQ : volume Q ≠ 0) (L : ℕ) :
    eLpNorm (counterexample Q L) ∞ volume = 1 := by
  rw [eLpNorm_exponent_top (measurable_counterexample hQm L).aestronglyMeasurable,
    counterexample, eLpNormEssSup_indicator_const_eq _ _ ?_, eNorm_one]
  refine (measure_pos_of_superset (Set.subset_iUnion (dyadicCopy Q L) 0) ?_).ne'
  rwa [dyadicCopy_zero]

/-! ### `P_{Lj} f(0) = Σ_i a(L(j − i))` and the lower bound `‖P_{Lj} f(0)‖ ≥ ‖A‖/2` -/

/-- `P_k f(0) = Σ_i ∫_{Q_i} ψ_k(−y) dy` (disjointness of the `Q_i`). -/
theorem proj_counterexample_zero {Q : Set V} (hQ : MeasurableSet Q) {L : ℕ}
    (hdisj : Pairwise (Function.onFun Disjoint (dyadicCopy Q L))) (ψ : 𝓢(V, ℂ)) (k : ℤ) :
    proj ψ k (counterexample Q L) 0 =
      ∑' i : ℕ, ∫ y in dyadicCopy Q L i, dilatedKernel ψ k (-y) := by
  have hmeas : ∀ i, MeasurableSet (dyadicCopy Q L i) := measurableSet_dyadicCopy hQ L
  have hint : Integrable fun y ↦ dilatedKernel ψ k (-y) := (dilatedKernel ψ k).integrable.comp_neg
  unfold proj counterexample
  simp_rw [zero_sub]
  have h : ∀ y, dilatedKernel ψ k (-y) * (⋃ j, dyadicCopy Q L j).indicator (fun _ ↦ (1 : ℂ)) y =
      (⋃ j, dyadicCopy Q L j).indicator (fun y ↦ dilatedKernel ψ k (-y)) y := by
    intro y
    by_cases hy : y ∈ ⋃ j, dyadicCopy Q L j <;> simp [hy]
  simp_rw [h]
  rw [integral_indicator (MeasurableSet.iUnion hmeas),
    integral_iUnion hmeas hdisj hint.integrableOn]

/-- **Change of variables**: `∫_{Q_i} ψ_{Lj}(−y) dy = a(L(j − i))`. -/
theorem setIntegral_dilatedKernel_dyadicCopy (ψ : 𝓢(V, ℂ)) (Q : Set V) (L i j : ℕ) :
    ∫ y in dyadicCopy Q L i, dilatedKernel ψ ((L : ℤ) * j) (-y) =
      chunkIntegral ψ Q ((L : ℤ) * ((j : ℤ) - i)) := by
  set k : ℤ := (L : ℤ) * j with hk
  have hk0 : ((2 : ℝ) ^ k) ≠ 0 := two_zpow_ne_zero k
  simp_rw [dilatedKernel_apply, smul_neg]
  rw [integral_const_mul]
  have hcv := Measure.setIntegral_comp_smul volume (fun z ↦ ψ (-z)) (dyadicCopy Q L i) hk0
  rw [hcv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, two_zpow_mul_abs_inv_pow,
    Complex.ofReal_one, one_mul]
  unfold chunkIntegral dyadicCopy
  rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : k + -((L : ℤ) * i) = (L : ℤ) * ((j : ℤ) - i) := by rw [hk]; ring
  rw [hexp]

/-- `(1/2)^{Ln} ≤ 2 (1/2)^L (1/2)^n` for `L, n ≥ 1`. -/
theorem half_pow_mul_le {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ^ (L * n) ≤ 2 * (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : L + n' ≤ L * (n' + 1) := by
    rw [mul_add, mul_one, add_comm]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left n' hL) L
  calc (1 / 2 : ℝ) ^ (L * (n' + 1)) ≤ (1 / 2 : ℝ) ^ (L + n') :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    _ = 2 * (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (n' + 1) := by rw [pow_add, pow_succ]; ring

/-- The absolute value of the negative integer `-(n + 1)` is `n + 1`. -/
theorem natAbs_neg_natCast_add_one (n : ℕ) : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega

/-- `Σ_{m ∈ ℤ} (1/2)^{|m|} = 3`. -/
theorem summable_half_pow_natAbs : Summable fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simpa only [Int.natAbs_natCast] using summable_geometric_two
  · simp only [natAbs_neg_natCast_add_one, pow_succ]
    exact summable_geometric_two.mul_right _

/-- The sum of `2^{-|m|}` over the integers is `3`. -/
theorem tsum_half_pow_natAbs : ∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs = 3 := by
  rw [tsum_of_nat_of_neg_add_one]
  · simp only [Int.natAbs_natCast, natAbs_neg_natCast_add_one, pow_succ]
    rw [tsum_geometric_two, tsum_mul_right, tsum_geometric_two]; norm_num
  · simpa only [Int.natAbs_natCast] using summable_geometric_two
  · simp only [natAbs_neg_natCast_add_one, pow_succ]
    exact summable_geometric_two.mul_right _

/-- **The error estimate**: if `‖a(m)‖ ≤ K (1/2)^{|m|}` and `L ≥ 1`, then
`‖P_{Lj} f(0) − a(0)‖ ≤ 6 K (1/2)^L` for every `j`. -/
theorem norm_proj_counterexample_zero_sub_le {Q : Set V} (hQ : MeasurableSet Q) {L : ℕ}
    (hL : 1 ≤ L) (hdisj : Pairwise (Function.onFun Disjoint (dyadicCopy Q L))) (ψ : 𝓢(V, ℂ))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ m : ℤ, ‖chunkIntegral ψ Q m‖ ≤ K * (1 / 2 : ℝ) ^ m.natAbs)
    (j : ℕ) :
    ‖proj ψ ((L : ℤ) * j) (counterexample Q L) 0 - chunkIntegral ψ Q 0‖ ≤
      6 * K * (1 / 2 : ℝ) ^ L := by
  rw [proj_counterexample_zero hQ hdisj]
  simp_rw [setIntegral_dilatedKernel_dyadicCopy]
  -- the majorant `b(m) = 2K (1/2)^L (1/2)^{|m|}` on `ℤ`
  set b : ℤ → ℝ := fun m ↦ 2 * K * (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ m.natAbs with hb
  have hb_nonneg : ∀ m, 0 ≤ b m := fun m ↦ by positivity
  have hb_summable : Summable b := summable_half_pow_natAbs.mul_left _
  have hb_tsum : ∑' m, b m = 6 * K * (1 / 2 : ℝ) ^ L := by
    simp only [hb]
    rw [tsum_mul_left, tsum_half_pow_natAbs]; ring
  have hinj : Function.Injective fun i : ℕ ↦ (j : ℤ) - i := fun a b h ↦ by
    have : (a : ℤ) = b := by simpa using h
    exact_mod_cast this
  -- the terms with the diagonal removed
  set t : ℕ → ℂ := fun i ↦
    chunkIntegral ψ Q ((L : ℤ) * ((j : ℤ) - i)) - if i = j then chunkIntegral ψ Q 0 else 0 with ht
  have ht_bound : ∀ i, ‖t i‖ ≤ b ((j : ℤ) - i) := by
    intro i
    by_cases hij : i = j
    · subst hij
      have h0 : t i = 0 := by simp [ht]
      rw [h0, norm_zero]
      exact hb_nonneg _
    · simp only [ht, hij, ite_false, sub_zero]
      refine (hK _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hn : 1 ≤ ((j : ℤ) - i).natAbs := by omega
      have h := half_pow_mul_le hL hn
      simp only [hb]
      calc K * (1 / 2 : ℝ) ^ (L * ((j : ℤ) - i).natAbs)
          ≤ K * (2 * (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ ((j : ℤ) - i).natAbs) :=
            mul_le_mul_of_nonneg_left h hK0
        _ = _ := by ring
  have hbj : Summable fun i : ℕ ↦ b ((j : ℤ) - i) := hb_summable.comp_injective hinj
  have ht_norm : Summable fun i ↦ ‖t i‖ :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) ht_bound hbj
  have ht_sum : Summable t := ht_norm.of_norm
  have hite : Summable fun i : ℕ ↦ if i = j then chunkIntegral ψ Q 0 else 0 :=
    (hasSum_ite_eq j _).summable
  have ha_sum : Summable fun i : ℕ ↦ chunkIntegral ψ Q ((L : ℤ) * ((j : ℤ) - i)) := by
    have := ht_sum.add hite
    refine this.congr fun i ↦ ?_
    simp only [ht, sub_add_cancel]
  have hsplit : ∑' i : ℕ, chunkIntegral ψ Q ((L : ℤ) * ((j : ℤ) - i)) - chunkIntegral ψ Q 0 =
      ∑' i, t i := by
    simp only [ht]
    rw [ha_sum.tsum_sub hite, tsum_ite_eq]
  rw [hsplit]
  calc ‖∑' i, t i‖ ≤ ∑' i, ‖t i‖ := norm_tsum_le_tsum_norm ht_norm
    _ ≤ ∑' i : ℕ, b ((j : ℤ) - i) := ht_norm.tsum_le_tsum ht_bound hbj
    _ ≤ ∑' m, b m :=
        Summable.tsum_le_tsum_of_inj _ hinj (fun m _ ↦ hb_nonneg m) (fun _ ↦ le_rfl) hbj
          hb_summable
    _ = 6 * K * (1 / 2 : ℝ) ^ L := hb_tsum

/-- **Lower bound at the origin**: `‖P_{Lj} f(0)‖ ≥ ‖A‖/2` once `6K(1/2)^L ≤ ‖A‖/2`. -/
theorem norm_proj_counterexample_zero_ge {Q : Set V} (hQ : MeasurableSet Q) {L : ℕ}
    (hL : 1 ≤ L) (hdisj : Pairwise (Function.onFun Disjoint (dyadicCopy Q L))) (ψ : 𝓢(V, ℂ))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ m : ℤ, ‖chunkIntegral ψ Q m‖ ≤ K * (1 / 2 : ℝ) ^ m.natAbs)
    (hL6 : 6 * K * (1 / 2 : ℝ) ^ L ≤ ‖chunkIntegral ψ Q 0‖ / 2) (j : ℕ) :
    ‖chunkIntegral ψ Q 0‖ / 2 ≤ ‖proj ψ ((L : ℤ) * j) (counterexample Q L) 0‖ := by
  have h := norm_proj_counterexample_zero_sub_le hQ hL hdisj ψ hK0 hK j
  have h2 := norm_sub_norm_le (chunkIntegral ψ Q 0) (proj ψ ((L : ℤ) * j) (counterexample Q L) 0)
  rw [norm_sub_rev] at h2
  linarith

/-! ### Continuity of the pieces and the conclusion -/

/-- `P_k f = ψ_k ⋆ f` is continuous for `f ∈ L¹` (`ψ_k` is bounded and continuous). -/
theorem continuous_proj_of_integrable (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) :
    Continuous (proj ψ k f) := by
  rw [proj_eq_convolution, ← ContinuousLinearMap.flip_mul (𝕜 := ℂ) (R := ℂ),
    MeasureTheory.convolution_flip]
  refine BddAbove.continuous_convolution_right_of_integrable _
    ⟨SchwartzMap.seminorm ℂ 0 0 (dilatedKernel ψ k), ?_⟩ hf (dilatedKernel ψ k).continuous
  rintro _ ⟨x, rfl⟩
  exact SchwartzMap.norm_le_seminorm ℂ _ x

/-- If every superlevel set `{g > c}` has positive measure then `essSup g = ∞`. -/
theorem essSup_eq_top_of_forall_measure_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} (h : ∀ c : ℝ, 0 < μ {x | ENNReal.ofReal c < g x}) : essSup g μ = ∞ := by
  by_contra hne
  have hae : ∀ᵐ x ∂μ, g x ≤ essSup g μ := ENNReal.ae_le_essSup g
  have h0 : μ {x | essSup g μ < g x} = 0 := by
    rw [ae_iff] at hae
    simpa only [not_le] using hae
  have := h (essSup g μ).toReal
  rw [ENNReal.ofReal_toReal hne, h0] at this
  exact lt_irrefl _ this

/-- **Failure of the `L^∞` bound**: for every nonzero Schwartz `ψ` there is a measurable `f` with
`‖f‖_∞ = 1` and `‖Sf‖_∞ = ∞`. -/
theorem exists_eLpNorm_top_eq_one_essSup_squareFunction_eq_top [Nontrivial V] (ψ : 𝓢(V, ℂ))
    (hψ : ψ ≠ 0) :
    ∃ f : V → ℂ, Measurable f ∧ eLpNorm f ∞ volume = 1 ∧
      essSup (squareFunction ψ f) volume = ∞ := by
  have hd : 0 < Module.finrank ℝ V := Module.finrank_pos
  obtain ⟨w, δ, hδ, hδw, hA⟩ := exists_chunk ψ hψ
  set Q := ball w δ with hQdef
  have hA0 : chunkIntegral ψ Q 0 = ∫ z in Q, ψ (-z) := chunkIntegral_zero ψ Q
  rw [← hA0] at hA
  have hAn : 0 < ‖chunkIntegral ψ Q 0‖ := norm_pos_iff.mpr hA
  set a₀ := ‖w‖ - δ with ha₀def
  set b₀ := ‖w‖ + δ with hb₀def
  have ha₀ : 0 < a₀ := by rw [ha₀def]; linarith
  have hQab : ∀ q ∈ Q, a₀ < ‖q‖ ∧ ‖q‖ < b₀ := by
    intro q hq
    refine ⟨norm_sub_lt_norm_of_mem_ball hq, ?_⟩
    have hqw : ‖q - w‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.mp hq
    calc ‖q‖ = ‖w + (q - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖q - w‖ := norm_add_le _ _
      _ < b₀ := by rw [hb₀def]; linarith
  have hQb : Q ⊆ ball 0 b₀ := fun q hq ↦ mem_ball_zero_iff.mpr (hQab q hq).2
  have hQmeas : MeasurableSet Q := measurableSet_ball
  have hQne : volume Q ≠ 0 := (measure_ball_pos volume w hδ).ne'
  -- the constant `K`
  set K := (SchwartzMap.seminorm ℂ 0 0 ψ +
    SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ / a₀ ^ (Module.finrank ℝ V + 1)) *
      volume.real Q with hKdef
  have hK0 : 0 ≤ K :=
    mul_nonneg (add_nonneg (apply_nonneg _ _) (div_nonneg (apply_nonneg _ _) (by positivity)))
      measureReal_nonneg
  have hK : ∀ m : ℤ, ‖chunkIntegral ψ Q m‖ ≤ K * (1 / 2 : ℝ) ^ m.natAbs :=
    norm_chunkIntegral_le hd.ne' ψ hδw
  -- the lacunarity parameter `L`
  obtain ⟨L₁, hL₁⟩ := pow_unbounded_of_one_lt (b₀ / a₀) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L₂, hL₂⟩ := exists_pow_lt_of_lt_one (x := ‖chunkIntegral ψ Q 0‖ / 2 / (6 * K + 1))
    (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  set L := L₁ + L₂ + 1 with hLdef
  have hL1 : 1 ≤ L := by omega
  have hLdisj : b₀ ≤ 2 ^ L * a₀ := by
    have h : b₀ / a₀ < 2 ^ L := hL₁.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [div_lt_iff₀ ha₀] at h
    exact h.le
  have hL6 : 6 * K * (1 / 2 : ℝ) ^ L ≤ ‖chunkIntegral ψ Q 0‖ / 2 := by
    have h1 : (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ L₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ L < ‖chunkIntegral ψ Q 0‖ / 2 / (6 * K + 1) := h1.trans_lt hL₂
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L]
  have hdisj := pairwise_disjoint_dyadicCopy ha₀.le hQab hLdisj
  refine ⟨counterexample Q L, measurable_counterexample hQmeas L,
    eLpNorm_top_counterexample hQmeas hQne L, ?_⟩
  have hlow : ∀ j : ℕ, ‖chunkIntegral ψ Q 0‖ / 2 ≤
      ‖proj ψ ((L : ℤ) * j) (counterexample Q L) 0‖ :=
    norm_proj_counterexample_zero_ge hQmeas hL1 hdisj ψ hK0 hK hL6
  have hcont : ∀ k, Continuous (proj ψ k (counterexample Q L)) := fun k ↦
    continuous_proj_of_integrable ψ k (integrable_counterexample hQmeas hQb L)
  apply essSup_eq_top_of_forall_measure_pos
  intro c
  set A4 := ‖chunkIntegral ψ Q 0‖ / 4 with hA4
  have hA4pos : 0 < A4 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((max c 0) ^ 2 / A4 ^ 2)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN' : (max c 0) ^ 2 < N * A4 ^ 2 := by
    rwa [div_lt_iff₀ (by positivity)] at hN
  -- near `0`, all the pieces `P_{Lj} f`, `j < N`, are large
  have hev : ∀ᶠ x in 𝓝 (0 : V), ∀ j ∈ Finset.range N,
      A4 < ‖proj ψ ((L : ℤ) * j) (counterexample Q L) x‖ := by
    rw [eventually_all_finset]
    intro j _
    have hc : ContinuousAt (fun x ↦ ‖proj ψ ((L : ℤ) * j) (counterexample Q L) x‖) 0 :=
      (hcont _).norm.continuousAt
    exact continuousAt_const.eventually_lt hc (by linarith [hlow j])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine lt_of_lt_of_le (measure_ball_pos volume (0 : V) hε) (measure_mono fun x hx ↦ ?_)
  have hx' := hball (mem_ball.mp hx)
  change ENNReal.ofReal c < squareFunction ψ (counterexample Q L) x
  -- lower bound for `Sf(x)²`
  have hinjL : Set.InjOn (fun j : ℕ ↦ (L : ℤ) * j) ↑(Finset.range N) := by
    intro a _ b _ h
    have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    exact_mod_cast mul_left_cancel₀ hL0 h
  have hsq : ENNReal.ofReal (N * A4 ^ 2) ≤ squareFunction ψ (counterexample Q L) x ^ 2 := by
    rw [squareFunction_sq]
    calc ENNReal.ofReal (N * A4 ^ 2) = ∑ j ∈ Finset.range N, ENNReal.ofReal A4 ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_pow hA4pos.le]
      _ ≤ ∑ j ∈ Finset.range N, ‖proj ψ ((L : ℤ) * j) (counterexample Q L) x‖ₑ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [← ofReal_norm]
          exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (hx' j hj).le) 2
      _ = ∑ k ∈ (Finset.range N).image (fun j : ℕ ↦ (L : ℤ) * j),
            ‖proj ψ k (counterexample Q L) x‖ₑ ^ 2 :=
          (Finset.sum_image (f := fun k ↦ ‖proj ψ k (counterexample Q L) x‖ₑ ^ 2) hinjL).symm
      _ ≤ ∑' k : ℤ, ‖proj ψ k (counterexample Q L) x‖ₑ ^ 2 := sum_le_tsum _
  have hlt : ENNReal.ofReal (max c 0) ^ 2 < squareFunction ψ (counterexample Q L) x ^ 2 := by
    refine lt_of_lt_of_le ?_ hsq
    rw [← ENNReal.ofReal_pow (le_max_right _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hN'
  have hmax : ENNReal.ofReal (max c 0) < squareFunction ψ (counterexample Q L) x := by
    by_contra hcon
    exact absurd hlt (not_lt.mpr (pow_le_pow_left (not_lt.mp hcon) 2))
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hmax

end LittlewoodPaleySquare

end

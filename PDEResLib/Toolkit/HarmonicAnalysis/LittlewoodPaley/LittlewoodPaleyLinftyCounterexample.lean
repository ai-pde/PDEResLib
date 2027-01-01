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
  have hxn := norm_pos_iff.mpr hx0
  have hψx := norm_pos_iff.mpr hx
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp ψ.continuous.continuousAt _ (half_pos hψx)
  have hδ : 0 < min ε (‖x‖ / 2) := lt_min hε (half_pos hxn)
  refine ⟨-x, _, hδ, by rw [norm_neg]; exact (min_le_right _ _).trans_lt (half_lt_self hxn),
    fun hzero ↦ ?_⟩
  have hQ : 0 < volume.real (ball (-x) (min ε (‖x‖ / 2))) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hδ).ne' measure_ball_lt_top.ne
  have hbound : ‖∫ z in ball (-x) (min ε (‖x‖ / 2)), (ψ (-z) - ψ x)‖ ≤ _ :=
    norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z hz ↦ by
      rw [← dist_eq_norm]
      exact (hball (by simpa [← dist_neg_neg (-z)] using hz.trans_le (min_le_left _ _))).le
  rw [integral_sub ψ.integrable.comp_neg.integrableOn (integrableOn_const measure_ball_lt_top.ne),
    hzero, zero_sub, norm_neg, setIntegral_const, norm_smul, Real.norm_of_nonneg hQ.le] at hbound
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
  rw [mul_assoc, mul_comm (volume.real Q)]
  exact h1.trans (by gcongr)

/-- Large scales `m = n ≥ 0`, `Q = B(w, δ)` with `0 < δ < ‖w‖`:
`‖a(n)‖ ≤ S (‖w‖−δ)^{−(d+1)} |Q| (1/2)^n`, `S = sup ‖z‖^{d+1} ‖ψ(z)‖` (Schwartz decay on
`2^n Q ⊆ {‖z‖ ≥ 2^n (‖w‖ − δ)}`). -/
theorem norm_chunkIntegral_nat_le (ψ : 𝓢(V, ℂ)) {w : V} {δ : ℝ} (hδw : δ < ‖w‖)
    (n : ℕ) :
    ‖chunkIntegral ψ (ball w δ) (n : ℤ)‖ ≤
      SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ / (‖w‖ - δ) ^ (Module.finrank ℝ V + 1) *
        volume.real (ball w δ) * (1 / 2 : ℝ) ^ n := by
  set d := Module.finrank ℝ V
  have ha₀ : 0 < ‖w‖ - δ := sub_pos.2 hδw
  -- pointwise decay bound on `2^n Q`
  have hpt : ∀ z ∈ (2 : ℝ) ^ (n : ℤ) • ball w δ,
      ‖ψ (-z)‖ ≤ SchwartzMap.seminorm ℂ (d + 1) 0 ψ / (2 ^ n * (‖w‖ - δ)) ^ (d + 1) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ (d + 1) (-((2 : ℝ) ^ (n : ℤ) • q)))
    simp only [norm_neg, norm_smul, zpow_natCast, norm_pow, Real.norm_ofNat]
    gcongr
    exact (norm_sub_lt_norm_of_mem_ball hq).le
  refine (norm_setIntegral_le_of_norm_le_const
    (measure_two_zpow_smul_lt_top measure_ball_lt_top _) hpt).trans_eq ?_
  rw [measureReal_two_zpow_smul, zpow_natCast, mul_pow, pow_succ (2 ^ n : ℝ) d, one_div_pow]
  field_simp
  rfl

/-- **Uniform bound** `‖a(m)‖ ≤ K (1/2)^{|m|}` for all `m ∈ ℤ`, with
`K = (M + S (‖w‖−δ)^{−(d+1)}) |Q|`. -/
theorem norm_chunkIntegral_le (hd : Module.finrank ℝ V ≠ 0) (ψ : 𝓢(V, ℂ)) {w : V} {δ : ℝ}
    (hδw : δ < ‖w‖) (m : ℤ) :
    ‖chunkIntegral ψ (ball w δ) m‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 ψ +
        SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ /
          (‖w‖ - δ) ^ (Module.finrank ℝ V + 1)) * volume.real (ball w δ) *
        (1 / 2 : ℝ) ^ m.natAbs := by
  have hS : 0 ≤ SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ /
      (‖w‖ - δ) ^ (Module.finrank ℝ V + 1) := by have := sub_pos.2 hδw; positivity
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · refine (norm_chunkIntegral_nat_le ψ hδw n).trans ?_
    rw [Int.natAbs_natCast]
    gcongr
    exact le_add_of_nonneg_left (apply_nonneg _ _)
  · refine (norm_chunkIntegral_neg_le hd ψ measure_ball_lt_top n).trans ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    gcongr
    exact le_add_of_nonneg_right hS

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
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hq'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The copies `Q_j` are pairwise disjoint when `Q ⊆ {a₀ < ‖q‖ < b₀}` and `b₀ ≤ 2^L a₀`. -/
theorem pairwise_disjoint_dyadicCopy {Q : Set V} {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hQ : ∀ q ∈ Q, a₀ < ‖q‖ ∧ ‖q‖ < b₀) {L : ℕ} (hL : b₀ ≤ 2 ^ L * a₀) :
    Pairwise (Function.onFun Disjoint (dyadicCopy Q L)) := by
  refine (pairwise_disjoint_on _).2 fun i j hij ↦ Set.disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hz⟩
  have hpos (k : ℤ) : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hn := congrArg norm hz
  simp only [norm_smul, Real.norm_of_nonneg (hpos _).le] at hn
  have hexp : -((L : ℤ) * j) + L ≤ -((L : ℤ) * i) := by
    have : (L : ℤ) * (i + 1) ≤ L * j := by gcongr; exact_mod_cast hij
    linarith
  have h := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hexp
  rw [zpow_add₀ two_ne_zero, zpow_natCast] at h
  linarith [mul_lt_mul_of_pos_left (hQ q hq).1 (hpos (-((L : ℤ) * i))),
    mul_lt_mul_of_pos_left (hQ q' hq').2 (hpos (-((L : ℤ) * j))),
    mul_le_mul_of_nonneg_left hL (hpos (-((L : ℤ) * j))).le, mul_le_mul_of_nonneg_right h ha₀]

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
  refine (integrableOn_const ?_).integrable_indicator
    (.iUnion fun j ↦ measurableSet_dyadicCopy hQ L j)
  exact ((measure_mono (Set.iUnion_subset fun j ↦ dyadicCopy_subset_ball hQb L j)).trans_lt
    measure_ball_lt_top).ne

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
  have hb0 : ∀ m, 0 ≤ b m := fun m ↦ by positivity
  have hbs : Summable b := summable_half_pow_natAbs.mul_left _
  have hinj : Function.Injective fun i : ℕ ↦ (j : ℤ) - i := fun a b h ↦ by linarith
  have hL0 : (L : ℤ) ≠ 0 := by omega
  have hsum : Summable fun i : ℕ ↦ chunkIntegral ψ Q ((L : ℤ) * ((j : ℤ) - i)) :=
    .of_norm_bounded ((summable_half_pow_natAbs.mul_left K).comp_injective
      ((mul_right_injective₀ hL0).comp hinj)) fun i ↦ hK _
  -- the terms with the diagonal removed
  have ht (i : ℕ) : ‖if i = j then 0 else chunkIntegral ψ Q ((L : ℤ) * ((j : ℤ) - i))‖
      ≤ b ((j : ℤ) - i) := by
    split_ifs with hij
    · simpa using hb0 _
    · refine (hK _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (mul_le_mul_of_nonneg_left (half_pow_mul_le hL (by omega)) hK0).trans_eq
        (by simp only [hb]; ring)
  rw [hsum.tsum_eq_add_tsum_ite j, sub_self, mul_zero, add_sub_cancel_left]
  calc _ ≤ ∑' i : ℕ, b ((j : ℤ) - i) := tsum_of_norm_bounded (hbs.comp_injective hinj).hasSum ht
    _ ≤ ∑' m, b m := tsum_comp_le_tsum_of_inj hbs hb0 hinj
    _ = 6 * K * (1 / 2 : ℝ) ^ L := by rw [tsum_mul_left, tsum_half_pow_natAbs]; ring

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
  have h0 : μ {x | essSup g μ < g x} = 0 := by
    simpa only [ae_iff, not_le] using ENNReal.ae_le_essSup (μ := μ) g
  simpa [ENNReal.ofReal_toReal hne, h0] using h (essSup g μ).toReal

/-- If the pieces `P_k f` are continuous and infinitely many of them are bounded below by a
constant `A > 0` at the origin, then `‖Sf‖_∞ = ∞`: `Sf` is lower semicontinuous and
`Sf(0) = ∞`. -/
theorem essSup_squareFunction_eq_top {ψ : 𝓢(V, ℂ)} {f : V → ℂ}
    (hcont : ∀ k, Continuous (proj ψ k f)) {A : ℝ} (hA : 0 < A) {s : ℕ → ℤ}
    (hs : Function.Injective s) (hlow : ∀ j, A ≤ ‖proj ψ (s j) f 0‖) :
    essSup (squareFunction ψ f) volume = ∞ := by
  refine essSup_eq_top_of_forall_measure_pos fun c ↦ ?_
  have hlsc : LowerSemicontinuous fun x ↦ ∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2 :=
    lowerSemicontinuous_tsum fun k ↦
      ((ENNReal.continuous_pow 2).comp (hcont k).eNorm).lowerSemicontinuous
  have h0 : ∑' k : ℤ, ‖proj ψ k f 0‖ₑ ^ 2 = ∞ := by
    refine top_unique ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hA).ne')]
    refine le_trans (tsum_le_tsum fun j ↦ ?_)
      (tsum_comp_le_tsum_of_injective hs fun k ↦ ‖proj ψ k f 0‖ₑ ^ 2)
    rw [← ofReal_norm]
    gcongr
    exact hlow j
  refine (((hlsc.isOpen_preimage (ENNReal.ofReal c ^ 2)).measure_pos volume ⟨0, ?_⟩)).trans_le
    (measure_mono fun x hx ↦ ?_)
  · simp [h0]
  · rw [Set.mem_preimage, Set.mem_Ioi, ← squareFunction_sq] at hx
    exact lt_of_not_ge fun h ↦ hx.not_ge (pow_le_pow_left₀ zero_le h 2)

/-- **Failure of the `L^∞` bound**: for every nonzero Schwartz `ψ` there is a measurable `f` with
`‖f‖_∞ = 1` and `‖Sf‖_∞ = ∞`. -/
theorem exists_eLpNorm_top_eq_one_essSup_squareFunction_eq_top [Nontrivial V] (ψ : 𝓢(V, ℂ))
    (hψ : ψ ≠ 0) :
    ∃ f : V → ℂ, Measurable f ∧ eLpNorm f ∞ volume = 1 ∧
      essSup (squareFunction ψ f) volume = ∞ := by
  obtain ⟨w, δ, hδ, hδw, hA⟩ := exists_chunk ψ hψ
  set Q := ball w δ
  rw [← chunkIntegral_zero, ← norm_pos_iff] at hA
  have ha₀ : 0 < ‖w‖ - δ := sub_pos.2 hδw
  have hQab (q) (hq : q ∈ Q) : ‖w‖ - δ < ‖q‖ ∧ ‖q‖ < ‖w‖ + δ :=
    ⟨norm_sub_lt_norm_of_mem_ball hq, norm_lt_of_mem_ball hq⟩
  have hK := norm_chunkIntegral_le Module.finrank_pos.ne' ψ hδw
  set K := (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ (Module.finrank ℝ V + 1) 0 ψ /
    (‖w‖ - δ) ^ (Module.finrank ℝ V + 1)) * volume.real Q
  have hK0 : 0 ≤ K := by positivity
  -- the lacunarity parameter `L`
  obtain ⟨L, hL1, hLd, hL6⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
      ((‖w‖ + δ) / (‖w‖ - δ))).and (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (6 * K)).eventually_le_const
          (by simpa using hA : _ < ‖chunkIntegral ψ Q 0‖ / 2)))).exists
  rw [div_le_iff₀ ha₀] at hLd
  have hdisj := pairwise_disjoint_dyadicCopy ha₀.le hQab hLd
  exact ⟨counterexample Q L, measurable_counterexample measurableSet_ball L,
    eLpNorm_top_counterexample measurableSet_ball (measure_ball_pos volume w hδ).ne' L,
    essSup_squareFunction_eq_top (fun k ↦ continuous_proj_of_integrable ψ k
      (integrable_counterexample measurableSet_ball
        (fun q hq ↦ mem_ball_zero_iff.mpr (hQab q hq).2) L)) (half_pos hA)
      (s := fun j ↦ (L : ℤ) * j) (fun a b h ↦ by simpa [Nat.one_le_iff_ne_zero.1 hL1] using h)
      (norm_proj_counterexample_zero_ge measurableSet_ball hL1 hdisj ψ hK0 hK hL6)⟩

end LittlewoodPaleySquare

end

import PDEResLib.EllipticRegularity.Elliptic.Energy.Boundedness

/-!
# Oscillation decay and Hölder continuity for abstract De Giorgi classes

In an energy setting `E` (`Elliptic/Energy/Setting.lean`):

* `measureToPointwise_dgClass` — **De Giorgi's second lemma**: the De Giorgi classes satisfy the
  measure-to-pointwise estimate in the three-radius form (`MeasureToPointwiseBall`): if
  `u ∈ DG(B(z, r), γ)`, `u ≤ 1` in `B(z, r)` and `u ≤ 0` on a fraction `μ₀` of `B(z, r/2)`, then
  `u ≤ 1 − θ` in `B(z, r/4)`.
  On the levels `k_j = 1 − 2⁻ʲ`, the isoperimetric inequality of `E` on `B_{r/2}`, Hölder and the
  Caccioppoli inequality from `B_{r/2}` to `B_r` (where `(u − k_j)₊ ≤ 2⁻ʲ`) give
  `|B_{r/2} ∩ {u ≥ k_{j+1}}| ≤ K |B_{r/2}|^{1/p} |B_{r/2} ∩ {k_j < u < k_{j+1}}|^{1 − 1/p}`
  (`exists_measure_level_le`); the sets `{k_j < u < k_{j+1}}` are disjoint, so
  `|B_{r/2} ∩ {u ≥ k_N}|` is a small fraction of `|B_{r/2}|` for large `N`
  (`exists_measure_dgLevel_le`), and local boundedness
  (`ae_le_add_of_memDGPlus`) from `B_{r/2}` to `B_{r/4}` at the level `k_N` lowers the supremum.
* `exists_holder_dgClass` — **Hölder continuity** (De Giorgi's theorem for De Giorgi classes), from
  the dilation-free `exists_holder_ballFamily`.

Both are special cases of theorems for the classes with a source term of size `K r^β`:
`measureToPointwise_dgClassSource`, where the source term is assumed to be small (it needs only one
of the two inequalities, `measureToPointwise_dgPlusClassSource`), and
`exists_holder_dgClassSource`, where `M` is replaced by `M + K R^β`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-! ### Numerical helpers -/

/-- **Hölder on a set**: `∫ g ≤ (∫ gᵖ)^{1/p} μ(univ)^{1 − 1/p}` for `g ≥ 0`, `p > 1`. -/
theorem lintegral_le_rpow_mul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 < p) {g : α → ℝ} (hg : AEMeasurable g μ) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ) ^ (1 / p) * μ Set.univ ^ (1 - 1 / p) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp)
    (f := fun x ↦ ENNReal.ofReal (g x)) (g := 1) hg.ennreal_ofReal aemeasurable_const
  have hq : 1 / Real.conjExponent p = 1 - 1 / p := by
    rw [Real.conjExponent]; field_simp
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    hq] at h
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (hg0 _) (by linarith : (0 : ℝ) ≤ p)] at h
  exact h

/-- `∫_S (u − k)₊ᵖ ≤ mᵖ |S ∩ {u > k}|` if `u ≤ k + m` a.e. on `S`. -/
theorem setLIntegral_max_sub_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    {S : Set α} (hu : AEMeasurable u (μ.restrict S)) {p k m : ℝ} (hp : 0 < p) (hm : 0 ≤ m)
    (h : ∀ᵐ y ∂μ.restrict S, u y ≤ k + m) :
    ∫⁻ y in S, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ ≤
      ENNReal.ofReal (m ^ p) * μ (S ∩ {y | k < u y}) := by
  have hS : NullMeasurableSet {y | k < u y} (μ.restrict S) :=
    nullMeasurableSet_lt aemeasurable_const hu
  rw [Set.inter_comm, ← Measure.restrict_apply₀ hS, ← lintegral_indicator_const₀ hS]
  refine lintegral_mono_ae (h.mono fun y hy ↦ ?_)
  by_cases hk : k < u y
  · rw [Set.indicator_of_mem (show y ∈ {y | k < u y} from hk)]
    have : max (u y - k) 0 ≤ m := max_le (by linarith) hm
    gcongr
  · simp [max_eq_right (sub_nonpos.2 (not_lt.1 hk)), Real.zero_rpow hp.ne']

/-- **Small density gives a small average**: if `u ≤ k + m` on `Q` and `|Q ∩ {u > k}| ≤ δᵖ |Q|`,
then `(⨍_Q (u − k)₊ᵖ)^{1/p} ≤ m δ`. -/
theorem toReal_setLAverage_max_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    {Q : Set α} (hu : AEMeasurable u (μ.restrict Q)) {p k m δ : ℝ} (hp : 0 < p) (hm : 0 ≤ m)
    (hδ : 0 ≤ δ) (h : ∀ᵐ y ∂μ.restrict Q, u y ≤ k + m)
    (hd : μ (Q ∩ {y | k < u y}) ≤ ENNReal.ofReal (δ ^ p) * μ Q) :
    ((⨍⁻ y in Q, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ) ^ (1 / p)).toReal ≤ m * δ := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [one_div, ENNReal.rpow_inv_le_iff hp, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    setLAverage_eq, Real.mul_rpow hm hδ, ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.div_le_of_le_mul ((setLIntegral_max_sub_rpow_le hu hp hm h).trans ?_)
  rw [mul_assoc]
  gcongr

/-- **Normalizing the isoperimetric inequality**: if `x zᵃ ≤ c bᵃ y` and `z ≥ β b`, then
`x βᵃ ≤ c y`. -/
theorem mul_rpow_le_of_mul_rpow_le {x y z b β c : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0)
    (hbt : b ≠ ⊤) (hz : β * b ≤ z) (h : x * z ^ a ≤ c * b ^ a * y) : x * β ^ a ≤ c * y := by
  rw [← ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb) hbt).ne'
    (ENNReal.rpow_ne_top_of_nonneg ha hbt)]
  calc x * β ^ a * b ^ a = x * (β * b) ^ a := by rw [ENNReal.mul_rpow_of_nonneg _ _ ha, mul_assoc]
    _ ≤ x * z ^ a := by gcongr
    _ ≤ c * b ^ a * y := h
    _ = c * y * b ^ a := by ring

/-- **The level strips are disjoint**: `∑_{j<N} |S ∩ {k_j < u < k_{j+1}}| ≤ |S|` for increasing
levels `k_j`. -/
theorem sum_measure_level_strip_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    {S : Set α} (hu : AEMeasurable u (μ.restrict S)) {k : ℕ → ℝ} (hk : Monotone k) (N : ℕ) :
    ∑ j ∈ Finset.range N, μ (S ∩ {y | k j < u y ∧ u y < k (j + 1)}) ≤ μ S := by
  have hT : ∀ j, NullMeasurableSet {y | k j < u y ∧ u y < k (j + 1)} (μ.restrict S) := fun j ↦
    (nullMeasurableSet_lt aemeasurable_const hu).inter (nullMeasurableSet_lt hu aemeasurable_const)
  have hd : Pairwise (Function.onFun Disjoint fun j ↦ {y | k j < u y ∧ u y < k (j + 1)}) :=
    (pairwise_disjoint_on _).2 fun i j hij ↦ Set.disjoint_left.2 fun y hi hj ↦
      (hi.2.trans_le (hk hij)).not_gt hj.1
  simp_rw [Set.inter_comm S, ← Measure.restrict_apply₀ (hT _)]
  rw [← measure_biUnion_finset₀ (fun i _ j _ hij ↦ (hd hij).aedisjoint) fun j _ ↦ hT j]
  exact (measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ S)

/-- The De Giorgi levels `k_j = 1 − 2⁻ʲ`. -/
def dgLevel (j : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ j

/-- The De Giorgi truncation levels are nonnegative. -/
theorem dgLevel_nonneg (j : ℕ) : 0 ≤ dgLevel j :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

/-- The increment from level `j` to level `j + 1` is `(1 / 2 : ℝ) ^ (j + 1)`. -/
theorem dgLevel_succ_sub (j : ℕ) : dgLevel (j + 1) - dgLevel j = (1 / 2 : ℝ) ^ (j + 1) := by
  simp only [dgLevel, pow_succ]; ring

/-- The De Giorgi truncation levels increase with the iteration index. -/
theorem dgLevel_mono {i j : ℕ} (h : i ≤ j) : dgLevel i ≤ dgLevel j :=
  sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) 1

/-- **Summing the level steps**: if `x ≤ K a_jˢ` for all `j < N` and `∑_{j<N} a_j ≤ ω`, then
`N x^{1/s} ≤ K^{1/s} ω`. -/
theorem natCast_mul_rpow_le_of_forall_lt {x K ω : ℝ≥0∞} {a : ℕ → ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    {N : ℕ} (h : ∀ j < N, x ≤ K * a j ^ s) (ha : ∑ j ∈ Finset.range N, a j ≤ ω) :
    N * x ^ (1 / s) ≤ K ^ (1 / s) * ω := by
  rw [← nsmul_eq_mul, ← Finset.card_range N, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul' le_rfl ha))
  refine (ENNReal.rpow_le_rpow (h j (Finset.mem_range.1 hj)) (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne',
    ENNReal.rpow_one]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (E : EnergySetting X μ)

/-! ### De Giorgi's second lemma -/

/-- **The Caccioppoli inequality near the supremum**: for `(u, g) ∈ DG⁺(B(z, r), γ)` with a source
term of size `H r^β ≤ t` and `u ≤ 1` on `B(z, r)`,
`(∫_{B_{r/2} ∩ {u > 1 − t}} gᵖ)^{1/p} ≤ (2t/r) (γ^{1/p} + 1) max(C_D, 1) |B_{r/2}|^{1/p}`. -/
theorem lintegral_superlevel_rpow_le {γ H β τ t : ℝ} (hγ : 0 ≤ γ) (hH : 0 ≤ H) (hτ1 : τ ≤ 1)
    (ht : 0 ≤ t) {z : X} {r : ℝ} (hr : 0 < r) (hHt : H * r ^ β ≤ t) {u g : X → ℝ}
    (hadm : (u, g) ∈ E.adm z r) (hDG : MemDGPlusSource E γ H β τ z r u g)
    (hu1 : ∀ᵐ y ∂μ.restrict (E.ball z r), u y ≤ 1) :
    (∫⁻ y in E.ball z (r / 2) ∩ {y | 1 - t < u y}, ENNReal.ofReal (g y ^ E.p) ∂μ) ^ (1 / E.p) ≤
      ENNReal.ofReal (t * (r / 2)⁻¹ * ((γ ^ (1 / E.p) + 1) * max E.doublingConst 1)) *
        μ (E.ball z (r / 2)) ^ (1 / E.p) := by
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  have hr2 : 0 < r / 2 := by positivity
  set p := E.p
  set D := max E.doublingConst 1
  have hD : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by simp [D]
  have h1 : (∫⁻ y in E.ball z r, ENNReal.ofReal (max (u y - (1 - t)) 0 ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal t * μ (E.ball z r) ^ (1 / p) := by
    rw [← ofReal_rpow_mul_rpow_one_div ht hp]
    refine ENNReal.rpow_le_rpow ((setLIntegral_max_sub_rpow_le (E.aemeasurable_fst z r _ hadm) hp ht
      (hu1.mono fun y hy ↦ by simpa using hy)).trans ?_) (by positivity)
    gcongr
    exact Set.inter_subset_left
  have h2 : (μ (E.ball z r ∩ {y | 1 - t < u y}) / μ (E.ball z r)) ^ ((1 - τ) / p) ≤ 1 :=
    ENNReal.rpow_le_one (ENNReal.div_le_of_le_mul (by
      rw [one_mul]; exact measure_mono Set.inter_subset_left)) (div_nonneg (by linarith) hp.le)
  have h3 : H * r ^ β / r ≤ t * (r / 2)⁻¹ := by
    rw [show t * (r / 2)⁻¹ = 2 * t / r by field_simp]
    gcongr ?_ / r
    linarith
  calc _ ≤ _ := hDG.lintegral_rpow_one_div_le hγ hH subset_rfl hr2 (by linarith) (1 - t)
    _ ≤ ENNReal.ofReal (γ ^ (1 / p) / (r - r / 2)) * (ENNReal.ofReal t * μ (E.ball z r) ^ (1 / p)) +
        ENNReal.ofReal (t * (r / 2)⁻¹) * (μ (E.ball z r) ^ (1 / p) * 1) := by gcongr
    _ = ENNReal.ofReal (t * (r / 2)⁻¹ * (γ ^ (1 / p) + 1)) * μ (E.ball z r) ^ (1 / p) := by
        rw [sub_half, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (t * (r / 2)⁻¹ * (γ ^ (1 / p) + 1)) *
        (ENNReal.ofReal D * μ (E.ball z (r / 2)) ^ (1 / p)) := by
        gcongr
        refine (ENNReal.rpow_le_rpow (E.measure_ball_le_of_half_le z hr le_rfl)
          (by positivity)).trans ?_
        exact mul_rpow_le_mul_rpow_of_one_le hD (by positivity) ((div_le_one hp).2 E.one_lt_p.le) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]

/-- **One step of De Giorgi's second lemma**: for `(u, g) ∈ DG⁺(B(z, r), γ)` with a source term of
size `H r^β ≤ 2⁻ʲ`, `u ≤ 1` on `B_r = B(z, r)` and `u ≤ 0` on a fraction `μ₀` of `B_{r/2}`, the
isoperimetric inequality on `B_{r/2}` at the levels `k_j < k_{j+1}`, Hölder and the Caccioppoli
inequality from `B_{r/2}` to `B_r` give
`|B_{r/2} ∩ {u ≥ k_{j+1}}| ≤ K |B_{r/2}|^{1/p} |B_{r/2} ∩ {k_j < u < k_{j+1}}|^{1−1/p}`. -/
theorem exists_measure_level_le {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ H β τ : ℝ, 0 ≤ H → τ ≤ 1 →
      ∀ z r, 0 < r → ∀ u g, (u, g) ∈ E.adm z r → MemDGPlusSource E γ H β τ z r u g →
      (∀ᵐ y ∂μ.restrict (E.ball z r), u y ≤ 1) →
      ENNReal.ofReal μ₀ * μ (E.ball z (r / 2)) ≤ μ {y | y ∈ E.ball z (r / 2) ∧ u y ≤ 0} →
      ∀ j : ℕ, H * r ^ β ≤ (1 / 2 : ℝ) ^ j →
        μ {y | y ∈ E.ball z (r / 2) ∧ dgLevel (j + 1) ≤ u y} ≤
        ENNReal.ofReal K * μ (E.ball z (r / 2)) ^ (1 / E.p) *
          μ (E.ball z (r / 2) ∩ {y | dgLevel j < u y ∧ u y < dgLevel (j + 1)}) ^ (1 - 1 / E.p) := by
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  have ha : 0 ≤ 1 - 1 / E.nu :=
    sub_nonneg.2 ((div_le_one (by linarith [E.one_le_nu])).2 E.one_le_nu)
  set a := 1 - 1 / E.nu
  set Ci := max E.isoConst 0
  set G := (γ ^ (1 / E.p) + 1) * max E.doublingConst 1
  have hCi : 0 ≤ Ci := le_max_right _ _
  refine ⟨2 * Ci * G * (μ₀ ^ a)⁻¹, by positivity,
    fun H β τ hH0 hτ1 z r hr u g hadm hDG hu1 hZ j hHj ↦ ?_⟩
  set p := E.p
  set t := (1 / 2 : ℝ) ^ j with ht
  have ht0 : 0 < t := by positivity
  have hr2 : 0 < r / 2 := by positivity
  set B := E.ball z (r / 2)
  have hBr : B ⊆ E.ball z r := E.ball_mono z (by linarith)
  have hB0 : μ B ≠ 0 := (E.measure_ball_pos z _ hr2).ne'
  set A := B ∩ {y | dgLevel j < u y ∧ u y < dgLevel (j + 1)}
  have hk : dgLevel (j + 1) - dgLevel j = t / 2 := by rw [dgLevel_succ_sub, pow_succ, ht]; ring
  -- Hölder on `A` and the Caccioppoli inequality from `B_{r/2}` to `B_r`
  have hH := lintegral_le_rpow_mul_measure E.one_lt_p ((E.aemeasurable_snd z r _ hadm).mono_measure
    (Measure.restrict_mono (Set.inter_subset_left.trans hBr : A ⊆ _) le_rfl))
    (E.snd_nonneg z r _ hadm)
  rw [Measure.restrict_apply_univ] at hH
  have hA : A ⊆ B ∩ {y | 1 - t < u y} := fun y hy ↦ ⟨hy.1, hy.2.1⟩
  have hH' := hH.trans (mul_le_mul' ((ENNReal.rpow_le_rpow (lintegral_mono_set hA)
    (by positivity)).trans
      (lintegral_superlevel_rpow_le E hγ hH0 hτ1 ht0.le hr hHj hadm hDG hu1)) le_rfl)
  -- the isoperimetric inequality on `B_{r/2}`
  have hZj : ENNReal.ofReal μ₀ * μ B ≤ μ {y | y ∈ B ∧ u y ≤ dgLevel j} :=
    hZ.trans (measure_mono fun y hy ↦ ⟨hy.1, le_trans hy.2 (dgLevel_nonneg j)⟩)
  have hiso := mul_rpow_le_of_mul_rpow_le ha hB0 (E.measure_ball_lt_top z _).ne hZj
    (E.isoperimetric z (r / 2) hr2 (u, g) (E.adm_restrict z r z _ hr2 hBr hadm) (dgLevel j)
      (dgLevel (j + 1)) (by linarith) ((ENNReal.mul_pos (by simpa using hμ₀) hB0).trans_le hZj).ne')
  dsimp only at hiso
  rw [hk, mul_right_comm, ENNReal.ofReal_rpow_of_pos hμ₀, ← ENNReal.ofReal_mul (by positivity)]
    at hiso
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (t / 2 * μ₀ ^ a))
    (by simpa using by positivity) ENNReal.ofReal_ne_top).1 ?_
  calc _ ≤ ENNReal.ofReal (Ci * (r / 2)) * (ENNReal.ofReal (t * (r / 2)⁻¹ * G) * μ B ^ (1 / p) *
        μ A ^ (1 - 1 / p)) := by
        refine hiso.trans ?_
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (t / 2 * μ₀ ^ a * (2 * Ci * G * (μ₀ ^ a)⁻¹)) *
        (μ B ^ (1 / p) * μ A ^ (1 - 1 / p)) := by
        rw [mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **Shrinking of superlevel sets**: for a fraction `μ₀` and `ε > 0` there is `N` such that for
`(u, g) ∈ DG⁺(B(z, r), γ)` with a source term of size `H r^β ≤ 2⁻ᴺ`, `u ≤ 1` on `B(z, r)` and
`u ≤ 0` on a fraction `μ₀` of `B_{r/2}`, one has `|B_{r/2} ∩ {u ≥ 1 − 2⁻ᴺ}| ≤ ε |B_{r/2}|`. -/
theorem exists_measure_dgLevel_le {γ μ₀ ε : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ H β τ : ℝ, 0 ≤ H → τ ≤ 1 →
      ∀ z r, 0 < r → ∀ u g, (u, g) ∈ E.adm z r → MemDGPlusSource E γ H β τ z r u g →
      (∀ᵐ y ∂μ.restrict (E.ball z r), u y ≤ 1) →
      ENNReal.ofReal μ₀ * μ (E.ball z (r / 2)) ≤ μ {y | y ∈ E.ball z (r / 2) ∧ u y ≤ 0} →
      H * r ^ β ≤ (1 / 2 : ℝ) ^ N →
        μ {y | y ∈ E.ball z (r / 2) ∧ dgLevel N ≤ u y} ≤
          ENNReal.ofReal ε * μ (E.ball z (r / 2)) := by
  obtain ⟨K, hK, hstep⟩ := exists_measure_level_le E hγ hμ₀
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  have hs : 0 < 1 - 1 / E.p := sub_pos.2 ((div_lt_one hp).2 E.one_lt_p)
  set s := 1 - 1 / E.p
  obtain ⟨N, hN⟩ := exists_nat_gt ((K / ε) ^ s⁻¹)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNs : K ≤ N ^ s * ε := (div_le_iff₀ hε).1
    ((Real.rpow_inv_le_iff_of_pos (by positivity) hN0.le hs).1 hN.le)
  refine ⟨N, fun H β τ hH hτ1 z r hr u g hadm h hu1 hμ hHr ↦ ?_⟩
  have hum : AEMeasurable u (μ.restrict (E.ball z (r / 2))) :=
    (E.aemeasurable_fst z r _ hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono z (by linarith)) le_rfl)
  have hEN := natCast_mul_rpow_le_of_forall_lt hs
    (x := μ {y | y ∈ E.ball z (r / 2) ∧ dgLevel N ≤ u y})
    (fun j hj ↦ (measure_mono (Set.ofPred_subset_ofPred.2 fun y hy ↦
      ⟨hy.1, (dgLevel_mono (Nat.succ_le_of_lt hj)).trans hy.2⟩)).trans
      (hstep H β τ hH hτ1 z r hr u g hadm h hu1 hμ j
        (hHr.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le))))
    (sum_measure_level_strip_le hum (fun _ _ ↦ dgLevel_mono) N)
  have h1 := ENNReal.rpow_le_rpow hEN hs.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one,
    ENNReal.rpow_one, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hs.le,
    add_sub_cancel, ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_pos hN0] at h1
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (N ^ s))
    (by simpa using by positivity) ENNReal.ofReal_ne_top).1 (h1.trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- **De Giorgi's second lemma with a source term**, for the one-sided class: the
measure-to-pointwise estimate holds on the balls `B(z, r)` where the source term satisfies
`K r^β ≤ h₀`. -/
theorem measureToPointwise_dgPlusClassSource {γ μ₀ τ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ θ h₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < h₀ ∧ ∀ β : ℝ, 0 ≤ β →
      MeasureToPointwiseBall E.toBallFamily
        (smallSourceClass (fun K ↦ dgPlusClassSource E γ K β τ) β h₀) μ₀ θ := by
  obtain ⟨Cb, hCb, hBd⟩ := ae_le_add_of_memDGPlusSource E hγ hτ hτ1 hτν
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  set p := E.p
  set δ := (4 * Cb)⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_measure_dgLevel_le E hγ hμ₀ (by positivity : 0 < δ ^ p)
  set t := (1 / 2 : ℝ) ^ N with ht
  refine ⟨(1 / 2) ^ (N + 1), min t (t * δ), by positivity, pow_le_one₀ (by norm_num) (by norm_num),
    by positivity, fun β hβ z r hr u ⟨H, hH, hHr, g, hadm, h₁⟩ hu1 hμ ↦ ?_⟩
  have hr2 : 0 < r / 2 := by positivity
  have hBr : E.ball z (r / 2) ⊆ E.ball z r := E.ball_mono z (by linarith)
  have hE := hN H β τ hH hτ1 z r hr u g hadm h₁ hu1 hμ (hHr.trans (min_le_left _ _))
  have hroot := toReal_setLAverage_max_sub_le (k := dgLevel N)
    ((E.aemeasurable_fst z r _ hadm).mono_measure (Measure.restrict_mono hBr le_rfl)) hp
    (by positivity : 0 ≤ t) hδ.le
    (ae_restrict_of_ae_restrict_of_subset hBr (hu1.mono fun y hy ↦ by simpa [dgLevel, ht] using hy))
    (hE.trans' (measure_mono fun y hy ↦ ⟨hy.1, le_of_lt hy.2⟩))
  -- local boundedness from `B_{r/2}` to `B_{r/4}` at the level `k_N`
  have hHr2 : H * (r / 2) ^ β ≤ t * δ := by
    refine le_trans ?_ (hHr.trans (min_le_right _ _))
    gcongr
    linarith
  have hBd' := hBd H β hH hβ z (r / 2) hr2 u g (E.adm_restrict z r z _ hr2 hBr hadm) (h₁.mono hBr)
    (dgLevel N)
  rw [show r / 2 / 2 = r / 4 by ring] at hBd'
  filter_upwards [hBd'] with y hy
  calc u y ≤ dgLevel N + Cb * (t * δ + t * δ) := hy.trans (by gcongr)
    _ = 1 - (1 / 2) ^ (N + 1) := by
        simp only [dgLevel, pow_succ, δ, ← ht]; field_simp; ring

/-- **De Giorgi's second lemma with a source term**: the measure-to-pointwise estimate holds on the
balls `B(z, r)` where the source term satisfies `K r^β ≤ h₀`. -/
theorem measureToPointwise_dgClassSource {γ μ₀ τ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ θ h₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < h₀ ∧ ∀ β : ℝ, 0 ≤ β →
      MeasureToPointwiseBall E.toBallFamily
        (smallSourceClass (fun K ↦ dgClassSource E γ K β τ) β h₀) μ₀ θ := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, h⟩ := measureToPointwise_dgPlusClassSource E hγ hμ₀ hτ hτ1 hτν
  exact ⟨θ, h₀, hθ, hθ1, hh₀, fun β hβ z r hr u ⟨K, hK, hKr, hu⟩ ↦
    h β hβ z r hr u ⟨K, hK, hKr, dgClassSource_subset_dgPlusClassSource hu⟩⟩

/-- **De Giorgi's second lemma**: De Giorgi classes satisfy the measure-to-pointwise estimate. -/
theorem measureToPointwise_dgClass {γ μ₀ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ MeasureToPointwiseBall E.toBallFamily (dgClass E γ) μ₀ θ := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, h⟩ := measureToPointwise_dgClassSource E hγ hμ₀ le_rfl zero_le_one
    (div_pos (by linarith [E.one_lt_p]) (by linarith [E.one_le_nu]))
  exact ⟨θ, hθ, hθ1, fun z r hr u hu ↦ h 0 le_rfl z r hr u
    ⟨0, le_rfl, by simpa using hh₀.le, dgClassSource_zero.ge hu⟩⟩

/-! ### Hölder continuity -/

/-- De Giorgi classes with a source term form a ball class with a source term. -/
theorem isBallClassSource_dgClassSource (γ β τ : ℝ) :
    IsBallClassSource E.toBallFamily (fun K ↦ dgClassSource E γ K β τ) where
  restrict _ _ _ _ _ hr' hsub _ := dgClassSource_restrict hr' hsub
  affine _ _ _ hK _ hu _ b ha := dgClassSource_affine hK hu ha b
  neg _ _ _ _ := dgClassSource_neg

/-- **Hölder continuity for De Giorgi classes with a source term**: for `u` in the class on
`B(x, R)` with `|u| ≤ M` there, `u` is within `C (r/R)^α (M + K R^β)` of a constant on every
`B(z, r)`, `z ∈ B(x, R/2)`, `r ≤ R/2`. -/
theorem exists_holder_dgClassSource {γ β τ : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ K, 0 ≤ K → ∀ x R, 0 < R → ∀ u ∈ dgClassSource E γ K β τ x R,
      ∀ M : ℝ, (∀ᵐ y ∂μ.restrict (E.ball x R), |u y| ≤ M) →
      ∀ z ∈ E.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (E.ball z r), |u y - c| ≤ C * (r / R) ^ α * (M + K * R ^ β) := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, hMP⟩ :=
    measureToPointwise_dgClassSource E hγ (μ₀ := 1 / 2) one_half_pos hτ hτ1 hτν
  exact exists_holder_region_source E.toBallFamily (isBallClassSource_dgClassSource E γ β τ)
    (I := fun z r ↦ E.ball z (r / 2)) le_rfl hθ hθ1 hβ hh₀ (hMP β hβ.le)

/-- **Hölder continuity for De Giorgi classes**: for `u ∈ DG(B(x, R), γ)` with `|u| ≤ M` in
`B(x, R)`, `u` is within `C (r/R)^α M` of a constant on every `B(z, r)`, `z ∈ B(x, R/2)`,
`r ≤ R/2`. -/
theorem exists_holder_dgClass {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ x R, 0 < R → ∀ u ∈ dgClass E γ x R, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (E.ball x R), |u y| ≤ M) →
      ∀ z ∈ E.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (E.ball z r), |u y - c| ≤ C * (r / R) ^ α * M := by
  obtain ⟨θ, hθ, hθ1, hMP⟩ := measureToPointwise_dgClass E hγ (μ₀ := 1 / 2) one_half_pos
  exact exists_holder_ballFamily E.toBallFamily (isBallClass_dgClass E γ) le_rfl hθ hθ1 hMP

end EllipticRegularity

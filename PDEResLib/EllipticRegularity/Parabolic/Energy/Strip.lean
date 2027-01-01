import PDEResLib.EllipticRegularity.Parabolic.Energy.Slices

/-!
# The level-strip argument on a time–space rectangle

DiBenedetto (*Degenerate Parabolic Equations*, Ch. II, the parabolic "shrinking" lemma); LSU (Ch. II
§7). On `W = (a, b] × B`, let `kⱼ = 1 − θ₀ 2⁻ʲ`. Assume:

* on a.e. slice, `u ≤ 1 − θ₀` on a fraction `β` of `B`;
* the isoperimetric inequality `(h−k) |{u ≥ h}| |{u ≤ k}|^{1−1/ν} ≤ c |B|^{1−1/ν} ∫_{k<u<h} g` holds
  on a.e. slice;
* the energy bounds `∫∫_{W ∩ {u > kⱼ}} g² ≤ (θ₀ 2⁻ʲ)² K` hold for `j < N`.

The isoperimetric inequality at the levels `kⱼ < kⱼ₊₁`, integrated in time, is combined with
Cauchy–Schwarz. Summing the squares over the disjoint strips `{kⱼ < u < kⱼ₊₁}` gives
`N (β^{1−1/ν} |W ∩ {u > k_N}|)² ≤ 4 c² K |W|`
(`measure_inter_lt_strip_le`).

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapter II.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Section II.7.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} [SFinite μY]

/-- **Cauchy–Schwarz**: `(∫_S g)² ≤ ∫_S g² · |S|` for `g ≥ 0`. -/
theorem setLIntegral_ofReal_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) (S : Set α) :
    (∫⁻ y in S, ENNReal.ofReal (g y) ∂μ) ^ 2 ≤ (∫⁻ y in S, ENNReal.ofReal (g y ^ 2) ∂μ) * μ S := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) Real.HolderConjugate.two_two
    (f := fun y ↦ ENNReal.ofReal (g y)) (g := fun _ ↦ 1) (by fun_prop) aemeasurable_const
  have e : ∀ y, ENNReal.ofReal (g y) ^ (2 : ℝ) = ENNReal.ofReal (g y ^ 2) := fun y ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (hg0 y) zero_le_two, Real.rpow_two]
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul, e] at h
  calc _ ≤ ((∫⁻ y in S, ENNReal.ofReal (g y ^ 2) ∂μ) ^ (1 / 2 : ℝ) * μ S ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast (μ S ^ _),
        ← ENNReal.rpow_mul]
      norm_num

/-- One strip: `θ₀2^{-(j+1)} β^{1−1/ν} |W ∩ {u ≥ k_{j+1}}| ≤ c ∫∫_{W ∩ {kⱼ < u < k_{j+1}}} g`
(the slice isoperimetric inequality, integrated in time). -/
theorem strip_step {u g : ℝ × Y → ℝ} (hu : Measurable u) (hg : Measurable g) {a b : ℝ} {B : Set Y}
    (hB0 : μY B ≠ 0) (hBt : μY B ≠ ⊤) {ν c β : ℝ} (hν : 1 ≤ ν) {k h k₀ : ℝ} (hk : k < h)
    (hk₀ : k₀ ≤ k) (hβ : 0 < β)
    (hinfo : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      ENNReal.ofReal β * μY B ≤ μY (B ∩ {x | u (s, x) ≤ k₀}))
    (hiso : ∀ᵐ s ∂(volume.restrict (Ioc a b)), ∀ k h : ℝ, k < h →
      μY {x | x ∈ B ∧ u (s, x) ≤ k} ≠ 0 →
      ENNReal.ofReal (h - k) * μY {x | x ∈ B ∧ h ≤ u (s, x)} *
          μY {x | x ∈ B ∧ u (s, x) ≤ k} ^ (1 - 1 / ν) ≤
        ENNReal.ofReal c * μY B ^ (1 - 1 / ν) *
          ∫⁻ x in B ∩ {x | k < u (s, x) ∧ u (s, x) < h}, ENNReal.ofReal (g (s, x)) ∂μY) :
    ENNReal.ofReal (h - k) * ENNReal.ofReal β ^ (1 - 1 / ν) *
        (volume.prod μY) (Ioc a b ×ˢ B ∩ {y | h ≤ u y}) ≤
      ENNReal.ofReal c *
        ∫⁻ y in Ioc a b ×ˢ B ∩ {y | k < u y ∧ u y < h}, ENNReal.ofReal (g y) ∂(volume.prod μY) := by
  have he : 0 ≤ 1 - 1 / ν := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hν
  have hm1 : MeasurableSet {y : ℝ × Y | h ≤ u y} := measurableSet_le measurable_const hu
  have hm2 : MeasurableSet {y : ℝ × Y | k < u y ∧ u y < h} :=
    (measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const)
  rw [measure_Ioc_prod_inter hm1, setLIntegral_Ioc_prod_inter (by fun_prop) hm2,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hinfo, hiso] with s hs1 hs2
  set L := μY {x | x ∈ B ∧ u (s, x) ≤ k}
  have hL : ENNReal.ofReal β * μY B ≤ L :=
    hs1.trans (measure_mono fun x hx ↦ ⟨hx.1, hx.2.out.trans hk₀⟩)
  have hL0 : L ≠ 0 := (lt_of_lt_of_le (ENNReal.mul_pos (by simpa using hβ) hB0) hL).ne'
  have hiso := hs2 k h hk hL0
  have hBe0 : μY B ^ (1 - 1 / ν) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hB0) hBt).ne'
  have hBet : μY B ^ (1 - 1 / ν) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he hBt
  have hLe : ENNReal.ofReal β ^ (1 - 1 / ν) * μY B ^ (1 - 1 / ν) ≤ L ^ (1 - 1 / ν) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ he]; gcongr
  rw [← ENNReal.mul_le_mul_iff_left hBe0 hBet]
  calc ENNReal.ofReal (h - k) * ENNReal.ofReal β ^ (1 - 1 / ν) *
        μY (B ∩ {x | h ≤ u (s, x)}) * μY B ^ (1 - 1 / ν)
      = ENNReal.ofReal (h - k) * μY {x | x ∈ B ∧ h ≤ u (s, x)} *
          (ENNReal.ofReal β ^ (1 - 1 / ν) * μY B ^ (1 - 1 / ν)) := by
        rw [show B ∩ {x | h ≤ u (s, x)} = {x | x ∈ B ∧ h ≤ u (s, x)} from rfl]; ring
    _ ≤ ENNReal.ofReal (h - k) * μY {x | x ∈ B ∧ h ≤ u (s, x)} * L ^ (1 - 1 / ν) := by gcongr
    _ ≤ _ := hiso
    _ = _ := by ring

/-- **The level-strip argument**: `N (β^{1−1/ν} |W ∩ {u > k_N}|)² ≤ 4 c² K |W|`. -/
theorem measure_inter_lt_strip_le {u g : ℝ × Y → ℝ} (hu : Measurable u) (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) {a b : ℝ} {B : Set Y} (hB : MeasurableSet B) (hB0 : μY B ≠ 0)
    (hBt : μY B ≠ ⊤) {ν c β θ₀ : ℝ}
    (hν : 1 ≤ ν) (hβ : 0 < β) (hθ₀ : 0 < θ₀) {K : ℝ≥0∞} (N : ℕ)
    (hinfo : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      ENNReal.ofReal β * μY B ≤ μY (B ∩ {x | u (s, x) ≤ 1 - θ₀}))
    (hiso : ∀ᵐ s ∂(volume.restrict (Ioc a b)), ∀ k h : ℝ, k < h →
      μY {x | x ∈ B ∧ u (s, x) ≤ k} ≠ 0 →
      ENNReal.ofReal (h - k) * μY {x | x ∈ B ∧ h ≤ u (s, x)} *
          μY {x | x ∈ B ∧ u (s, x) ≤ k} ^ (1 - 1 / ν) ≤
        ENNReal.ofReal c * μY B ^ (1 - 1 / ν) *
          ∫⁻ x in B ∩ {x | k < u (s, x) ∧ u (s, x) < h}, ENNReal.ofReal (g (s, x)) ∂μY)
    (hen : ∀ j < N, ∫⁻ y in Ioc a b ×ˢ B ∩ {y | 1 - θ₀ / 2 ^ j < u y}, ENNReal.ofReal (g y ^ 2)
      ∂(volume.prod μY) ≤ ENNReal.ofReal ((θ₀ / 2 ^ j) ^ 2) * K) :
    (N : ℝ≥0∞) * (ENNReal.ofReal β ^ (1 - 1 / ν) *
        (volume.prod μY) (Ioc a b ×ˢ B ∩ {y | 1 - θ₀ / 2 ^ N < u y})) ^ 2 ≤
      4 * ENNReal.ofReal c ^ 2 * K * (volume.prod μY) (Ioc a b ×ˢ B) := by
  set kk : ℕ → ℝ := fun j ↦ 1 - θ₀ / 2 ^ j with hkk
  have hkmono : Monotone kk := fun i j hij ↦ by
    simp only [hkk]
    have : θ₀ / 2 ^ j ≤ θ₀ / 2 ^ i := div_le_div_of_nonneg_left hθ₀.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hij)
    linarith
  have hksucc : ∀ j, kk (j + 1) - kk j = θ₀ / 2 ^ (j + 1) := fun j ↦ by
    simp only [hkk, pow_succ]; field_simp; ring
  set W := Ioc a b ×ˢ B
  set D : ℕ → Set (ℝ × Y) := fun j ↦ W ∩ {y | kk j < u y ∧ u y < kk (j + 1)}
  set X := ENNReal.ofReal β ^ (1 - 1 / ν) * (volume.prod μY) (W ∩ {y | kk N < u y})
  have hstep : ∀ j < N, X ^ 2 ≤ 4 * ENNReal.ofReal c ^ 2 * K * (volume.prod μY) (D j) := by
    intro j hj
    have h1 := strip_step hu hg hB0 hBt hν (k := kk j) (h := kk (j + 1)) (k₀ := 1 - θ₀)
      (by rw [← sub_pos, hksucc]; positivity) (by
        have := hkmono (Nat.zero_le j); simpa [hkk] using this) hβ hinfo hiso
    rw [hksucc] at h1
    have hCS := setLIntegral_ofReal_sq_le (μ := volume.prod μY) hg hg0 (D j)
    have hD : ∫⁻ y in D j, ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤
        ENNReal.ofReal ((θ₀ / 2 ^ j) ^ 2) * K :=
      (lintegral_mono_set (show D j ⊆ W ∩ {y | kk j < u y} from
        inter_subset_inter_right W (fun _ hy ↦ hy.1))).trans (hen j hj)
    have hXle : X ≤ ENNReal.ofReal β ^ (1 - 1 / ν) *
        (volume.prod μY) (W ∩ {y | kk (j + 1) ≤ u y}) :=
      mul_le_mul_right (measure_mono (inter_subset_inter_right _ fun y hy ↦
        (hkmono (by omega : j + 1 ≤ N)).trans hy.out.le)) _
    have hq : ENNReal.ofReal (θ₀ / 2 ^ (j + 1)) ^ 2 * 4 = ENNReal.ofReal ((θ₀ / 2 ^ j) ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [pow_succ]; field_simp; ring
    have ht0 : ENNReal.ofReal ((θ₀ / 2 ^ j) ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    rw [← hq] at hD ht0
    rw [← ENNReal.mul_le_mul_iff_right ht0 (by rw [hq]; exact ENNReal.ofReal_ne_top)]
    set t := ENNReal.ofReal (θ₀ / 2 ^ (j + 1))
    set I := ∫⁻ y in D j, ENNReal.ofReal (g y) ∂(volume.prod μY)
    set Yj := ENNReal.ofReal β ^ (1 - 1 / ν) * (volume.prod μY) (W ∩ {y | kk (j + 1) ≤ u y})
    have h1' : t * Yj ≤ ENNReal.ofReal c * I := by rw [← mul_assoc]; exact h1
    calc t ^ 2 * 4 * X ^ 2 = 4 * (t * X) ^ 2 := by ring
      _ ≤ 4 * (t * Yj) ^ 2 := by gcongr
      _ ≤ 4 * (ENNReal.ofReal c * I) ^ 2 := by gcongr
      _ ≤ 4 * (ENNReal.ofReal c ^ 2 * ((t ^ 2 * 4 * K) * (volume.prod μY) (D j))) := by
          rw [mul_pow]; gcongr; exact hCS.trans (by gcongr)
      _ = _ := by ring
  have hdisj : PairwiseDisjoint (↑(Finset.range N)) D := by
    intro i _ j _ hij
    refine disjoint_left.2 fun y hi hj ↦ ?_
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hi.2.2, hj.2.1, hkmono (show i + 1 ≤ j by omega)]
    · linarith [hj.2.2, hi.2.1, hkmono (show j + 1 ≤ i by omega)]
  have hDm : ∀ j ∈ Finset.range N, MeasurableSet (D j) := fun j _ ↦
    (measurableSet_Ioc.prod hB).inter
      ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const))
  calc (N : ℝ≥0∞) * X ^ 2 = ∑ _j ∈ Finset.range N, X ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range N, 4 * ENNReal.ofReal c ^ 2 * K * (volume.prod μY) (D j) :=
        Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.1 hj)
    _ = 4 * ENNReal.ofReal c ^ 2 * K * (volume.prod μY) (⋃ j ∈ Finset.range N, D j) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj hDm]
    _ ≤ _ := by gcongr; exact iUnion₂_subset fun j _ ↦ inter_subset_left

end EllipticRegularity

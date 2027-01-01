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
  have h := lintegral_le_rpow_mul_measure (μ := μ.restrict S) one_lt_two hg.aemeasurable hg0
  refine (pow_le_pow_left h 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast, Measure.restrict_apply_univ]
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
  have he : 0 ≤ 1 - 1 / ν := sub_nonneg.2 (div_le_one_of_le₀ hν (by linarith))
  have hm1 : MeasurableSet {y : ℝ × Y | h ≤ u y} := measurableSet_le measurable_const hu
  have hm2 : MeasurableSet {y : ℝ × Y | k < u y ∧ u y < h} :=
    (measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const)
  rw [measure_Ioc_prod_inter hm1, setLIntegral_Ioc_prod_inter (by fun_prop) hm2,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hinfo, hiso] with s hs1 hs2
  have hL : ENNReal.ofReal β * μY B ≤ μY {x | x ∈ B ∧ u (s, x) ≤ k} :=
    hs1.trans (measure_mono fun x hx ↦ ⟨hx.1, hx.2.out.trans hk₀⟩)
  have hL0 := (ENNReal.mul_pos (by simpa using hβ) hB0).trans_le hL
  rw [mul_right_comm]
  exact mul_rpow_le_of_mul_rpow_le he hB0 hBt hL (hs2 k h hk hL0.ne')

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
  have hkmono : Monotone kk := fun i j hij ↦ by simp only [hkk]; gcongr; norm_num
  have hksucc : ∀ j, kk (j + 1) - kk j = θ₀ / 2 ^ (j + 1) := fun j ↦ by
    simp only [hkk, pow_succ]; field_simp; ring
  set W := Ioc a b ×ˢ B
  set D : ℕ → Set (ℝ × Y) := fun j ↦ W ∩ {y | kk j < u y ∧ u y < kk (j + 1)}
  set X := ENNReal.ofReal β ^ (1 - 1 / ν) * (volume.prod μY) (W ∩ {y | kk N < u y})
  have hstep : ∀ j < N, X ^ 2 ≤ 4 * ENNReal.ofReal c ^ 2 * K * (volume.prod μY) (D j) := by
    intro j hj
    have h1 := strip_step hu hg hB0 hBt hν (k := kk j) (h := kk (j + 1)) (k₀ := 1 - θ₀)
      (by rw [← sub_pos, hksucc]; positivity) (by simpa [hkk] using hkmono (Nat.zero_le j))
      hβ hinfo hiso
    rw [hksucc] at h1
    set t := ENNReal.ofReal (θ₀ / 2 ^ (j + 1)) with ht
    have hq : ENNReal.ofReal ((θ₀ / 2 ^ j) ^ 2) = t ^ 2 * 4 := by
      rw [ht, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [pow_succ]; field_simp; ring
    have hD : ∫⁻ y in D j, ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤ t ^ 2 * 4 * K :=
      hq ▸ (hen j hj).trans' (lintegral_mono_set (inter_subset_inter_right W fun _ hy ↦ hy.1))
    have hX : t * X ≤ ENNReal.ofReal c * ∫⁻ y in D j, ENNReal.ofReal (g y) ∂(volume.prod μY) := by
      refine h1.trans' ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono (inter_subset_inter_right _
        fun y hy ↦ (hkmono (by omega : j + 1 ≤ N)).trans hy.out.le)))
    have ht0 : t ^ 2 ≠ 0 := by simp only [ht, ne_eq, pow_eq_zero_iff two_ne_zero,
      ENNReal.ofReal_eq_zero, not_le]; positivity
    rw [← ENNReal.mul_le_mul_iff_right ht0 (by finiteness)]
    calc t ^ 2 * X ^ 2 = (t * X) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ENNReal.ofReal c ^ 2 * (t ^ 2 * 4 * K * (volume.prod μY) (D j)) := by
          refine (pow_le_pow_left hX 2).trans ?_
          rw [mul_pow]
          gcongr
          exact (setLIntegral_ofReal_sq_le hg hg0 (D j)).trans (by gcongr)
      _ = _ := by ring
  calc (N : ℝ≥0∞) * X ^ 2 = ∑ _j ∈ Finset.range N, X ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.1 hj)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_measure_level_strip_le (aemeasurable_restrict_of_measurable_subtype
          (measurableSet_Ioc.prod hB) (hu.comp measurable_subtypeVal)) hkmono N

end EllipticRegularity

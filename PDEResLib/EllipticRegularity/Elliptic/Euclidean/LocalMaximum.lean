import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Elliptic.Energy.Boundedness
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Setting

/-!
# The local maximum principle with small exponents

A function in the one-sided De Giorgi class of a ball of `ℝᵈ` is bounded from above on the ball of
half the radius by an average of an arbitrarily small power of its positive part.

## Main results

* `exists_ae_le_rpow_of_mem_dgPlusClassSource`: the **local maximum principle**
  `u ≤ C ((⨍_{B_R} u₊^ε)^{1/ε} + K R^β)` on `B_{R/2}`, for `0 < ε < p`.
* `exists_ae_le_rpow_of_forall_le_half_add`: the same with a multiple of the supremum on the right.
* `exists_ae_le_rpow_of_forall_lintegral_le`: a bound by averages of `u₊^p` gives a bound by
  averages of `u₊^ε`, for `0 < ε < p`.
* `ae_restrict_of_forall_ball`: a property that holds almost everywhere near every point of a set
  holds almost everywhere on the set.

## Implementation notes

Let `m(s)` be the supremum of `u₊` on `B_s`. Local boundedness on balls of radius `t − s`, with
`u₊^p ≤ m(t)^{p − ε} u₊^ε`, and Young's inequality give `m(s) ≤ m(t)/2 + A (t − s)^{−d/ε} + B`, and
the first term is absorbed by `le_of_le_mul_add`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- A property that holds almost everywhere on a ball around every point of `S` holds almost
everywhere on `S`. -/
theorem ae_restrict_of_forall_ball {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [_hX : OpensMeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {P : X → Prop} (h : ∀ z ∈ S, ∃ δ > 0, ∀ᵐ y ∂μ.restrict (ball z δ), P y) :
    ∀ᵐ y ∂μ.restrict S, P y :=
  ae_restrict_of_forall_nhds hS fun z hz ↦
    let ⟨δ, hδ, hP⟩ := h z hz
    ⟨ball z δ, ball_mem_nhds z hδ, hP⟩

/-- Young's inequality in the form `C M^{1−l} X^l ≤ M/2 + b X`. -/
private theorem exists_mul_rpow_le {C l : ℝ} (hC : 0 < C) (hl : 0 < l) (hl1 : l < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ M X : ℝ, 0 ≤ M → 0 ≤ X →
      C * (M ^ (1 - l) * X ^ l) ≤ 1 / 2 * M + b * X := by
  have h2 : (0 : ℝ) < 2 ^ (1 - l) := by positivity
  refine ⟨(C * 2 ^ (1 - l)) ^ l⁻¹, by positivity, fun M X hM hX ↦ ?_⟩
  set b := (C * 2 ^ (1 - l)) ^ l⁻¹
  have hb : b ^ l = C * 2 ^ (1 - l) := Real.rpow_inv_rpow (by positivity) hl.ne'
  have hX' : 0 ≤ b * X := by positivity
  calc C * (M ^ (1 - l) * X ^ l) = (M / 2) ^ (1 - l) * (b * X) ^ l := by
        rw [Real.div_rpow hM zero_le_two, Real.mul_rpow (by positivity) hX, hb]
        field_simp
    _ ≤ (1 - l) * (M / 2) + l * (b * X) := Real.geom_mean_le_arith_mean2_weighted
        (by linarith) hl.le (by positivity) hX' (by ring)
    _ ≤ _ := by
        linarith [mul_nonneg hl.le hM, mul_nonneg (sub_nonneg.2 hl1.le) hX']

/-- Young's inequality with the scaling of balls: for `0 < ε < p`,
`C (m^{p−ε} I Rⁿ / δⁿ)^{1/p} ≤ m/2 + b R^{n/ε} I^{1/ε} δ^{−n/ε}`. -/
private theorem exists_mul_div_rpow_le {C p ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hεp : ε < p) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (m I R δ ω : ℝ), 0 ≤ m → 0 ≤ I → 0 < R → 0 < δ → 0 < ω →
      C * (m ^ (p - ε) * (I * (R ^ n * ω)) / (δ ^ n * ω)) ^ (1 / p) ≤
        1 / 2 * m + b * (R ^ ((n : ℝ) / ε) * I ^ (1 / ε)) * δ ^ (-((n : ℝ) / ε)) := by
  have hp0 : 0 < p := hε.trans hεp
  obtain ⟨b, hb, hyoung⟩ := exists_mul_rpow_le hC (div_pos hε hp0) ((div_lt_one hp0).2 hεp)
  refine ⟨b, hb, fun n m I R δ ω hm hI hR hδ hω ↦ ?_⟩
  set Y := R ^ ((n : ℝ) / ε) * I ^ (1 / ε) * δ ^ (-((n : ℝ) / ε)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYε : Y ^ ε = R ^ n * I / δ ^ n := by
    rw [hY, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le,
      ← Real.rpow_mul hI, ← Real.rpow_mul hδ.le, one_div_mul_cancel hε.ne',
      neg_mul, div_mul_cancel₀ _ hε.ne', Real.rpow_one, Real.rpow_neg hδ.le, ← div_eq_mul_inv]
    norm_cast
  have h : m ^ (p - ε) * (I * (R ^ n * ω)) / (δ ^ n * ω) = m ^ (p - ε) * Y ^ ε := by
    rw [hYε]
    field_simp
  rw [h, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm, ← Real.rpow_mul hY0,
    mul_assoc b, ← hY]
  convert hyoung m Y hm hY0 using 4 <;> field_simp

/-- `∫ u₊^ε < ∞` if `∫ u₊^p < ∞`, for `0 < ε < p` and a finite measure. -/
private theorem lintegral_max_zero_rpow_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : X → ℝ} {p ε : ℝ} (hε : 0 < ε) (hεp : ε < p)
    (h : ∫⁻ y, ENNReal.ofReal (max (u y) 0 ^ p) ∂μ ≠ ⊤) :
    ∫⁻ y, ENNReal.ofReal (max (u y) 0 ^ ε) ∂μ ≠ ⊤ := by
  have h1 : ∫⁻ y, (1 + ENNReal.ofReal (max (u y) 0 ^ p)) ∂μ ≠ ⊤ := by
    rw [lintegral_add_left measurable_const, lintegral_one]
    exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, h⟩
  refine ne_top_of_le_ne_top h1 (lintegral_mono fun y ↦ ?_)
  have h0 := le_max_right (u y) 0
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total (max (u y) 0) 1 with h1 | h1
  · linarith [Real.rpow_le_one h0 h1 hε.le, Real.rpow_nonneg h0 p]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 hεp.le]

/-- `∫ u₊^p ≤ M^{p−ε} ∫ u₊^ε` if `u ≤ M` almost everywhere, for `0 < ε < p`. -/
private theorem lintegral_max_zero_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {p ε M : ℝ} (hε : 0 < ε) (hεp : ε < p) (hM : 0 ≤ M) (h : ∀ᵐ y ∂μ, u y ≤ M) :
    ∫⁻ y, ENNReal.ofReal (max (u y) 0 ^ p) ∂μ ≤
      ENNReal.ofReal (M ^ (p - ε)) * ∫⁻ y, ENNReal.ofReal (max (u y) 0 ^ ε) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun y hy ↦ ?_)
  have h1 := le_max_right (u y) 0
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc max (u y) 0 ^ p = max (u y) 0 ^ (p - ε) * max (u y) 0 ^ ε := by
        rw [← Real.rpow_add_of_nonneg h1 (by linarith) hε.le, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h1 (max_le hy hM) (by linarith)) (by positivity)

variable {d : ℕ+}

/-- Local boundedness on the balls of radius `t − s` centered in `B_s`: a bound `a` of the integral
of `u₊^p` over `B_t` gives a bound of `u` on `B_s`. -/
private theorem exists_ae_le_of_lintegral_le {p γ τ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτd : τ < p / d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      ∀ u ∈ dgPlusClassSource (euclideanEnergy d p hp) γ K β τ x R, ∀ s t a : ℝ, s < t → t ≤ R →
      0 < R → 0 ≤ a → ∫⁻ y in ball x t, ENNReal.ofReal (max (u y) 0 ^ p) ≤ ENNReal.ofReal a →
      ∀ᵐ y ∂volume.restrict (ball x s), u y ≤ C * ((a / ((t - s) ^ (d : ℕ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ (1 / p) + K * R ^ β) := by
  obtain ⟨C, hC, h⟩ := ae_le_add_of_memDGPlusSource (euclideanEnergy d p hp) hγ hτ hτ1 hτd
  refine ⟨C, hC, fun K β hK hβ x R u hu s t a hst htR hR ha hI ↦ ?_⟩
  have hω := volume_real_ball_pos d
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hδ : 0 < t - s := sub_pos.2 hst
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦
    ⟨(t - s) / 2, by positivity, ?_⟩
  have hsub : ball z (t - s) ⊆ ball x t := ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hsubR : ball z (t - s) ⊆ ball x R := hsub.trans (ball_subset_ball htR)
  obtain ⟨g, hadm, hDG⟩ := dgPlusClassSource_restrict hδ hsubR hu
  have key := h K β hK hβ z (t - s) hδ u g hadm hDG 0
  refine Filter.Eventually.mono key fun y hy ↦ hy.trans ?_
  rw [zero_add]
  have hs0 : 0 < s := pos_of_mem_ball hz
  have havg : (⨍⁻ y' in ball z (t - s), ENNReal.ofReal (max (u y' - 0) 0 ^ p) ∂volume) ≤
      ENNReal.ofReal (a / ((t - s) ^ (d : ℕ) * ω)) := by
    simp only [sub_zero]
    rw [setLAverage_eq, volume_ball_eq z hδ, ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_div_right ((lintegral_mono_set hsub).trans hI) _
  have h1p : 0 ≤ 1 / p := by positivity
  have hq : 0 ≤ a / ((t - s) ^ (d : ℕ) * ω) := by positivity
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC.le
  · refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg h1p ENNReal.ofReal_ne_top)
      (ENNReal.rpow_le_rpow havg h1p)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hq h1p, ENNReal.toReal_ofReal (by positivity)]
  · gcongr
    linarith

/-- **Smaller exponents, with an absorbed term**: suppose that `u₊^p` is integrable on `B_R(x)`,
that `u` is bounded from above on `B_{3R/4}`, and that, for all `s < t ≤ 3R/4`, a bound `a` of the
integral of `u₊^p` over `B_t` and a bound `M` of `u` on `B_t` give the bound
`u ≤ M/2 + C₀ ((a / |B_{t−s}|)^{1/p} + K)` on `B_s`. Then `u ≤ C ((⨍_{B_R} u₊^ε)^{1/ε} + K)` almost
everywhere on `B_{R/2}(x)`, for `0 < ε < p`. -/
theorem exists_ae_le_rpow_of_forall_le_half_add (d : ℕ+) {p ε C₀ : ℝ} (hε : 0 < ε) (hεp : ε < p)
    (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫⁻ y in ball x R, ENNReal.ofReal (max (u y) 0 ^ p) ≠ ⊤ →
      (∃ M₀ : ℝ, ∀ᵐ y ∂volume.restrict (ball x (3 / 4 * R)), u y ≤ M₀) →
      (∀ s t a M : ℝ, s < t → t ≤ 3 / 4 * R → 0 ≤ a → 0 ≤ M →
        ∫⁻ y in ball x t, ENNReal.ofReal (max (u y) 0 ^ p) ≤ ENNReal.ofReal a →
        (∀ᵐ y ∂volume.restrict (ball x t), u y ≤ M) →
        ∀ᵐ y ∂volume.restrict (ball x s), u y ≤ 1 / 2 * M + C₀ * ((a / ((t - s) ^ (d : ℕ) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ (1 / p) + K)) →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)),
        u y ≤ C * (((⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
          (1 / ε)).toReal + K) := by
  have hp0 : 0 < p := by linarith
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hω := volume_real_ball_pos d
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  obtain ⟨b, hb, hyoung⟩ := exists_mul_div_rpow_le (mul_pos two_pos hC₀) hε hεp
  obtain ⟨C₁, hC₁, habs⟩ := le_of_le_mul_add (ϑ := 3 / 4) (γ := d / ε) (by norm_num) (by norm_num)
    (by positivity)
  refine ⟨C₁ * (b * 4 ^ ((d : ℝ) / ε) + C₀), by positivity, fun K hK x R hR u hJ ⟨M₁, hM₁⟩ hbd ↦ ?_⟩
  set I := ⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume with hI
  have hV0 : volume (ball x R) ≠ 0 := (measure_ball_pos _ _ hR).ne'
  have hVt : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x R)) := isFiniteMeasure_restrict.2 hVt
  have hIt : I ≠ ⊤ := by
    rw [hI, setLAverage_eq]
    exact ENNReal.div_ne_top (lintegral_max_zero_rpow_ne_top hε hεp hJ) hV0
  have hIε : ∫⁻ y in ball x R, ENNReal.ofReal (max (u y) 0 ^ ε) =
      ENNReal.ofReal (I.toReal * (R ^ (d : ℕ) * ω)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hIt, ← volume_ball_eq x hR,
      hI, setLAverage_eq, ENNReal.div_mul_cancel hV0 hVt]
  -- the supremum `m(s)` of `u₊` on `B_s`
  set m : ℝ → ℝ := fun s ↦
    (essSup (fun y ↦ ENNReal.ofReal (u y)) (volume.restrict (ball x s))).toReal with hm
  have hm_le {s M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ y ∂volume.restrict (ball x s), u y ≤ M) : m s ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM
      (essSup_le_of_ae_le _ (h.mono fun y hy ↦ ENNReal.ofReal_le_ofReal hy))
  have hae₀ {s : ℝ} (hs : s ≤ 3 / 4 * R) : ∀ᵐ y ∂volume.restrict (ball x s), u y ≤ max M₁ 0 :=
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) hM₁).mono fun y hy ↦
      hy.trans (le_max_left _ _)
  have hle_m {s : ℝ} (hs : s ≤ 3 / 4 * R) : ∀ᵐ y ∂volume.restrict (ball x s), u y ≤ m s := by
    have hfin : essSup (fun y ↦ ENNReal.ofReal (u y)) (volume.restrict (ball x s)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (essSup_le_of_ae_le _ ((hae₀ hs).mono fun y hy ↦ ENNReal.ofReal_le_ofReal hy))
    filter_upwards [ENNReal.ae_le_essSup fun y ↦ ENNReal.ofReal (u y)] with y hy
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hy
  -- the recursion
  have hrec (s t : ℝ) (hs : R / 2 ≤ s) (hst : s < t) (ht : t ≤ 3 / 4 * R) :
      m s ≤ 3 / 4 * m t +
        b * (R ^ ((d : ℝ) / ε) * I.toReal ^ (1 / ε)) * (t - s) ^ (-((d : ℝ) / ε)) +
        C₀ * K := by
    have hδ : 0 < t - s := sub_pos.2 hst
    have hmt : 0 ≤ m t := ENNReal.toReal_nonneg
    have hint : ∫⁻ y in ball x t, ENNReal.ofReal (max (u y) 0 ^ p) ≤
        ENNReal.ofReal (m t ^ (p - ε) * (I.toReal * (R ^ (d : ℕ) * ω))) := by
      refine (lintegral_max_zero_rpow_le hε hεp hmt (hle_m ht)).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ← hIε]
      exact mul_le_mul' le_rfl (lintegral_mono_set (ball_subset_ball (by linarith)))
    have h1 := hm_le (by positivity) (hbd s t _ (m t) hst ht (by positivity) hmt hint (hle_m ht))
    have h2 := hyoung d (m t) I.toReal R (t - s) ω hmt ENNReal.toReal_nonneg hR hδ hω
    have h3 : 0 ≤ b * (R ^ ((d : ℝ) / ε) * I.toReal ^ (1 / ε)) * (t - s) ^ (-((d : ℝ) / ε)) := by
      positivity
    linarith
  have hfinal := habs m (R / 2) (3 / 4 * R) (b * (R ^ ((d : ℝ) / ε) * I.toReal ^ (1 / ε)))
    (C₀ * K) (by linarith) (by positivity) (by positivity)
    (fun s _ ↦ ENNReal.toReal_nonneg)
    ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact hm_le (le_max_right _ _) (hae₀ hs.2)⟩ hrec
  refine (hle_m (by linarith)).mono fun y hy ↦ hy.trans (hfinal.trans ?_)
  have h4 : R ^ ((d : ℝ) / ε) * (3 / 4 * R - R / 2) ^ (-((d : ℝ) / ε)) = 4 ^ ((d : ℝ) / ε) := by
    rw [show 3 / 4 * R - R / 2 = R / 4 by ring, Real.rpow_neg (by positivity),
      Real.div_rpow hR.le (by norm_num)]
    field_simp
  rw [← ENNReal.toReal_rpow]
  set J := I.toReal ^ (1 / ε)
  calc _ = C₁ * (b * (R ^ ((d : ℝ) / ε) * (3 / 4 * R - R / 2) ^ (-((d : ℝ) / ε))) * J +
          C₀ * K) := by ring
    _ ≤ C₁ * ((b * 4 ^ ((d : ℝ) / ε) + C₀) * (J + K)) := by
        rw [h4]
        refine mul_le_mul_of_nonneg_left ?_ hC₁.le
        have h5 : 0 ≤ b * 4 ^ ((d : ℝ) / ε) * K := by positivity
        have h6 : 0 ≤ C₀ * J := by positivity
        linarith
    _ = _ := by ring

/-- **Smaller exponents**: suppose that `u₊^p` is integrable on `B_R(x)` and that, for all
`s < t ≤ R`, a bound `a` of the integral of `u₊^p` over `B_t` gives the bound
`u ≤ C₀ ((a / |B_{t−s}|)^{1/p} + K)` on `B_s`. Then `u ≤ C ((⨍_{B_R} u₊^ε)^{1/ε} + K)` almost
everywhere on `B_{R/2}(x)`, for `0 < ε < p`. -/
theorem exists_ae_le_rpow_of_forall_lintegral_le (d : ℕ+) {p ε C₀ : ℝ} (hε : 0 < ε) (hεp : ε < p)
    (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫⁻ y in ball x R, ENNReal.ofReal (max (u y) 0 ^ p) ≠ ⊤ →
      (∀ s t a : ℝ, s < t → t ≤ R → 0 ≤ a →
        ∫⁻ y in ball x t, ENNReal.ofReal (max (u y) 0 ^ p) ≤ ENNReal.ofReal a →
        ∀ᵐ y ∂volume.restrict (ball x s), u y ≤ C₀ * ((a / ((t - s) ^ (d : ℕ) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ (1 / p) + K)) →
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)),
        u y ≤ C * (((⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
          (1 / ε)).toReal + K) := by
  obtain ⟨C, hC, h⟩ := exists_ae_le_rpow_of_forall_le_half_add d hε hεp hC₀
  refine ⟨C, hC, fun K hK x R hR u hJ hbd ↦ h K hK x R hR u hJ ⟨_, hbd (3 / 4 * R) R _
    (by linarith) le_rfl ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hJ).ge⟩
    fun s t a M hst ht ha hM hI _ ↦ ?_⟩
  exact (hbd s t a hst (by linarith) ha hI).mono fun y hy ↦ by linarith

/-- **The local maximum principle with a small exponent**: for `u` in the one-sided De Giorgi class
of `B_R(x)` and `0 < ε < p`, `u ≤ C ((⨍_{B_R} u₊^ε)^{1/ε} + K R^β)` almost everywhere on
`B_{R/2}(x)`. -/
theorem exists_ae_le_rpow_of_mem_dgPlusClassSource {p γ τ ε : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτd : τ < p / d) (hε : 0 < ε) (hεp : ε < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u ∈ dgPlusClassSource (euclideanEnergy d p hp) γ K β τ x R,
      ∀ᵐ y ∂volume.restrict (ball x (R / 2)),
        u y ≤ C * (((⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
          (1 / ε)).toReal + K * R ^ β) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := exists_ae_le_of_lintegral_le (d := d) hp hγ hτ hτ1 hτd
  obtain ⟨C, hC, h⟩ := exists_ae_le_rpow_of_forall_lintegral_le d hε hεp hC₀
  refine ⟨C, hC, fun K β hK hβ x R hR u hu ↦ h (K * R ^ β) (by positivity) x R hR u ?_
    fun s t a hst htR ha hI ↦ hbd K β hK hβ x R u hu s t a hst htR hR ha hI⟩
  obtain ⟨g, hadm, -⟩ := id hu
  refine ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
    ((euclideanEnergy d p hp).lintegral_lt_top x R _ hadm)).ne
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hp0.le

end EllipticRegularity

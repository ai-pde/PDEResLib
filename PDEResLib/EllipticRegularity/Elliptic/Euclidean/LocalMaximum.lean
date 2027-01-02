import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum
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

Local boundedness on balls of radius `t − s` gives a bound on `B_s` by the integral of `u₊^p` over
`B_t`. The step to small exponents is `exists_ae_le_of_lintegral_rpow_le`.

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
  have hp0 : 0 < p := hε.trans hεp
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hω := volume_real_ball_pos d
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set c := ω⁻¹ ^ (1 / p)
  have hc : 0 < c := by positivity
  obtain ⟨C, hC, h⟩ := exists_ae_le_of_lintegral_rpow_le (n := d / p) (C₀ := C₀ * (c + 1))
    (by positivity) hε hεp (by positivity)
  refine ⟨C * (4 ^ ((d : ℝ) / ε) * ω ^ (1 / ε) + 1), by positivity,
    fun K hK x R hR u hJ hM hbd ↦ ?_⟩
  set I := ⨍⁻ y' in ball x R, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume with hI
  have hV0 : volume (ball x R) ≠ 0 := (measure_ball_pos _ _ hR).ne'
  have hVt : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x R)) := isFiniteMeasure_restrict.2 hVt
  have hIt : I ≠ ⊤ := by
    rw [hI, setLAverage_eq]
    exact ENNReal.div_ne_top (lintegral_max_zero_rpow_ne_top hε hεp hJ) hV0
  have hIR : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  refine (h volume (ball x) u K (R / 2) (3 / 4 * R) ((I.toReal * (R ^ (d : ℕ) * ω)) ^ (1 / ε))
    (fun _ _ ↦ ball_subset_ball) hK (by linarith) (by positivity) hM
    (fun s t a M _ hst ht ha hM0 hint hMt ↦ ?_) ?_).mono fun y hy ↦ hy.trans ?_
  · have hts : 0 < t - s := sub_pos.2 hst
    refine (hbd s t _ M hst ht (by positivity) hM0 hint hMt).mono fun y hy ↦ hy.trans ?_
    have e : (a ^ p / ((t - s) ^ (d : ℕ) * ω)) ^ (1 / p) = (t - s) ^ (-(d / p : ℝ)) * a * c := by
      rw [div_eq_mul_inv, mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha,
        mul_one_div_cancel hp0.ne', Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_neg hts.le,
        ← Real.rpow_mul hts.le, neg_mul, mul_one_div, mul_left_comm, ← mul_assoc]
    have h1 : 0 ≤ (t - s) ^ (-(d / p : ℝ)) * a + c * K := by positivity
    rw [e]
    nlinarith
  · refine (lintegral_mono_set (t := ball x R) (ball_subset_ball (by linarith))).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one,
      ENNReal.ofReal_mul hIR, ENNReal.ofReal_toReal hIt, ← volume_ball_eq x hR, hI, setLAverage_eq,
      ENNReal.div_mul_cancel hV0 hVt]
  · have e : (3 / 4 * R - R / 2) ^ (-(d / p * p / ε)) * (I.toReal * (R ^ (d : ℕ) * ω)) ^ (1 / ε) =
        4 ^ ((d : ℝ) / ε) * ω ^ (1 / ε) * I.toReal ^ (1 / ε) := by
      rw [div_mul_cancel₀ _ hp0.ne', show 3 / 4 * R - R / 2 = R / 4 by ring,
        Real.mul_rpow hIR (by positivity), Real.mul_rpow (by positivity) hω.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_one_div, Real.rpow_neg (by positivity),
        Real.div_rpow hR.le (by norm_num)]
      field_simp
    rw [← ENNReal.toReal_rpow, e, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h1 : 0 ≤ 4 ^ ((d : ℝ) / ε) * ω ^ (1 / ε) * K + I.toReal ^ (1 / ε) := by positivity
    linarith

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

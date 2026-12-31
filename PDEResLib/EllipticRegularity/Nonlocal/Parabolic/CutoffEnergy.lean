import PDEResLib.EllipticRegularity.Nonlocal.Equation.Caccioppoli
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.WeakSolutions
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# The energy of cutoffs, uniformly in time

For a Lipschitz cutoff `ζ` with compact support in the interior of `C`, the energy of `ζ v` on the
whole space is bounded by the local energy of `v` on `C`. For functions of parabolic energy this
gives integrability in space-time of the energy of `ζ (u − k)₊`, and continuity in time of these
functions in the energy norm, in the integrated sense.

## Main results

* `exists_gagliardoSq_cutoff_le`: `[ζ v]² ≤ B P(v)`, with `P(v)` the local energy.
* `HasParabolicEnergy.integrable_cutoff_energy`: integrability in space-time.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ} {I : Set ℝ} {Ω C : Set (EuclideanSpace ℝ (Fin d))}
  {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ζ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The term `∬_{C × C} v(x)² |ζ(x) − ζ(y)|² |x − y|^{−d−2s}`. -/
private theorem integrable_sq_mul_cutoff (hd : 0 < d) (hs1 : s < 1) (hζ : LipschitzWith L ζ)
    {r : ℝ} (hr : 0 < r) (hCr : C ⊆ ball 0 r) (hC : MeasurableSet C) {v : E → ℝ} (hv : Measurable v)
    (hv2 : MemLp v 2 (volume.restrict C)) :
    Integrable (fun z : E × E ↦ v z.1 ^ 2 *
        (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2))
        ((volume.restrict C).prod (volume.restrict C)) ∧
      ∫ z : E × E, v z.1 ^ 2 * (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2)
          ∂((volume.restrict C).prod (volume.restrict C)) ≤
        L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s)) * ∫ x in C, v x ^ 2 := by
  have hc := cutoffConst_nonneg (d := d) hs1
  set c := L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s)) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hζm := hζ.continuous.measurable
  have hm : Measurable fun z : E × E ↦ v z.1 ^ 2 *
      (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2) := by fun_prop
  have h0 : ∀ z : E × E, 0 ≤ v z.1 ^ 2 *
      (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2) := fun z ↦ by positivity
  have h : ∫⁻ z : E × E, ENNReal.ofReal (v z.1 ^ 2 *
      (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2))
        ∂((volume.restrict C).prod (volume.restrict C)) ≤
      ENNReal.ofReal (c * ∫ x in C, v x ^ 2) := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable, ENNReal.ofReal_mul hc0,
      ofReal_integral_eq_lintegral_ofReal hv2.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hC fun x hx ↦ ?_
    simp only [ENNReal.ofReal_mul (sq_nonneg (v x))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    exact mul_le_mul' ((lintegral_mono_set hCr).trans
      (lintegral_sq_sub_cutoff_le hd hs1 hζ hr (hCr hx))) le_rfl
  have hi : Integrable (fun z : E × E ↦ v z.1 ^ 2 *
      (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2))
        ((volume.restrict C).prod (volume.restrict C)) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (.of_forall h0)).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (integral_nonneg fun _ ↦ sq_nonneg _))).1 h

/-- The pointwise bound for the energy of a cutoff. -/
private theorem sq_cutoff_sub_le {a b p q κ M : ℝ} (hκ : 0 ≤ κ) (hM : |b| ≤ M) :
    (a * p - b * q) ^ 2 * κ ≤ 2 * M ^ 2 * ((p - q) ^ 2 * κ) + 2 * (p ^ 2 * (κ * (a - b) ^ 2)) := by
  have h1 : b ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [neg_abs_le b]) (by linarith [le_abs_self b])
  have h2 : (a * p - b * q) ^ 2 ≤ 2 * (M ^ 2 * (p - q) ^ 2) + 2 * (p ^ 2 * (a - b) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (p - q))
    nlinarith [sq_nonneg (b * (p - q) - p * (a - b))]
  nlinarith [mul_le_mul_of_nonneg_right h2 hκ]

/-- **The energy of a cutoff**: `[ζ v]² ≤ B P(v)`, where `P(v)` is the local energy of `v` on a
compact set whose interior contains the support of the Lipschitz function `ζ`. -/
theorem exists_gagliardoSq_cutoff_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hζ : LipschitzWith L ζ) (hζc : HasCompactSupport ζ) (hC : IsCompact C)
    (hζC : tsupport ζ ⊆ interior C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : E → ℝ, Measurable v → MemLp v 2 (volume.restrict C) →
      Integrable (fun z : E × E ↦ (v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
        ((volume.restrict C).prod (volume.restrict C)) →
      gagliardoSq s (fun x ↦ ζ x * v x) ≤ B * localEnergySq s C v := by
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  simp only [Real.norm_eq_abs] at hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨r, hr, hCr⟩ := hC.isBounded.subset_ball_lt 0 0
  obtain ⟨δ, hδ, hδC⟩ := hζc.exists_cthickening_subset_open isOpen_interior hζC
  obtain ⟨M₁, hM₁, hker⟩ := exists_kernel_le_weight (d := d) hs hζc hδ
  have hfar : ∀ x ∈ tsupport ζ, ∀ y ∉ C, δ ≤ ‖x - y‖ := fun x hx y hy ↦ by
    by_contra h
    exact hy (interior_subset (hδC (mem_cthickening_of_dist_le y x δ _ hx
      (by rw [dist_comm, dist_eq_norm]; linarith))))
  set W := ∫ y : E, (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) with hW
  have hWi : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
    simpa only [one_mul] using (integrableWeighted_const (d := d)
      (show 0 < 2 * s by positivity) 1).integrable
  have hW0 : 0 ≤ W := integral_nonneg fun _ ↦ by positivity
  have hc := cutoffConst_nonneg (d := d) hs1
  set c := L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s)) with hcdef
  have hc0 : 0 ≤ c := by positivity
  refine ⟨2 * M ^ 2 + 2 * c + 2 * (M ^ 2 * M₁ * W), by positivity, fun v hv hv2 hve ↦ ?_⟩
  obtain ⟨h1i, h1⟩ := integrable_sq_mul_cutoff hd hs1 hζ hr hCr hC.measurableSet hv hv2
  have hz0 {x : E} (hx : x ∉ C) : ζ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hζC h))
  set g₁ : E × E → ℝ := fun z ↦ 2 * M ^ 2 *
      ((v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
    2 * (v z.1 ^ 2 * (‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) * (ζ z.1 - ζ z.2) ^ 2)) with hg₁
  have hg₁i : Integrable g₁ ((volume.restrict C).prod (volume.restrict C)) :=
    (hve.const_mul _).add (h1i.const_mul _)
  have hg₁0 : ∀ z, 0 ≤ g₁ z := fun z ↦ by simp only [hg₁]; positivity
  have i₁ : Integrable ((C ×ˢ C).indicator g₁) (volume.prod volume) := by
    rwa [integrable_indicator_iff (hC.measurableSet.prod hC.measurableSet), IntegrableOn,
      ← Measure.prod_restrict]
  set g₂ : E × E → ℝ := fun z ↦ M ^ 2 * M₁ *
    (C.indicator (fun x ↦ v x ^ 2) z.1 * (1 + ‖z.2‖) ^ (-((d : ℝ) + 2 * s))) with hg₂
  have hv2' : Integrable (C.indicator fun x ↦ v x ^ 2) :=
    (integrable_indicator_iff hC.measurableSet).2 hv2.integrable_sq
  have i₂ : Integrable g₂ (volume.prod volume) := (hv2'.mul_prod hWi).const_mul _
  have hg₂0 : ∀ z, 0 ≤ g₂ z := fun z ↦
    mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      (by positivity))
  have i₂' : Integrable (fun z : E × E ↦ g₂ z.swap) (volume.prod volume) := i₂.swap
  have hpt : ∀ z : E × E, (ζ z.1 * v z.1 - ζ z.2 * v z.2) ^ 2 *
      ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ≤ (C ×ˢ C).indicator g₁ z + (g₂ z + g₂ z.swap) := by
    intro z
    have n₂ := hg₂0 z
    have n₂' := hg₂0 z.swap
    have n₁ : 0 ≤ (C ×ˢ C).indicator g₁ z := indicator_nonneg (fun z _ ↦ hg₁0 z) z
    by_cases hz : z.1 ∈ C ∧ z.2 ∈ C
    · rw [indicator_of_mem (mk_mem_prod hz.1 hz.2)]
      have := sq_cutoff_sub_le (a := ζ z.1) (p := v z.1) (q := v z.2)
        (show 0 ≤ ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) by positivity) (hM z.2)
      simp only [hg₁]
      linarith
    have hone : ∀ x y : E, x ∈ tsupport ζ → y ∉ C → (ζ x * v x) ^ 2 *
        ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ g₂ (x, y) := fun x y hx hy ↦ by
      have h2 := hker x hx y (hfar x hx y hy)
      have h3 : ζ x ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [neg_abs_le (ζ x), hM x]) (by linarith [le_abs_self (ζ x), hM x])
      simp only [hg₂, indicator_of_mem (interior_subset (hζC hx)), mul_pow]
      calc _ ≤ M ^ 2 * v x ^ 2 * (M₁ * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by gcongr
        _ = _ := by ring
    by_cases hz1 : z.1 ∈ tsupport ζ
    · have hz2 : z.2 ∉ C := fun h ↦ hz ⟨interior_subset (hζC hz1), h⟩
      have := hone z.1 z.2 hz1 hz2
      rw [hz0 hz2, zero_mul, sub_zero]
      linarith
    by_cases hz2 : z.2 ∈ tsupport ζ
    · have hz1' : z.1 ∉ C := fun h ↦ hz ⟨h, interior_subset (hζC hz2)⟩
      have := hone z.2 z.1 hz2 hz1'
      rw [hz0 hz1', zero_mul, zero_sub, neg_sq, norm_sub_rev]
      change _ ≤ g₂ z.swap at this
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hz1, image_eq_zero_of_notMem_tsupport hz2]
      simp only [zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith
  have e₁ : ∫ z, (C ×ˢ C).indicator g₁ z ∂(volume.prod volume) ≤
      2 * M ^ 2 * (∫ z : E × E, (v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
        ∂((volume.restrict C).prod (volume.restrict C))) + 2 * (c * ∫ x in C, v x ^ 2) := by
    rw [integral_indicator (hC.measurableSet.prod hC.measurableSet), ← Measure.prod_restrict,
      integral_add (hve.const_mul _) (h1i.const_mul _), integral_const_mul, integral_const_mul]
    gcongr
  have e₂ : ∫ z, g₂ z ∂(volume.prod volume) = M ^ 2 * M₁ * ((∫ x in C, v x ^ 2) * W) := by
    rw [integral_const_mul, integral_prod_mul (C.indicator fun x ↦ v x ^ 2)
      fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)), integral_indicator hC.measurableSet]
  have e₃ : ∫ z : E × E, g₂ z.swap ∂(volume.prod volume) = ∫ z, g₂ z ∂(volume.prod volume) :=
    integral_prod_swap _
  have i₂₂ : Integrable (fun z : E × E ↦ g₂ z + g₂ z.swap) (volume.prod volume) := i₂.add i₂'
  have key := integral_mono_of_nonneg (.of_forall fun z ↦ by positivity) (i₁.add i₂₂)
    (.of_forall hpt)
  rw [integral_add' i₁ i₂₂, integral_add i₂ i₂', e₃, e₂] at key
  refine key.trans ?_
  set X := ∫ z : E × E, (v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
    ∂((volume.restrict C).prod (volume.restrict C)) with hX
  set Y := ∫ x in C, v x ^ 2 with hY
  have hX0 : 0 ≤ X := integral_nonneg fun _ ↦ by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun _ ↦ sq_nonneg _
  have hloc : localEnergySq s C v = X + Y := rfl
  rw [hloc]
  have n1 : 0 ≤ 2 * M ^ 2 * Y := by positivity
  have n2 : 0 ≤ (2 * c + 2 * (M ^ 2 * M₁ * W)) * X := by positivity
  linarith

/-! ### Functions of parabolic energy -/

/-- **Truncations** of functions of parabolic energy are of parabolic energy. -/
theorem HasParabolicEnergy.max_sub (hs : 0 < s) (h : HasParabolicEnergy s I Ω u) (k : ℝ) :
    HasParabolicEnergy s I Ω fun t x ↦ max (u t x - k) 0 := by
  have hm : Measurable (Function.uncurry fun t x ↦ max (u t x - k) 0) :=
    (h.measurable.sub_const k).max measurable_const
  have hut (t : ℝ) : Measurable (u t) := h.measurable.comp measurable_prodMk_left
  have hL : ∀ C ⊆ Ω, IsCompact C → ∀ t ∈ I,
      MemLp (fun x ↦ max (u t x - k) 0) 2 (volume.restrict C) := fun C hC hC' t ht ↦ by
    have : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC'.measure_lt_top⟩
    refine ((h.memLp C hC hC' t ht).sub (memLp_const k)).mono
      (((hut t).sub_const k).max measurable_const).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hcontr : ∀ a b : ℝ, (max (a - k) 0 - max (b - k) 0) ^ 2 ≤ (a - b) ^ 2 := fun a b ↦ by
    rw [← sq_abs, ← sq_abs (a - b)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simpa using abs_max_sub_max_le_abs (a - k) (b - k) 0
  refine ⟨hm, hL, fun C hC hC' t ht ↦ ?_, fun C hC hC' a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · refine squeeze_zero' (.of_forall fun τ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (h.tendsto C hC hC' t ht)
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact integral_mono ((hL C hC hC' τ hτ).sub (hL C hC hC' t ht)).integrable_sq
      ((h.memLp C hC hC' τ hτ).sub (h.memLp C hC hC' t ht)).integrable_sq fun x ↦ hcontr _ _
  · refine (h.energy C hC hC' a b hab).mono' ?_ (.of_forall fun p ↦ ?_)
    · have h1 : Measurable fun p : ℝ × E × E ↦ max (u p.1 p.2.1 - k) 0 :=
        hm.comp (measurable_fst.prodMk measurable_snd.fst)
      have h2 : Measurable fun p : ℝ × E × E ↦ max (u p.1 p.2.2 - k) 0 :=
        hm.comp (measurable_fst.prodMk measurable_snd.snd)
      exact (((h1.sub h2).pow_const 2).mul (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hcontr _ _) (by positivity)
  · have hw : Integrable (fun y : E ↦ |k| * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) :=
      (integrableWeighted_const (d := d) (show 0 < 2 * s by positivity) |k|).integrable
    refine ((h.weighted a b hab).norm.add ((integrable_const (1 : ℝ)).mul_prod hw)).mono'
      (hm.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have h0 : (0 : ℝ) ≤ (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)) := by positivity
    rw [norm_mul, Real.norm_of_nonneg h0, Pi.add_apply, norm_mul, Real.norm_of_nonneg h0,
      one_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (by linarith [le_abs_self (u p.1 p.2), neg_abs_le k]) (by positivity)

/-- **Integrability in space-time of the energy of a cutoff**. -/
theorem HasParabolicEnergy.integrable_cutoff_energy (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (h : HasParabolicEnergy s I Ω u) (hζ : LipschitzWith L ζ) (hζc : HasCompactSupport ζ)
    (hΩ : IsOpen Ω) (hζΩ : tsupport ζ ⊆ Ω) {a b : ℝ} (hab : Icc a b ⊆ I) :
    Integrable (fun p : ℝ × E × E ↦ (ζ p.2.1 * u p.1 p.2.1 - ζ p.2.2 * u p.1 p.2.2) ^ 2 *
        ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s))) ((volume.restrict (Icc a b)).prod volume) ∧
      Integrable (fun p : ℝ × E ↦ (ζ p.2 * u p.1 p.2) ^ 2)
        ((volume.restrict (Icc a b)).prod volume) := by
  obtain ⟨C, hC, hζC, hCΩ⟩ := exists_compact_between hζc hΩ hζΩ
  obtain ⟨B, hB, hbd⟩ := exists_gagliardoSq_cutoff_le hd hs hs1 hζ hζc hC hζC
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  simp only [Real.norm_eq_abs] at hM
  have hζm := hζ.continuous.measurable
  have hut (t : ℝ) : Measurable (u t) := h.measurable.comp measurable_prodMk_left
  have hW : Measurable fun p : ℝ × E ↦ ζ p.2 * u p.1 p.2 :=
    (hζm.comp measurable_snd).mul h.measurable
  have hW1 : Measurable fun p : ℝ × E × E ↦ ζ p.2.1 * u p.1 p.2.1 :=
    hW.comp (measurable_fst.prodMk measurable_snd.fst)
  have hW2 : Measurable fun p : ℝ × E × E ↦ ζ p.2.2 * u p.1 p.2.2 :=
    hW.comp (measurable_fst.prodMk measurable_snd.snd)
  have hm : Measurable fun p : ℝ × E × E ↦ (ζ p.2.1 * u p.1 p.2.1 - ζ p.2.2 * u p.1 p.2.2) ^ 2 *
      ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s)) := ((hW1.sub hW2).pow_const 2).mul (by fun_prop)
  have hloc := h.integrableOn_localEnergySq hCΩ hC hab
  constructor
  · refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [h.ae_hasLocalEnergy hCΩ hC hab] with t ht
      exact (ht.isNonlocalTest_mul hs hs1 isOpen_interior hζ hζc hζC).integrable_sq_sub
    · refine (hloc.const_mul B).mono' (hm.norm.stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (E × E)))).aestronglyMeasurable ?_
      filter_upwards [(h.energy C hCΩ hC a b hab).prod_right_ae, ae_restrict_mem measurableSet_Icc]
        with t h1 ht
      have h2 := hbd (u t) (hut t) (h.memLp C hCΩ hC t (hab ht)) h1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun z ↦ ?_))) h2
      exact Real.norm_of_nonneg (by positivity)
  · refine (integrable_prod_iff (hW.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [h.ae_hasLocalEnergy hCΩ hC hab] with t ht
      exact (ht.isNonlocalTest_mul hs hs1 isOpen_interior hζ hζc hζC).memLp.integrable_sq
    · refine (hloc.const_mul (M ^ 2)).mono' ((hW.pow_const 2).norm.stronglyMeasurable
        |>.integral_prod_right' (ν := (volume : Measure E))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h1 : ∫ x, ‖(ζ x * u t x) ^ 2‖ = ∫ x in C, (ζ x * u t x) ^ 2 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hζC h))]; simp]
        exact integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h1]
      have h3 : ∫ x in C, (ζ x * u t x) ^ 2 ≤ M ^ 2 * ∫ x in C, u t x ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((h.memLp C hCΩ hC t (hab ht)).integrable_sq.const_mul _) (.of_forall fun x ↦ ?_)
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [neg_abs_le (ζ x), hM x])
          (by linarith [le_abs_self (ζ x), hM x])) (sq_nonneg _)
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
      exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ by positivity)

/-! ### Translations in time -/

/-- **Translations in time on an interval**: if `∫_a^b ∫ H² < ∞`, then
`∫_a^{b−r} ∫ |H(τ + r) − H(τ)|² → 0` as `r → 0+`. -/
theorem tendsto_setIntegral_time_translation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ν : Measure V}
    [ν.IsAddHaarMeasure] {H : ℝ → V → ℝ} {a b : ℝ} (hm : Measurable (Function.uncurry H))
    (hi : Integrable (fun p : ℝ × V ↦ H p.1 p.2 ^ 2) ((volume.restrict (Icc a b)).prod ν)) :
    (∀ r : ℝ, 0 ≤ r → IntegrableOn (fun τ ↦ ∫ v, (H (τ + r) v - H τ v) ^ 2 ∂ν) (Icc a (b - r))) ∧
      Tendsto (fun r ↦ ∫ τ in Icc a (b - r), ∫ v, (H (τ + r) v - H τ v) ^ 2 ∂ν)
        (𝓝[>] 0) (𝓝 0) := by
  set S : Set (ℝ × V) := Icc a b ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  set G : ℝ × V → ℝ := S.indicator (Function.uncurry H) with hG
  have hGm : Measurable G := hm.indicator hSm
  have hG2 : MemLp G 2 ((volume : Measure ℝ).prod ν) := by
    rw [memLp_indicator_iff_restrict hSm.nullMeasurableSet, hS, ← Measure.prod_restrict,
      Measure.restrict_univ]
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi
  have hD : ∀ r : ℝ, MemLp (fun p : ℝ × V ↦ G (p - (-r, 0)) - G p) 2
      ((volume : Measure ℝ).prod ν) := fun r ↦
    (hG2.comp_measurePreserving (measurePreserving_sub_right _ _)).sub hG2
  have heq : ∀ r : ℝ, 0 ≤ r → ∀ p ∈ Icc a (b - r) ×ˢ (univ : Set V),
      (H (p.1 + r) p.2 - H p.1 p.2) ^ 2 = (G (p - (-r, 0)) - G p) ^ 2 := fun r hr p hp ↦ by
    have h1 : p ∈ S := ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, trivial⟩
    have h2 : p - (-r, 0) ∈ S := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp only [Prod.fst_sub, sub_neg_eq_add] <;>
        linarith [hp.1.1, hp.1.2]
    rw [hG, indicator_of_mem h1, indicator_of_mem h2]
    simp [Function.uncurry]
  have hint : ∀ r : ℝ, 0 ≤ r → Integrable (fun p : ℝ × V ↦ (H (p.1 + r) p.2 - H p.1 p.2) ^ 2)
      ((volume.restrict (Icc a (b - r))).prod ν) := fun r hr ↦ by
    have h := (hD r).integrable_sq.integrableOn (s := Icc a (b - r) ×ˢ (univ : Set V))
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    refine h.congr ?_
    have := ae_restrict_mem (μ := (volume : Measure ℝ).prod ν)
      (measurableSet_Icc.prod MeasurableSet.univ : MeasurableSet (Icc a (b - r) ×ˢ (univ : Set V)))
    rw [← Measure.prod_restrict, Measure.restrict_univ] at this
    filter_upwards [this] with p hp
    exact (heq r hr p hp).symm
  refine ⟨fun r hr ↦ (hint r hr).integral_prod_left, ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ ∫ p, (G (p - (-r, 0)) - G p) ^ 2 ∂((volume : Measure ℝ).prod ν))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ ((-r, 0) : ℝ × V)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ ↦ ((-r, 0) : ℝ × V) := by fun_prop
      have h := this.tendsto 0
      rw [neg_zero, ← Prod.zero_eq_mk] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_eLpNorm_comp_sub_sub (μ := (volume : Measure ℝ).prod ν) one_le_two
      (by simp) hG2).comp h1
    have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).pow 2
    simp only [Function.comp_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h3
    refine h3.congr fun r ↦ ?_
    rw [← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (hD r)]
    simp only [Real.norm_eq_abs, sq_abs]
  refine squeeze_zero' (.of_forall fun r ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    sq_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 ≤ r := le_of_lt hr
  rw [← integral_prod _ (hint r hr)]
  have e : (volume.restrict (Icc a (b - r))).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Icc a (b - r) ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e, setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) (heq r hr)]
  exact setIntegral_le_integral (hD r).integrable_sq (.of_forall fun _ ↦ sq_nonneg _)

end EllipticRegularity

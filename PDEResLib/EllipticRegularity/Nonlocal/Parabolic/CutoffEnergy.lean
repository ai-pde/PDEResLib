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
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (.of_forall h0)).1
    (h.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The pointwise bound for the energy of a cutoff. -/
private theorem sq_cutoff_sub_le {a b p q κ M : ℝ} (hκ : 0 ≤ κ) (hM : |b| ≤ M) :
    (a * p - b * q) ^ 2 * κ ≤ 2 * M ^ 2 * ((p - q) ^ 2 * κ) + 2 * (p ^ 2 * (κ * (a - b) ^ 2)) := by
  have h1 : b ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hM).1 (abs_le.1 hM).2
  have h2 : (a * p - b * q) ^ 2 ≤ 2 * (M ^ 2 * (p - q) ^ 2) + 2 * (p ^ 2 * (a - b) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (p - q))
    nlinarith [sq_nonneg (b * (p - q) - p * (a - b))]
  nlinarith [mul_le_mul_of_nonneg_right h2 hκ]

/-- **Cutoffs of square integrable functions**: if `|ζ| ≤ M` and `ζ = 0` outside `C`, then
`ζ v ∈ L²` with `∫ (ζ v)² ≤ M² ∫_C v²`. -/
theorem memLp_cutoff_mul {v : E → ℝ} {M : ℝ} (hζ : Continuous ζ) (hM : ∀ x, |ζ x| ≤ M)
    (hC : MeasurableSet C) (h0 : ∀ x ∉ C, ζ x = 0) (hv : MemLp v 2 (volume.restrict C)) :
    MemLp (fun x ↦ ζ x * v x) 2 volume ∧
      ∫ x, (ζ x * v x) ^ 2 ≤ M ^ 2 * ∫ x in C, v x ^ 2 := by
  have h1 : MemLp (fun x ↦ ζ x * v x) 2 (volume.restrict C) :=
    hv.of_le_mul (c := M) (hζ.aestronglyMeasurable.mul hv.aestronglyMeasurable) <|
      .of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have h2 : C.indicator (fun x ↦ ζ x * v x) = fun x ↦ ζ x * v x :=
    indicator_eq_self.2 fun x hx ↦ not_not.1 fun h ↦ hx (by simp [h0 x h])
  refine ⟨h2 ▸ (memLp_indicator_iff_restrict hC.nullMeasurableSet).2 h1, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx],
    ← integral_const_mul]
  refine integral_mono h1.integrable_sq (hv.integrable_sq.const_mul _) fun x ↦ ?_
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hM x)).1 (abs_le.1 (hM x)).2)
    (sq_nonneg _)

/-- **Extension by zero**: for functions `φ` which vanish outside a compact subset `S` of the
interior of the compact set `C`, the energy on the whole space is at most the energy on `C × C` plus
`B ∫ φ²`. -/
private theorem exists_gagliardoSq_le_of_support (hs : 0 < s) {S : Set E} (hS : IsCompact S)
    (hC : IsCompact C) (hSC : S ⊆ interior C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : E → ℝ, (∀ x ∉ S, φ x = 0) → MemLp φ 2 volume →
      Integrable (fun z : E × E ↦ (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
        ((volume.restrict C).prod (volume.restrict C)) →
      gagliardoSq s φ ≤ (∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
        ∂((volume.restrict C).prod (volume.restrict C))) + B * ∫ x, φ x ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight_of_subset_interior (d := d) hs hS hSC
  refine ⟨2 * (M * ∫ y : E, (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))), by positivity,
    fun φ h0 hφ he ↦ ?_⟩
  set F : E × E → ℝ := fun z ↦ M * (φ z.1 ^ 2 * (1 + ‖z.2‖) ^ (-((d : ℝ) + 2 * s))) with hFdef
  have hF : Integrable F (volume.prod volume) :=
    (hφ.integrable_sq.mul_prod (integrable_weight (d := d) hs)).const_mul M
  have hF0 (z : E × E) : 0 ≤ F z := by positivity
  have hCC := hC.measurableSet.prod hC.measurableSet
  rw [Measure.prod_restrict] at he ⊢
  have far (x y : E) (hy : y ∉ C) :
      (φ x - φ y) ^ 2 * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ F (x, y) := by
    rw [h0 y fun h ↦ hy (interior_subset (hSC h)), sub_zero]
    by_cases hx : x ∈ S
    · exact (mul_le_mul_of_nonneg_left (hM _ hx _ hy) (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)
    · simp [hFdef, h0 x hx]
  have key := integral_mono_of_nonneg (f := fun z : E × E ↦ (φ z.1 - φ z.2) ^ 2 *
    ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) (.of_forall fun z ↦ by positivity)
    (((integrable_indicator_iff hCC).2 he).add (hF.add hF.swap)) (.of_forall fun z ↦ ?_)
  · have hsw : ∫ z, (F ∘ Prod.swap) z ∂(volume.prod volume) = ∫ z, F z ∂(volume.prod volume) :=
      integral_prod_swap F
    rw [integral_add' ((integrable_indicator_iff hCC).2 he) (hF.add hF.swap),
      integral_add' hF hF.swap, integral_indicator hCC, hsw,
      integral_const_mul, integral_prod_mul (fun x ↦ φ x ^ 2)
        fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))] at key
    exact key.trans_eq (by ring)
  · have n1 : 0 ≤ (C ×ˢ C).indicator (fun z : E × E ↦
        (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) z :=
      indicator_nonneg (fun _ _ ↦ by positivity) z
    simp only [Pi.add_apply, Function.comp_apply]
    by_cases hz2 : z.2 ∈ C
    · by_cases hz1 : z.1 ∈ C
      · rw [indicator_of_mem (mk_mem_prod hz1 hz2)]
        linarith [hF0 z, hF0 z.swap]
      · have := far z.2 z.1 hz1
        rw [norm_sub_rev, ← neg_sub (φ z.1), neg_sq] at this
        linarith [hF0 z, show F z.swap = F (z.2, z.1) from rfl]
    · linarith [far z.1 z.2 hz2, hF0 z.swap]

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
  obtain ⟨r, hr, hCr⟩ := hC.isBounded.subset_ball_lt 0 0
  obtain ⟨B₁, hB₁, hext⟩ := exists_gagliardoSq_le_of_support (d := d) hs hζc hC hζC
  have hc := cutoffConst_nonneg (d := d) hs1
  set c := L ^ 2 * (cutoffConst d s * r ^ (2 - 2 * s))
  refine ⟨2 * M ^ 2 + 2 * c + B₁ * M ^ 2, by positivity, fun v hv hv2 hve ↦ ?_⟩
  obtain ⟨h1i, h1⟩ := integrable_sq_mul_cutoff hd hs1 hζ hr hCr hC.measurableSet hv hv2
  obtain ⟨hφ, h2⟩ := memLp_cutoff_mul hζ.continuous hM hC.measurableSet
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hζC h))) hv2
  have hζm := hζ.continuous.measurable
  have hdom := (hve.const_mul (2 * M ^ 2)).add (h1i.const_mul 2)
  have hpt (z : E × E) := sq_cutoff_sub_le (a := ζ z.1) (p := v z.1) (q := v z.2)
    (show 0 ≤ ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) by positivity) (hM z.2)
  have hi := hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun z ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hpt z))
  have h3 := integral_mono hi hdom hpt
  rw [integral_add' (hve.const_mul _) (h1i.const_mul _), integral_const_mul,
    integral_const_mul] at h3
  have h4 := hext _ (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]) hφ hi
  have hX : 0 ≤ ∫ z : E × E, (v z.1 - v z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
    ∂((volume.restrict C).prod (volume.restrict C)) := integral_nonneg fun _ ↦ by positivity
  have hY : 0 ≤ ∫ x in C, v x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [localEnergySq]
  linarith [mul_le_mul_of_nonneg_left h2 hB₁, mul_nonneg (sq_nonneg M) hY,
    mul_nonneg (show 0 ≤ 2 * c + B₁ * M ^ 2 by positivity) hX]

/-! ### Functions of parabolic energy -/

/-- **Truncations** of functions of parabolic energy are of parabolic energy. -/
theorem HasParabolicEnergy.max_sub (hs : 0 < s) (h : HasParabolicEnergy s I Ω u) (k : ℝ) :
    HasParabolicEnergy s I Ω fun t x ↦ max (u t x - k) 0 := by
  have hu := h.measurable
  have hL : ∀ C ⊆ Ω, IsCompact C → ∀ t ∈ I,
      MemLp (fun x ↦ max (u t x - k) 0) 2 (volume.restrict C) := fun C hC hC' t ht ↦
    have : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC'.measure_lt_top⟩
    ((h.memLp C hC hC' t ht).sub (memLp_const k)).pos_part
  have hcontr (a b : ℝ) : (max (a - k) 0 - max (b - k) 0) ^ 2 ≤ (a - b) ^ 2 :=
    sq_le_sq.2 (by simpa using abs_max_sub_max_le_abs (a - k) (b - k) 0)
  refine ⟨by fun_prop, hL, fun C hC hC' t ht ↦ ?_, fun C hC hC' a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · refine squeeze_zero' (.of_forall fun τ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (h.tendsto C hC hC' t ht)
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact integral_mono ((hL C hC hC' τ hτ).sub (hL C hC hC' t ht)).integrable_sq
      ((h.memLp C hC hC' τ hτ).sub (h.memLp C hC hC' t ht)).integrable_sq fun x ↦ hcontr _ _
  · refine (h.energy C hC hC' a b hab).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hcontr _ _) (by positivity)
  · refine ((h.weighted a b hab).norm.add ((integrable_const |k|).mul_prod
      (integrable_weight (d := d) hs))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p ↦ ?_)
    have h0 : (0 : ℝ) ≤ (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)) := by positivity
    rw [Pi.add_apply, norm_mul, norm_mul, Real.norm_of_nonneg h0, ← add_mul,
      Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith [le_abs_self (u p.1 p.2), neg_abs_le k])
      (by positivity)) h0

/-- Nonnegative functions on a product are integrable if the integrals of almost all slices are at
most an integrable function. -/
theorem integrable_prod_of_forall_integral_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν] {F : X × Y → ℝ} {g : X → ℝ}
    (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, Integrable (fun y ↦ F (t, y)) ν ∧ ∫ y, F (t, y) ∂ν ≤ g t) :
    Integrable F (μ.prod ν) := by
  refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨h.mono fun t ht ↦ ht.1, ?_⟩
  simp only [Real.norm_of_nonneg (hF0 _)]
  refine hg.mono' hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (h.mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hF0 _)]
  exact ht.2

/-- **Integrability in space-time of the energy of a cutoff**. -/
theorem HasParabolicEnergy.integrable_cutoff_energy (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (h : HasParabolicEnergy s I Ω u) (hζ : LipschitzWith L ζ) (hζc : HasCompactSupport ζ)
    (hΩ : IsOpen Ω) (hζΩ : tsupport ζ ⊆ Ω) {a b : ℝ} (hab : Icc a b ⊆ I) :
    Integrable (fun p : ℝ × E × E ↦ (ζ p.2.1 * u p.1 p.2.1 - ζ p.2.2 * u p.1 p.2.2) ^ 2 *
        ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s))) ((volume.restrict (Icc a b)).prod volume) ∧
      Integrable (fun p : ℝ × E ↦ (ζ p.2 * u p.1 p.2) ^ 2)
        ((volume.restrict (Icc a b)).prod volume) := by
  obtain ⟨C, hC, hζC, hCΩ⟩ := exists_compact_between hζc hΩ hζΩ
  obtain ⟨B, -, hbd⟩ := exists_gagliardoSq_cutoff_le hd hs hs1 hζ hζc hC hζC
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  have hζm := hζ.continuous.measurable
  have hu := h.measurable
  constructor
  · refine integrable_prod_of_forall_integral_le (by fun_prop) (fun p ↦ by positivity)
      ((h.integrableOn_localEnergySq hCΩ hC hab).const_mul B) ?_
    filter_upwards [h.ae_hasLocalEnergy hCΩ hC hab, (h.energy C hCΩ hC a b hab).prod_right_ae,
      ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
    exact ⟨(h1.isNonlocalTest_mul hs hs1 isOpen_interior hζ hζc hζC).integrable_sq_sub,
      hbd (u t) (by fun_prop) (h.memLp C hCΩ hC t (hab ht)) h2⟩
  · refine integrable_prod_of_forall_integral_le (by fun_prop) (fun p ↦ sq_nonneg _)
      (((h.continuousOn_setIntegral_sq hCΩ hC).mono hab).integrableOn_Icc.const_mul (M ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h1 := memLp_cutoff_mul hζ.continuous hM hC.measurableSet
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hζC h)))
      (h.memLp C hCΩ hC t (hab ht))
    exact ⟨h1.1.integrable_sq, h1.2⟩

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
  have hS (c : ℝ) : MeasurableSet (Icc a c ×ˢ (univ : Set V)) := measurableSet_Icc.prod .univ
  rw [Measure.restrict_prod_eq_prod_univ] at hi
  set G : ℝ × V → ℝ := (Icc a b ×ˢ univ).indicator (Function.uncurry H) with hG
  have hG2 : MemLp G 2 ((volume : Measure ℝ).prod ν) :=
    (memLp_indicator_iff_restrict (hS b).nullMeasurableSet).2
      ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi)
  have hD (r : ℝ) : MemLp (fun p : ℝ × V ↦ G (p - (-r, 0)) - G p) 2
      ((volume : Measure ℝ).prod ν) :=
    (hG2.comp_measurePreserving (measurePreserving_sub_right _ _)).sub hG2
  have heq (r : ℝ) (hr : 0 ≤ r) : EqOn (fun p : ℝ × V ↦ (G (p - (-r, 0)) - G p) ^ 2)
      (fun p ↦ (H (p.1 + r) p.2 - H p.1 p.2) ^ 2) (Icc a (b - r) ×ˢ univ) := fun p hp ↦ by
    have h1 : a ≤ p.1 ∧ p.1 ≤ b - r := hp.1
    simp [hG, Function.uncurry, h1.1, show p.1 ≤ b by linarith,
      show a ≤ p.1 + r by linarith, show p.1 + r ≤ b by linarith]
  have hint (r : ℝ) (hr : 0 ≤ r) : Integrable (fun p : ℝ × V ↦ (H (p.1 + r) p.2 - H p.1 p.2) ^ 2)
      ((volume.restrict (Icc a (b - r))).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hD r).integrable_sq.integrableOn.congr_fun (heq r hr) (hS _)
  refine ⟨fun r hr ↦ (hint r hr).integral_prod_left, ?_⟩
  have h1 : Tendsto (fun r : ℝ ↦ ((-r, 0) : ℝ × V)) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ ((-r, 0) : ℝ × V)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendsto_eLpNorm_comp_sub_sub
    (μ := (volume : Measure ℝ).prod ν) one_le_two (by simp) hG2).comp h1)).pow 2
  simp only [Function.comp_def, ENNReal.toReal_zero, zero_pow two_ne_zero,
    ← L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two (hD _)] at hlim
  refine squeeze_zero' (.of_forall fun r ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    sq_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 ≤ r := le_of_lt hr
  rw [← integral_prod _ (hint r hr), Measure.restrict_prod_eq_prod_univ,
    ← setIntegral_congr_fun (hS _) (heq r hr)]
  exact setIntegral_le_integral (hD r).integrable_sq (.of_forall fun _ ↦ sq_nonneg _)

end EllipticRegularity

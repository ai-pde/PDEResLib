import PDEResLib.Toolkit.FunctionSpaces.BMO.Hardy.CZDecomposition
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.MaximalFunction

/-!
# The sharp maximal function

The **sharp maximal function** `f^#(x)` of `f` is the supremum of the mean oscillations of `f` over
the cubes containing `x`; `f ∈ BMO` iff `f^#` is bounded. The inequality of Fefferman and Stein
bounds the `Lᵖ` norm of `f` by the `Lᵖ` norm of `f^#`, for `1 < p < ∞`.

The proof compares `f^#` with the dyadic maximal function by a good-`λ` inequality, which is proved
on the Calderón–Zygmund cubes of `f`.

## Main definitions

* `BMO.sharpFun f`: the sharp maximal function;
* `BMO.dyadicMaximal f`: the dyadic maximal function.

## Main results

* `BMO.lintegral_rpow_le_of_goodLambda`: the abstract good-`λ` argument;
* `BMO.volume_goodLambda_le`: the good-`λ` inequality for `f^#` and the dyadic maximal function;
* `BMO.exists_lintegral_rpow_le_sharpFun`: **the Fefferman–Stein inequality**.
-/

open MeasureTheory Set Filter Topology CalderonZygmund
open scoped ENNReal NNReal

noncomputable section

namespace BMO

/-! ### The abstract argument -/

/-- **Good-`λ` inequalities**: if `|{G > κ l, H ≤ γ l}| ≤ a |{G > l}|` for all `l > 0`, with
`2 a κᵖ ≤ 1`, and `∫ Gᵖ < ∞`, then `∫ Gᵖ ≤ 2 κᵖ γ⁻ᵖ ∫ Hᵖ`. -/
theorem lintegral_rpow_le_of_goodLambda {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {G H : α → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) {p : ℝ} (hp : 0 < p) {κ γ a : ℝ≥0∞}
    (hκ0 : κ ≠ 0) (hκ : κ ≠ ⊤) (hγ0 : γ ≠ 0) (hγ : γ ≠ ⊤) (ha : 2 * (a * κ ^ p) ≤ 1)
    (h : ∀ l : ℝ, 0 < l → μ {x | κ * ENNReal.ofReal l < G x ∧ H x ≤ γ * ENNReal.ofReal l} ≤
      a * μ {x | ENNReal.ofReal l < G x}) (hfin : ∫⁻ x, G x ^ p ∂μ ≠ ⊤) :
    ∫⁻ x, G x ^ p ∂μ ≤ 2 * (κ ^ p * (γ⁻¹) ^ p) * ∫⁻ x, H x ^ p ∂μ := by
  have hκp0 : κ ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hκ0) hκ).ne'
  have hκp : κ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hκ
  set I := ∫⁻ x, G x ^ p ∂μ
  set J := ∫⁻ x, H x ^ p ∂μ
  have key : ∫⁻ x, (κ⁻¹ * G x) ^ p ∂μ ≤ a * I + (γ⁻¹) ^ p * J := by
    have e1 := PDEResLib.lintegral_rpow_eq_lintegral_meas_lt
      (ν := μ) (hG.const_mul κ⁻¹).aemeasurable hp
    have e2 := PDEResLib.lintegral_rpow_eq_lintegral_meas_lt (ν := μ) hG.aemeasurable hp
    have e3 := PDEResLib.lintegral_rpow_eq_lintegral_meas_lt
      (ν := μ) (hH.const_mul γ⁻¹).aemeasurable hp
    have e4 : (γ⁻¹) ^ p * J = ∫⁻ x, (γ⁻¹ * H x) ^ p ∂μ := by
      rw [← lintegral_const_mul _ (hH.pow_const p)]
      exact lintegral_congr fun x ↦ (ENNReal.mul_rpow_of_nonneg _ _ hp.le).symm
    have hanti : Measurable fun s : ℝ ↦ μ {x | ENNReal.ofReal s < G x} := by
      refine Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦ ?_
      exact (ENNReal.ofReal_le_ofReal hst).trans_lt hx
    have hw : Measurable fun s : ℝ ↦ ENNReal.ofReal (p * s ^ (p - 1)) := by fun_prop
    have hprod : Measurable fun s : ℝ ↦
        μ {x | ENNReal.ofReal s < G x} * ENNReal.ofReal (p * s ^ (p - 1)) := hanti.mul hw
    rw [e4, e1, e3, show I = _ from e2, ← lintegral_const_mul _ hprod,
      ← lintegral_add_left (hprod.const_mul a)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    rw [← mul_assoc, ← add_mul]
    gcongr
    calc μ {x | ENNReal.ofReal s < κ⁻¹ * G x}
        ≤ μ ({x | κ * ENNReal.ofReal s < G x ∧ H x ≤ γ * ENNReal.ofReal s} ∪
            {x | ENNReal.ofReal s < γ⁻¹ * H x}) := by
          refine measure_mono fun x hx ↦ ?_
          have h1 : κ * ENNReal.ofReal s < G x := by
            have h2 := (ENNReal.mul_lt_mul_iff_right hκ0 hκ).2 (show _ < _ from hx)
            rwa [← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκ, one_mul] at h2
          by_cases h2 : H x ≤ γ * ENNReal.ofReal s
          · exact .inl ⟨h1, h2⟩
          · refine .inr ?_
            have h3 := (ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.2 hγ)
              (ENNReal.inv_ne_top.2 hγ0)).2 (not_le.1 h2)
            rwa [← mul_assoc, ENNReal.inv_mul_cancel hγ0 hγ, one_mul] at h3
      _ ≤ _ := (measure_union_le _ _).trans (by gcongr; exact h s hs)
  have e5 : I = κ ^ p * ∫⁻ x, (κ⁻¹ * G x) ^ p ∂μ := by
    rw [← lintegral_const_mul _ ((hG.const_mul _).pow_const p)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκ, one_mul]
  have h6 : 2 * I ≤ I + 2 * (κ ^ p * (γ⁻¹) ^ p) * J := by
    calc 2 * I = 2 * (κ ^ p * ∫⁻ x, (κ⁻¹ * G x) ^ p ∂μ) := by rw [← e5]
      _ ≤ 2 * (κ ^ p * (a * I + (γ⁻¹) ^ p * J)) := by gcongr
      _ = 2 * (a * κ ^ p) * I + 2 * (κ ^ p * (γ⁻¹) ^ p) * J := by ring
      _ ≤ 1 * I + 2 * (κ ^ p * (γ⁻¹) ^ p) * J := by gcongr
      _ = _ := by rw [one_mul]
  rw [two_mul] at h6
  exact (ENNReal.add_le_add_iff_left hfin).1 h6

/-! ### The sharp and the dyadic maximal functions -/

variable {n : ℕ}

/-- The **sharp maximal function**: the supremum of the mean oscillations over cubes containing the
point. -/
def sharpFun (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : x ∈ cube c r), meanOsc f (cube c r)

/-- The mean oscillation over a cube containing `x` is at most `f^#(x)`. -/
theorem meanOsc_le_sharpFun (f : EuclideanSpace ℝ (Fin n) → ℂ) {c x : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : 0 < r) (hx : x ∈ cube c r) : meanOsc f (cube c r) ≤ sharpFun f x :=
  le_iSup₂_of_le c r <| le_iSup₂_of_le (f := fun _ _ ↦ meanOsc f (cube c r)) hr hx le_rfl

/-- The sharp maximal function is lower semicontinuous. -/
theorem lowerSemicontinuous_sharpFun (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    LowerSemicontinuous (sharpFun f) := by
  intro x t ht
  simp only [sharpFun, lt_iSup_iff] at ht
  obtain ⟨c, r, hr, hx, ht⟩ := ht
  filter_upwards [(isOpen_cube c r).mem_nhds hx] with y hy
  exact ht.trans_le (meanOsc_le_sharpFun f hr hy)

/-- The sharp maximal function is measurable. -/
theorem measurable_sharpFun (f : EuclideanSpace ℝ (Fin n) → ℂ) : Measurable (sharpFun f) :=
  (lowerSemicontinuous_sharpFun f).measurable

/-- The dyadic maximal function: the supremum of the averages of `|f|` over the dyadic cubes
containing the point. -/
def dyadicMaximal (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ Q : DyadicCube n, Q.set.indicator (fun _ ↦ (∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set) x

/-- The dyadic maximal function is measurable. -/
theorem measurable_dyadicMaximal (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    Measurable (dyadicMaximal f) :=
  .iSup fun Q ↦ measurable_const.indicator Q.measurableSet_set

/-- The level sets of the dyadic maximal function are the unions of the Calderón–Zygmund cubes. -/
theorem lt_dyadicMaximal_iff (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    {l : ℝ} (hl : 0 < l) {x : EuclideanSpace ℝ (Fin n)} :
    ENNReal.ofReal l < dyadicMaximal f x ↔ x ∈ czSet f l := by
  rw [dyadicMaximal, lt_iSup_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    by_cases hx : x ∈ Q.set
    · rw [indicator_of_mem hx, ENNReal.lt_div_iff_mul_lt (.inl Q.volume_set_pos.ne')
        (.inl Q.volume_set_ne_top)] at hQ
      obtain ⟨Q', hQ', hsub⟩ := exists_mem_czCubes_of_lt hn.ne' hf hl hQ
      exact set_subset_czSet hQ' (hsub hx)
    · rw [indicator_of_notMem hx] at hQ
      exact absurd hQ not_lt_zero
  · intro hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_czSet_iff.1 hx
    refine ⟨Q, ?_⟩
    rw [indicator_of_mem hxQ, ENNReal.lt_div_iff_mul_lt (.inl Q.volume_set_pos.ne')
      (.inl Q.volume_set_ne_top)]
    exact hQ.1

/-- `|f|` is bounded by the dyadic maximal function almost everywhere. -/
theorem ae_eNorm_le_dyadicMaximal (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) : ∀ᵐ x, ‖f x‖ₑ ≤ dyadicMaximal f x := by
  have h : ∀ᵐ x, ∀ q : {q : ℚ // 0 < q}, x ∉ czSet f (q : ℚ) →
      ‖f x‖ₑ ≤ ENNReal.ofReal ((q : ℚ) : ℝ) :=
    ae_all_iff.2 fun q ↦ ae_enorm_le_of_notMem_czSet hn hf (by exact_mod_cast q.property)
  filter_upwards [h] with x hx
  by_contra! hlt
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  have hq : 0 < q := by
    refine lt_of_le_of_ne hq0 fun h0 ↦ ?_
    rw [← h0] at hq1
    simp at hq1
  have h1 := hx ⟨q, hq⟩ fun hmem ↦ (not_lt.2 hq1.le)
    ((lt_dyadicMaximal_iff hn hf (by exact_mod_cast hq)).2 hmem)
  exact (not_le.2 hq2) h1

/-! ### The good-`λ` inequality -/

/-- The oscillation over a dyadic cube around its mean is bounded by the sharp maximal function at
any point of the cube. -/
theorem lintegral_sub_average_le_sharpFun {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (Q : DyadicCube n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set) :
    ∫⁻ y in Q.set, ‖f y - ⨍ z in Q.set, f z‖ₑ ≤ 2 * 2 ^ n * volume Q.set * sharpFun f x := by
  have hr : (0 : ℝ) < 2 ^ Q.j := by positivity
  have hsub := DyadicCube.set_subset_cube Q
  have hvol : volume (cube Q.corner (2 ^ Q.j)) = 2 ^ n * volume Q.set := by
    rw [volume_cube _ hr.le, Q.volume_set, mul_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hr.le]
  have hV0 := Q.volume_set_pos.ne'
  have hVt := Q.volume_set_ne_top
  set a := ⨍ y in cube Q.corner (2 ^ Q.j), f y
  have h1 : ∫⁻ y in Q.set, ‖f y - ⨍ z in Q.set, f z‖ₑ ≤ 2 * ∫⁻ y in Q.set, ‖f y - a‖ₑ := by
    have h2 := meanOsc_le_two_mul hVt hf.integrableOn a
    rw [meanOsc, setLAverage_eq, setLAverage_eq, ← mul_div_assoc,
      ENNReal.div_le_iff hV0 hVt, ENNReal.div_mul_cancel hV0 hVt] at h2
    exact h2
  calc _ ≤ 2 * ∫⁻ y in Q.set, ‖f y - a‖ₑ := h1
    _ ≤ 2 * ∫⁻ y in cube Q.corner (2 ^ Q.j), ‖f y - a‖ₑ := by
        gcongr
    _ = 2 * (2 ^ n * volume Q.set * meanOsc f (cube Q.corner (2 ^ Q.j))) := by
        rw [lintegral_eq_volume_mul_meanOsc (volume_cube_pos _ hr).ne' (volume_cube_ne_top _ _),
          hvol]
    _ ≤ 2 * (2 ^ n * volume Q.set * sharpFun f x) := by
        gcongr
        exact meanOsc_le_sharpFun f hr (hsub hx)
    _ = _ := by ring

/-- The part of a Calderón–Zygmund cube at height `l` covered by the cubes at height `2ⁿ⁺¹ l`. -/
theorem mul_volume_inter_czSet_le (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) {l : ℝ} (hl : 0 < l) {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    2 ^ n * ENNReal.ofReal l * volume (Q.set ∩ czSet f (2 ^ (n + 1) * l)) ≤
      ∫⁻ y in Q.set, ‖f y - ⨍ z in Q.set, f z‖ₑ := by
  set L : ℝ := 2 ^ (n + 1) * l
  have hlL : l ≤ L := le_mul_of_one_le_left hl.le (one_le_pow₀ one_le_two)
  have hL : ENNReal.ofReal L = 2 ^ n * ENNReal.ofReal l + 2 ^ n * ENNReal.ofReal l := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      pow_succ]
    ring
  set a := ⨍ z in Q.set, f z
  set 𝒞 : Set (DyadicCube n) := {Q' | Q' ∈ czCubes f L ∧ Q'.set ⊆ Q.set}
  have h𝒞 : 𝒞.Countable := Set.to_countable _
  have hdisj : 𝒞.PairwiseDisjoint DyadicCube.set :=
    czCubes_pairwiseDisjoint.subset fun Q' h ↦ h.1
  have hU : Q.set ∩ czSet f L = ⋃ Q' ∈ 𝒞, Q'.set := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, exists_prop]
    refine ⟨fun ⟨hxQ, hx⟩ ↦ ?_, fun ⟨Q', hQ', hx⟩ ↦ ⟨hQ'.2 hx, set_subset_czSet hQ'.1 hx⟩⟩
    obtain ⟨Q', hQ', hxQ'⟩ := mem_czSet_iff.1 hx
    refine ⟨Q', ⟨hQ', ?_⟩, hxQ'⟩
    obtain ⟨Q'', hQ'', hsub⟩ := exists_mem_czCubes_of_lt hn.ne' hf hl (Q := Q')
      (lt_of_le_of_lt (by gcongr) hQ'.1)
    by_cases h : Q'' = Q
    · exact h ▸ hsub
    · exact absurd hxQ (disjoint_left.1 (czCubes_pairwiseDisjoint hQ'' hQ h) (hsub hxQ'))
  have hcube : ∀ Q' ∈ 𝒞, 2 ^ n * ENNReal.ofReal l * volume Q'.set ≤ ∫⁻ y in Q'.set, ‖f y - a‖ₑ := by
    intro Q' hQ'
    have hm : AEMeasurable (fun y ↦ ‖f y - a‖ₑ) (volume.restrict Q'.set) :=
      (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.restrict
    have h1 : ENNReal.ofReal L * volume Q'.set ≤
        (∫⁻ y in Q'.set, ‖f y - a‖ₑ) + 2 ^ n * ENNReal.ofReal l * volume Q'.set := by
      calc _ ≤ ∫⁻ y in Q'.set, ‖f y‖ₑ := hQ'.1.1.le
        _ ≤ ∫⁻ y in Q'.set, (‖f y - a‖ₑ + 2 ^ n * ENNReal.ofReal l) := by
            refine lintegral_mono fun y ↦ ?_
            calc ‖f y‖ₑ = ‖(f y - a) + a‖ₑ := by rw [sub_add_cancel]
              _ ≤ ‖f y - a‖ₑ + ‖a‖ₑ := eNorm_add_le _ _
              _ ≤ _ := by gcongr; exact enorm_setAverage_le_of_mem_czCubes hQ
        _ = _ := by rw [lintegral_add_left' hm, setLIntegral_const]
    rw [hL, add_mul] at h1
    have hfin : 2 ^ n * ENNReal.ofReal l * volume Q'.set ≠ ⊤ :=
      ENNReal.mul_ne_top (by finiteness) Q'.volume_set_ne_top
    exact (ENNReal.add_le_add_iff_right hfin).1 h1
  rw [hU, measure_biUnion h𝒞 hdisj fun Q' _ ↦ Q'.measurableSet_set, ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' Q' : 𝒞, ∫⁻ y in (Q' : DyadicCube n).set, ‖f y - a‖ₑ :=
        tsum_le_tsum fun Q' ↦ hcube Q' Q'.property
    _ = ∫⁻ y in ⋃ Q' ∈ 𝒞, Q'.set, ‖f y - a‖ₑ :=
        (lintegral_biUnion h𝒞 (fun Q' _ ↦ Q'.measurableSet_set) hdisj _).symm
    _ ≤ _ := lintegral_mono_set (iUnion₂_subset fun Q' h ↦ h.2)

/-- **The good-`λ` inequality**: `|{M_d f > 2ⁿ⁺¹ l, f^# ≤ γ l}| ≤ 2 γ |{M_d f > l}|`. -/
theorem volume_goodLambda_le (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    {l : ℝ} (hl : 0 < l) (γ : ℝ≥0∞) :
    volume (czSet f (2 ^ (n + 1) * l) ∩ {x | sharpFun f x ≤ γ * ENNReal.ofReal l}) ≤
      2 * γ * volume (czSet f l) := by
  set L : ℝ := 2 ^ (n + 1) * l
  have hlL : l ≤ L := le_mul_of_one_le_left hl.le (one_le_pow₀ one_le_two)
  set A := {x | sharpFun f x ≤ γ * ENNReal.ofReal l}
  have hcube (Q : DyadicCube n) (hQ : Q ∈ czCubes f l) :
      volume (Q.set ∩ (czSet f L ∩ A)) ≤ 2 * γ * volume Q.set := by
    rcases (Q.set ∩ (czSet f L ∩ A)).eq_empty_or_nonempty with h0 | ⟨x, hxQ, -, hxA⟩
    · rw [h0, measure_empty]
      exact zero_le
    have h1 := (mul_volume_inter_czSet_le hn hf hl hQ).trans
      (lintegral_sub_average_le_sharpFun hf Q hxQ)
    have hc0 : (2 : ℝ≥0∞) ^ n * ENNReal.ofReal l ≠ 0 :=
      mul_ne_zero (by positivity) (ENNReal.ofReal_pos.2 hl).ne'
    have hct : (2 : ℝ≥0∞) ^ n * ENNReal.ofReal l ≠ ⊤ := by finiteness
    refine (measure_mono (inter_subset_inter_right _ inter_subset_left)).trans ?_
    refine (ENNReal.mul_le_mul_iff_right hc0 hct).1 (h1.trans ?_)
    calc 2 * 2 ^ n * volume Q.set * sharpFun f x
        ≤ 2 * 2 ^ n * volume Q.set * (γ * ENNReal.ofReal l) := by gcongr; exact hxA
      _ = _ := by ring
  have hsub : czSet f L ∩ A ⊆ ⋃ Q ∈ czCubes f l, Q.set ∩ (czSet f L ∩ A) := by
    intro x hx
    obtain ⟨Q', hQ', hxQ'⟩ := mem_czSet_iff.1 hx.1
    obtain ⟨Q, hQ, hsub⟩ := exists_mem_czCubes_of_lt hn.ne' hf hl (Q := Q')
      (lt_of_le_of_lt (by gcongr) hQ'.1)
    exact mem_iUnion₂.2 ⟨Q, hQ, hsub hxQ', hx⟩
  calc volume (czSet f L ∩ A) ≤ volume (⋃ Q ∈ czCubes f l, Q.set ∩ (czSet f L ∩ A)) :=
        measure_mono hsub
    _ ≤ ∑' Q : czCubes f l, volume ((Q : DyadicCube n).set ∩ (czSet f L ∩ A)) :=
        measure_biUnion_le _ countable_czCubes _
    _ ≤ ∑' Q : czCubes f l, 2 * γ * volume (Q : DyadicCube n).set :=
        tsum_le_tsum fun Q ↦ hcube Q Q.property
    _ = 2 * γ * volume (czSet f l) := by
        rw [ENNReal.tsum_mul_left, czSet, measure_biUnion countable_czCubes
          czCubes_pairwiseDisjoint fun Q _ ↦ Q.measurableSet_set]

/-! ### The Fefferman–Stein inequality -/

/-- Truncations of the dyadic maximal function of an integrable function are in `Lᵖ`, `p > 1`. -/
theorem lintegral_min_dyadicMaximal_rpow_ne_top (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ∫⁻ x, min (dyadicMaximal f x) N ^ p ≠ ⊤ := by
  have hp0 : 0 < p := by linarith
  rw [PDEResLib.lintegral_rpow_eq_lintegral_meas_lt
    ((measurable_dyadicMaximal f).min measurable_const).aemeasurable hp0]
  set I := ∫⁻ x, ‖f x‖ₑ
  have hI : I ≠ ⊤ := hf.hasFiniteIntegral.ne
  have hle : ∀ s ∈ Ioi (0 : ℝ), volume {x | ENNReal.ofReal s < min (dyadicMaximal f x) N} *
      ENNReal.ofReal (p * s ^ (p - 1)) ≤
        (Ioc (0 : ℝ) N).indicator (fun s ↦ I * ENNReal.ofReal (p * s ^ (p - 2))) s := by
    intro s hs
    have hs0 : 0 < s := hs
    by_cases hsN : s ≤ N
    · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) N from ⟨hs0, hsN⟩)]
      have h1 : volume {x | ENNReal.ofReal s < min (dyadicMaximal f x) N} ≤
          I / ENNReal.ofReal s := by
        refine (measure_mono fun x hx ↦ ?_).trans (volume_czSet_le (f := f) hs0)
        exact (lt_dyadicMaximal_iff hn hf hs0).1 (lt_min_iff.1 hx).1
      refine (mul_le_mul_left h1 _).trans_eq ?_
      rw [div_eq_mul_inv, mul_assoc, ← ENNReal.ofReal_inv_of_pos hs0,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hs0.ne']
      field_simp
    · have h0 : {x | ENNReal.ofReal s < min (dyadicMaximal f x) N} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have h1 : ENNReal.ofReal s < N := (lt_min_iff.1 (show _ < min _ _ from hx)).2
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le] at h1
        exact hsN h1.le
      rw [h0, measure_empty, zero_mul]
      exact zero_le
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi hle)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ hI]
  refine ENNReal.mul_ne_top hI ?_
  have hint : IntegrableOn (fun s : ℝ ↦ p * s ^ (p - 2)) (Ioc 0 N) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
  exact hint.lintegral_lt_top.ne

/-- **The Fefferman–Stein inequality**: for `1 < p < ∞` and an integrable function `f` on `ℝⁿ`,
`∫ |f|ᵖ ≤ C ∫ (f^#)ᵖ`, with `C` depending only on `n` and `p`. -/
theorem exists_lintegral_rpow_le_sharpFun (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
      ∫⁻ x, ‖f x‖ₑ ^ p ≤ C * ∫⁻ x, sharpFun f x ^ p := by
  have hp0 : 0 < p := by linarith
  set κ : ℝ≥0∞ := 2 ^ (n + 1)
  have hκ0 : κ ≠ 0 := by positivity
  have hκ : κ ≠ ⊤ := by finiteness
  have hκp0 : κ ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hκ0) hκ).ne'
  have hκp : κ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hκ
  set γ : ℝ≥0∞ := (4 * κ ^ p)⁻¹
  have hγ0 : γ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (by finiteness) hκp)
  have hγ : γ ≠ ⊤ := ENNReal.inv_ne_top.2 (mul_ne_zero (by norm_num) hκp0)
  have hκl {l : ℝ} : κ * ENNReal.ofReal l = ENNReal.ofReal (2 ^ (n + 1) * l) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  refine ⟨2 * (κ ^ p * (γ⁻¹) ^ p), ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top hκp
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.inv_ne_top.2 hγ0))), fun f hf ↦ ?_⟩
  -- the inequality for the truncated dyadic maximal function
  have htrunc (N : ℕ) : ∫⁻ x, min (dyadicMaximal f x) N ^ p ≤
      2 * (κ ^ p * (γ⁻¹) ^ p) * ∫⁻ x, sharpFun f x ^ p := by
    refine lintegral_rpow_le_of_goodLambda (a := 2 * γ)
      ((measurable_dyadicMaximal f).min measurable_const) (measurable_sharpFun f) hp0 hκ0 hκ hγ0 hγ
      ?_ (fun l hl ↦ ?_) (lintegral_min_dyadicMaximal_rpow_ne_top hn hf hp N)
    · refine le_of_eq ?_
      calc 2 * (2 * γ * κ ^ p) = 4 * κ ^ p * γ := by ring
        _ = 1 := ENNReal.mul_inv_cancel (mul_ne_zero (by norm_num) hκp0)
            (ENNReal.mul_ne_top (by finiteness) hκp)
    · have hL : (0 : ℝ) < 2 ^ (n + 1) * l := by positivity
      by_cases hN : κ * ENNReal.ofReal l < N
      · have h1 : {x | κ * ENNReal.ofReal l < min (dyadicMaximal f x) N ∧
            sharpFun f x ≤ γ * ENNReal.ofReal l} ⊆
              czSet f (2 ^ (n + 1) * l) ∩ {x | sharpFun f x ≤ γ * ENNReal.ofReal l} := by
          rintro x ⟨hx1, hx2⟩
          rw [hκl] at hx1
          exact ⟨(lt_dyadicMaximal_iff hn hf hL).1 (lt_min_iff.1 hx1).1, hx2⟩
        have h2 : czSet f l ⊆ {x | ENNReal.ofReal l < min (dyadicMaximal f x) N} := by
          intro x hx
          refine lt_min_iff.2 ⟨(lt_dyadicMaximal_iff hn hf hl).2 hx, lt_of_le_of_lt ?_ hN⟩
          exact le_mul_of_one_le_left zero_le (one_le_pow₀ one_le_two)
        exact (measure_mono h1).trans ((volume_goodLambda_le hn hf hl γ).trans
          (by gcongr))
      · have h1 : {x | κ * ENNReal.ofReal l < min (dyadicMaximal f x) N ∧
            sharpFun f x ≤ γ * ENNReal.ofReal l} = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ hN (lt_min_iff.1 hx.1).2
        rw [h1, measure_empty]
        exact zero_le
  -- monotone convergence
  calc ∫⁻ x, ‖f x‖ₑ ^ p ≤ ∫⁻ x, dyadicMaximal f x ^ p :=
        lintegral_mono_ae ((ae_eNorm_le_dyadicMaximal hn hf).mono fun x hx ↦ by gcongr)
    _ ≤ ∫⁻ x, liminf (fun N : ℕ ↦ min (dyadicMaximal f x) N ^ p) atTop := by
        refine lintegral_mono fun x ↦ ?_
        have h1 : Tendsto (fun N : ℕ ↦ min (dyadicMaximal f x) (N : ℝ≥0∞) ^ p) atTop
            (𝓝 (dyadicMaximal f x ^ p)) := by
          have h2 := (tendsto_const_nhds (x := dyadicMaximal f x)).min ENNReal.tendsto_nat_nhds_top
          rw [min_eq_left le_top] at h2
          exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp h2
        exact h1.liminf_eq.ge
    _ ≤ liminf (fun N : ℕ ↦ ∫⁻ x, min (dyadicMaximal f x) N ^ p) atTop :=
        lintegral_liminf_le fun N ↦
          ((measurable_dyadicMaximal f).min measurable_const).pow_const p
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨N, hN⟩ := hb.exists
        exact hN.trans (htrunc N)

end BMO

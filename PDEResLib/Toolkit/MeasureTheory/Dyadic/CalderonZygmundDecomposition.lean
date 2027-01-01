import PDEResLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundCubes

/-!
# The Calderón–Zygmund decomposition `f = g + ∑_Q b_Q`

Let `f : ℝⁿ → ℂ` be integrable, `λ > 0`, and let `(Q)_{Q ∈ czCubes f λ}` be the Calderón–Zygmund
cubes with union `Ω = czSet f λ` (`CalderonZygmundCubes.lean`). The **good part**

  `g(x) = ⨍_Q f` for `x ∈ Q ∈ czCubes f λ`, `g(x) = f(x)` for `x ∉ Ω`   (`CalderonZygmund.goodPart`)

satisfies `‖g‖ ≤ 2^n λ` a.e. (`ae_enorm_goodPart_le`), `∫ ‖g‖ ≤ ∫ ‖f‖`
(`lintegral_enorm_goodPart_le`), hence `g` is integrable (`integrable_goodPart`) with
`∫ ‖g‖² ≤ 2^n λ ∫ ‖f‖` (`lintegral_enorm_goodPart_sq_le`). The **bad parts** `b_Q = 𝟙_Q (f − ⨍_Q f)`
(`badPart`) are supported in `Q`, have mean zero (`integral_badPart`), `∫ ‖b_Q‖ ≤ 2 ∫_Q ‖f‖`,
`∑_Q ∫ ‖b_Q‖ ≤ 2 ∫ ‖f‖` (`tsum_lintegral_enorm_badPart_le`), and `f − g = ∑_Q b_Q` pointwise
(`sub_goodPart_eq_tsum_badPart`), with `𝟙_Q (f − g) = b_Q` (`indicator_sub_goodPart`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace CalderonZygmund

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ}

/-! ### The Calderón–Zygmund cube of a point of `Ω` -/

/-- The Calderón–Zygmund cube containing a point `x ∈ Ω`. -/
def czCubeOf {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) : DyadicCube n :=
  (mem_czSet_iff.mp hx).choose

/-- The cube chosen for a point of the Calderón–Zygmund set is a Calderón–Zygmund cube. -/
theorem czCubeOf_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) :
    czCubeOf hx ∈ czCubes f l := (mem_czSet_iff.mp hx).choose_spec.1

/-- A point of the Calderón–Zygmund set lies in its chosen cube. -/
theorem mem_czCubeOf {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) :
    x ∈ (czCubeOf hx).set := (mem_czSet_iff.mp hx).choose_spec.2

/-- The Calderón–Zygmund cube that contains a given point is unique. -/
theorem czCubeOf_eq {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) {Q : DyadicCube n}
    (hQ : Q ∈ czCubes f l) (hxQ : x ∈ Q.set) : czCubeOf hx = Q := by
  by_contra hne
  exact Set.disjoint_left.mp (czCubes_pairwiseDisjoint (czCubeOf_mem hx) hQ hne)
    (mem_czCubeOf hx) hxQ

/-! ### The good and bad parts -/

open Classical in
/-- The **good part**: the average of `f` on the Calderón–Zygmund cube containing `x`, and `f x`
outside `Ω`. -/
def goodPart (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if hx : x ∈ czSet f l then ⨍ y in (czCubeOf hx).set, f y else f x

/-- The **bad part** attached to a cube: `b_Q = 𝟙_Q (f − ⨍_Q f)`. -/
def badPart (f : EuclideanSpace ℝ (Fin n) → ℂ) (_l : ℝ) (Q : DyadicCube n) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  Q.set.indicator fun x ↦ f x - ⨍ y in Q.set, f y

/-- On a Calderón–Zygmund cube, the good part is the mean over the cube. -/
theorem goodPart_of_mem {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.set) : goodPart f l x = ⨍ y in Q.set, f y := by
  have hx' : x ∈ czSet f l := set_subset_czSet hQ hx
  rw [goodPart, dite_eq_left hx', czCubeOf_eq hx' hQ hx]

/-- Outside the Calderón–Zygmund set, the good part is the function. -/
theorem goodPart_of_notMem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ czSet f l) :
    goodPart f l x = f x := by
  rw [goodPart, dite_eq_right hx]

/-- On its cube, the bad part is the function minus its mean. -/
theorem badPart_of_mem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.set) :
    badPart f l Q x = f x - ⨍ y in Q.set, f y := Set.indicator_of_mem hx _

/-- If `x` lies outside `Q.set`, then `badPart f l Q x` vanishes. -/
theorem badPart_of_notMem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Q.set) :
    badPart f l Q x = 0 := Set.indicator_of_notMem hx _

/-- The bad part of a cube is supported in that cube. -/
theorem support_badPart_subset (Q : DyadicCube n) :
    Function.support (badPart f l Q) ⊆ Q.set := Set.support_indicator_subset

/-- `f − g = ∑_Q b_Q` pointwise (at most one term is nonzero). -/
theorem sub_goodPart_eq_tsum_badPart (x : EuclideanSpace ℝ (Fin n)) :
    f x - goodPart f l x = ∑' Q : czCubes f l, badPart f l (Q : DyadicCube n) x := by
  by_cases hx : x ∈ czSet f l
  · have h0 : ∀ Q : czCubes f l, Q ≠ ⟨czCubeOf hx, czCubeOf_mem hx⟩ →
        badPart f l (Q : DyadicCube n) x = 0 := by
      intro Q hQ
      refine badPart_of_notMem fun hxQ ↦ hQ (Subtype.ext ?_)
      exact (czCubeOf_eq hx Q.property hxQ).symm
    rw [tsum_eq_single _ h0, goodPart, dite_eq_left hx]
    exact (badPart_of_mem (mem_czCubeOf hx)).symm
  · have h0 : ∀ Q : czCubes f l, badPart f l (Q : DyadicCube n) x = 0 := fun Q ↦
      badPart_of_notMem fun hxQ ↦ hx (set_subset_czSet Q.property hxQ)
    rw [tsum_congr h0, tsum_zero, goodPart_of_notMem hx, sub_self]

/-- `𝟙_Q (f − g) = b_Q` for a Calderón–Zygmund cube `Q`. -/
theorem indicator_sub_goodPart {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    Q.set.indicator (f - goodPart f l) = badPart f l Q := by
  funext x
  by_cases hx : x ∈ Q.set
  · rw [Set.indicator_of_mem hx, badPart_of_mem hx, Pi.sub_apply, goodPart_of_mem hQ hx]
  · rw [Set.indicator_of_notMem hx, badPart_of_notMem hx]

/-- Outside the Calderón–Zygmund set, the function equals its good part. -/
theorem sub_goodPart_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ czSet f l) :
    (f - goodPart f l) x = 0 := by
  rw [Pi.sub_apply, goodPart_of_notMem hx, sub_self]

/-! ### Bounds on the averages -/

/-- `‖⨍_Q f‖ ≤ (∫_Q ‖f‖) / |Q|` (in `ℝ≥0∞`). -/
theorem enorm_setAverage_le_div (Q : DyadicCube n) :
    ‖⨍ y in Q.set, f y‖ₑ ≤ (∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set := by
  have h := ENNReal.toReal_pos Q.volume_set_pos.ne' Q.volume_set_ne_top
  rw [setAverage_eq, eNorm_smul, Real.eNorm_eq_ofReal (by positivity), measureReal_def,
    ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_toReal Q.volume_set_ne_top, mul_comm,
    ← div_eq_mul_inv]
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

/-- `|Q| ‖⨍_Q f‖ ≤ ∫_Q ‖f‖`. -/
theorem volume_mul_enorm_setAverage_le (Q : DyadicCube n) :
    volume Q.set * ‖⨍ y in Q.set, f y‖ₑ ≤ ∫⁻ y in Q.set, ‖f y‖ₑ := by
  calc volume Q.set * ‖⨍ y in Q.set, f y‖ₑ
      ≤ volume Q.set * ((∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set) := by
        gcongr; exact enorm_setAverage_le_div Q
    _ = ∫⁻ y in Q.set, ‖f y‖ₑ := by
        simpa [mul_comm] using ENNReal.div_mul_cancel Q.volume_set_pos.ne' Q.volume_set_ne_top

/-- `‖⨍_Q f‖ ≤ 2^n l` for a Calderón–Zygmund cube. -/
theorem enorm_setAverage_le_of_mem_czCubes {Q : DyadicCube n} (hQ : Q ∈ czCubes f l) :
    ‖⨍ y in Q.set, f y‖ₑ ≤ 2 ^ n * ENNReal.ofReal l := by
  calc ‖⨍ y in Q.set, f y‖ₑ ≤ (∫⁻ y in Q.set, ‖f y‖ₑ) / volume Q.set := enorm_setAverage_le_div Q
    _ ≤ (2 ^ n * ENNReal.ofReal l * volume Q.set) / volume Q.set :=
        ENNReal.div_le_div_right (lintegral_le_of_mem_czCubes hQ) _
    _ = 2 ^ n * ENNReal.ofReal l :=
        ENNReal.mul_div_cancel_right Q.volume_set_pos.ne' Q.volume_set_ne_top

/-! ### Properties of the good part -/

/-- **The good part is bounded**: `‖g‖ ≤ 2^n l` a.e. (for `n ≥ 1`). -/
theorem ae_enorm_goodPart_le (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) :
    ∀ᵐ x, ‖goodPart f l x‖ₑ ≤ 2 ^ n * ENNReal.ofReal l := by
  filter_upwards [ae_enorm_le_of_notMem_czSet hn hf hl] with x hx
  by_cases hxΩ : x ∈ czSet f l
  · rw [goodPart_of_mem (czCubeOf_mem hxΩ) (mem_czCubeOf hxΩ)]
    exact enorm_setAverage_le_of_mem_czCubes (czCubeOf_mem hxΩ)
  · rw [goodPart_of_notMem hxΩ]
    exact (hx hxΩ).trans (le_mul_of_one_le_left bot_le (one_le_pow₀ (by norm_num)))

/-- `∫ ‖g‖ ≤ ∫ ‖f‖`. -/
theorem lintegral_enorm_goodPart_le : ∫⁻ x, ‖goodPart f l x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  rw [← lintegral_add_compl _ (measurableSet_czSet (f := f) (l := l)),
    ← lintegral_add_compl (fun x ↦ ‖f x‖ₑ) (measurableSet_czSet (f := f) (l := l))]
  refine add_le_add ?_ ?_
  · rw [lintegral_czSet, lintegral_czSet]
    refine tsum_le_tsum fun Q ↦ ?_
    calc ∫⁻ x in (Q : DyadicCube n).set, ‖goodPart f l x‖ₑ
        = ∫⁻ _ in (Q : DyadicCube n).set, ‖⨍ y in (Q : DyadicCube n).set, f y‖ₑ :=
          setLIntegral_congr_fun Q.val.measurableSet_set fun x hx ↦ by
            rw [goodPart_of_mem Q.property hx]
      _ = ‖⨍ y in (Q : DyadicCube n).set, f y‖ₑ * volume (Q : DyadicCube n).set :=
          setLIntegral_const _ _
      _ ≤ ∫⁻ y in (Q : DyadicCube n).set, ‖f y‖ₑ := by
          rw [mul_comm]; exact volume_mul_enorm_setAverage_le _
  · refine le_of_eq (setLIntegral_congr_fun measurableSet_czSet.compl fun x hx ↦ ?_)
    rw [goodPart_of_notMem hx]

open Classical in
/-- The good part on `Ω`, extended by `0`. -/
def goodPartOn (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if hx : x ∈ czSet f l then ⨍ y in (czCubeOf hx).set, f y else 0

/-- The good part splits into the function outside the set and the means on the cubes. -/
theorem goodPart_eq_indicator_add : goodPart f l = (czSet f l)ᶜ.indicator f + goodPartOn f l := by
  funext x
  by_cases hx : x ∈ czSet f l
  · rw [Pi.add_apply, Set.indicator_of_notMem (by simpa using hx), zero_add, goodPart, goodPartOn,
      dite_eq_left hx, dite_eq_left hx]
  · rw [Pi.add_apply, Set.indicator_of_mem (by simpa using hx), goodPart, goodPartOn,
      dite_eq_right hx,
      dite_eq_right hx, add_zero]

/-- `goodPartOn` is measurable: it is constant on each Calderón–Zygmund cube and vanishes off `Ω`.
-/
theorem measurable_goodPartOn : Measurable (goodPartOn f l) := by
  let t : Option (czCubes f l) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ i.elim (czSet f l)ᶜ fun Q ↦ Q.val.set
  let g : Option (czCubes f l) → ℂ := fun i ↦ i.elim 0 fun Q ↦ ⨍ y in Q.val.set, f y
  have key : ∀ i, ∀ x ∈ t i, goodPartOn f l x = g i := by
    rintro (_ | Q) x hx
    · exact dite_eq_right hx
    · rw [goodPartOn, dite_eq_left (set_subset_czSet Q.property hx), czCubeOf_eq _ Q.property hx]
      rfl
  obtain ⟨G, hG, h⟩ := exists_measurable_piecewise t
    (by rintro (_ | Q); exacts [measurableSet_czSet.compl, Q.val.measurableSet_set])
    (fun i _ ↦ g i) (fun _ ↦ measurable_const)
    fun i j _ x hx ↦ (key i x hx.1).symm.trans (key j x hx.2)
  convert hG
  funext x
  obtain ⟨i, hi⟩ : ∃ i, x ∈ t i := by
    by_cases hx : x ∈ czSet f l
    exacts [⟨some ⟨_, czCubeOf_mem hx⟩, mem_czCubeOf hx⟩, ⟨none, hx⟩]
  exact (key i x hi).trans (h i hi).symm

/-- The good part of an almost everywhere strongly measurable function is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_goodPart (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (goodPart f l) volume := by
  rw [goodPart_eq_indicator_add]
  exact (hf.indicator measurableSet_czSet.compl).add
    measurable_goodPartOn.aestronglyMeasurable

/-- **The good part is integrable.** -/
theorem integrable_goodPart (hf : Integrable f) : Integrable (goodPart f l) :=
  ⟨aestronglyMeasurable_goodPart hf.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr (lintegral_enorm_goodPart_le.trans_lt
      (hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral))⟩

/-- **The good part is in `L²`**: `∫ ‖g‖² ≤ 2^n l ∫ ‖f‖` (for `n ≥ 1`). -/
theorem lintegral_enorm_goodPart_sq_le (hn : 0 < n) (hf : Integrable f) (hl : 0 < l) :
    ∫⁻ x, ‖goodPart f l x‖ₑ ^ 2 ≤ 2 ^ n * ENNReal.ofReal l * ∫⁻ x, ‖f x‖ₑ := by
  calc ∫⁻ x, ‖goodPart f l x‖ₑ ^ 2
      ≤ ∫⁻ x, 2 ^ n * ENNReal.ofReal l * ‖goodPart f l x‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_enorm_goodPart_le hn hf hl] with x hx
        rw [pow_two]
        gcongr
    _ = 2 ^ n * ENNReal.ofReal l * ∫⁻ x, ‖goodPart f l x‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          ENNReal.ofReal_ne_top)
    _ ≤ 2 ^ n * ENNReal.ofReal l * ∫⁻ x, ‖f x‖ₑ :=
        mul_le_mul_right (lintegral_enorm_goodPart_le) _

/-- `f − g` is integrable. -/
theorem integrable_sub_goodPart (hf : Integrable f) : Integrable (f - goodPart f l) :=
  hf.sub (integrable_goodPart hf)

/-! ### Properties of the bad parts -/

/-- The bad parts are integrable. -/
theorem integrable_badPart (hf : Integrable f) (Q : DyadicCube n) : Integrable (badPart f l Q) := by
  rw [badPart, integrable_indicator_iff Q.measurableSet_set]
  have : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr Q.volume_set_ne_top
  exact hf.integrableOn.sub (integrable_const _)

/-- **Mean zero**: `∫ b_Q = 0`. -/
theorem integral_badPart (Q : DyadicCube n) : ∫ x, badPart f l Q x = 0 := by
  rw [badPart, integral_indicator Q.measurableSet_set]
  have : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr Q.volume_set_ne_top
  exact integral_sub_average (volume.restrict Q.set) f

/-- `∫ ‖b_Q‖ ≤ 2 ∫_Q ‖f‖`. -/
theorem lintegral_enorm_badPart_le (Q : DyadicCube n) :
    ∫⁻ x, ‖badPart f l Q x‖ₑ ≤ 2 * ∫⁻ x in Q.set, ‖f x‖ₑ := by
  rw [badPart]
  simp_rw [eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator Q.measurableSet_set]
  calc ∫⁻ x in Q.set, ‖f x - ⨍ y in Q.set, f y‖ₑ
      ≤ ∫⁻ x in Q.set, (‖f x‖ₑ + ‖⨍ y in Q.set, f y‖ₑ) := lintegral_mono fun x ↦ eNorm_sub_le
    _ = (∫⁻ x in Q.set, ‖f x‖ₑ) + ‖⨍ y in Q.set, f y‖ₑ * volume Q.set := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (∫⁻ x in Q.set, ‖f x‖ₑ) + ∫⁻ x in Q.set, ‖f x‖ₑ := by
        gcongr
        rw [mul_comm]; exact volume_mul_enorm_setAverage_le Q
    _ = 2 * ∫⁻ x in Q.set, ‖f x‖ₑ := (two_mul _).symm

/-- **Total size of the bad parts**: `∑_Q ∫ ‖b_Q‖ ≤ 2 ∫ ‖f‖`. -/
theorem tsum_lintegral_enorm_badPart_le :
    ∑' Q : czCubes f l, ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  calc ∑' Q : czCubes f l, ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ
      ≤ ∑' Q : czCubes f l, 2 * ∫⁻ x in (Q : DyadicCube n).set, ‖f x‖ₑ :=
        tsum_le_tsum fun Q ↦ lintegral_enorm_badPart_le _
    _ = 2 * ∫⁻ x in czSet f l, ‖f x‖ₑ := by rw [ENNReal.tsum_mul_left, lintegral_czSet]
    _ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Cancellation of a bad part**: `∫ k b_Q = ∫_Q (k − c) b_Q` for every constant `c`, since
`∫ b_Q = 0` and `b_Q` vanishes outside `Q`. -/
theorem integral_mul_badPart {k : EuclideanSpace ℝ (Fin n) → ℂ} (c : ℂ) (Q : DyadicCube n)
    (hf : Integrable f) (hk : Integrable fun y ↦ k y * badPart f l Q y) :
    ∫ y, k y * badPart f l Q y = ∫ y in Q.set, (k y - c) * badPart f l Q y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [badPart_of_notMem hy, mul_zero]]
  simp_rw [sub_mul]
  rw [integral_sub hk ((integrable_badPart hf Q).const_mul c), integral_const_mul,
    integral_badPart, mul_zero, sub_zero]

/-- The integral of `k` against `f − g`, `g` the good part, is the sum of its integrals against
the bad parts: `∫ k (f − g) = ∑_Q ∫ k b_Q`. -/
theorem integral_mul_sub_goodPart {k : EuclideanSpace ℝ (Fin n) → ℂ}
    (hk : Integrable fun y ↦ k y * (f - goodPart f l) y) :
    ∫ y, k y * (f - goodPart f l) y =
      ∑' Q : czCubes f l, ∫ y, k y * badPart f l (Q : DyadicCube n) y := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := czSet f l)
      (fun y hy ↦ by rw [sub_goodPart_eq_zero_of_notMem hy, mul_zero]),
    ← iUnion_czCubes_subtype,
    integral_iUnion (fun Q ↦ Q.val.measurableSet_set) pairwise_disjoint_czCubes_subtype
      hk.integrableOn]
  refine tsum_congr fun Q ↦ ?_
  simp_rw [← integral_indicator Q.val.measurableSet_set, Set.indicator_mul_right,
    indicator_sub_goodPart Q.property]

end CalderonZygmund

end

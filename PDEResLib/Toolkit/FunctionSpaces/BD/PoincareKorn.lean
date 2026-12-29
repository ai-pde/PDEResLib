import PDEResLib.Toolkit.FunctionSpaces.BD.RigidMotion

/-!
# The Poincaré–Korn inequality in `BD`

On a bounded convex open set `Ω`, a field of bounded deformation is controlled in `L¹(Ω)` by its
strain, up to an infinitesimal rigid motion:
`‖u - R‖_{L¹(Ω)} ≤ C |Eu|(Ω)` for some `R x = A x + b` with `A` antisymmetric.

## Main results

* `PDEResLib.exists_lintegral_sub_rigidMotion_le`: the inequality for `C¹` fields, with a constant
  which is uniform for convex sets of bounded diameter containing a fixed ball.
* `PDEResLib.strainVariation_normed_convolution_le`: mollification does not increase the strain.
* `PDEResLib.MemBD.exists_eLpNorm_sub_rigidMotion_le`: **the Poincaré–Korn inequality in `BD`**.

## Implementation notes

The proof is direct. The rigid motion is fitted to the values of `u` at a point `x₀` and at the
points `x₀ + δ bᵢ` (`PDEResLib.skewFit`), so the error at `x` is bounded by integrals of the strain
over the segments between these points and `x`. Averaging over `x₀` in a ball gives a good point.
There is no compactness argument for the inequality itself; compactness of bounded sets of rigid
motions is used only to pass from the mollifications to `u`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace Convolution ContDiff

noncomputable section

namespace PDEResLib

/-! ### Integrals over segments -/

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral `∫₀¹ H (y + t (x - y)) dt` over the segment from `y` to `x`. -/
def segmentLIntegral (H : E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : E → ℝ≥0∞}

/-- The integral over a segment is a measurable function of the end points. -/
theorem measurable_segmentLIntegral (hH : Measurable H) :
    Measurable fun p : E × E ↦ segmentLIntegral H p.1 p.2 := by
  have h : Measurable fun z : (E × E) × ℝ ↦ H (z.1.2 + z.2 • (z.1.1 - z.1.2)) :=
    hH.comp (by fun_prop)
  exact h.lintegral_prod_right'

variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- The integral over parallel translates of a fixed segment. -/
theorem lintegral_segmentLIntegral_add [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hH : Measurable H) (a a' : E) :
    ∫⁻ z, segmentLIntegral H (z + a) (z + a') ∂μ = ∫⁻ z, H z ∂μ := by
  have h : Measurable (Function.uncurry fun (z : E) (t : ℝ) ↦
      H (z + a' + t • (z + a - (z + a')))) := hH.comp (by fun_prop)
  simp only [segmentLIntegral]
  rw [lintegral_lintegral_swap h.aemeasurable]
  have h1 : ∀ t : ℝ, ∫⁻ z, H (z + a' + t • (z + a - (z + a'))) ∂μ = ∫⁻ z, H z ∂μ := fun t ↦ by
    rw [← lintegral_add_right_eq_self H (a' + t • (a - a'))]
    refine lintegral_congr fun z ↦ congrArg H ?_
    rw [add_sub_add_left_eq_sub, add_assoc]
  simp only [h1, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- For `t ≥ 1/2`, the homothety of ratio `t` costs a factor at most `2ⁿ`. -/
private theorem lintegral_comp_homothety_le (H : E → ℝ≥0∞) (y : E) {t : ℝ}
    (ht : 1 / 2 ≤ t) :
    ∫⁻ x, H (y + t • (x - y)) ∂μ ≤ 2 ^ finrank ℝ E * ∫⁻ z, H z ∂μ := by
  have ht0 : 0 < t := by linarith
  rw [lintegral_comp_homothety y ht0.ne' H, abs_of_pos (pow_pos ht0 _)]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two, ← inv_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.2 ht0.le)
    (inv_le_of_inv_le₀ two_pos (by linarith)) _)

/-- **Segments between two points of a set `S`**: the double integral over `S × S` of the integral
of `H` over the segment is at most `2ⁿ μ(S) ∫ H`. -/
theorem lintegral_lintegral_segmentLIntegral_le (hH : Measurable H) (S : Set E)
    (hS : μ S ≠ ⊤) :
    ∫⁻ y in S, ∫⁻ x in S, segmentLIntegral H x y ∂μ ∂μ ≤
      2 ^ finrank ℝ E * μ S * ∫⁻ z, H z ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS.lt_top⟩
  have h3 : Measurable fun z : (E × E) × ℝ ↦ H (z.1.1 + z.2 • (z.1.2 - z.1.1)) :=
    hH.comp (by fun_prop)
  have hin : ∀ y, ∫⁻ x in S, segmentLIntegral H x y ∂μ =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in S, H (y + t • (x - y)) ∂μ := fun y ↦ by
    have h : Measurable (Function.uncurry fun (x : E) (t : ℝ) ↦ H (y + t • (x - y))) :=
      hH.comp (by fun_prop)
    exact lintegral_lintegral_swap h.aemeasurable
  simp only [hin]
  have h2 : Measurable (Function.uncurry fun (y : E) (t : ℝ) ↦
      ∫⁻ x in S, H (y + t • (x - y)) ∂μ) := by
    have h : Measurable fun z : (E × ℝ) × E ↦ H (z.1.1 + z.1.2 • (z.2 - z.1.1)) :=
      hH.comp (by fun_prop)
    exact h.lintegral_prod_right'
  rw [lintegral_lintegral_swap h2.aemeasurable]
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in S, ∫⁻ x in S, H (y + t • (x - y)) ∂μ ∂μ ≤
      2 ^ finrank ℝ E * μ S * ∫⁻ z, H z ∂μ := fun t ht ↦ by
    have hc : ∀ G : E → E → ℝ≥0∞, (∀ y, ∫⁻ x, G y x ∂μ ≤ 2 ^ finrank ℝ E * ∫⁻ z, H z ∂μ) →
        ∫⁻ y in S, ∫⁻ x in S, G y x ∂μ ∂μ ≤ 2 ^ finrank ℝ E * μ S * ∫⁻ z, H z ∂μ := fun G hG ↦
      calc _ ≤ ∫⁻ _ in S, 2 ^ finrank ℝ E * ∫⁻ z, H z ∂μ ∂μ :=
            lintegral_mono fun y ↦ (setLIntegral_le_lintegral _ _).trans (hG y)
        _ = _ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
            ring
    rcases le_total (1 / 2) t with h | h
    · exact hc _ fun y ↦ lintegral_comp_homothety_le H y h
    · have hs : Measurable (Function.uncurry fun (y x : E) ↦ H (y + t • (x - y))) :=
        hH.comp (by fun_prop)
      rw [lintegral_lintegral_swap hs.aemeasurable]
      refine hc _ fun x ↦ ?_
      refine (lintegral_congr fun y ↦ congrArg H ?_).trans_le
        (lintegral_comp_homothety_le H x (t := 1 - t) (by linarith))
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
  calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ finrank ℝ E * μ S * ∫⁻ z, H z ∂μ :=
        setLIntegral_mono' measurableSet_Ioc key
    _ = _ := by simp

attribute [local irreducible] segmentLIntegral

/-- The averages, over the base point `x₀ ∈ B`, of the integrals over the segments from `x₀ + a` to
the points of `U`. -/
private theorem setLIntegral_segment_add_le (hH : Measurable H) {B U : Set E}
    (hB : MeasurableSet B) (hU : MeasurableSet U) (hUt : μ U ≠ ⊤) {a : E}
    (ha : ∀ x₀ ∈ B, x₀ + a ∈ U) :
    ∫⁻ x₀ in B, ∫⁻ x in U, segmentLIntegral H x (x₀ + a) ∂μ ∂μ ≤
      2 ^ finrank ℝ E * (μ U * ∫⁻ z, H z ∂μ) := by
  calc _ ≤ ∫⁻ x₀, U.indicator (fun y ↦ ∫⁻ x in U, segmentLIntegral H x y ∂μ) (x₀ + a) ∂μ := by
        rw [← lintegral_indicator hB]
        refine lintegral_mono fun x₀ ↦ ?_
        by_cases hx₀ : x₀ ∈ B
        · rw [indicator_of_mem hx₀, indicator_of_mem (ha x₀ hx₀)]
        · rw [indicator_of_notMem hx₀]
          exact bot_le
    _ = ∫⁻ y in U, ∫⁻ x in U, segmentLIntegral H x y ∂μ ∂μ := by
        rw [lintegral_add_right_eq_self (U.indicator _), lintegral_indicator hU]
    _ ≤ _ := (lintegral_lintegral_segmentLIntegral_le hH U hUt).trans_eq (mul_assoc _ _ _)

omit [μ.IsAddHaarMeasure] in
/-- The averages, over the base point `x₀ ∈ B`, of the integrals over the segments between
`x₀ + a` and `x₀ + a'`. -/
private theorem setLIntegral_segment_add_add_le [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hH : Measurable H) (B : Set E) (a a' : E) :
    ∫⁻ x₀ in B, segmentLIntegral H (x₀ + a) (x₀ + a') ∂μ ≤ ∫⁻ z, H z ∂μ :=
  (setLIntegral_le_lintegral _ _).trans_eq (lintegral_segmentLIntegral_add hH a a')

/-- The first group of terms in the choice of the base point. -/
private theorem setLIntegral_first_le (hH : Measurable H) {B U : Set E} (hB : MeasurableSet B)
    (hU : MeasurableSet U) (hUt : μ U ≠ ⊤) {N : ℕ} {q : Fin N → E}
    (hq : ∀ i, ∀ x₀ ∈ B, x₀ + q i ∈ U) (h0 : ∀ x₀ ∈ B, x₀ + 0 ∈ U) :
    ∫⁻ x₀ in B, ∑ i, (∫⁻ x in U, segmentLIntegral H x (x₀ + q i) ∂μ +
        ∫⁻ x in U, segmentLIntegral H x (x₀ + 0) ∂μ +
          μ U * segmentLIntegral H (x₀ + q i) (x₀ + 0)) ∂μ ≤
      N * ((2 ^ finrank ℝ E + 2 ^ finrank ℝ E + 1) * (μ U * ∫⁻ z, H z ∂μ)) := by
  have hJ := measurable_segmentLIntegral hH
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hUt.lt_top⟩
  have hA' : Measurable fun y ↦ ∫⁻ x in U, segmentLIntegral H x y ∂μ :=
    (hJ.comp measurable_swap).lintegral_prod_right'
  have hA : ∀ a, Measurable fun x₀ ↦ ∫⁻ x in U, segmentLIntegral H x (x₀ + a) ∂μ := fun a ↦
    hA'.comp (measurable_add_const a)
  have hP : ∀ a a', Measurable fun x₀ ↦ segmentLIntegral H (x₀ + a) (x₀ + a') := fun a a' ↦
    hJ.comp ((measurable_add_const a).prodMk (measurable_add_const a'))
  have hs : ∀ i, Measurable fun x₀ ↦ ∫⁻ x in U, segmentLIntegral H x (x₀ + q i) ∂μ +
      ∫⁻ x in U, segmentLIntegral H x (x₀ + 0) ∂μ +
        μ U * segmentLIntegral H (x₀ + q i) (x₀ + 0) := fun i ↦
    ((hA (q i)).add (hA 0)).add ((hP (q i) 0).const_mul (μ U))
  rw [lintegral_finsetSum _ fun i _ ↦ hs i]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [lintegral_add_right _ ((hP _ _).const_mul _), lintegral_add_right _ (hA 0),
    lintegral_const_mul _ (hP _ _), add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (setLIntegral_segment_add_le hH hB hU hUt (hq i))
    (setLIntegral_segment_add_le hH hB hU hUt h0))
      (mul_le_mul_right (setLIntegral_segment_add_add_le hH B _ _) _)

/-- The second group of terms in the choice of the base point. -/
private theorem setLIntegral_second_le (hH : Measurable H) (B : Set E) {N : ℕ} (q : Fin N → E) :
    ∫⁻ x₀ in B, ∑ i, ∑ j, (segmentLIntegral H (x₀ + q i) (x₀ + q j) +
        segmentLIntegral H (x₀ + q i) (x₀ + 0) + segmentLIntegral H (x₀ + q j) (x₀ + 0)) ∂μ ≤
      N * (N * (3 * ∫⁻ z, H z ∂μ)) := by
  have hJ := measurable_segmentLIntegral hH
  have hP : ∀ a a', Measurable fun x₀ ↦ segmentLIntegral H (x₀ + a) (x₀ + a') := fun a a' ↦
    hJ.comp ((measurable_add_const a).prodMk (measurable_add_const a'))
  have hs : ∀ i j, Measurable fun x₀ ↦ segmentLIntegral H (x₀ + q i) (x₀ + q j) +
      segmentLIntegral H (x₀ + q i) (x₀ + 0) + segmentLIntegral H (x₀ + q j) (x₀ + 0) :=
    fun i j ↦ ((hP _ _).add (hP _ _)).add (hP _ _)
  rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hs i j]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [lintegral_finsetSum _ fun j _ ↦ hs i j]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [lintegral_add_right _ (hP _ _), lintegral_add_right _ (hP _ _),
    show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (setLIntegral_segment_add_add_le hH B _ _)
    (setLIntegral_segment_add_add_le hH B _ _)) (setLIntegral_segment_add_add_le hH B _ _)

/-- **A good base point** `x₀ ∈ B` for the integrals over the segments between `x₀`, the points
`x₀ + q i` and the points of `U`. -/
private theorem exists_base_point (hH : Measurable H) {B U : Set E} (hB : MeasurableSet B)
    (hB0 : μ B ≠ 0) (hBt : μ B ≠ ⊤) (hU : MeasurableSet U) (hUt : μ U ≠ ⊤) {N : ℕ}
    {q : Fin N → E} (hq : ∀ i, ∀ x₀ ∈ B, x₀ + q i ∈ U) (h0 : ∀ x₀ ∈ B, x₀ + 0 ∈ U)
    (c₁ c₂ : ℝ≥0∞) :
    ∃ x₀ ∈ B, ∫⁻ x in U, (c₁ * ∑ i, (segmentLIntegral H x (x₀ + q i) +
          segmentLIntegral H x (x₀ + 0) + segmentLIntegral H (x₀ + q i) (x₀ + 0)) +
        c₂ * ∑ i, ∑ j, (segmentLIntegral H (x₀ + q i) (x₀ + q j) +
          segmentLIntegral H (x₀ + q i) (x₀ + 0) + segmentLIntegral H (x₀ + q j) (x₀ + 0))) ∂μ ≤
      (c₁ * (N * (2 ^ finrank ℝ E + 2 ^ finrank ℝ E + 1)) + c₂ * (N * (N * 3))) * μ U / μ B *
        ∫⁻ z, H z ∂μ := by
  have hJ := measurable_segmentLIntegral hH
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hUt.lt_top⟩
  have hA' : Measurable fun y ↦ ∫⁻ x in U, segmentLIntegral H x y ∂μ :=
    (hJ.comp measurable_swap).lintegral_prod_right'
  have hP : ∀ a a', Measurable fun x₀ ↦ segmentLIntegral H (x₀ + a) (x₀ + a') := fun a a' ↦
    hJ.comp ((measurable_add_const a).prodMk (measurable_add_const a'))
  have hJx : ∀ y, Measurable fun x ↦ segmentLIntegral H x y := fun y ↦
    hJ.comp (measurable_id.prodMk measurable_const)
  set g₁ : E → ℝ≥0∞ := fun x₀ ↦ ∑ i, (∫⁻ x in U, segmentLIntegral H x (x₀ + q i) ∂μ +
    ∫⁻ x in U, segmentLIntegral H x (x₀ + 0) ∂μ + μ U * segmentLIntegral H (x₀ + q i) (x₀ + 0))
  set g₂ : E → ℝ≥0∞ := fun x₀ ↦ ∑ i, ∑ j, (segmentLIntegral H (x₀ + q i) (x₀ + q j) +
    segmentLIntegral H (x₀ + q i) (x₀ + 0) + segmentLIntegral H (x₀ + q j) (x₀ + 0))
  have hg₁ : Measurable g₁ := Finset.measurable_sum _ fun i _ ↦
    ((hA'.comp (measurable_add_const _)).add (hA'.comp (measurable_add_const _))).add
      ((hP _ _).const_mul _)
  have hg₂ : Measurable g₂ := Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((hP _ _).add (hP _ _)).add (hP _ _)
  have hg : Measurable fun x₀ ↦ c₁ * g₁ x₀ + c₂ * μ U * g₂ x₀ :=
    (hg₁.const_mul _).add (hg₂.const_mul _)
  obtain ⟨x₀, hx₀, h⟩ := exists_le_setLAverage hB0 hBt hg.aemeasurable
  refine ⟨x₀, hx₀, ?_⟩
  have e : ∫⁻ x in U, (c₁ * ∑ i, (segmentLIntegral H x (x₀ + q i) +
          segmentLIntegral H x (x₀ + 0) + segmentLIntegral H (x₀ + q i) (x₀ + 0)) +
        c₂ * g₂ x₀) ∂μ = c₁ * g₁ x₀ + c₂ * μ U * g₂ x₀ := by
    have hs : ∀ i, Measurable fun x ↦ segmentLIntegral H x (x₀ + q i) +
        segmentLIntegral H x (x₀ + 0) + segmentLIntegral H (x₀ + q i) (x₀ + 0) := fun i ↦
      ((hJx _).add (hJx _)).add_const _
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hs i),
      lintegral_finsetSum _ fun i _ ↦ hs i, setLIntegral_const, mul_right_comm]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (hJx _),
      setLIntegral_const, mul_comm (μ U)]
  refine e.trans_le (h.trans ?_)
  rw [setLAverage_eq, lintegral_add_right _ (hg₂.const_mul _), lintegral_const_mul _ hg₁,
    lintegral_const_mul _ hg₂]
  calc _ ≤ (c₁ * (N * ((2 ^ finrank ℝ E + 2 ^ finrank ℝ E + 1) * (μ U * ∫⁻ z, H z ∂μ))) +
        c₂ * μ U * (N * (N * (3 * ∫⁻ z, H z ∂μ)))) / μ B :=
      ENNReal.div_le_div_right (add_le_add
        (mul_le_mul_right (setLIntegral_first_le hH hB hU hUt hq h0) _)
        (mul_le_mul_right (setLIntegral_second_le hH B q) _)) _
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end Segment

/-! ### The inequality for smooth fields -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `PDEResLib.norm_sub_sub_skewFit_le` with extended nonnegative values. -/
theorem enorm_sub_sub_skewFit_le (w : E → E) (x₀ x : E) {δ : ℝ} (hδ : 0 < δ) :
    let p := fun i ↦ x₀ + δ • stdOrthonormalBasis ℝ E i
    let I := fun y z ↦ ‖⟪w y - w z, y - z⟫‖ₑ
    ‖w x - (w x₀ + skewFit w x₀ δ (x - x₀))‖ₑ ≤
      ENNReal.ofReal δ⁻¹ * ∑ i, (I x (p i) + I x x₀ + I (p i) x₀) +
        ENNReal.ofReal ((2 * δ ^ 2)⁻¹ * ‖x - x₀‖) *
          ∑ i, ∑ j, (I (p i) (p j) + I (p i) x₀ + I (p j) x₀) := by
  intro p I
  have h := norm_sub_sub_skewFit_le w x₀ x hδ
  dsimp only at h
  have hI : ∀ y z, I y z = ENNReal.ofReal |⟪w y - w z, y - z⟫| := fun y z ↦
    Real.eNorm_eq_ofReal_abs _
  simp only [hI]
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * δ ^ 2)⁻¹ * ‖x - x₀‖),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The norm of the strain of a field, extended by zero outside `U`. -/
private def strainInd (U : Set E) (w : E → E) : E → ℝ≥0∞ :=
  U.indicator fun z ↦ ‖HSHom.sym (HSHom.ofCLM E E (fderiv ℝ w z))‖ₑ

/-- The strain extended by zero is measurable. -/
private theorem measurable_strainInd {U : Set E} (hU : MeasurableSet U) (w : E → E) :
    Measurable (strainInd U w) := by
  refine Measurable.indicator ?_ hU
  exact (continuous_eNorm.comp
    (HSHom.sym.continuous.comp (HSHom.ofCLM E E).continuous)).measurable.comp
      (measurable_fderiv ℝ w)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a convex set of diameter at most `D`, `|⟪w x - w y, x - y⟫|` is at most `D²` times the
integral of the strain over the segment. -/
private theorem enorm_inner_sub_le_segmentLIntegral {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {D : ℝ} (hD : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ D) {w : E → E}
    (hw : ContDiffOn ℝ 1 w U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖⟪w x - w y, x - y⟫‖ₑ ≤ ENNReal.ofReal (D ^ 2) * segmentLIntegral (strainInd U w) x y := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ U := fun t ht ↦
    hconv.add_smul_sub_mem hy hx ht
  refine (enorm_inner_sub_le_lintegral_segment hU hw hseg).trans ?_
  rw [segmentLIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  rw [strainInd, indicator_of_mem (hseg t (Ioc_subset_Icc_self ht)), Real.eNorm_eq_ofReal_abs,
    ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set A := HSHom.ofCLM E E (fderiv ℝ w (y + t • (x - y)))
  have h1 : ⟪fderiv ℝ w (y + t • (x - y)) (x - y), x - y⟫ =
      ⟪HSHom.eval (x - y) (HSHom.sym A), x - y⟫ := by
    rw [HSHom.inner_eval_sym_self, HSHom.eval_ofCLM]
  rw [h1]
  calc _ ≤ ‖HSHom.eval (x - y) (HSHom.sym A)‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖HSHom.sym A‖ * ‖x - y‖ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (HSHom.norm_eval_le _ _) (norm_nonneg _)
    _ = ‖x - y‖ ^ 2 * ‖HSHom.sym A‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hD x hx y hy) 2) (norm_nonneg _)

variable [μ.IsAddHaarMeasure]

/-- **The Poincaré–Korn inequality for `C¹` fields** on convex open sets `U` of diameter at most
`D` and measure at most `M` which contain the ball `B(c, 2δ)`. The constant does not depend on
`U`. -/
theorem exists_lintegral_sub_rigidMotion_le (c : E) {δ : ℝ} (hδ : 0 < δ) (D : ℝ) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ U : Set E, IsOpen U → Convex ℝ U → ball c (2 * δ) ⊆ U → μ U ≤ M →
      (∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ D) → ∀ w : E → E, ContDiffOn ℝ 1 w U →
        ∃ R ∈ rigidMotions E, ∫⁻ x in U, ‖w x - R x‖ₑ ∂μ ≤
          C * ∫⁻ x in U, ‖HSHom.sym (HSHom.ofCLM E E (fderiv ℝ w x))‖ₑ ∂μ := by
  set n := finrank ℝ E
  set B := ball c δ
  set c₁ : ℝ≥0∞ := ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (D ^ 2)
  set c₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * δ ^ 2)⁻¹ * D) * ENNReal.ofReal (D ^ 2)
  set K : ℝ≥0∞ := c₁ * (n * (2 ^ n + 2 ^ n + 1)) + c₂ * (n * (n * 3))
  have hK : K ≠ ⊤ := by finiteness
  have hB0 : μ B ≠ 0 := (measure_ball_pos μ c hδ).ne'
  have hBt : μ B ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨K * M / μ B, ENNReal.div_lt_top (ENNReal.mul_ne_top hK hM) hB0,
    fun U hU hconv hBU hUM hD w hw ↦ ?_⟩
  have hUm : MeasurableSet U := hU.measurableSet
  have hH := measurable_strainInd hUm w
  set q : Fin n → E := fun i ↦ δ • stdOrthonormalBasis ℝ E i
  have hq : ∀ i, ‖q i‖ = δ := fun i ↦ by
    rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_of_nonneg hδ.le]
  have hqU : ∀ i, ∀ x₀ ∈ B, x₀ + q i ∈ U := fun i x₀ hx₀ ↦ hBU (by
    rw [mem_ball_iff_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hq, two_mul]
    exact add_lt_add_left (mem_ball_iff_norm.1 hx₀) δ)
  have h0U : ∀ x₀ ∈ B, x₀ + 0 ∈ U := fun x₀ hx₀ ↦ by
    rw [add_zero]
    exact hBU (ball_subset_ball (by linarith) hx₀)
  obtain ⟨x₀, hx₀, hg⟩ := exists_base_point (μ := μ) hH measurableSet_ball hB0 hBt hUm
    (ne_top_of_le_ne_top hM hUM) hqU h0U c₁ c₂
  refine ⟨_, fit_mem_rigidMotions w x₀ δ, ?_⟩
  have hx₀U : x₀ ∈ U := by simpa using h0U x₀ hx₀
  have hI : ∀ {x y}, x ∈ U → y ∈ U → ‖⟪w x - w y, x - y⟫‖ₑ ≤
      ENNReal.ofReal (D ^ 2) * segmentLIntegral (strainInd U w) x y :=
    fun hx hy ↦ enorm_inner_sub_le_segmentLIntegral hU hconv hD hw hx hy
  refine (setLIntegral_mono' hUm fun x hx ↦ ?_).trans (hg.trans ?_)
  · refine (enorm_sub_sub_skewFit_le w x₀ x hδ).trans ?_
    have hDx : ENNReal.ofReal ((2 * δ ^ 2)⁻¹ * ‖x - x₀‖) ≤
        ENNReal.ofReal ((2 * δ ^ 2)⁻¹ * D) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hD x hx x₀ hx₀U) (by positivity))
    simp only [add_zero]
    refine add_le_add ?_ ?_
    · rw [mul_assoc, Finset.mul_sum (a := ENNReal.ofReal (D ^ 2))]
      refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (hI hx (hqU i x₀ hx₀)) (hI hx hx₀U))
        (hI (hqU i x₀ hx₀) hx₀U)
    · rw [mul_assoc, Finset.mul_sum (a := ENNReal.ofReal (D ^ 2))]
      refine mul_le_mul' hDx (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (hI (hqU i x₀ hx₀) (hqU j x₀ hx₀))
        (hI (hqU i x₀ hx₀) hx₀U)) (hI (hqU j x₀ hx₀) hx₀U)
  · rw [strainInd, lintegral_indicator hUm]
    exact mul_le_mul_left (ENNReal.div_le_div_right (mul_le_mul_right hUM _) _) _

/-! ### Mollification -/

variable {Ω : Opens E} {u : E → E}

/-- **Mollification does not increase the strain**: `|E(ρ ⋆ u)|(Ω_ε) ≤ |Eu|(Ω)`. -/
theorem strainVariation_normed_convolution_le (hu : IntegrableOn u Ω μ)
    (φ : ContDiffBump (0 : E)) :
    strainVariation μ (shrinkOpens Ω φ.rOut)
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) ≤ strainVariation μ Ω u := by
  have hmΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hloc : LocallyIntegrableOn u Ω μ := hu.locallyIntegrableOn
  set f := (Ω : Set E).indicator u
  have hf : Integrable f μ := (integrable_indicator_iff hmΩ).2 hu
  have hks := support_normed_subset_closedBall (μ := μ) φ
  have hw : LocallyIntegrableOn (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u)
      (shrinkOpens Ω φ.rOut) μ :=
    (contDiffOn_normed_convolution φ hloc).continuousOn.locallyIntegrableOn
      (shrinkOpens Ω φ.rOut).isOpen.measurableSet
  refine (strainVariation_le_iff hw).2 fun Φ hΦs hΦ1 ↦ ?_
  have hsub : cthickening φ.rOut (tsupport Φ) ⊆ Ω := by
    rw [Φ.hasCompactSupport.isCompact.cthickening_eq_biUnion_closedBall φ.rOut_pos.le]
    exact iUnion₂_subset fun x hx ↦ Φ.tsupport_subset hx
  let Φ' : 𝓓(Ω, HSHom E E) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport,
    Φ.tsupport_subset.trans (shrinkOpens_le φ.rOut_pos.le)⟩
  set Ψ := mollifyTest (μ := μ) φ Φ' hsub
  have hΨs : ∀ x, HSHom.transpose (Ψ x) = Ψ x := fun x ↦ by
    change HSHom.transpose ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Φ) x) =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Φ) x
    have hi := (Φ.hasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.integrable_normed (μ := μ)).locallyIntegrable Φ.continuous x).integrable
    rw [convolution_def, ← ContinuousLinearMap.integral_comp_comm _ hi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.lsmul_apply, map_smul, hΦs]
  have hΨ1 : ∀ x, ‖Ψ x‖ ≤ 1 :=
    norm_normed_convolution_le_of_ae_le (μ := μ) φ (.of_forall hΦ1)
  have h1 := (strainVariation_le_iff hloc).1 le_rfl Ψ hΨs hΨ1
  have h2 := integral_inner_normed_convolution_fieldDiv (μ := μ) φ hf Φ' hsub
  have h3 : ∫ x in shrinkOpens Ω φ.rOut,
      ⟪(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x, fieldDiv Φ x⟫ ∂μ =
        ∫ x in Ω, ⟪u x, fieldDiv Ψ x⟫ ∂μ := by
    rw [← integral_indicator hmΩ]
    refine Eq.trans ?_ (h2.trans (integral_congr_ae (.of_forall fun x ↦ ?_)))
    · rw [← integral_indicator (shrinkOpens Ω φ.rOut).isOpen.measurableSet]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (shrinkOpens Ω φ.rOut : Set E)
      · dsimp only
        rw [indicator_of_mem hx, convolution_eq_of_eqOn (ContinuousLinearMap.lsmul ℝ ℝ) hks
          (g := f) fun y hy ↦ (indicator_of_mem (hx hy) u).symm]
        rfl
      · have h0 : fieldDiv Φ x = 0 := by
          rw [← divTest_apply]
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((divTest Φ).tsupport_subset h)
        dsimp only
        rw [indicator_of_notMem hx, show (fieldDiv Φ' x : E) = 0 from h0, inner_zero_right]
    · dsimp only [f]
      by_cases hx : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_left]
  rw [h3]
  exact h1

/-! ### Bounded sequences of rigid motions -/

omit [μ.IsAddHaarMeasure] in
/-- A sequence of infinitesimal rigid motions which is bounded in `L¹` of a ball has a subsequence
which converges in `L¹` on every compact set to an infinitesimal rigid motion. -/
theorem exists_subseq_tendsto_rigidMotions [μ.IsAddHaarMeasure] {R : ℕ → E → E}
    (hR : ∀ j, R j ∈ rigidMotions E) {c : E} {r : ℝ} (hr : 0 < r) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ j, eLpNorm (R j) 1 (μ.restrict (closedBall c r)) ≤ M) :
    ∃ R' ∈ rigidMotions E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K, IsCompact K →
      Tendsto (fun j ↦ eLpNorm (R (φ j) - R') 1 (μ.restrict K)) atTop (𝓝 0) := by
  set L := rigidMotionsToLp μ (isCompact_closedBall c r)
  have hLi : Function.Injective L := fun f g hfg ↦ by
    have h1 := (MemLp.toLp_eq_toLp_iff
      (memLp_of_mem_rigidMotions (isCompact_closedBall c r) f.property)
      (memLp_of_mem_rigidMotions (isCompact_closedBall c r) g.property)).1 hfg
    exact Subtype.ext (eq_of_mem_rigidMotions_of_eqOn_ball f.property g.property hr
      (Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall h1)
        isOpen_ball (contDiff_of_mem_rigidMotions (n := 0) f.property).continuous.continuousOn
        (contDiff_of_mem_rigidMotions (n := 0) g.property).continuous.continuousOn))
  set e := LinearEquiv.ofInjective L hLi
  have : ProperSpace (LinearMap.range L) := FiniteDimensional.proper ℝ _
  have hbd : ∀ j, e ⟨R j, hR j⟩ ∈ closedBall (0 : LinearMap.range L) M.toReal := fun j ↦ by
    rw [mem_closedBall_zero_iff]
    change ‖(memLp_of_mem_rigidMotions (isCompact_closedBall c r) (hR j)).toLp‖ ≤ _
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hM (hb j)
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hbd
  refine ⟨e.symm z, (e.symm z).property, φ, hφ, fun K hK ↦ ?_⟩
  have hc : Continuous (rigidMotionsToLp μ hK ∘ₗ e.symm.toLinearMap) :=
    LinearMap.continuous_of_finiteDimensional _
  have h1 := (hc.tendsto z).comp hz
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j ↦ R (φ j))
    (fun j ↦ memLp_of_mem_rigidMotions hK (hR _)) _
    (memLp_of_mem_rigidMotions hK (e.symm z).property)).1 (h1.congr fun j ↦ ?_)
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rfl

/-! ### The inequality in `BD` -/

/-- **The Poincaré–Korn inequality in `BD`**: on a bounded convex open set `Ω` there is `C < ∞` such
that every `u ∈ BD(Ω)` has an infinitesimal rigid motion `R x = A x + b`, `A` antisymmetric, with
`‖u - R‖_{L¹(Ω)} ≤ C |Eu|(Ω)`. -/
theorem MemBD.exists_eLpNorm_sub_rigidMotion_le (hconv : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : E → E, MemBD μ Ω u → ∃ R ∈ rigidMotions E,
      eLpNorm (u - R) 1 (μ.restrict Ω) ≤ C * strainVariation μ Ω u := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨c, hc⟩
  · exact ⟨0, ENNReal.zero_lt_top, fun u _ ↦ ⟨0, zero_mem _, by simp [hΩe]⟩⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen c hc
  obtain ⟨D, hD⟩ := isBounded_iff.1 hb
  set δ := r / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC, hmain⟩ := exists_lintegral_sub_rigidMotion_le (μ := μ) c hδ D
    (hb.measure_lt_top (μ := μ)).ne
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hui : IntegrableOn u Ω μ := memLp_one_iff_integrable.1 hu.1
  have hloc : LocallyIntegrableOn u Ω μ := hu.locallyIntegrableOn
  set V := strainVariation μ Ω u
  have hV : V ≠ ⊤ := hu.2.ne
  have hCV : C * V ≠ ⊤ := ENNReal.mul_ne_top hC.ne hV
  set K₀ := closedBall c (2 * δ)
  have hK₀ : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀Ω : K₀ ⊆ Ω := (closedBall_subset_ball (by simp only [δ]; linarith)).trans hrΩ
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set w : ℕ → E → E := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have hconvK : ∀ K, IsCompact K → K ⊆ (Ω : Set E) →
      Tendsto (fun j ↦ eLpNorm (w j - u) 1 (μ.restrict K)) atTop (𝓝 0) := fun K hK hKΩ ↦
    tendsto_eLpNorm_restrict_normed_convolution_sub
      (μ := μ) hK hKΩ hφ le_rfl ENNReal.one_ne_top hu.1
  have hwm : ∀ j K, IsCompact K → K ⊆ shrinkOpens Ω (φ j).rOut →
      AEStronglyMeasurable (w j) (μ.restrict K) := fun j K hK hKj ↦
    ((contDiffOn_normed_convolution (φ j) hloc).continuousOn.mono hKj).aestronglyMeasurable
      hK.measurableSet
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hφ.eventually
    (hK₀.eventually_subset_shrinkOpens hK₀Ω)).and
      ((hconvK K₀ hK₀ hK₀Ω).eventually (Iic_mem_nhds zero_lt_one)))
  -- the inequality for the mollifications
  have hrig : ∀ j, ∃ R ∈ rigidMotions E,
      ∫⁻ x in shrinkOpens Ω (φ (j + N)).rOut, ‖w (j + N) x - R x‖ₑ ∂μ ≤ C * V := fun j ↦ by
    have hj := (hN (j + N) (Nat.le_add_left _ _)).1
    have hle : shrinkOpens Ω (φ (j + N)).rOut ≤ Ω := shrinkOpens_le (φ (j + N)).rOut_pos.le
    have hcd : ContDiffOn ℝ 1 (w (j + N)) (shrinkOpens Ω (φ (j + N)).rOut) :=
      (contDiffOn_normed_convolution (φ (j + N)) hloc).of_le (by simp)
    obtain ⟨R, hR, h⟩ := hmain _ (shrinkOpens Ω (φ (j + N)).rOut).isOpen
      (convex_shrinkOpens hconv _) (ball_subset_closedBall.trans hj) (measure_mono hle)
      (fun x hx y hy ↦ by rw [← dist_eq_norm]; exact hD (hle hx) (hle hy)) _ hcd
    refine ⟨R, hR, h.trans (mul_le_mul_right ?_ C)⟩
    rw [← (hasWeakFDeriv_of_contDiffOn hcd).strainVariation_eq]
    exact strainVariation_normed_convolution_le hui _
  choose R hR hRe using hrig
  have hRK : ∀ j K, IsCompact K → K ⊆ shrinkOpens Ω (φ (j + N)).rOut →
      eLpNorm (w (j + N) - R j) 1 (μ.restrict K) ≤ C * V := fun j K hK hKj ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hwm _ K hK hKj).sub
      (memLp_of_mem_rigidMotions hK (hR j)).aestronglyMeasurable)]
    exact (lintegral_mono_set hKj).trans (hRe j)
  -- a limit of the rigid motions
  have hbd : ∀ j, eLpNorm (R j) 1 (μ.restrict K₀) ≤
      eLpNorm u 1 (μ.restrict Ω) + 1 + C * V := fun j ↦ by
    have hj := hN (j + N) (Nat.le_add_left _ _)
    have e : R j = u + (w (j + N) - u) - (w (j + N) - R j) := by abel
    calc eLpNorm (R j) 1 (μ.restrict K₀)
        = eLpNorm (u + (w (j + N) - u) - (w (j + N) - R j)) 1 (μ.restrict K₀) := by rw [← e]
      _ ≤ _ := (eLpNorm_sub_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
          (add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hK₀Ω le_rfl)) hj.2))
            (hRK j K₀ hK₀ hj.1))
  obtain ⟨R', hR', ψ, hψ, hlim⟩ := exists_subseq_tendsto_rigidMotions (μ := μ) hR
    (mul_pos two_pos hδ) (by finiteness [hu.1.eLpNorm_ne_top]) hbd
  refine ⟨R', hR', ?_⟩
  -- the inequality on compact subsets
  have hKle : ∀ K, IsCompact K → K ⊆ (Ω : Set E) → eLpNorm (u - R') 1 (μ.restrict K) ≤ C * V := by
    intro K hK hKΩ
    have ht : Tendsto (fun j ↦ ψ j + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have h1 := ((hconvK K hK hKΩ).comp ht).add ((hlim K hK).add_const (C * V))
    rw [zero_add, zero_add] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [ht.eventually (hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ))] with j hj
    have e : u - R' = -(w (ψ j + N) - u) + ((R (ψ j) - R') + (w (ψ j + N) - R (ψ j))) := by abel
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add (eLpNorm_neg _ _ _).le ?_)
    exact (eLpNorm_add_le le_rfl).trans (add_le_add le_rfl (hRK (ψ j) K hK hj))
  -- exhaustion
  obtain ⟨F, hFc, hFΩ, hFU, hFm⟩ := Ω.isOpen.exists_iUnion_isClosed
  have hR'm : AEStronglyMeasurable R' μ :=
    (contDiff_of_mem_rigidMotions (n := 0) hR').continuous.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hui.aestronglyMeasurable.sub hR'm.restrict), ← hFU,
    setLIntegral_iUnion_of_directed _ hFm.directed_le]
  refine iSup_le fun k ↦ ?_
  have hFk : IsCompact (F k) := isCompact_of_isClosed_isBounded (hFc k) (hb.subset (hFΩ k))
  rw [← eLpNorm_one_eq_lintegral_eNorm
    ((hui.mono_set (hFΩ k)).aestronglyMeasurable.sub hR'm.restrict)]
  exact hKle (F k) hFk (hFΩ k)

end PDEResLib

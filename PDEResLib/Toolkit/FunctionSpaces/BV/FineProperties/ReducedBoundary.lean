import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Measure
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Basic

/-!
# The reduced boundary of a set of finite perimeter

Let `A` be a set of finite perimeter in `Ω`, that is `1_A ∈ BV(Ω)`, with gradient measure `D1_A = σ
|D1_A|`. A unit vector `ν` is the **measure theoretic inner normal** of `A` at `x` if `D1_A(B_r(x))
/ |D1_A|(B_r(x)) → ν` as `r → 0`; the points of `Ω` with such a normal form the **reduced boundary**
of `A` (De Giorgi; Ambrosio–Fusco–Pallara, Definition 3.54).

## Main definitions

* `PDEResLib.perimeterMeasure μ Ω A`: the measure `|D1_A|`.
* `PDEResLib.HasInnerNormal μ Ω A x ν`, `PDEResLib.reducedBoundary μ Ω A`.

## Main results

* `PDEResLib.perimeterMeasure_apply_of_isOpen`: `|D1_A|(V) = P(A; V ∩ Ω)` for open `V`.
* `PDEResLib.perimeterMeasure_compl_set`: `A` and its complement have the same perimeter measure.
* `PDEResLib.perimeterMeasure_compl_reducedBoundary`: `|D1_A|` is concentrated on the reduced
  boundary.
* `PDEResLib.HasInnerNormal.eventually_le_setIntegral`: near a point of the reduced boundary,
  `(1 - ε) |D1_A|(B_r) ≤ ν · D1_A(B_r)`.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E} {A : Set E} {x ν ν' : E}

/-- The **perimeter measure** `|D1_A|` of `A` in `Ω`. -/
def perimeterMeasure (μ : Measure E) (Ω : Opens E) (A : Set E) : Measure E :=
  variationMeasure μ Ω (A.indicator fun _ ↦ (1 : ℝ))

section Measure

variable [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- The perimeter measure of an open set `V` is the perimeter of `A` in `V ∩ Ω`. -/
theorem perimeterMeasure_apply_of_isOpen [IsFiniteMeasureOnCompacts μ]
    (hA : NullMeasurableSet A (μ.restrict Ω)) (V : Opens E) :
    perimeterMeasure μ Ω A V = perimeter μ (V ⊓ Ω) A :=
  variationMeasure_apply_of_isOpen (locallyIntegrableOn_indicator_one hA) V

omit [μ.IsAddHaarMeasure] in
/-- The perimeter measure is finite if the perimeter is. -/
theorem isFiniteMeasure_perimeterMeasure [IsFiniteMeasureOnCompacts μ]
    (hA : NullMeasurableSet A (μ.restrict Ω))
    (hP : perimeter μ Ω A < ⊤) : IsFiniteMeasure (perimeterMeasure μ Ω A) :=
  (isFiniteMeasure_variationMeasure_iff (locallyIntegrableOn_indicator_one hA)).2 hP

/-- **A set and its complement have the same perimeter measure.** -/
theorem perimeterMeasure_compl_set (hA : NullMeasurableSet A (μ.restrict Ω))
    (hP : perimeter μ Ω A < ⊤) : perimeterMeasure μ Ω Aᶜ = perimeterMeasure μ Ω A := by
  have := isFiniteMeasure_perimeterMeasure hA hP
  have := isFiniteMeasure_perimeterMeasure hA.compl (by rwa [perimeter_compl hA])
  refine Measure.OuterRegular.ext_isOpen fun V hV ↦ ?_
  have h1 := perimeterMeasure_apply_of_isOpen hA ⟨V, hV⟩
  have h2 := perimeterMeasure_apply_of_isOpen hA.compl ⟨V, hV⟩
  rw [Opens.coe_mk] at h1 h2
  rw [h1, h2, perimeter_compl (NullMeasurableSet.mono hA (Measure.restrict_mono
    (show ((⟨V, hV⟩ ⊓ Ω : Opens E) : Set E) ⊆ Ω from inter_subset_right) le_rfl))]

omit [μ.IsAddHaarMeasure] in
/-- The perimeter measure is local. -/
theorem perimeterMeasure_restrict (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) (h : Ω' ≤ Ω) :
    (perimeterMeasure μ Ω A).restrict Ω' = perimeterMeasure μ Ω' A :=
  variationMeasure_restrict hu h

end Measure

/-! ### The normal -/

/-- The unit vector `ν` is the **measure theoretic inner normal** of `A` at `x`: the perimeter
measure of all balls `B_r(x)` is positive and `D1_A(B_r(x)) / |D1_A|(B_r(x)) → ν`. -/
def HasInnerNormal (μ : Measure E) (Ω : Opens E) (A : Set E) (x ν : E) : Prop :=
  ‖ν‖ = 1 ∧ (∀ r : ℝ, 0 < r → perimeterMeasure μ Ω A (closedBall x r) ≠ 0) ∧
    Tendsto (fun r ↦ ⨍ y in closedBall x r, gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y
      ∂perimeterMeasure μ Ω A) (𝓝[>] (0 : ℝ)) (𝓝 (HSHom.ofVector E ν))

/-- The **reduced boundary** of `A` in `Ω`: the points with a measure theoretic normal. -/
def reducedBoundary (μ : Measure E) (Ω : Opens E) (A : Set E) : Set E :=
  {x | x ∈ Ω ∧ ∃ ν, HasInnerNormal μ Ω A x ν}

/-- The normal is unique. -/
theorem HasInnerNormal.unique (h : HasInnerNormal μ Ω A x ν) (h' : HasInnerNormal μ Ω A x ν') :
    ν = ν' :=
  (HSHom.ofVector E).injective (tendsto_nhds_unique h.2.2 h'.2.2)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The functional `⟪v, ·⟫` as an element of rank one. -/
theorem HSHom.ofVector_eq_tensor (v : E) : HSHom.ofVector E v = HSHom.tensor v (1 : ℝ) :=
  HSHom.ext_eval fun w ↦ by rw [HSHom.eval_ofVector, HSHom.eval_tensor, smul_eq_mul, mul_one]

/-- **The perimeter measure is concentrated on the reduced boundary.** -/
theorem perimeterMeasure_compl_reducedBoundary (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    perimeterMeasure μ Ω A (reducedBoundary μ Ω A)ᶜ = 0 := by
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have hΩ : ∀ᵐ x ∂perimeterMeasure μ Ω A, x ∈ Ω := mem_ae_iff.2 variationMeasure_compl
  have hi : Integrable (gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ))) (perimeterMeasure μ Ω A) :=
    hu.integrable_gradDensity
  have hn : ∀ᵐ x ∂perimeterMeasure μ Ω A,
      ‖gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) x‖ = 1 := hu.norm_gradDensity
  change ∀ᵐ x ∂perimeterMeasure μ Ω A, x ∈ reducedBoundary μ Ω A
  filter_upwards [hΩ, hn, (Besicovitch.vitaliFamily
      (perimeterMeasure μ Ω A)).ae_tendsto_average hi.locallyIntegrable,
    (Besicovitch.vitaliFamily (perimeterMeasure μ Ω A)).ae_eventually_measure_pos]
    with x hxΩ hx1 hx2 hx3
  have ht := Besicovitch.tendsto_filterAt (perimeterMeasure μ Ω A) x
  refine ⟨hxΩ, (HSHom.ofVector E).symm (gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) x), ?_,
    fun r hr ↦ ?_, ?_⟩
  · rw [← HSHom.norm_ofVector, ContinuousLinearEquiv.apply_symm_apply, hx1]
  · obtain ⟨s, hs1, hs2⟩ := ((ht.eventually hx3).and (Ioo_mem_nhdsGT hr)).exists
    exact (hs1.trans_le (measure_mono (closedBall_subset_closedBall hs2.2.le))).ne'
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hx2.comp ht

/-- Near a point of the reduced boundary the normal component of the gradient carries almost all the
perimeter: `(1 - ε) |D1_A|(B_r) ≤ ν · D1_A(B_r)` for small `r`. -/
theorem HasInnerNormal.eventually_le_setIntegral (h : HasInnerNormal μ Ω A x ν)
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 - ε) * (perimeterMeasure μ Ω A).real (closedBall x r) ≤
      ∫ y in closedBall x r, ⟪gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y,
        HSHom.tensor ν (1 : ℝ)⟫ ∂perimeterMeasure μ Ω A := by
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have hi : Integrable (gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ))) (perimeterMeasure μ Ω A) :=
    hu.integrable_gradDensity
  have h1 := h.2.2.inner (𝕜 := ℝ) (tendsto_const_nhds (x := HSHom.ofVector E ν))
  rw [real_inner_self_eq_norm_sq, HSHom.norm_ofVector, h.1, one_pow] at h1
  filter_upwards [h1.eventually_const_lt (show 1 - ε < 1 by linarith), self_mem_nhdsWithin]
    with r hr hr0
  have hpos : 0 < (perimeterMeasure μ Ω A).real (closedBall x r) :=
    ENNReal.toReal_pos (h.2.1 r hr0) (measure_ne_top _ _)
  rw [setAverage_eq, real_inner_smul_left, ← div_eq_inv_mul, lt_div_iff₀ hpos] at hr
  refine hr.le.trans (le_of_eq ?_)
  rw [real_inner_comm, ← integral_inner hi.integrableOn]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only
    rw [real_inner_comm, HSHom.ofVector_eq_tensor])

end PDEResLib

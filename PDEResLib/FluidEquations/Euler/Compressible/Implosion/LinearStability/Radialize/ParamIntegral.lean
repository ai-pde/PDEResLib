import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth parametric integrals over a compact parameter space

Let `G` be a compact (second countable) space with a finite measure `μ`, `j : G → M` continuous
into a normed space, and `Φ : P × M → F` jointly `C^∞` (`P` proper, e.g. `ℝ³`). Then
`I(q) = ∫_G Φ(q, j g) dμ(g)` is `C^∞` and every derivative is computed under the integral sign:

* `CompactParam.integrable_of_continuous` — continuous functions on `G` are `μ`-integrable;
* `CompactParam.hasFDerivAt_integral`, `fderiv_integral` — `DI(q) = ∫ D_q Φ(q, j g) dμ`;
* `CompactParam.contDiff_integral` — `I ∈ C^∞`;
* `CompactParam.iteratedFDeriv_integral` — `DⁿI(q) = ∫ Dⁿ_q Φ(q, j g) dμ`.

This is the regularity tool behind the rotation average of `Radialize/Average.lean` (`G` the
orthogonal group with its Haar measure, `M = ℝ³ →L ℝ³`). The domination argument is the standard
one for parametric integrals over a bounded parameter set, adapted here to a compact parameter
space.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion.LinearStability.CompactParam

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [SecondCountableTopology G] {μ : Measure G} [IsFiniteMeasure μ]
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {j : G → M}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

omit [SecondCountableTopology G] in
/-- If `f` is continuous, then `f` is integrable with respect to `μ`. -/
theorem integrable_of_continuous {F : Type} [NormedAddCommGroup F] {f : G → F}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [OpensMeasurableSpace G] [SecondCountableTopology G] [NormedSpace ℝ M] [NormedSpace ℝ P]
    [MeasurableSpace G] in
/-- A continuous `Ψ` is bounded on `closedBall q₀ 1 × j(G)`. -/
theorem exists_bound {F : Type} [NormedAddCommGroup F] (hj : Continuous j) {Ψ : P × M → F}
    (hΨ : Continuous Ψ) (q₀ : P) : ∃ C, 0 ≤ C ∧ ∀ q ∈ closedBall q₀ 1, ∀ g, ‖Ψ (q, j g)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall q₀ 1).prod
    (isCompact_range hj)).exists_bound_of_continuousOn hΨ.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun q hq g ↦
    (hC (q, j g) ⟨hq, mem_range_self g⟩).trans (le_max_left _ _)⟩

omit [CompactSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G] [NormedSpace ℝ M]
  [NormedSpace ℝ P] [ProperSpace P] [MeasurableSpace G] in
/-- If `j` is continuous and `Ψ` is continuous, then the map `fun g ↦ Ψ (q, j g)` is continuous.
-/
theorem continuous_comp {F : Type} [NormedAddCommGroup F] (hj : Continuous j) {Ψ : P × M → F}
    (hΨ : Continuous Ψ) (q : P) : Continuous fun g ↦ Ψ (q, j g) :=
  hΨ.comp (continuous_const.prodMk hj)

omit [NormedSpace ℝ M] [NormedSpace ℝ P] in
/-- **Continuity of the parametric integral.** -/
theorem continuous_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hj : Continuous j)
    {Φ : P × M → F} (hΦ : Continuous Φ) : Continuous fun q ↦ ∫ g, Φ (q, j g) ∂μ := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  obtain ⟨C, -, hC⟩ := exists_bound hj hΦ q₀
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun q ↦ (continuous_comp hj hΦ q).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds q₀ one_pos] with q hq
    exact Eventually.of_forall fun g ↦ hC q hq g
  · exact Eventually.of_forall fun g ↦
      (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt

omit [ProperSpace P] in
/-- The norm of `ContinuousLinearMap.inl ℝ P M` is bounded above by `1`. -/
theorem norm_inl_le_one : ‖ContinuousLinearMap.inl ℝ P M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, one_mul]
    exact max_le le_rfl (norm_nonneg v)

omit [ProperSpace P] in
/-- If `Φ` is differentiable, then the Fréchet derivative of `fun y ↦ Φ (y, a)` at `q` equals
`(fderiv ℝ Φ (q, a)).comp (ContinuousLinearMap.inl ℝ P M)`. -/
theorem fderiv_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : P × M → F}
    (hΦ : Differentiable ℝ Φ) (q : P) (a : M) :
    fderiv ℝ (fun y ↦ Φ (y, a)) q = (fderiv ℝ Φ (q, a)).comp (ContinuousLinearMap.inl ℝ P M) :=
  ((hΦ (q, a)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q a)).fderiv

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **Differentiation under the integral sign** over a compact parameter space. -/
theorem hasFDerivAt_integral (hj : Continuous j) {Φ : P × M → F} (hΦ : ContDiff ℝ 1 Φ) (q₀ : P) :
    HasFDerivAt (fun q ↦ ∫ g, Φ (q, j g) ∂μ)
      (∫ g, (fderiv ℝ Φ (q₀, j g)).comp (ContinuousLinearMap.inl ℝ P M) ∂μ) q₀ := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hΦ' : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_bound hj hΦ' q₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q g ↦ Φ (q, j g))
    (F' := fun q g ↦ (fderiv ℝ Φ (q, j g)).comp (ContinuousLinearMap.inl ℝ P M))
    (bound := fun _ ↦ C) (closedBall_mem_nhds q₀ one_pos) ?_ ?_ ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun q ↦ (continuous_comp hj hΦ.continuous q).aestronglyMeasurable
  · exact integrable_of_continuous (continuous_comp hj hΦ.continuous q₀)
  · exact ((continuous_comp hj hΦ' q₀).clm_comp continuous_const).aestronglyMeasurable
  · refine Eventually.of_forall fun g q hq ↦ ?_
    calc ‖(fderiv ℝ Φ (q, j g)).comp (ContinuousLinearMap.inl ℝ P M)‖
        ≤ ‖fderiv ℝ Φ (q, j g)‖ * ‖ContinuousLinearMap.inl ℝ P M‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul (hC q hq g) norm_inl_le_one (norm_nonneg _) hC0
      _ = C := mul_one C
  · exact Eventually.of_forall fun g q _ ↦
      (hΦd (q, j g)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q (j g))

omit [CompleteSpace F] in
/-- If `j` is continuous and `Φ` is continuously differentiable, then the Fréchet derivative of
`(fun q ↦ ∫ g, Φ (q, j g) ∂μ)` at `q` is the integral `∫ g, fderiv ℝ (fun y ↦ Φ (y, j g)) q ∂μ`.
-/
theorem fderiv_integral (hj : Continuous j) {Φ : P × M → F} (hΦ : ContDiff ℝ 1 Φ) (q : P) :
    fderiv ℝ (fun q ↦ ∫ g, Φ (q, j g) ∂μ) q = ∫ g, fderiv ℝ (fun y ↦ Φ (y, j g)) q ∂μ := by
  rw [(hasFDerivAt_integral hj hΦ q).fderiv]
  simp only [fderiv_slice (hΦ.differentiable one_ne_zero)]

omit [ProperSpace P] [CompleteSpace F] in
/-- The `n`-th partial derivative in `q` as a function of `(q, a)`. -/
theorem iteratedFDeriv_slice {Φ : P × M → F} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) (q : P) (a : M) :
    iteratedFDeriv ℝ n (fun y ↦ Φ (y, a)) q =
      (iteratedFDeriv ℝ n Φ (q, a)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ P M) := by
  have e : (fun y ↦ Φ (y, a)) = (fun z ↦ Φ (z + ((0 : P), a))) ∘
      (ContinuousLinearMap.inl ℝ P M) := by
    funext y; simp
  have hc : ContDiff ℝ ∞ fun z ↦ Φ (z + ((0 : P), a)) :=
    hΦ.comp (contDiff_id.add contDiff_const)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc q (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

omit [ProperSpace P] [CompleteSpace F] in
/-- If `Φ` is smooth, then `fun p : P × M ↦ iteratedFDeriv ℝ n (fun y ↦ Φ (y, p.2)) p.1` is
smooth. -/
theorem contDiff_slice_iter {Φ : P × M → F} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) :
    ContDiff ℝ ∞ fun p : P × M ↦ iteratedFDeriv ℝ n (fun y ↦ Φ (y, p.2)) p.1 := by
  simp only [iteratedFDeriv_slice hΦ]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ P M)).contDiff.comp
      (hΦ.iteratedFDeriv_right (m := ∞) (i := n) (by exact_mod_cast le_top))

/-- **Iterated derivatives under the integral sign.** -/
theorem iteratedFDeriv_integral (hj : Continuous j) {Φ : P × M → F} (hΦ : ContDiff ℝ ∞ Φ)
    (n : ℕ) : iteratedFDeriv ℝ n (fun q ↦ ∫ g, Φ (q, j g) ∂μ) =
      fun q ↦ ∫ g, iteratedFDeriv ℝ n (fun y ↦ Φ (y, j g)) q ∂μ := by
  induction n with
  | zero =>
    funext q
    rw [iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ P F).symm.toLinearIsometry.integral_comp_comm
      _).symm
  | succ n ih =>
    funext q
    have hD := contDiff_slice_iter hΦ n
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      fderiv_integral hj (Φ := fun p : P × M ↦ iteratedFDeriv ℝ n (fun y ↦ Φ (y, p.2)) p.1)
        (hD.of_le (by exact_mod_cast le_top)) q]
    refine (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := P →L[ℝ] (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ P) F))
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ P) F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ P) F).symm.toLinearIsometry
        (fun g ↦ fderiv ℝ (iteratedFDeriv ℝ n (fun y ↦ Φ (y, j g))) q)).symm.trans ?_
    congr 1

/-- If `j` is continuous and `Φ` is smooth, then the map `fun q ↦ ∫ g, Φ (q, j g) ∂μ` is smooth.
-/
theorem contDiff_integral (hj : Continuous j) {Φ : P × M → F} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ fun q ↦ ∫ g, Φ (q, j g) ∂μ := by
  refine contDiff_of_differentiable_iteratedFDeriv fun m _ ↦ ?_
  rw [iteratedFDeriv_integral hj hΦ m]
  intro q
  exact (hasFDerivAt_integral hj ((contDiff_slice_iter hΦ m).of_le
    (by exact_mod_cast le_top)) q).differentiableAt

end FluidEquations.CompressibleEuler.Implosion.LinearStability.CompactParam

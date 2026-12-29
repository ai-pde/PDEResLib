import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.PrincipalValueHomogeneous
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel
import PDEResLib.Toolkit.Calculus.Integration.UnitBallVolumeSphereArea

/-!
# Radial power integrals over annuli and exterior domains

Polar-coordinate evaluation (via `PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi`) of the
integrals of `‖y‖^β` over open annuli `{s < ‖y‖ < t}` and exterior domains `{s < ‖y‖}` in a
finite-dimensional normed space `E` of dimension `d` with an additive Haar measure, together with
the elementary bounds used in Calderón–Zygmund-type Hölder estimates:

* `setIntegral_rpow_norm_annulus` — `∫_{s<|y|<t} |y|^β = σ ∫_s^t r^{d−1+β} dr`
  (`σ = volume.toSphere univ`);
* `setIntegral_rpow_norm_annulus_eq` / `setIntegral_rpow_norm_annulus_le` — for `0 < α ≤ 1`,
  `∫_{s<|y|<t} |y|^{α−d} = σ (t^α − s^α)/α ≤ σ (t − s)^α / α`;
* `integrableOn_rpow_norm_gtNorm`, `setIntegral_rpow_norm_gtNorm_eq` — for `α < 1`,
  `∫_{|y|>s} |y|^{α−d−1} = σ s^{α−1}/(1 − α)`;
* `rpow_sub_rpow_le` — `t^α − s^α ≤ (t − s)^α` for `0 ≤ s ≤ t`, `0 ≤ α ≤ 1`.

The section `EuclideanSpace` specialises to `E N = EuclideanSpace ℝ (Fin N)` (`d = N`), where
`σ = UnitSphereArea.unitSphereArea N`.

Blueprint: MIT 18.156 (S16) Pset 2, Problem 1 (near/far radial integrals).
-/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

set_option linter.unusedSectionVars false

namespace HomogeneousKernelAnnulus

/-- Subadditivity of `x ↦ x^α` on `[0, ∞)` for `0 ≤ α ≤ 1`, in the form
`t^α − s^α ≤ (t − s)^α` (`0 ≤ s ≤ t`). -/
theorem rpow_sub_rpow_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t ^ α - s ^ α ≤ (t - s) ^ α := by
  have h := NNReal.rpow_add_le_add_rpow (Real.toNNReal (t - s)) (Real.toNNReal s) hα hα1
  have h' := NNReal.coe_le_coe.mpr h
  simp only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hst),
    Real.coe_toNNReal _ hs, sub_add_cancel] at h'
  linarith

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

local notation "dim" => Module.finrank ℝ

omit [FiniteDimensional ℝ E] [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedSpace ℝ E] in
/-- `{y : E | s < ‖y‖ ∧ ‖y‖ < t}` is measurable. -/
theorem measurableSet_openAnnulus (s t : ℝ) : MeasurableSet {y : E | s < ‖y‖ ∧ ‖y‖ < t} :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [NormedSpace ℝ E] [MeasureSpace E] in
/-- The powers of the norm are continuous away from the origin. -/
theorem continuousOn_rpow_norm (β : ℝ) : ContinuousOn (fun y : E ↦ ‖y‖ ^ β) {0}ᶜ :=
  continuous_norm.continuousOn.rpow_const fun _ hy ↦ Or.inl (norm_ne_zero_iff.mpr hy)

omit [Nontrivial E] in
/-- `‖y‖^β` is integrable on every open annulus `{s < ‖y‖ < t}`, `s > 0`. -/
theorem integrableOn_rpow_norm_annulus (β : ℝ) {s t : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ β) {y | s < ‖y‖ ∧ ‖y‖ < t} :=
  (Distrib.PVHomogeneous.integrableOn_annulus (continuousOn_rpow_norm β) hs t).mono_set
    fun _ hy ↦ ⟨hy.1, hy.2.le⟩

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- The cast of `dim E - 1` to the reals. -/
theorem natCast_finrank_sub_one : ((dim E - 1 : ℕ) : ℝ) = (dim E : ℝ) - 1 := by
  rw [Nat.cast_sub (Module.finrank_pos (R := ℝ) (M := E)), Nat.cast_one]

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- The radial factor `r^{d−1} · r^β = r^{d−1+β}` for `r > 0`. -/
theorem pow_mul_rpow_eq {β r : ℝ} (hr : 0 < r) :
    r ^ (dim E - 1) * r ^ β = r ^ ((dim E : ℝ) - 1 + β) := by
  rw [Real.rpow_add hr, ← Real.rpow_natCast, natCast_finrank_sub_one (E := E)]

/-- **Polar coordinates on an annulus**: `∫_{s<|y|<t} |y|^β = σ ∫_s^t r^{d−1+β} dr`. -/
theorem setIntegral_rpow_norm_annulus (β : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ y in {y : E | s < ‖y‖ ∧ ‖y‖ < t}, ‖y‖ ^ β =
      (volume : Measure E).toSphere.real univ * ∫ r in s..t, r ^ ((dim E : ℝ) - 1 + β) := by
  rw [← integral_indicator (measurableSet_openAnnulus s t)]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
    ({y : E | s < ‖y‖ ∧ ‖y‖ < t}.indicator fun y ↦ ‖y‖ ^ β) (fun _ ↦ (1 : ℝ))
    ((Ioo s t).indicator fun r ↦ r ^ β)]
  · rw [integral_const, smul_eq_mul, mul_one]
    congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioo s t).indicator (fun r ↦ r ^ β) r
        = ∫ r in Ioi (0 : ℝ), (Ioo s t).indicator (fun r ↦ r ^ ((dim E : ℝ) - 1 + β)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioo s t
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_eq (E := E) hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioo s t, r ^ ((dim E : ℝ) - 1 + β) := by
          have hI : Ioi (0 : ℝ) ∩ Ioo s t = Ioo s t :=
            inter_eq_right.mpr fun r hr ↦ lt_trans hs hr.1
          rw [setIntegral_indicator measurableSet_Ioo, hI]
      _ = ∫ r in s..t, r ^ ((dim E : ℝ) - 1 + β) := by
          rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioo s t
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖ ∧ ‖y‖ < t} := by
        change s < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ < t
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖ ∧ ‖y‖ < t} := by
        change ¬ (s < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ < t)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-- `∫_{s<|y|<t} |y|^{α−d} = σ (t^α − s^α)/α` for `α > 0`. -/
theorem setIntegral_rpow_norm_annulus_eq {α : ℝ} (hα : 0 < α) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) :
    ∫ y in {y : E | s < ‖y‖ ∧ ‖y‖ < t}, ‖y‖ ^ (α - dim E) =
      (volume : Measure E).toSphere.real univ * ((t ^ α - s ^ α) / α) := by
  rw [setIntegral_rpow_norm_annulus (α - dim E) hs hst]
  congr 1
  have : (dim E : ℝ) - 1 + (α - dim E) = α - 1 := by ring
  rw [this, integral_rpow (Or.inl (by linarith)), sub_add_cancel]

/-- `∫_{s<|y|<t} |y|^{α−d} ≤ σ (t − s)^α / α` for `0 < α ≤ 1`. -/
theorem setIntegral_rpow_norm_annulus_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    ∫ y in {y : E | s < ‖y‖ ∧ ‖y‖ < t}, ‖y‖ ^ (α - dim E) ≤
      (volume : Measure E).toSphere.real univ * ((t - s) ^ α / α) := by
  rw [setIntegral_rpow_norm_annulus_eq hα hs hst]
  gcongr
  exact rpow_sub_rpow_le hα.le hα1 hs.le hst

/-- `‖y‖^β` is integrable on `{s < ‖y‖}` for `β < −d`, `s > 0`. -/
theorem integrableOn_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ β) {y | s < ‖y‖} := by
  rw [← integrable_indicator_iff (Distrib.PVHomogeneous.measurableSet_gtNorm s)]
  refine Distrib.PVHomogeneous.integrable_of_toSphere_mul _ (fun _ ↦ (1 : ℝ))
    ((Ioi s).indicator fun r ↦ r ^ β) ?_ (integrable_const 1) ?_
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioi s
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖} := by
        change s < ‖r • (u : E)‖
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖} := by
        change ¬ (s < ‖r • (u : E)‖)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]
  · have h1 : IntegrableOn (fun r : ℝ ↦ r ^ ((dim E : ℝ) - 1 + β)) (Ioi s) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hs
    have h2 : IntegrableOn ((Ioi s).indicator fun r : ℝ ↦ r ^ ((dim E : ℝ) - 1 + β)) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr h1).integrableOn
    refine h2.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr' : 0 < r := hr
    by_cases hmem : r ∈ Ioi s
    · simp only [indicator_of_mem hmem]
      exact (pow_mul_rpow_eq (E := E) hr').symm
    · simp [indicator_of_notMem hmem]

/-- **Polar coordinates on an exterior domain**: for `β < −d`,
`∫_{|y|>s} |y|^β = σ · (−s^{d+β}/(d+β))`. -/
theorem setIntegral_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ y in {y : E | s < ‖y‖}, ‖y‖ ^ β =
      (volume : Measure E).toSphere.real univ * (-s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β)) := by
  rw [← integral_indicator (Distrib.PVHomogeneous.measurableSet_gtNorm s)]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
    ({y : E | s < ‖y‖}.indicator fun y ↦ ‖y‖ ^ β) (fun _ ↦ (1 : ℝ))
    ((Ioi s).indicator fun r ↦ r ^ β)]
  · rw [integral_const, smul_eq_mul, mul_one]
    congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioi s).indicator (fun r ↦ r ^ β) r
        = ∫ r in Ioi (0 : ℝ), (Ioi s).indicator (fun r ↦ r ^ ((dim E : ℝ) - 1 + β)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioi s
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_eq (E := E) hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioi s, r ^ ((dim E : ℝ) - 1 + β) := by
          have hI : Ioi (0 : ℝ) ∩ Ioi s = Ioi s :=
            inter_eq_right.mpr fun r hr ↦ lt_trans hs hr
          rw [setIntegral_indicator measurableSet_Ioi, hI]
      _ = -s ^ ((dim E : ℝ) - 1 + β + 1) / ((dim E : ℝ) - 1 + β + 1) :=
          integral_Ioi_rpow_of_lt (by linarith) hs
      _ = -s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β) := by
          have : (dim E : ℝ) - 1 + β + 1 = (dim E : ℝ) + β := by ring
          rw [this]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioi s
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖} := by
        change s < ‖r • (u : E)‖
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖} := by
        change ¬ (s < ‖r • (u : E)‖)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-- `∫_{|y|>s} |y|^{α−d−1} = σ s^{α−1}/(1 − α)` for `α < 1`. -/
theorem setIntegral_rpow_norm_gtNorm_eq {α : ℝ} (hα1 : α < 1) {s : ℝ} (hs : 0 < s) :
    ∫ y in {y : E | s < ‖y‖}, ‖y‖ ^ (α - dim E - 1) =
      (volume : Measure E).toSphere.real univ * (s ^ (α - 1) / (1 - α)) := by
  rw [setIntegral_rpow_norm_gtNorm (by linarith) hs]
  congr 1
  have : (dim E : ℝ) + (α - dim E - 1) = α - 1 := by ring
  rw [this, show (1 : ℝ) - α = -(α - 1) by ring, div_neg, neg_div]

end General

/-! ### Specialisation to `EuclideanSpace ℝ (Fin N)` -/

section EuclideanSpace

open Heat UnitSphereArea

/-- The dimension of `E N` is `N`. -/
theorem finrank_E (N : ℕ) : Module.finrank ℝ (E N) = N := finrank_euclideanSpace_fin

/-- `∫_{s<|y|<t} |y|^{α−N} ≤ σ_N (t − s)^α / α` on `ℝ^N` (`N ≥ 1`, `0 < α ≤ 1`). -/
theorem setIntegral_rpow_norm_annulus_le_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ y in {y : E N | s < ‖y‖ ∧ ‖y‖ < t}, ‖y‖ ^ (α - N) ≤ unitSphereArea N * ((t - s) ^ α / α) := by
  have : Nontrivial (E N) := by
    have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : E N) ≠ 0 := by
      intro h
      have := congrArg (fun v : E N ↦ v ⟨0, by omega⟩) h
      simp at this
    exact nontrivial_of_ne _ _ h
  have := setIntegral_rpow_norm_annulus_le (E := E N) hα hα1 hs hst
  rwa [finrank_E] at this

/-- The powers of the norm are integrable on an annulus. -/
theorem integrableOn_rpow_norm_annulus_E {N : ℕ} (β : ℝ) {s t : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : E N ↦ ‖y‖ ^ β) {y | s < ‖y‖ ∧ ‖y‖ < t} := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : {y : E 0 | s < ‖y‖ ∧ ‖y‖ < t} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h
      have : ‖y‖ = 0 := by
        rw [norm_eq_zero]
        exact Subsingleton.elim _ _
      linarith
    rw [this]
    exact integrableOn_empty
  · have : Nontrivial (E N) := by
      have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : E N) ≠ 0 := by
        intro h
        have := congrArg (fun v : E N ↦ v ⟨0, by omega⟩) h
        simp at this
      exact nontrivial_of_ne _ _ h
    exact integrableOn_rpow_norm_annulus β hs

/-- `‖y‖^{α−N−1}` is integrable on `{s < ‖y‖}` for `α < 1`, `s > 0`, `N ≥ 1`. -/
theorem integrableOn_rpow_norm_gtNorm_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun y : E N ↦ ‖y‖ ^ (α - N - 1)) {y | s < ‖y‖} := by
  have : Nontrivial (E N) := by
    have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : E N) ≠ 0 := by
      intro h
      have := congrArg (fun v : E N ↦ v ⟨0, by omega⟩) h
      simp at this
    exact nontrivial_of_ne _ _ h
  refine integrableOn_rpow_norm_gtNorm (E := E N) ?_ hs
  rw [finrank_E]; linarith

/-- `∫_{|y|>s} |y|^{α−N−1} = σ_N s^{α−1}/(1 − α)` on `ℝ^N` (`N ≥ 1`, `α < 1`). -/
theorem setIntegral_rpow_norm_gtNorm_eq_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    ∫ y in {y : E N | s < ‖y‖}, ‖y‖ ^ (α - N - 1) = unitSphereArea N * (s ^ (α - 1) / (1 - α)) := by
  have : Nontrivial (E N) := by
    have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : E N) ≠ 0 := by
      intro h
      have := congrArg (fun v : E N ↦ v ⟨0, by omega⟩) h
      simp at this
    exact nontrivial_of_ne _ _ h
  have := setIntegral_rpow_norm_gtNorm_eq (E := E N) hα1 hs
  rwa [finrank_E] at this

end EuclideanSpace

end HomogeneousKernelAnnulus

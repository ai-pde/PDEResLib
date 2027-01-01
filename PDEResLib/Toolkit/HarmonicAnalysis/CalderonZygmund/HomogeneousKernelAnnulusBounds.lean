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

namespace HomogeneousKernelAnnulus

/-- Subadditivity of `x ↦ x^α` on `[0, ∞)` for `0 ≤ α ≤ 1`, in the form
`t^α − s^α ≤ (t − s)^α` (`0 ≤ s ≤ t`). -/
theorem rpow_sub_rpow_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t ^ α - s ^ α ≤ (t - s) ^ α := by
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.2 hst) hs hα hα1
  rw [sub_add_cancel] at h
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
  refine (integral_fun_norm_addHaar volume ((Ioo s t).indicator fun r ↦ r ^ β)).trans ?_
  rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← Measure.toSphere_real_apply_univ,
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
    ← inter_eq_right.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hs.le)),
    ← setIntegral_indicator measurableSet_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [smul_eq_mul, indicator_apply, mul_ite, mul_zero, pow_mul_rpow_eq (E := E) hr,
    mem_inter_iff, hr, true_and]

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
  refine (integrable_fun_norm_addHaar volume (f := (Ioi s).indicator fun r ↦ r ^ β)).2 ?_
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ ((dim E : ℝ) - 1 + β)) (Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hs
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr h1).integrableOn.congr_fun
    (fun r hr ↦ ?_) measurableSet_Ioi
  simp only [indicator_apply, smul_eq_mul, mul_ite, mul_zero, pow_mul_rpow_eq (E := E) hr]

/-- **Polar coordinates on an exterior domain**: for `β < −d`,
`∫_{|y|>s} |y|^β = σ · (−s^{d+β}/(d+β))`. -/
theorem setIntegral_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ y in {y : E | s < ‖y‖}, ‖y‖ ^ β =
      (volume : Measure E).toSphere.real univ * (-s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β)) := by
  rw [← integral_indicator (Distrib.PVHomogeneous.measurableSet_gtNorm s)]
  refine (integral_fun_norm_addHaar volume ((Ioi s).indicator fun r ↦ r ^ β)).trans ?_
  rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← Measure.toSphere_real_apply_univ,
    show (dim E : ℝ) + β = (dim E : ℝ) - 1 + β + 1 by ring,
    ← integral_Ioi_rpow_of_lt (by linarith) hs,
    ← inter_eq_right.2 (Ioi_subset_Ioi hs.le), ← setIntegral_indicator measurableSet_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [smul_eq_mul, indicator_apply, mul_ite, mul_zero, pow_mul_rpow_eq (E := E) hr,
    mem_inter_iff, hr, true_and]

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
  have : Nontrivial (E N) :=
    nontrivial_of_ne (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) 0 (by simp)
  have := setIntegral_rpow_norm_annulus_le (E := E N) hα hα1 hs hst
  rwa [finrank_E] at this

/-- `‖y‖^{α−N−1}` is integrable on `{s < ‖y‖}` for `α < 1`, `s > 0`, `N ≥ 1`. -/
theorem integrableOn_rpow_norm_gtNorm_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun y : E N ↦ ‖y‖ ^ (α - N - 1)) {y | s < ‖y‖} := by
  have : Nontrivial (E N) :=
    nontrivial_of_ne (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) 0 (by simp)
  refine integrableOn_rpow_norm_gtNorm (E := E N) ?_ hs
  rw [finrank_E]; linarith

/-- `∫_{|y|>s} |y|^{α−N−1} = σ_N s^{α−1}/(1 − α)` on `ℝ^N` (`N ≥ 1`, `α < 1`). -/
theorem setIntegral_rpow_norm_gtNorm_eq_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    ∫ y in {y : E N | s < ‖y‖}, ‖y‖ ^ (α - N - 1) = unitSphereArea N * (s ^ (α - 1) / (1 - α)) := by
  have : Nontrivial (E N) :=
    nontrivial_of_ne (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) 0 (by simp)
  have := setIntegral_rpow_norm_gtNorm_eq (E := E N) hα1 hs
  rwa [finrank_E] at this

end EuclideanSpace

end HomogeneousKernelAnnulus

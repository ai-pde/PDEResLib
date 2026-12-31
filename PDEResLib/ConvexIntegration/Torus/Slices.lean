import PDEResLib.ConvexIntegration.Torus.Integration
import PDEResLib.ConvexIntegration.Torus.SmoothNorms
import PDEResLib.ConvexIntegration.Analysis.ParametricIntegral
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averages and primitives along one coordinate

The two one-dimensional operations from which antidivergence operators on the torus are built:

* the **coordinate average** `avg j h x = ∫₀¹ h (x + t eⱼ) dt`, which is periodic, smooth when `h`
  is, commutes with derivatives (`pd_avg`), is a contraction of every `L^p(𝕋^ι)`
  (`eLpNorm_avg_le`, by Minkowski's integral inequality and translation invariance), does not
  depend on the `j`-th coordinate (`avg_add_smul_unitVec`), is idempotent and preserves the mean;
* the **coordinate primitive** `prim j h x = ∫₀^{xⱼ} h (update x j τ) dτ` (`ConvexIntegration/Torus/
  Primitive.lean`).

Here `unitVec j = eⱼ` is the `j`-th standard basis vector.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Torus

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The standard basis vector `eⱼ`. -/
abbrev unitVec (j : ι) : ι → ℝ := Pi.single j 1

omit [Fintype ι] in
/-- `unitVec j i` equals `if i = j then 1 else 0`. -/
lemma unitVec_apply (j i : ι) : unitVec j i = if i = j then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

omit [Fintype ι] in
/-- `latticePt (Pi.single j (1 : ℤ))` equals `unitVec j`. -/
lemma latticePt_single_eq_unitVec (j : ι) : latticePt (Pi.single j (1 : ℤ)) = unitVec j :=
  latticePt_single j

/-- `∫_{[0,1]} g = ∫₀¹ g` (set integral versus interval integral). -/
lemma setIntegral_Icc_eq_intervalIntegral (g : ℝ → E) :
    ∫ t in Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-! ### The coordinate average -/

/-- The average of `h` over the `j`-th coordinate: `avg j h x = ∫₀¹ h (x + t eⱼ) dt`. -/
noncomputable def avg (j : ι) (h : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  ∫ t in Icc (0 : ℝ) 1, h (x + t • unitVec j)

/-- `∫_{[0,1]} c = c`. -/
lemma integral_Icc_const [CompleteSpace E] (c : E) : ∫ _ in Icc (0 : ℝ) 1, c = c := by
  rw [integral_const]
  simp [measureReal_def]

section avg

variable {j : ι} {h f g : (ι → ℝ) → E}

/-- The integrand of `avg` as a jointly smooth function of `(x, t)`. -/
lemma contDiff_avg_integrand {k : WithTop ℕ∞} (hc : ContDiff ℝ k h) (j : ι) :
    ContDiff ℝ k fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j) :=
  hc.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))

omit [Fintype ι] [NormedSpace ℝ E] in
/-- If `h` is continuous, then `fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j)` is continuous.
-/
lemma continuous_avg_integrand (hc : Continuous h) (j : ι) :
    Continuous fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j) :=
  hc.comp (continuous_fst.add (continuous_snd.smul continuous_const))

omit [Fintype ι] in
/-- If `h` is periodic, then `Torus.avg j h` is periodic. -/
theorem IsPeriodic.avg (hh : IsPeriodic h) (j : ι) : IsPeriodic (Torus.avg j h) := fun m x ↦ by
  unfold Torus.avg
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [add_right_comm, hh m]

/-- If `h` is of differentiability order `k`, then `avg j h` is of differentiability order `k`. -/
theorem contDiff_avg {k : ℕ} (hc : ContDiff ℝ k h) (j : ι) : ContDiff ℝ k (avg j h) :=
  ParametricIntegral.contDiff_integral_Icc (contDiff_avg_integrand hc j)

/-- If `h` is smooth, then `avg j h` is smooth. -/
theorem contDiff_avg_smooth (hc : ContDiff ℝ ∞ h) (j : ι) : ContDiff ℝ ∞ (avg j h) :=
  ParametricIntegral.contDiff_integral_Icc_smooth (contDiff_avg_integrand hc j)

omit [Fintype ι] in
/-- If `h` is continuous, then `avg j h` is continuous. -/
theorem continuous_avg [Finite ι] (hc : Continuous h) (j : ι) : Continuous (avg j h) := by
  have := Fintype.ofFinite ι
  exact ParametricIntegral.continuous_integral_Icc (continuous_avg_integrand hc j)

/-- The coordinate average commutes with partial derivatives: `∂ᵢ (avg j h) = avg j (∂ᵢ h)`. -/
theorem pd_avg (hc : ContDiff ℝ 1 h) (i j : ι) : pd i (avg j h) = avg j (pd i h) := by
  funext x
  have hΦ : ContDiff ℝ 1 fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j) :=
    contDiff_avg_integrand hc j
  have hint : Integrable (fun t ↦ ParametricIntegral.partialX
      (fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j)) (x, t)) ParametricIntegral.μI :=
    ParametricIntegral.integrable_integrand
      (ParametricIntegral.contDiff_partialX (k := 0) (by simpa using hΦ)).continuous x
  have hd : HasFDerivAt (avg j h) (∫ s in Icc (0 : ℝ) 1, ParametricIntegral.partialX
      (fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j)) (x, s)) x :=
    ParametricIntegral.hasFDerivAt_integral_Icc hΦ x
  simp only [pd, avg]
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  beta_reduce
  rw [← ParametricIntegral.fderiv_eq_partialX (hΦ.differentiable one_ne_zero)]
  change (fderiv ℝ (fun x ↦ h (x + t • unitVec j)) x) (Pi.single i 1) = _
  rw [fderiv_comp_add_right]

omit [Fintype ι] in
/-- `avg j (fun _ : ι → ℝ ↦ c)` is given pointwise by `fun _ ↦ c`. -/
theorem avg_const [CompleteSpace E] (c : E) (j : ι) : avg j (fun _ : ι → ℝ ↦ c) = fun _ ↦ c := by
  funext x
  exact integral_Icc_const c

omit [Fintype ι] in
/-- If `f` is continuous and `g` is continuous, then `avg j` preserves addition. -/
theorem avg_add [Finite ι] (hf : Continuous f) (hg : Continuous g) (j : ι) :
    avg j (f + g) = avg j f + avg j g := by
  have := Fintype.ofFinite ι
  funext x
  simp only [avg, Pi.add_apply]
  exact integral_add (ParametricIntegral.integrable_integrand (continuous_avg_integrand hf j) x)
    (ParametricIntegral.integrable_integrand (continuous_avg_integrand hg j) x)

omit [Fintype ι] in
/-- If `f` is continuous and `g` is continuous, then `avg j` preserves subtraction. -/
theorem avg_sub [Finite ι] (hf : Continuous f) (hg : Continuous g) (j : ι) :
    avg j (f - g) = avg j f - avg j g := by
  have := Fintype.ofFinite ι
  funext x
  simp only [avg, Pi.sub_apply]
  exact integral_sub (ParametricIntegral.integrable_integrand (continuous_avg_integrand hf j) x)
    (ParametricIntegral.integrable_integrand (continuous_avg_integrand hg j) x)

omit [Fintype ι] in
/-- `avg j` preserves scalar multiplication. -/
theorem avg_smul (c : ℝ) (j : ι) : avg j (c • h) = c • avg j h := by
  funext x
  simp [avg, integral_smul]

omit [Fintype ι] in
/-- `avg` commutes with negation. -/
theorem avg_neg (j : ι) : avg j (-h) = -avg j h := by
  funext x
  simp [avg, integral_neg]

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The line `t ↦ h (x + t eⱼ)` is `1`-periodic for periodic `h`. -/
lemma periodic_line (hh : IsPeriodic h) (x : ι → ℝ) (j : ι) :
    Function.Periodic (fun t : ℝ ↦ h (x + t • unitVec j)) 1 := fun t ↦ by
  simp only
  rw [add_smul, one_smul, ← add_assoc, ← latticePt_single_eq_unitVec, hh]

omit [Fintype ι] in
/-- `avg j h` is independent of the `j`-th coordinate. -/
theorem avg_add_smul_unitVec (hh : IsPeriodic h) (x : ι → ℝ) (s : ℝ) :
    avg j h (x + s • unitVec j) = avg j h x := by
  unfold avg
  rw [setIntegral_Icc_eq_intervalIntegral, setIntegral_Icc_eq_intervalIntegral]
  have hper := periodic_line hh x j
  have : (fun t : ℝ ↦ h (x + s • unitVec j + t • unitVec j))
      = fun t ↦ h (x + (t + s) • unitVec j) := by
    funext t; rw [add_smul, add_assoc, add_comm (s • _)]
  rw [this]
  have h2 : ∫ t in (0 : ℝ)..1, h (x + (t + s) • unitVec j)
      = ∫ t in (0 + s : ℝ)..(0 + s + 1), h (x + t • unitVec j) := by
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ h (x + t • unitVec j)) s]
    simp [add_comm]
  rw [h2, hper.intervalIntegral_add_eq (0 + s) 0]
  simp

omit [Fintype ι] in
/-- The coordinate average is idempotent. -/
theorem avg_avg [CompleteSpace E] (hh : IsPeriodic h) (j : ι) : avg j (avg j h) = avg j h := by
  funext x
  have : (fun t : ℝ ↦ avg j h (x + t • unitVec j)) = fun _ ↦ avg j h x := by
    funext t; exact avg_add_smul_unitVec hh x t
  change ∫ t in Icc (0 : ℝ) 1, avg j h (x + t • unitVec j) = avg j h x
  rw [this]
  exact integral_Icc_const _

/-- The coordinate average preserves the mean over the torus. -/
theorem integral_avg [CompleteSpace E] (hh : IsPeriodic h) (hc : Continuous h) (j : ι) :
    ∫ x, avg j h x ∂(vol ι) = ∫ x, h x ∂(vol ι) := by
  obtain ⟨C, hC⟩ := hh.exists_bound hc
  have hint : Integrable (Function.uncurry fun (x : ι → ℝ) (t : ℝ) ↦ h (x + t • unitVec j))
      ((vol ι).prod ParametricIntegral.μI) := by
    refine (MemLp.of_bound (continuous_avg_integrand hc j).aestronglyMeasurable C
      (Eventually.of_forall fun q ↦ hC _)).integrable le_rfl
  unfold avg
  rw [integral_integral_swap hint]
  have : ∀ t : ℝ, ∫ x, h (x + t • unitVec j) ∂(vol ι) = ∫ x, h x ∂(vol ι) := fun t ↦ by
    unfold vol; exact setIntegral_cube_add_right hh (t • unitVec j)
  simp_rw [this]
  exact integral_Icc_const _

/-- The coordinate average contracts `L^p(𝕋^ι)`, `1 ≤ p < ∞`. -/
theorem eLpNorm_avg_le (hh : IsPeriodic h) (hc : Continuous h) {p : ENNReal} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (j : ι) : eLpNorm (avg j h) p (vol ι) ≤ eLpNorm h p (vol ι) := by
  have hf : AEStronglyMeasurable (fun q : (ι → ℝ) × ℝ ↦ h (q.1 + q.2 • unitVec j))
      ((vol ι).prod ParametricIntegral.μI) :=
    (continuous_avg_integrand hc j).aestronglyMeasurable
  calc eLpNorm (avg j h) p (vol ι)
      ≤ ∫⁻ t, eLpNorm (fun x ↦ h (x + t • unitVec j)) p (vol ι) ∂ParametricIntegral.μI :=
        MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hf hp
    _ = ∫⁻ _, eLpNorm h p (vol ι) ∂ParametricIntegral.μI := by
        refine lintegral_congr fun t ↦ ?_
        have hm : AEStronglyMeasurable (fun x ↦ h (x + t • unitVec j)) (vol ι) :=
          (hc.comp (continuous_add_const (t • unitVec j))).aestronglyMeasurable
        exact eLpNorm_add_right hh hc.aestronglyMeasurable (t • unitVec j) hp'
    _ = eLpNorm h p (vol ι) := by
        rw [lintegral_const, ParametricIntegral.μI_univ, mul_one]

end avg

end Torus

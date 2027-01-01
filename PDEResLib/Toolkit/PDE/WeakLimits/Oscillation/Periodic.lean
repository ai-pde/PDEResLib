import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Integral.Average
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Weak limits of oscillating periodic functions

Let `g` be a bounded measurable function on a finite dimensional space `E` which is periodic with
respect to a lattice. As `t → ∞` the functions `x ↦ g(t x)` converge weakly-* in `L^∞` to the mean
of `g` over a cell of the lattice.

## Main results

* `PDEResLib.tendsto_integral_smul_comp_smul_add_sub`: replacing `g(t x)` by `g(t x + y)` does not
  change the limit.
* `PDEResLib.tendsto_integral_smul_comp_smul`: the statement for a function whose means over all
  translates of a set `Y` agree.
* `PDEResLib.tendsto_integral_smul_comp_smul_of_periodic`: the statement for periodic functions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : E → F} {φ : E → ℝ} {M : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- `|∫ φ h| ≤ M ∫ |φ|` if `|h| ≤ M`. -/
private theorem norm_integral_smul_le (hφ : Integrable φ μ) {h : E → F} (hM : ∀ x, ‖h x‖ ≤ M) :
    ‖∫ x, φ x • h x ∂μ‖ ≤ M * ∫ x, ‖φ x‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.norm.const_mul M) (.of_forall fun x ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- **Translations of the fast variable are negligible**: if `g` is bounded and `φ` is integrable,
then `∫ φ(x) g(t x + y) dx - ∫ φ(x) g(t x) dx → 0` as `t → ∞`. -/
theorem tendsto_integral_smul_comp_smul_add_sub (hg : StronglyMeasurable g)
    (hM : ∀ x, ‖g x‖ ≤ M) (hφ : Integrable φ μ) (y : E) :
    Tendsto (fun t : ℝ ↦ ∫ x, φ x • g (t • x + y) ∂μ - ∫ x, φ x • g (t • x) ∂μ) atTop (𝓝 0) := by
  have h3 : Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ φ (x - t⁻¹ • y) - φ x) 1 μ) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_comp_sub_sub (μ := μ) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hφ)).comp ?_
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y
  have h4 : Tendsto (fun t : ℝ ↦ M * (eLpNorm (fun x ↦ φ (x - t⁻¹ • y) - φ x) 1 μ).toReal)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3).const_mul M
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hφ' : Integrable (fun x ↦ φ (x - t⁻¹ • y)) μ := hφ.comp_sub_right _
  have hg0 : AEStronglyMeasurable (fun x ↦ g (t • x)) μ :=
    (hg.comp_measurable (measurable_const_smul t)).aestronglyMeasurable
  have hd : Integrable (fun x ↦ φ (x - t⁻¹ • y) - φ x) μ := hφ'.sub hφ
  -- a translation by `y` is a translation by `y / t` of the test function
  have e : ∫ x, φ x • g (t • x + y) ∂μ - ∫ x, φ x • g (t • x) ∂μ =
      ∫ x, (φ (x - t⁻¹ • y) - φ x) • g (t • x) ∂μ := by
    rw [← integral_sub_right_eq_self (fun x ↦ φ x • g (t • x + y)) (t⁻¹ • y)]
    simp only [smul_sub, smul_inv_smul₀ ht.ne', sub_add_cancel, sub_smul]
    exact (integral_sub (hφ'.smul_bdd M hg0 (.of_forall fun x ↦ hM _))
      (hφ.smul_bdd M hg0 (.of_forall fun x ↦ hM _))).symm
  rw [e, eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hd.aestronglyMeasurable]
  exact norm_integral_smul_le hd fun x ↦ hM _

/-- **Weak limits of oscillating functions**: if `g` is bounded and all translates of `g` have the
same integral `|Y| m` over a set `Y` of finite positive measure, then `g(t ·) → m` weakly-* as
`t → ∞`. -/
theorem tendsto_integral_smul_comp_smul [CompleteSpace F] (hg : StronglyMeasurable g)
    (hM : ∀ x, ‖g x‖ ≤ M) {Y : Set E} (hY0 : μ Y ≠ 0) (hY : μ Y ≠ ⊤)
    {m : F} (hm : ∀ z, ∫ y in Y, g (z + y) ∂μ = μ.real Y • m) (hφ : Integrable φ μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, φ x • g (t • x) ∂μ) atTop (𝓝 ((∫ x, φ x ∂μ) • m)) := by
  have : IsFiniteMeasure (μ.restrict Y) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hY' : μ.real Y ≠ 0 := (ENNReal.toReal_pos hY0 hY).ne'
  set I : ℝ → E → F := fun t y ↦ ∫ x, φ x • g (t • x + y) ∂μ
  set J : ℝ → F := fun t ↦ ∫ x, φ x • g (t • x) ∂μ
  -- the integral over `Y` of the translates is the claimed limit
  have hprod (t : ℝ) : Integrable (fun q : E × E ↦ φ q.1 • g (t • q.1 + q.2))
      (μ.prod (μ.restrict Y)) :=
    (hφ.comp_fst (μ.restrict Y)).smul_bdd M
      (hg.comp_measurable (g := fun q : E × E ↦ t • q.1 + q.2)
        (by fun_prop)).aestronglyMeasurable (.of_forall fun q ↦ hM _)
  have hIm (t : ℝ) : Integrable (I t) (μ.restrict Y) := (hprod t).integral_prod_right
  have h1 (t : ℝ) : ∫ y in Y, (I t y - J t) ∂μ = μ.real Y • ((∫ x, φ x ∂μ) • m - J t) := by
    rw [integral_sub (hIm t) (integrable_const _), setIntegral_const, smul_sub]
    simp only [I]
    rw [← integral_integral_swap (f := fun x y ↦ φ x • g (t • x + y)) (hprod t)]
    simp only [integral_smul, hm]
    rw [integral_smul_const, smul_comm]
  have h2 : Tendsto (fun t : ℝ ↦ ∫ y in Y, (I t y - J t) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict Y) (l := atTop)
      (F := fun (t : ℝ) y ↦ I t y - J t) (f := fun _ ↦ 0)
      (fun _ ↦ M * ∫ x, ‖φ x‖ ∂μ + M * ∫ x, ‖φ x‖ ∂μ)
      (.of_forall fun t ↦ ((hIm t).sub (integrable_const _)).aestronglyMeasurable)
      (.of_forall fun t ↦ .of_forall fun y ↦ (norm_sub_le _ _).trans
        (add_le_add (norm_integral_smul_le hφ fun x ↦ hM _)
          (norm_integral_smul_le hφ fun x ↦ hM _)))
      (integrable_const _)
      (.of_forall fun y ↦ tendsto_integral_smul_comp_smul_add_sub hg hM hφ y)
  simpa only [h1, inv_smul_smul₀ hY', smul_zero, sub_zero, sub_sub_cancel] using
    (h2.const_smul (μ.real Y)⁻¹).const_sub ((∫ x, φ x ∂μ) • m)

/-- **Weak limits of oscillating periodic functions**: if `g` is bounded and periodic with respect
to the lattice of a basis `b`, then `g(t ·)` converges weakly-* in `L^∞` to the mean of `g` over
the cell of `b`, as `t → ∞`. -/
theorem tendsto_integral_smul_comp_smul_of_periodic [CompleteSpace F] {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (hg : StronglyMeasurable g) (hM : ∀ x, ‖g x‖ ≤ M)
    (hper : ∀ i x, g (b i + x) = g x) (hφ : Integrable φ μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, φ x • g (t • x) ∂μ) atTop
      (𝓝 ((∫ x, φ x ∂μ) • ⨍ y in ZSpan.fundamentalDomain b, g y ∂μ)) := by
  cases nonempty_fintype ι
  set Y := ZSpan.fundamentalDomain b
  have hY0 : μ Y ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have hY : μ Y ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hYr : μ.real Y ≠ 0 := (ENNReal.toReal_pos hY0 hY).ne'
  have hL : ∀ v ∈ Submodule.span ℤ (range b), ∀ x, g (v + x) = g x := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hper i
    | zero => simp
    | add v w _ _ hv hw => intro x; rw [add_assoc, hv, hw]
    | smul n v _ hv =>
      intro x
      have hP : Function.Periodic g v := fun x ↦ by rw [add_comm, hv]
      rw [add_comm]
      exact hP.zsmul n x
  refine tendsto_integral_smul_comp_smul hg hM hY0 hY (fun z ↦ ?_) hφ
  rw [setAverage_eq, smul_inv_smul₀ hYr]
  have : VAddInvariantMeasure (Submodule.span ℤ (range b)) E μ :=
    inferInstanceAs <| VAddInvariantMeasure (Submodule.span ℤ (range b)).toAddSubgroup E μ
  have hY1 := ZSpan.isAddFundamentalDomain b μ
  have hY2 : IsAddFundamentalDomain (Submodule.span ℤ (range b)) (z +ᵥ Y) μ :=
    hY1.vadd_of_comm z
  have e1 : ∫ y in Y, g (z + y) ∂μ = ∫ y in z +ᵥ Y, g y ∂μ :=
    ((measurePreserving_add_left μ z).setIntegral_image_emb
      (measurableEmbedding_addLeft z) g Y).symm
  rw [e1]
  exact hY2.setIntegral_eq hY1 fun v x ↦ hL v v.property x

end PDEResLib

import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Energy identity in `L²`

For test functions `U, V`:

* `integral_inner_op`: **Green's formula** `∫ ⟪L U, V⟫ = ∫ ⟪U, L' V⟫`, `L'` the formal adjoint;
* `re_integral_inner_op_self`: the **energy identity**
  `Re ∫ ⟪L U, U⟫ = ∫ Re ⟪(½ Σₖ ∂ₖAₖ − B) U, U⟫` (the principal part contributes only through
  `Σₖ ∂ₖAₖ`, by symmetry of `Aₖ` and integration by parts);
* `re_inner_preOp_le`: **dissipativity** `Re ⟪L f, f⟫ ≤ rate n C ‖f‖²` on the test domain.
-/

open MeasureTheory

open scoped ContDiff InnerProductSpace

noncomputable section

namespace HyperbolicEquations.SymmetricSystem

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- `∫ ∂ᵥφ = 0` for `φ` smooth with compact support. -/
theorem integral_fderiv_apply_eq_zero_of_isTestScalar {φ : Sp n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Sp n) : ∫ x, fderiv ℝ φ x v = 0 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ' : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := φ) (v := v) (by simp)
    (by simpa using hφ'.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using h

/-- If `W` is continuous and `U` is a smooth compactly supported test function, then `fun x => ⟪W
x, U x⟫_ℂ` is integrable. -/
theorem integrable_inner_of_isTest_right {W U : Sp n → St m} (hW : Continuous W)
    (hU : IsTest U) : Integrable (fun x => ⟪W x, U x⟫_ℂ) :=
  (hW.inner hU.1.continuous).integrable_of_hasCompactSupport
    (hU.2.mono fun x hx h0 => hx (by simp [h0]))

/-- If `W` is continuous and `U` is a smooth compactly supported test function, then `fun x => ⟪U
x, W x⟫_ℂ` is integrable. -/
theorem integrable_inner_of_isTest_left {W U : Sp n → St m} (hW : Continuous W)
    (hU : IsTest U) : Integrable (fun x => ⟪U x, W x⟫_ℂ) :=
  (hU.1.continuous.inner hW).integrable_of_hasCompactSupport
    (hU.2.mono fun x hx h0 => hx (by simp [h0]))

/-- `⟪S.A k x u, v⟫_ℂ` equals `⟪u, S.A k x v⟫_ℂ`. -/
theorem inner_A_left (k : Fin n) (x : Sp n) (u v : St m) :
    ⟪S.A k x u, v⟫_ℂ = ⟪u, S.A k x v⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (S.isSelfAdjoint_A k x) u v

/-- `∂ᵥ (Aₖ V) = (∂ᵥAₖ) V + Aₖ ∂ᵥV`. -/
theorem fderiv_A_apply_apply (k : Fin n) {V : Sp n → St m} (hV : ContDiff ℝ ∞ V)
    (x v : Sp n) :
    fderiv ℝ (fun y => S.A k y (V y)) x v =
      fderiv ℝ (S.A k) x v (V x) + S.A k x (fderiv ℝ V x v) := by
  have hA : DifferentiableAt ℝ (S.A k) x := (S.contDiff_A k).differentiable (by simp) x
  have hVd : DifferentiableAt ℝ V x := hV.differentiable (by simp) x
  set R := ContinuousLinearMap.restrictScalarsL ℂ (St m) (St m) ℝ ℝ
  have hg := (R.hasFDerivAt.comp x hA.hasFDerivAt).clm_apply hVd.hasFDerivAt
  rw [show (fun y => S.A k y (V y)) = fun y => ((R ∘ S.A k) y) (V y) from rfl, hg.fderiv]
  simp [R, add_comm]

/-- The pointwise Green identity: `⟪U, L'V⟫ = ⟪LU, V⟫ + Σₖ ∂ₖ⟪U, Aₖ V⟫`. -/
theorem inner_adjoint_op_eq {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) (x : Sp n) :
    ⟪U x, S.adjoint.op V x⟫_ℂ = ⟪S.op U x, V x⟫_ℂ +
      ∑ k, fderiv ℝ (fun y => ⟪U y, S.A k y (V y)⟫_ℂ) x (EuclideanSpace.single k 1) := by
  have hUd : Differentiable ℝ U := hU.1.differentiable (by simp)
  have hg : ∀ k, Differentiable ℝ (fun y => S.A k y (V y)) := fun k =>
    (contDiff_clm_apply_complex (S.contDiff_A k) hV.1).differentiable (by simp)
  simp only [fun k => fderiv_inner_apply ℂ (hUd x) (hg k x), fderiv_A_apply_apply S _ hV.1]
  simp only [op, adjoint, divA, pd, inner_neg_left, inner_neg_right, inner_add_left,
    inner_add_right, sum_inner, inner_sum, sub_apply,
    neg_apply, FunLike.coe_sum, Finset.sum_apply,
    inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_A_left,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- **Green's formula.** -/
theorem integral_inner_op {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) :
    ∫ x, ⟪S.op U x, V x⟫_ℂ = ∫ x, ⟪U x, S.adjoint.op V x⟫_ℂ := by
  have hφ : ∀ k, ContDiff ℝ ∞ fun y => ⟪U y, S.A k y (V y)⟫_ℂ := fun k =>
    hU.1.inner ℂ (contDiff_clm_apply_complex (S.contDiff_A k) hV.1)
  have hφc : ∀ k, HasCompactSupport fun y => ⟪U y, S.A k y (V y)⟫_ℂ := fun k =>
    hU.2.mono fun x hx h0 => hx (by simp [h0])
  have hint : ∀ k, Integrable fun x =>
      fderiv ℝ (fun y => ⟪U y, S.A k y (V y)⟫_ℂ) x (EuclideanSpace.single k 1) := fun k =>
    (((hφ k).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hφc k).fderiv_apply (𝕜 := ℝ) _)
  simp_rw [S.inner_adjoint_op_eq hU hV]
  rw [integral_add (integrable_inner_of_isTest_right (hU.op S).1.continuous hV)
    (integrable_finsetSum _ fun k _ => hint k), integral_finsetSum _ fun k _ => hint k]
  simp [integral_fderiv_apply_eq_zero_of_isTestScalar (hφ _) (hφc _)]

/-- Pointwise: `Re ⟪LU, U⟫ + Re ⟪U, L'U⟫ = 2 Re ⟪(½ Σₖ ∂ₖAₖ − B) U, U⟫`. -/
theorem re_inner_op_add_re_inner_adjoint_op (U : Sp n → St m) (x : Sp n) :
    RCLike.re ⟪S.op U x, U x⟫_ℂ + RCLike.re ⟪U x, S.adjoint.op U x⟫_ℂ =
      2 * RCLike.re ⟪((1 / 2 : ℂ) • S.divA x - S.B x) (U x), U x⟫_ℂ := by
  simp only [op, adjoint, inner_neg_left, inner_neg_right, inner_add_left,
    inner_add_right, sum_inner, inner_sum, sub_apply, neg_apply, inner_sub_right, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_right, map_add, map_neg, map_sub, map_sum,
    smul_apply, inner_smul_left]
  simp only [inner_re_symm (𝕜 := ℂ) (U x), Finset.sum_neg_distrib]
  have h : RCLike.re ((starRingEnd ℂ) (1 / 2) * ⟪S.divA x (U x), U x⟫_ℂ) =
      1 / 2 * RCLike.re ⟪S.divA x (U x), U x⟫_ℂ := by
    simp
  rw [h]
  ring

/-- **Energy identity.** -/
theorem re_integral_inner_op_self {U : Sp n → St m} (hU : IsTest U) :
    RCLike.re (∫ x, ⟪S.op U x, U x⟫_ℂ) =
      ∫ x, RCLike.re ⟪((1 / 2 : ℂ) • S.divA x - S.B x) (U x), U x⟫_ℂ := by
  have h1 := integrable_inner_of_isTest_right (hU.op S).1.continuous hU
  have h2 : Integrable fun x => ⟪U x, S.adjoint.op U x⟫_ℂ :=
    integrable_inner_of_isTest_left (hU.op S.adjoint).1.continuous hU
  have e1 := integral_re h1 (𝕜 := ℂ)
  have e2 := integral_re h2 (𝕜 := ℂ)
  rw [← S.integral_inner_op hU hU] at e2
  have e3 := integral_add h1.re h2.re
  simp only [re_inner_op_add_re_inner_adjoint_op, integral_const_mul] at e3
  rw [e1, e2] at e3
  linarith

/-- If `U` is a smooth compactly supported test function, then `fun x => RCLike.re ⟪((1 / 2 : ℂ) •
S.divA x - S.B x) (U x), U x⟫ _ℂ` is integrable. -/
theorem integrable_re_inner_energy {U : Sp n → St m} (hU : IsTest U) :
    Integrable fun x => RCLike.re ⟪((1 / 2 : ℂ) • S.divA x - S.B x) (U x), U x⟫_ℂ := by
  have h1 := integrable_inner_of_isTest_right (hU.op S).1.continuous hU
  have h2 : Integrable fun x => ⟪U x, S.adjoint.op U x⟫_ℂ :=
    integrable_inner_of_isTest_left (hU.op S.adjoint).1.continuous hU
  refine ((h1.re.add h2.re).div_const 2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, re_inner_op_add_re_inner_adjoint_op]
  ring

/-- Assume `U` is a smooth compactly supported test function and `V` is a smooth compactly
supported test function. Then `⟪testToLp hU, testToLp hV⟫_ℂ` is the integral `∫ x, ⟪U x, V x⟫_ℂ`.
-/
theorem inner_testToLp {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) :
    ⟪testToLp hU, testToLp hV⟫_ℂ = ∫ x, ⟪U x, V x⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU.memLp.coeFn_toLp, hV.memLp.coeFn_toLp] with x h1 h2
  rw [testToLp, testToLp, h1, h2]

/-- **Dissipativity** on the test domain. -/
theorem re_inner_preOp_le {C : ℝ} (hS : S.Regular C) (f : S.preOp.domain) :
    RCLike.re ⟪S.preOp f, (f : L2 n m)⟫_ℂ ≤ rate n C * ‖(f : L2 n m)‖ ^ 2 := by
  have hf₀ := f.2
  obtain ⟨U, hU, hf⟩ := hf₀
  obtain rfl : f = ⟨testToLp hU, ⟨U, hU, rfl⟩⟩ := Subtype.ext hf.symm
  have hnorm : ‖testToLp hU‖ ^ 2 = ∫ x, ‖U x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_testToLp, ← integral_re
      (integrable_inner_of_isTest_left hU.1.continuous hU)]
    simp only [inner_self_eq_norm_sq]
  have hpt : ∀ x, RCLike.re ⟪((1 / 2 : ℂ) • S.divA x - S.B x) (U x), U x⟫_ℂ ≤
      rate n C * ‖U x‖ ^ 2 := by
    intro x
    have hT : ‖(1 / 2 : ℂ) • S.divA x - S.B x‖ ≤ rate n C := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      have h1 := Regular.norm_divA_le S hS x
      have h2 := hS.B_le x
      have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [h3, rate]
      linarith
    calc RCLike.re ⟪((1 / 2 : ℂ) • S.divA x - S.B x) (U x), U x⟫_ℂ
        ≤ ‖⟪((1 / 2 : ℂ) • S.divA x - S.B x) (U x), U x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖((1 / 2 : ℂ) • S.divA x - S.B x) (U x)‖ * ‖U x‖ := norm_inner_le_norm _ _
      _ ≤ ‖(1 / 2 : ℂ) • S.divA x - S.B x‖ * ‖U x‖ * ‖U x‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ rate n C * ‖U x‖ * ‖U x‖ := by gcongr
      _ = rate n C * ‖U x‖ ^ 2 := by ring
  have hU2 : Integrable fun x => ‖U x‖ ^ 2 :=
    (hU.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hU.2.mono fun x hx h0 => hx (by simp [h0]))
  change RCLike.re ⟪S.preOp ⟨testToLp hU, ⟨U, hU, rfl⟩⟩, testToLp hU⟫_ℂ ≤ _
  rw [preOp_apply, inner_testToLp, re_integral_inner_op_self S hU, hnorm,
    ← integral_const_mul]
  exact integral_mono (S.integrable_re_inner_energy hU) (hU2.const_mul _) hpt

end HyperbolicEquations.SymmetricSystem

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry

/-!
# Variable-coefficient symmetric hyperbolic systems

A **symmetric hyperbolic system** on `ℝⁿ` with values in `ℂᵐ` is

  `∂ₜU = L U`,   `L U = −(Σₖ Aₖ(x) ∂ₖU + B(x) U)`,

with smooth coefficients and each `Aₖ(x)` self-adjoint. The coefficients `Aₖ` may grow linearly in
`x` (only `∇Aₖ` is assumed bounded): this covers the scaling field `X · ∇` of self-similar
variables.

## Main definitions

* `SymmetricSystem n m`: the coefficients `Aₖ`, `B`;
* `SymmetricSystem.op S U`: `L U` for smooth `U`;
* `SymmetricSystem.divA S`: `Σₖ ∂ₖAₖ`;
* `SymmetricSystem.adjoint S`: the formal adjoint system (`A' = −A`, `B' = B* − Σₖ ∂ₖAₖ`), so that
  `∫ ⟪L U, V⟫ = ∫ ⟪U, L' V⟫` for test functions;
* `SymmetricSystem.Regular S C`: `‖∇Aₖ‖ ≤ C`, `‖B‖ ≤ C`;
* `rate n C = (n/2 + 1) C`: the energy growth rate;
* `IsTest U`, `testToLp`: smooth compactly supported functions and their `L²` classes;
* `testDomain n m`: the subspace of `L²` they span; `SymmetricSystem.preOp S`: `L` on it, as a
  partial linear map on `L²(ℝⁿ; ℂᵐ)`.
-/

open MeasureTheory

open scoped ContDiff InnerProductSpace

noncomputable section

namespace HyperbolicEquations

/-- Physical space `ℝⁿ`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- State space `ℂᵐ`. -/
abbrev St (m : ℕ) := EuclideanSpace ℂ (Fin m)

/-- `L²(ℝⁿ; ℂᵐ)`. -/
abbrev L2 (n m : ℕ) := Lp (St m) 2 (volume : Measure (Sp n))

/-- A symmetric hyperbolic system with smooth coefficients. -/
structure SymmetricSystem (n m : ℕ) where
  /-- The principal coefficients `Aₖ(x)`. -/
  A : Fin n → Sp n → (St m →L[ℂ] St m)
  /-- The lower-order coefficient `B(x)`. -/
  B : Sp n → (St m →L[ℂ] St m)
  /-- For every `k`, `A k` is smooth. -/
  contDiff_A : ∀ k, ContDiff ℝ ∞ (A k)
  /-- `B` is smooth. -/
  contDiff_B : ContDiff ℝ ∞ B
  /-- For every `k x`, `A k x` is self-adjoint. -/
  isSelfAdjoint_A : ∀ k x, IsSelfAdjoint (A k x)

/-- The partial derivative `∂ₖU`. -/
def pd {n m : ℕ} (k : Fin n) (U : Sp n → St m) (x : Sp n) : St m :=
  fderiv ℝ U x (EuclideanSpace.single k 1)

/-- Partial derivatives commute on `C²` functions: `∂ᵢ ∂ⱼ U = ∂ⱼ ∂ᵢ U`
(`PDEResLib.fderiv_fderiv_apply_comm`). -/
theorem pd_pd_comm {n m : ℕ} {U : Sp n → St m} (hU : ContDiff ℝ 2 U) (i j : Fin n) :
    pd i (pd j U) = pd j (pd i U) :=
  funext fun _ => PDEResLib.fderiv_fderiv_apply_comm hU.contDiffAt _ _

/-- Smooth compactly supported functions. -/
def IsTest {n m : ℕ} (U : Sp n → St m) : Prop := ContDiff ℝ ∞ U ∧ HasCompactSupport U

/-- The energy growth rate `(n/2 + 1) C`. -/
def rate (n : ℕ) (C : ℝ) : ℝ := ((n : ℝ) / 2 + 1) * C

namespace SymmetricSystem

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- `L U = −(Σₖ Aₖ ∂ₖU + B U)`. -/
def op (U : Sp n → St m) (x : Sp n) : St m :=
  -(∑ k, S.A k x (pd k U x) + S.B x (U x))

/-- `Σₖ ∂ₖAₖ`. -/
def divA (x : Sp n) : St m →L[ℂ] St m :=
  ∑ k, fderiv ℝ (S.A k) x (EuclideanSpace.single k 1)

/-- The formal adjoint system: `A' = −A`, `B' = B* − Σₖ ∂ₖAₖ`. -/
def adjoint : SymmetricSystem n m where
  A k x := -S.A k x
  B x := ContinuousLinearMap.adjoint (S.B x) - S.divA x
  contDiff_A k := (S.contDiff_A k).neg
  contDiff_B := by
    refine ContDiff.sub ?_ ?_
    · have := (starL' ℝ : (St m →L[ℂ] St m) ≃L[ℝ] _).contDiff.comp S.contDiff_B
      simpa [Function.comp_def, ContinuousLinearMap.star_eq_adjoint] using this
    · exact ContDiff.sum fun k _ =>
        ((S.contDiff_A k).fderiv_right le_rfl).clm_apply contDiff_const
  isSelfAdjoint_A k x := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v => by
    simpa [inner_neg_left, inner_neg_right] using
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (S.isSelfAdjoint_A k x) u v

/-- Regularity: `‖∇Aₖ‖ ≤ C` (so `Aₖ` may grow linearly) and `‖B‖ ≤ C`. -/
structure Regular (C : ℝ) : Prop where
  /-- `C` is nonnegative. -/
  nonneg : 0 ≤ C
  /-- For every `k x`, the norm of `fderiv ℝ (S.A k) x` is bounded above by `C`. -/
  fderiv_A_le : ∀ k x, ‖fderiv ℝ (S.A k) x‖ ≤ C
  /-- For every `x`, the norm of `S.B x` is bounded above by `C`. -/
  B_le : ∀ x, ‖S.B x‖ ≤ C

/-- `‖Σₖ ∂ₖAₖ‖ ≤ n C`. -/
theorem Regular.norm_divA_le {C : ℝ} (h : S.Regular C) (x : Sp n) : ‖S.divA x‖ ≤ n * C := by
  unfold divA
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖fderiv ℝ (S.A k) x (EuclideanSpace.single k 1)‖
      ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ =>
        ((fderiv ℝ (S.A k) x).le_opNorm _).trans (by
          simpa using h.fderiv_A_le k x)
    _ = n * C := by simp

/-- Taking the formal adjoint preserves coefficient regularity with the bound enlarged by the
factor `n + 1`. -/
theorem Regular.adjoint {C : ℝ} (h : S.Regular C) : S.adjoint.Regular ((n + 1) * C) := by
  have hC := h.nonneg
  refine ⟨by positivity, fun k x => ?_, fun x => ?_⟩
  · change ‖fderiv ℝ (fun y => -S.A k y) x‖ ≤ _
    rw [fderiv_fun_neg]
    refine (norm_neg (fderiv ℝ (S.A k) x)).le.trans ((h.fderiv_A_le k x).trans ?_)
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · change ‖ContinuousLinearMap.adjoint (S.B x) - S.divA x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith [h.B_le x, Regular.norm_divA_le S h x]

end SymmetricSystem

/-- If `U` is a smooth compactly supported test function, then `U` belongs to $L^2$ with respect
to `volume`. -/
theorem IsTest.memLp {n m : ℕ} {U : Sp n → St m} (hU : IsTest U) : MemLp U 2 volume :=
  hU.1.continuous.memLp_of_hasCompactSupport hU.2

/-- The `L²` class of a test function. -/
def testToLp {n m : ℕ} {U : Sp n → St m} (hU : IsTest U) : L2 n m := hU.memLp.toLp U

/-- `x ↦ T x (u x)` is smooth over `ℝ` for smooth `ℂ`-linear `T` and smooth `u`. -/
theorem contDiff_clm_apply_complex {n m : ℕ} {T : Sp n → St m →L[ℂ] St m} {u : Sp n → St m}
    (hT : ContDiff ℝ ∞ T) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fun x => T x (u x)) := by
  have hT' : ContDiff ℝ ∞ (fun x => (T x).restrictScalars ℝ : Sp n → St m →L[ℝ] St m) :=
    (ContinuousLinearMap.restrictScalarsL ℂ (St m) (St m) ℝ ℝ).contDiff.comp hT
  exact hT'.clm_apply hu

/-- If `U` is a smooth compactly supported test function, then the partial derivative of `U` in
direction `k` is smooth. -/
theorem IsTest.contDiff_pd {n m : ℕ} {U : Sp n → St m} (hU : IsTest U) (k : Fin n) :
    ContDiff ℝ ∞ (pd k U) :=
  (hU.1.fderiv_right le_rfl).clm_apply contDiff_const

/-- If `x` lies outside the topological support of `U`, then `pd k U x` vanishes. -/
theorem pd_eq_zero_of_notMem_tsupport {n m : ℕ} {U : Sp n → St m} {x : Sp n}
    (hx : x ∉ tsupport U) (k : Fin n) : pd k U x = 0 := by
  have : fderiv ℝ U x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  simp [pd, this]

/-- If `U` is a smooth compactly supported test function, then `S.op U` is a smooth compactly
supported test function. -/
theorem IsTest.op {n m : ℕ} (S : SymmetricSystem n m) {U : Sp n → St m} (hU : IsTest U) :
    IsTest (S.op U) := by
  refine ⟨?_, hU.2.mono' fun x hx => ?_⟩
  · refine (ContDiff.add (ContDiff.sum fun k _ => ?_) ?_).neg
    · exact contDiff_clm_apply_complex (S.contDiff_A k) (hU.contDiff_pd k)
    · exact contDiff_clm_apply_complex S.contDiff_B hU.1
  · by_contra h
    apply hx
    simp [SymmetricSystem.op, pd_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]

/-- Assume `U` is a smooth compactly supported test function and `V` is a smooth compactly
supported test function. Then `U + V` is a smooth compactly supported test function. -/
theorem IsTest.add {n m : ℕ} {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) :
    IsTest (U + V) :=
  ⟨hU.1.add hV.1, hU.2.add hV.2⟩

/-- If `U` is a smooth compactly supported test function, then `c • U` is a smooth compactly
supported test function. -/
theorem IsTest.const_smul {n m : ℕ} {U : Sp n → St m} (hU : IsTest U) (c : ℂ) :
    IsTest (c • U) :=
  ⟨hU.1.const_smul c, hU.2.mono (Function.support_const_smul_subset c U)⟩

/-- Assume `U` is a smooth compactly supported test function and `V` is a smooth compactly
supported test function. Then `testToLp (hU.add hV)` equals `testToLp hU + testToLp hV`. -/
theorem testToLp_add {n m : ℕ} {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) :
    testToLp (hU.add hV) = testToLp hU + testToLp hV :=
  MemLp.toLp_add _ _

/-- If `U` is a smooth compactly supported test function, then `testToLp (hU.const_smul c)` equals
`c • testToLp hU`. -/
theorem testToLp_const_smul {n m : ℕ} {U : Sp n → St m} (hU : IsTest U) (c : ℂ) :
    testToLp (hU.const_smul c) = c • testToLp hU :=
  MemLp.toLp_const_smul _ _

/-- A test function is determined by its `L²` class (continuous representatives are unique). -/
theorem eq_of_testToLp_eq {n m : ℕ} {U V : Sp n → St m} {hU : IsTest U} {hV : IsTest V}
    (h : testToLp hU = testToLp hV) : U = V :=
  (Continuous.ae_eq_iff_eq volume hU.1.continuous hV.1.continuous).1
    ((MemLp.toLp_eq_toLp_iff _ _).1 h)

/-- Assume `U` is a smooth compactly supported test function, `V` is a smooth compactly supported
test function, and `U = V`. Then `testToLp hU` equals `testToLp hV`. -/
theorem testToLp_congr {n m : ℕ} {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V)
    (h : U = V) : testToLp hU = testToLp hV := by
  subst h; rfl

/-- The classes of test functions, a dense subspace of `L²`. -/
def testDomain (n m : ℕ) : Submodule ℂ (L2 n m) where
  carrier := {f | ∃ U : Sp n → St m, ∃ hU : IsTest U, testToLp hU = f}
  zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, MemLp.toLp_zero _⟩
  add_mem' := by
    rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
    exact ⟨U + V, hU.add hV, testToLp_add hU hV⟩
  smul_mem' := by
    rintro c _ ⟨U, hU, rfl⟩
    exact ⟨c • U, hU.const_smul c, testToLp_const_smul hU c⟩

/-- `(testDomain n m : Set (L2 n m))` is dense. -/
theorem dense_testDomain (n m : ℕ) : Dense (testDomain n m : Set (L2 n m)) := by
  refine (Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ENNReal) ≠ ⊤)).mono ?_
  rintro f ⟨g, hfg, hg, hgs⟩
  refine ⟨g, ⟨hgs, hg⟩, ?_⟩
  rw [← Lp.toLp_coeFn f (Lp.memLp f)]
  exact (MemLp.toLp_eq_toLp_iff _ _).2 hfg.symm

namespace SymmetricSystem

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- Assume `U` is a smooth compactly supported test function and `V` is a smooth compactly
supported test function. Then `pd k (U + V) x` equals `pd k U x + pd k V x`. -/
theorem pd_add {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) (k : Fin n) (x : Sp n) :
    pd k (U + V) x = pd k U x + pd k V x := by
  simp only [pd]
  rw [fderiv_add (hU.1.differentiable (by simp) x) (hV.1.differentiable (by simp) x)]
  rfl

/-- If `U` is a smooth compactly supported test function, then `pd k (c • U) x` equals `c • pd k U
x`. -/
theorem pd_const_smul {U : Sp n → St m} (hU : IsTest U) (c : ℂ) (k : Fin n) (x : Sp n) :
    pd k (c • U) x = c • pd k U x := by
  simp only [pd]
  rw [fderiv_const_smul (hU.1.differentiable (by simp) x) c]
  rfl

/-- Assume `U` is a smooth compactly supported test function and `V` is a smooth compactly
supported test function. Then `S.op` preserves addition. -/
theorem op_add {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) :
    S.op (U + V) = S.op U + S.op V := by
  funext x
  simp only [op, pd_add hU hV, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- If `U` is a smooth compactly supported test function, then `S.op` preserves scalar
multiplication. -/
theorem op_const_smul {U : Sp n → St m} (hU : IsTest U) (c : ℂ) :
    S.op (c • U) = c • S.op U := by
  funext x
  simp only [op, pd_const_smul hU c, Pi.smul_apply, map_smul, Finset.smul_sum, smul_add,
    smul_neg]

/-- Assume `U` is a smooth compactly supported test function, `V` is a smooth compactly supported
test function, and `testToLp hU = testToLp hV`. Then `testToLp (IsTest.op S hU)` equals `testToLp
(IsTest.op S hV)`. -/
theorem testToLp_op_congr {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V)
    (h : testToLp hU = testToLp hV) : testToLp (IsTest.op S hU) = testToLp (IsTest.op S hV) := by
  obtain rfl := eq_of_testToLp_eq h
  rfl

/-- If `U` is a smooth compactly supported test function and `testToLp hU = f`, then `testToLp
(IsTest.op S f.2.choose_spec.choose)` equals `testToLp (IsTest.op S hU)`. -/
theorem testToLp_op_choose (f : testDomain n m) {U : Sp n → St m} (hU : IsTest U)
    (h : testToLp hU = f) :
    testToLp (IsTest.op S f.2.choose_spec.choose) = testToLp (IsTest.op S hU) :=
  testToLp_op_congr S _ hU (f.2.choose_spec.choose_spec.trans h.symm)

/-- `L` on test functions, as a partial linear map on `L²` (well defined: a continuous
representative is unique). -/
def preOp : L2 n m →ₗ.[ℂ] L2 n m where
  domain := testDomain n m
  toFun :=
    { toFun := fun f => by
        classical
        exact testToLp (IsTest.op S f.2.choose_spec.choose)
      map_add' := by
        intro f g
        have hf₀ := f.2
        have hg₀ := g.2
        obtain ⟨U, hU, hf⟩ := hf₀
        obtain ⟨V, hV, hg⟩ := hg₀
        have hfg : testToLp (hU.add hV) = ((f + g : testDomain n m) : L2 n m) := by
          rw [testToLp_add hU hV, hf, hg, Submodule.coe_add]
        rw [testToLp_op_choose S (f + g) _ hfg, testToLp_op_choose S f hU hf,
          testToLp_op_choose S g hV hg, ← testToLp_add, testToLp_congr _ _ (S.op_add hU hV)]
      map_smul' := by
        intro c f
        have hf₀ := f.2
        obtain ⟨U, hU, hf⟩ := hf₀
        have hcf : testToLp (hU.const_smul c) = ((c • f : testDomain n m) : L2 n m) := by
          rw [testToLp_const_smul hU c, hf, Submodule.coe_smul]
        rw [testToLp_op_choose S (c • f) _ hcf, testToLp_op_choose S f hU hf]
        exact (testToLp_congr _ _ (S.op_const_smul hU c)).trans (testToLp_const_smul _ c) }

/-- If `U` is a smooth compactly supported test function, then `S.preOp ⟨testToLp hU, ⟨U, hU,
rfl⟩⟩` equals `testToLp (IsTest.op S hU)`. -/
theorem preOp_apply {U : Sp n → St m} (hU : IsTest U) :
    S.preOp ⟨testToLp hU, ⟨U, hU, rfl⟩⟩ = testToLp (IsTest.op S hU) :=
  testToLp_op_choose S ⟨testToLp hU, ⟨U, hU, rfl⟩⟩ hU rfl

end SymmetricSystem

end HyperbolicEquations

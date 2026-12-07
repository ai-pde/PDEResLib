import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.L2.Generation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Perturbation.Conjugation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.SqrtIso
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Generation in weighted `L²`

For a positive smooth weight `w` with `‖Aₖ(x)‖ ‖∇w(x)‖ ≤ C w(x)` (e.g. `w = ⟨x⟩^η` with linearly
growing `Aₖ`), the closure of `L` on test functions generates a `C₀`-semigroup on
`L²_w = L²(ℝⁿ, w dx; ℂᵐ)`.

Proof: `V = w^{1/2} U` is a unitary map `L²_w → L²` that maps test functions to test functions and
conjugates `L` to the symmetric system with the same `Aₖ` and lower-order term
`B − ½ Σₖ (∂ₖ log w) Aₖ`, which is again regular; apply the `L²` theorem.

## Implementation

* `WeightedL2.wIso`: the unitary `Φ f = √w f : L²_w ≃ₗᵢ[ℂ] L²`, an instance of
  `PDEResLib.sqrtWeightIso` (`Toolkit/FunctionSpaces/Sobolev/Weighted/SqrtIso.lean`);
* `WeightedL2.wSys`: the conjugated system, `WeightedL2.wSys_op`: `L̃ (√w U) = √w L U`;
* conjugation of partial linear maps and of semigroups (`LinearPMap.conj`, `C0Semigroup.conj`,
  with `LinearPMap.closure_conj` and `C0Semigroup.generator_conj`) is in
  `Toolkit/Semigroup/Perturbation/Conjugation.lean`;
* `preOpW` is defined (for a positive smooth `w`) as `Φ⁻¹ L̃ Φ` on `testDomainW`; `preOpW_apply`
  shows that it is `L` on test functions, as for `preOp` in `L²`. For other `w` it is the zero map
  on `testDomainW` (a junk value, irrelevant to the theorem).
-/

open MeasureTheory Filter Topology

open scoped ContDiff

noncomputable section

namespace HyperbolicEquations

/-- The weighted space `L²_w = L²(ℝⁿ, w dx; ℂᵐ)`. -/
abbrev L2w (n m : ℕ) (w : Sp n → ℝ) :=
  Lp (St m) 2 ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (w x))

namespace WeightedL2

variable {n m : ℕ} {w : Sp n → ℝ}

/-- The weighted measure `w dx`. -/
abbrev μw (w : Sp n → ℝ) : Measure (Sp n) :=
  (volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (w x)

/-- The good weights: positive and smooth. -/
def Good (w : Sp n → ℝ) : Prop := (∀ x, 0 < w x) ∧ ContDiff ℝ ∞ w

/-- If `Good w`, then `w` is continuous. -/
theorem Good.continuous (hw : Good w) : Continuous w := hw.2.continuous

/-- If `Good w`, then `w` is measurable. -/
theorem Good.measurable (hw : Good w) : Measurable w := hw.continuous.measurable

/-- Lebesgue measure is absolutely continuous with respect to the measure given by a positive
smooth weight. -/
theorem Good.ac (hw : Good w) : (volume : Measure (Sp n)) ≪ μw w :=
  PDEResLib.absolutelyContinuous_withDensity_ofReal hw.measurable.aemeasurable (ae_of_all _ hw.1)

/-- The unitary map `Φ f = √w f : L²_w → L²`. -/
def wIso (hw : Good w) : L2w n m w ≃ₗᵢ[ℂ] L2 n m :=
  PDEResLib.sqrtWeightIso ℂ (St m) volume hw.measurable.aemeasurable (ae_of_all _ hw.1)

/-- If `Good w`, then `(wIso hw f : Sp n → St m)` agrees with the map `fun x => √(w x) • f x`
almost everywhere with respect to `volume`. -/
theorem wIso_apply_ae (hw : Good w) (f : L2w n m w) :
    (wIso hw f : Sp n → St m) =ᵐ[volume] fun x => √(w x) • f x :=
  PDEResLib.sqrtWeightIso_apply_ae hw.measurable.aemeasurable (ae_of_all _ hw.1) f

/-- If `Good w`, then `√(w x)` is nonzero. -/
theorem sqrt_ne (hw : Good w) (x : Sp n) : √(w x) ≠ 0 := (Real.sqrt_pos.2 (hw.1 x)).ne'

/-- If `Good w`, then the map `fun x => √(w x)` is smooth. -/
theorem contDiff_sqrt (hw : Good w) : ContDiff ℝ ∞ fun x => √(w x) :=
  hw.2.sqrt fun x => (hw.1 x).ne'

/-- `(0 : Sp n → St m)` is a smooth compactly supported test function. -/
theorem isTest_zero : IsTest (0 : Sp n → St m) := ⟨contDiff_const, HasCompactSupport.zero⟩

/-- If `U` is a smooth compactly supported test function and `Good w`, then the map `fun x => √(w
x) • U x` is a smooth compactly supported test function. -/
theorem isTest_sqrt_smul (hw : Good w) {U : Sp n → St m} (hU : IsTest U) :
    IsTest fun x => √(w x) • U x :=
  ⟨(contDiff_sqrt hw).smul hU.1, hU.2.smul_left (f := fun x => √(w x))⟩

/-- If `U` is a smooth compactly supported test function and `Good w`, then the map `fun x => (√(w
x))⁻¹ • U x` is a smooth compactly supported test function. -/
theorem isTest_inv_sqrt_smul (hw : Good w) {U : Sp n → St m} (hU : IsTest U) :
    IsTest fun x => (√(w x))⁻¹ • U x :=
  ⟨((contDiff_sqrt hw).inv (sqrt_ne hw)).smul hU.1,
    hU.2.smul_left (f := fun x => (√(w x))⁻¹)⟩

/-- If `U` is a smooth compactly supported test function and `Good w`, then `U` belongs to $L^2$
with respect to `μw w`. -/
theorem memLp_w_of_isTest (hw : Good w) {U : Sp n → St m} (hU : IsTest U) :
    MemLp U 2 (μw w) := by
  have h := PDEResLib.memLp_inv_sqrt_smul hw.measurable.aemeasurable (ae_of_all _ hw.1)
    (isTest_sqrt_smul hw hU).memLp
  rwa [show (fun x => (√(w x))⁻¹ • √(w x) • U x) = U from funext fun x => by
    rw [smul_smul, inv_mul_cancel₀ (sqrt_ne hw x), one_smul]] at h


/-- Assume `U` is a smooth compactly supported test function, `U` belongs to $L^2$ with respect to
`μw w`, and `Good w`. Then `wIso hw (h.toLp U)` equals `testToLp (isTest_sqrt_smul hw hU)`. -/
theorem wIso_toLp (hw : Good w) {U : Sp n → St m} (hU : IsTest U) (h : MemLp U 2 (μw w)) :
    wIso hw (h.toLp U) = testToLp (isTest_sqrt_smul hw hU) := by
  refine Lp.ext ?_
  filter_upwards [wIso_apply_ae hw (h.toLp U), hw.ac.ae_le h.coeFn_toLp,
    (isTest_sqrt_smul hw hU).memLp.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2]
  exact h3.symm

/-- If `V` is a smooth compactly supported test function and `Good w`, then `(wIso hw).symm
(testToLp hV)` equals `(memLp_w_of_isTest hw (isTest_inv_sqrt_smul hw hV)).toLp _`. -/
theorem wIso_symm_testToLp (hw : Good w) {V : Sp n → St m} (hV : IsTest V) :
    (wIso hw).symm (testToLp hV) =
      (memLp_w_of_isTest hw (isTest_inv_sqrt_smul hw hV)).toLp _ := by
  apply (wIso hw).injective
  rw [LinearIsometryEquiv.apply_symm_apply, wIso_toLp hw (isTest_inv_sqrt_smul hw hV)]
  congr 1
  funext x
  rw [smul_smul, mul_inv_cancel₀ (sqrt_ne hw x), one_smul]

/-- `∂ₖ w`. -/
def pdw (w : Sp n → ℝ) (k : Fin n) (x : Sp n) : ℝ := fderiv ℝ w x (EuclideanSpace.single k 1)

/-- If `Good w`, then `pdw w k` is smooth. -/
theorem contDiff_pdw (hw : Good w) (k : Fin n) : ContDiff ℝ ∞ (pdw w k) :=
  (hw.2.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The absolute value of `pdw w k x` is bounded above by the norm of `fderiv ℝ w x`. -/
theorem abs_pdw_le (k : Fin n) (x : Sp n) : |pdw w k x| ≤ ‖fderiv ℝ w x‖ := by
  have := (fderiv ℝ w x).le_opNorm (EuclideanSpace.single k 1)
  rwa [PiLp.norm_single, norm_one, mul_one] at this

/-- The conjugated system: same `Aₖ`, lower-order term `B − ½ Σₖ (∂ₖ w / w) Aₖ`. -/
def wSys (S : SymmetricSystem n m) (hw : Good w) : SymmetricSystem n m where
  A := S.A
  B x := S.B x - ∑ k, (pdw w k x / (2 * w x)) • S.A k x
  contDiff_A := S.contDiff_A
  contDiff_B := S.contDiff_B.sub (ContDiff.sum fun k _ =>
    ((contDiff_pdw hw k).div (contDiff_const.mul hw.2) fun x => by
      have := hw.1 x; positivity).smul (S.contDiff_A k))
  isSelfAdjoint_A := S.isSelfAdjoint_A

/-- Conjugating the system by the weight gives a regular system with constant `C + n * C / 2`. -/
theorem regular_wSys {S : SymmetricSystem n m} {C : ℝ} (hS : S.Regular C) (hw : Good w)
    (hc : ∀ k x, ‖S.A k x‖ * ‖fderiv ℝ w x‖ ≤ C * w x) :
    (wSys S hw).Regular (C + n * C / 2) where
  nonneg := by have := hS.nonneg; positivity
  fderiv_A_le k x := (hS.fderiv_A_le k x).trans (by
    have := hS.nonneg; have : 0 ≤ n * C / 2 := by positivity
    linarith)
  B_le x := by
    show ‖S.B x - ∑ k, (pdw w k x / (2 * w x)) • S.A k x‖ ≤ C + n * C / 2
    have hwx := hw.1 x
    have hk : ∀ k, ‖(pdw w k x / (2 * w x)) • S.A k x‖ ≤ C / 2 := fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * w x)]
      calc |pdw w k x| / (2 * w x) * ‖S.A k x‖
          ≤ ‖fderiv ℝ w x‖ / (2 * w x) * ‖S.A k x‖ := by gcongr; exact abs_pdw_le k x
        _ = (‖S.A k x‖ * ‖fderiv ℝ w x‖) / (2 * w x) := by ring
        _ ≤ (C * w x) / (2 * w x) := div_le_div_of_nonneg_right (hc k x) (by positivity)
        _ = C / 2 := by field_simp
    calc _ ≤ ‖S.B x‖ + ‖∑ k, (pdw w k x / (2 * w x)) • S.A k x‖ := norm_sub_le _ _
      _ ≤ C + ∑ _k : Fin n, C / 2 :=
          add_le_add (hS.B_le x) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k))
      _ = C + n * C / 2 := by simp; ring

/-- If `U` is a smooth compactly supported test function and `Good w`, then `pd k (fun x => √(w x)
• U x) x` equals `√(w x) • pd k U x + (pdw w k x / (2 * √(w x))) • U x`. -/
theorem pd_sqrt_smul (hw : Good w) {U : Sp n → St m} (hU : IsTest U) (k : Fin n) (x : Sp n) :
    pd k (fun x => √(w x) • U x) x =
      √(w x) • pd k U x + (pdw w k x / (2 * √(w x))) • U x := by
  have h1 : HasFDerivAt w (fderiv ℝ w x) x :=
    (hw.2.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 := (h1.sqrt (hw.1 x).ne').smul
    ((hU.1.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have : (fun x => √(w x) • U x) = (fun y => √(w y)) • U := rfl
  rw [pd, this, h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, pdw]
  congr 2
  ring

/-- The conjugation identity `L̃ (√w U) = √w L U`. -/
theorem wSys_op (S : SymmetricSystem n m) (hw : Good w) {U : Sp n → St m} (hU : IsTest U) :
    (wSys S hw).op (fun x => √(w x) • U x) = fun x => √(w x) • S.op U x := by
  funext x
  have hsq : √(w x) * √(w x) = w x := Real.mul_self_sqrt (hw.1 x).le
  have hc : ∀ k, pdw w k x / (2 * √(w x)) = pdw w k x / (2 * w x) * √(w x) := fun k => by
    have := sqrt_ne hw x
    set s := √(w x)
    rw [← hsq]; field_simp
  simp only [SymmetricSystem.op, wSys, pd_sqrt_smul hw hU, hc, map_add,
    _root_.sub_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.map_smul_of_tower,
    Finset.sum_add_distrib, mul_smul, smul_add, smul_neg, Finset.smul_sum]
  abel

end WeightedL2

namespace SymmetricSystem

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- `w` is an admissible weight for `S` with constant `C`. -/
structure IsWeight (w : Sp n → ℝ) (C : ℝ) : Prop where
  /-- For every `x`, `w x` is positive. -/
  pos : ∀ x, 0 < w x
  /-- `w` is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- For every `k x`, `‖S.A k x‖ * ‖fderiv ℝ w x‖` is bounded above by `C * w x`. -/
  compat : ∀ k x, ‖S.A k x‖ * ‖fderiv ℝ w x‖ ≤ C * w x

/-- The classes of test functions in `L²_w`. -/
def testDomainW (w : Sp n → ℝ) : Submodule ℂ (L2w n m w) where
  carrier := {f | ∃ U : Sp n → St m, ∃ _ : IsTest U, ∃ h : MemLp U 2 (WeightedL2.μw w),
    h.toLp U = f}
  zero_mem' := ⟨0, WeightedL2.isTest_zero, MemLp.zero, MemLp.toLp_zero _⟩
  add_mem' := by
    rintro _ _ ⟨U, hU, h, rfl⟩ ⟨V, hV, h', rfl⟩
    exact ⟨U + V, hU.add hV, h.add h', MemLp.toLp_add h h'⟩
  smul_mem' := by
    rintro c _ ⟨U, hU, h, rfl⟩
    exact ⟨c • U, hU.const_smul c, h.const_smul c, MemLp.toLp_const_smul c h⟩

end SymmetricSystem

namespace WeightedL2

variable {n m : ℕ} {w : Sp n → ℝ}

open SymmetricSystem

/-- If `Good w`, then `f` belongs to `testDomainW w` if and only if `wIso hw f` belongs to
`testDomain n m`. -/
theorem mem_testDomainW_iff (hw : Good w) (f : L2w n m w) :
    f ∈ testDomainW w ↔ wIso hw f ∈ testDomain n m := by
  constructor
  · rintro ⟨U, hU, h, rfl⟩
    rw [wIso_toLp hw hU h]
    exact ⟨_, _, rfl⟩
  · rintro ⟨V, hV, hf⟩
    refine ⟨_, isTest_inv_sqrt_smul hw hV, memLp_w_of_isTest hw (isTest_inv_sqrt_smul hw hV), ?_⟩
    rw [← wIso_symm_testToLp hw hV, hf, LinearIsometryEquiv.symm_apply_apply]

/-- `Φ⁻¹ L̃ Φ` on `testDomainW`, for a positive smooth weight. -/
def preOpWAux (S : SymmetricSystem n m) (hw : Good w) : L2w n m w →ₗ.[ℂ] L2w n m w where
  domain := testDomainW w
  toFun := (wIso (m := m) hw).symm.toLinearEquiv.toLinearMap.comp
    ((wSys S hw).preOp.toFun.comp
      (((wIso (m := m) hw).toLinearEquiv.toLinearMap.domRestrict _).codRestrict
        (wSys S hw).preOp.domain fun f => (mem_testDomainW_iff hw f.1).1 f.2))

/-- If `Good w`, then `preOpWAux S hw` equals `(wSys S hw).preOp.conj (wIso
hw).toContinuousLinearEquiv.toLinearEquiv`. -/
theorem preOpWAux_eq_conj (S : SymmetricSystem n m) (hw : Good w) :
    preOpWAux S hw = (wSys S hw).preOp.conj (wIso hw).toContinuousLinearEquiv.toLinearEquiv :=
  LinearPMap.ext (Submodule.ext fun f => mem_testDomainW_iff hw f) fun _ _ _ => rfl

/-- Assume `U` is a smooth compactly supported test function, `U` belongs to $L^2$ with respect to
`μw w`, `h.toLp U ∈ (preOpWAux S hw).domain`, and `Good w`. Then `preOpWAux S hw ⟨h.toLp U, hf⟩`
equals `(memLp_w_of_isTest hw (hU.op S)).toLp (S.op U)`. -/
theorem preOpWAux_apply (S : SymmetricSystem n m) (hw : Good w) {U : Sp n → St m}
    (hU : IsTest U) (h : MemLp U 2 (μw w)) (hf : h.toLp U ∈ (preOpWAux S hw).domain) :
    preOpWAux S hw ⟨h.toLp U, hf⟩ = (memLp_w_of_isTest hw (hU.op S)).toLp (S.op U) := by
  have e : (⟨wIso hw (h.toLp U), (mem_testDomainW_iff hw _).1 hf⟩ : (wSys S hw).preOp.domain) =
      ⟨testToLp (isTest_sqrt_smul hw hU), ⟨_, _, rfl⟩⟩ := Subtype.ext (wIso_toLp hw hU h)
  change (wIso hw).symm ((wSys S hw).preOp ⟨wIso hw (h.toLp U), _⟩) = _
  rw [e, SymmetricSystem.preOp_apply,
    testToLp_congr _ (isTest_sqrt_smul hw (hU.op S)) (wSys_op S hw hU), wIso_symm_testToLp]
  congr 1
  funext x
  rw [smul_smul, inv_mul_cancel₀ (sqrt_ne hw x), one_smul]

end WeightedL2

namespace SymmetricSystem

variable {n m : ℕ} (S : SymmetricSystem n m)

open WeightedL2

/-- `L` on test functions in `L²_w` (for a positive smooth `w`; see `preOpW_apply`). -/
def preOpW (S : SymmetricSystem n m) (w : Sp n → ℝ) : L2w n m w →ₗ.[ℂ] L2w n m w := by
  classical
  exact if hw : Good w then preOpWAux S hw else ⟨testDomainW w, 0⟩

/-- `(S.preOpW w).domain` equals `testDomainW (m := m) w`. -/
theorem domain_preOpW (w : Sp n → ℝ) : (S.preOpW w).domain = testDomainW (m := m) w := by
  unfold preOpW
  split_ifs <;> rfl

/-- If `Good w`, then `S.preOpW w` equals `preOpWAux S hw`. -/
theorem preOpW_of_good {w : Sp n → ℝ} (hw : Good w) : S.preOpW w = preOpWAux S hw := by
  unfold preOpW
  rw [dif_pos hw]

/-- `preOpW` is `L` on test functions. -/
theorem preOpW_apply {w : Sp n → ℝ} (hw : Good w) {U : Sp n → St m} (hU : IsTest U)
    (h : MemLp U 2 (μw w)) (hf : h.toLp U ∈ (S.preOpW w).domain) :
    S.preOpW w ⟨h.toLp U, hf⟩ = (memLp_w_of_isTest hw (hU.op S)).toLp (S.op U) := by
  revert hf
  rw [preOpW_of_good S hw]
  exact preOpWAux_apply S hw hU h

/-- **Generation in `L²_w`.** -/
theorem exists_c0Semigroup_weighted {C : ℝ} (hS : S.Regular C) {w : Sp n → ℝ}
    (hw : S.IsWeight w C) :
    ∃ (T : C0Semigroup ℂ (L2w n m w)) (rateW : ℝ),
      T.generator = (S.preOpW w).closure ∧ T.IsBound 1 rateW := by
  have hg : Good w := ⟨hw.pos, hw.contDiff⟩
  obtain ⟨T, hT, hb⟩ := (wSys S hg).exists_c0Semigroup (regular_wSys hS hg hw.compat)
  refine ⟨T.conj (wIso hg).toContinuousLinearEquiv, rate n (C + n * C / 2), ?_,
    hb.conj_isometry _⟩
  have hcl : (wSys S hg).preOp.IsClosable := by
    by_contra hnc
    have h1 : (wSys S hg).preOp.IsClosed := by
      rw [← LinearPMap.closure_def' hnc, ← hT]
      exact T.isClosed_generator
    exact hnc h1.isClosable
  rw [C0Semigroup.generator_conj, hT, preOpW_of_good S hg, preOpWAux_eq_conj,
    LinearPMap.closure_conj _ hcl]

end SymmetricSystem

end HyperbolicEquations

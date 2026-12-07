import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.TestFunction
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry

/-!
# The operator `L` on `Hᵏ_w`

The weighted Sobolev space `Hᵏ_w(ℝⁿ; ℂᵐ)` is `PDEResLib.WeightedWkpSpace volume w 2 k (St m)`
for a continuous weight `w` on `ℝⁿ` (`PDEResLib.ContinuousWeight ⊤`), a complex Hilbert space in
which the test functions `𝓓(ℝⁿ, ℂᵐ)` (Mathlib's `TestFunction`) are dense
(`WeightedWkpSpace.denseRange_ofTestFunction`). `Hk n m k` is the unweighted space (`w = 1`), and
`toL2one` its inclusion into the `L²` of K5 batch 1.

`preOpHk S k w` is the operator `L U = −(Σ_k A_k ∂_k U + B U)` on test functions, as a densely
defined operator on `Hᵏ_w`. Its closure is the generator in `Hᵏ_w` (`Generation.lean`,
`Weighted.lean`).

The energy estimates are computed in coordinates: `hkInner k w U V` and `hkNormSq k w U` are the
weighted `Hᵏ` inner product and squared norm `Σ_{j ≤ k} Σ_i ∫ w ⟪∂ᵢU, ∂ᵢV⟫` of functions, with the
classical partial derivatives `∂ᵢ U x = D^j U x (e_{i 0}, …, e_{i (j-1)})` along ordered tuples
`i : Fin j → Fin n` of coordinate directions; on test functions they are the inner product and
the squared norm of `Hᵏ_w` (`inner_ofTestFunction_eq_hkInner`,
`norm_sq_ofTestFunction_eq_hkNormSq`).

## Main definitions

* `hkInner`, `hkNormSq`; `IsTest.toTestFunction`; `Hk n m k`; `toL2one`;
  `SymmetricSystem.opTest S : 𝓓 →ₗ 𝓓`; `SymmetricSystem.preOpHk S k w`.

## Main statements

* `inner_ofTestFunction_eq_hkInner`, `norm_sq_ofTestFunction_eq_hkNormSq`;
  `toL2one_ofTestFunction`, `toL2one_injective`; `SymmetricSystem.preOpHk_apply`.
-/

open MeasureTheory TopologicalSpace Distributions PDEResLib PDEResLib.WeightedWkpSpace

open scoped ContDiff InnerProductSpace

noncomputable section

namespace HyperbolicEquations

/-- The tuple `(e_{i 0}, …, e_{i (r-1)})` of coordinate vectors. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single (i l) (1 : ℝ)

variable {n m : ℕ}

/-! ### Derivatives along coordinate directions -/

/-- `x ↦ a x (F x)` is `C^r` for `C^r` maps `a` (with `ℂ`-linear values) and `F`. -/
theorem contDiff_clm_apply_complex_of {r : WithTop ℕ∞} {a : Sp n → (St m →L[ℂ] St m)}
    {F : Sp n → St m} (ha : ContDiff ℝ r a) (hF : ContDiff ℝ r F) :
    ContDiff ℝ r (fun x => a x (F x)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ (St m) (St m) ℝ ℝ).contDiff.comp ha).clm_apply hF

/-- If `F` is of differentiability order `r`, then the map `fun x => iteratedFDeriv ℝ r F x v` is
continuous. -/
theorem continuous_iteratedFDeriv_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} {F : Sp n → G} (hF : ContDiff ℝ r F) (v : Fin r → Sp n) :
    Continuous fun x => iteratedFDeriv ℝ r F x v :=
  (continuous_eval_const v).comp (hF.continuous_iteratedFDeriv le_rfl)

/-- If `F` has compact support, then the map `fun x => iteratedFDeriv ℝ r F x v` has compact
support. -/
theorem hasCompactSupport_iteratedFDeriv_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : Sp n → G} (hF : HasCompactSupport F) (r : ℕ) (v : Fin r → Sp n) :
    HasCompactSupport fun x => iteratedFDeriv ℝ r F x v :=
  (hF.iteratedFDeriv (𝕜 := ℝ) r).comp_left
    (g := fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r => Sp n) G => T v) rfl

/-- The coordinate tuple of `Fin.cons a i` is `Fin.cons e_a (e_i)`. -/
theorem single_comp_cons {r : ℕ} (a : Fin n) (i : Fin r → Fin n) :
    (𝐞[(Fin.cons a i : Fin (r + 1) → Fin n)] : Fin (r + 1) → Sp n) =
      Fin.cons (EuclideanSpace.single a (1 : ℝ)) 𝐞[i] := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- `∂_{(a, i)} F = ∂_a ∂_i F` where `D^r F` is differentiable. -/
theorem iteratedFDeriv_cons_apply {F : Sp n → St m} {r : ℕ} {x : Sp n}
    (hF : DifferentiableAt ℝ (iteratedFDeriv ℝ r F) x) (a : Fin n) (i : Fin r → Fin n) :
    iteratedFDeriv ℝ (r + 1) F x 𝐞[(Fin.cons a i : Fin (r + 1) → Fin n)] =
      pd a (fun y => iteratedFDeriv ℝ r F y 𝐞[i]) x := by
  rw [single_comp_cons, iteratedFDeriv_succ_apply_cons hF]
  rfl

/-- Multiplication of test functions by a smooth real function. -/
def smulTest (f : Sp n → ℝ) (hf : ContDiff ℝ ∞ f) :
    𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) where
  toFun U := ⟨fun x => f x • U x, hf.smul U.contDiff, U.hasCompactSupport.smul_left (f := f),
    by simp⟩
  map_add' U V := TestFunction.ext fun x => by simp [smul_add]
  map_smul' c U := TestFunction.ext fun x => by simp [smul_comm (f x) c]

/-- If `f` is smooth, then `(smulTest f hf U : Sp n → St m)` is given pointwise by `fun x => f x •
U x`. -/
@[simp]
theorem coe_smulTest (f : Sp n → ℝ) (hf : ContDiff ℝ ∞ f) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    (smulTest f hf U : Sp n → St m) = fun x => f x • U x :=
  rfl


/-! ### The weighted energies in coordinates -/

/-- The weighted `Hᵏ` inner product `Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫ w ⟪∂ᵢU, ∂ᵢV⟫` of two
functions, `∂ᵢ U x = D^j U x (e_{i 0}, …, e_{i (j-1)})`. -/
def hkInner (k : ℕ) (w : Sp n → ℝ) (U V : Sp n → St m) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), ∑ i : Fin j → Fin n, ∫ x, (w x : ℂ) *
    ⟪iteratedFDeriv ℝ j U x (fun l => EuclideanSpace.single (i l) (1 : ℝ)),
      iteratedFDeriv ℝ j V x (fun l => EuclideanSpace.single (i l) (1 : ℝ))⟫_ℂ

/-- The weighted squared `Hᵏ` norm `Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫ w ‖∂ᵢU‖²` of a function. -/
def hkNormSq (k : ℕ) (w : Sp n → ℝ) (U : Sp n → St m) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ i : Fin j → Fin n, ∫ x, w x *
    ‖iteratedFDeriv ℝ j U x (fun l => EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2

/-- The real part of `hkInner k w U U` equals `hkNormSq k w U`. -/
theorem re_hkInner_self (k : ℕ) (w : Sp n → ℝ) (U : Sp n → St m) :
    RCLike.re (hkInner k w U U) = hkNormSq k w U := by
  simp only [hkInner, hkNormSq, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x, (w x : ℂ) *
      ⟪iteratedFDeriv ℝ j U x (fun l => EuclideanSpace.single (i l) (1 : ℝ)),
        iteratedFDeriv ℝ j U x (fun l => EuclideanSpace.single (i l) (1 : ℝ))⟫_ℂ =
      ((w x * ‖iteratedFDeriv ℝ j U x (fun l => EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2 :
        ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [integral_congr_ae (ae_of_all _ h), integral_complex_ofReal]
  exact Complex.ofReal_re _

/-! ### Test functions -/

/-- A test function is a test function in the sense of `IsTest`. -/
theorem isTest_testFunction (U : 𝓓((⊤ : Opens (Sp n)), St m)) : IsTest (U : Sp n → St m) :=
  ⟨U.contDiff, U.hasCompactSupport⟩

/-- A function with `IsTest U`, as a test function. -/
def IsTest.toTestFunction {U : Sp n → St m} (hU : IsTest U) : 𝓓((⊤ : Opens (Sp n)), St m) :=
  ⟨U, hU.1, hU.2, by simp⟩

/-- If `U` is a smooth compactly supported test function, then `(hU.toTestFunction : Sp n → St m)`
equals `U`. -/
@[simp]
theorem IsTest.coe_toTestFunction {U : Sp n → St m} (hU : IsTest U) :
    (hU.toTestFunction : Sp n → St m) = U :=
  rfl

/-! ### Topological-algebra instances on `Hᵏ_w` -/

/-! The generic instance search for the `Prop`-valued classes below on
`WeightedWkpSpace volume w 2 k (St m)` explores the whole algebraic hierarchy and takes seconds;
these direct instances (derived from the normed structure) avoid it. -/

/-- Continuity of addition on `WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)`. -/
instance instContinuousAddHkw (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : ℕ) :
    ContinuousAdd (WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd

/-- The weighted Sobolev topology is Hausdorff. -/
instance instT2SpaceHkw (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : ℕ) :
    T2Space (WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)) :=
  t2Space_of_metrizableSpace

/-- Continuity of scalar multiplication on `WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St
m)`. -/
instance instContinuousSMulHkw (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : ℕ) :
    ContinuousSMul ℂ (WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)) :=
  @IsBoundedSMul.continuousSMul _ _ _ _ _ _ _
    (@NormedSpace.toIsBoundedSMul _ _ _ _ WeightedWkpSpace.instNormedSpace)

/-- Continuity of multiplication by a fixed scalar on `WeightedWkpSpace (volume : Measure (Sp n))
w 2 k (St m)`. -/
instance instContinuousConstSMulHkw (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : ℕ) :
    ContinuousConstSMul ℂ (WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)) :=
  @ContinuousSMul.continuousConstSMul _ _ _ _ _ (instContinuousSMulHkw w k)

/-- The inner product of `Hᵏ_w` on test functions, in coordinates. -/
theorem inner_ofTestFunction_eq_hkInner (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : ℕ)
    (U V : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪(ofTestFunction U : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)),
      ofTestFunction V⟫_ℂ = hkInner k w U V := by
  rw [inner_ofTestFunction_euclidean, hkInner, ← Fin.sum_univ_eq_sum_range]
  simp only [Opens.coe_top, Measure.restrict_univ]
  rfl

/-- The squared norm of `Hᵏ_w` on test functions, in coordinates. -/
theorem norm_sq_ofTestFunction_eq_hkNormSq (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : ℕ)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ‖(ofTestFunction U : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m))‖ ^ 2 =
      hkNormSq k w U := by
  rw [@norm_sq_eq_re_inner ℂ, inner_ofTestFunction_eq_hkInner, re_hkInner_self]

/-! ### Unweighted `Hᵏ` and its inclusion into `L²` -/

/-- Unweighted `Hᵏ(ℝⁿ; ℂᵐ)`. -/
abbrev Hk (n m k : ℕ) :=
  WeightedWkpSpace (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ : Opens (Sp n))) 2 k (St m)

/-- Test functions are dense in `Hᵏ`. -/
theorem denseRange_ofTestFunction_hk (k : ℕ) :
    DenseRange (ofTestFunction : 𝓓((⊤ : Opens (Sp n)), St m) → Hk n m k) :=
  denseRange_ofTestFunction ENNReal.ofNat_ne_top

/-- `(ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume` equals `volume`. -/
theorem measure_one_volume :
    (ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume = volume := by
  rw [ContinuousWeight.measure_one, Opens.coe_top, Measure.restrict_univ]

/-- `(∀ᵐ x ∂(ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume, P x)` if and only if for
almost every `x` with respect to `(volume : Measure (Sp n))`, `P x`. -/
theorem ae_one_iff {P : Sp n → Prop} :
    (∀ᵐ x ∂(ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume, P x) ↔
      ∀ᵐ x ∂(volume : Measure (Sp n)), P x := by
  rw [measure_one_volume]

/-- The $L^2$ seminorm of `f` for `(ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume`
equals the $L^2$ seminorm of `f` for `volume`. -/
theorem eLpNorm_one_eq (f : Sp n → St m) :
    eLpNorm f 2 ((ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume) =
      eLpNorm f 2 volume := by
  rw [measure_one_volume]

/-- `(u : Sp n → St m)` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_volume {k : ℕ} (u : Hk n m k) : MemLp (u : Sp n → St m) 2 volume := by
  have key : ∀ f : Sp n → St m,
      MemLp f 2 ((ContinuousWeight.one (⊤ : Opens (Sp n))).measure volume) → MemLp f 2 volume :=
    fun f hf => by rwa [measure_one_volume] at hf
  exact key _ (Lp.memLp u.toLp)

/-- The inclusion `Hᵏ → L²` (the `L²` of K5 batch 1). -/
def toL2one (k : ℕ) : Hk n m k →L[ℂ] L2 n m :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_volume u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_one_iff.1 ?_)
        exact Lp.coeFn_add u.toLp v.toLp
      map_smul' := fun c u => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_one_iff.1 ?_)
        exact Lp.coeFn_smul c u.toLp } 1 fun u => by
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (norm_toLp_le u)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_one_eq]

/-- `(toL2one k u : Sp n → St m)` agrees with `u` almost everywhere with respect to `volume`. -/
theorem coeFn_toL2one (k : ℕ) (u : Hk n m k) :
    (toL2one k u : Sp n → St m) =ᵐ[volume] u :=
  (memLp_volume u).coeFn_toLp

/-- `toL2one k (ofTestFunction U : Hk n m k)` equals `testToLp (isTest_testFunction U)`. -/
theorem toL2one_ofTestFunction (k : ℕ) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    toL2one k (ofTestFunction U : Hk n m k) = testToLp (isTest_testFunction U) :=
  MemLp.toLp_congr (memLp_volume _) _ (ae_one_iff.1 (coeFn_ofTestFunction U))

/-- `toL2one (n := n) (m := m) k` is injective. -/
theorem toL2one_injective (k : ℕ) : Function.Injective (toL2one (n := n) (m := m) k) := by
  intro u v h
  refine ext (Lp.ext ?_)
  have h1 := (coeFn_toL2one k u).symm.trans ((congrArg (fun f : L2 n m => (f : Sp n → St m)) h
    ▸ coeFn_toL2one k v))
  exact ae_one_iff.2 h1

namespace SymmetricSystem

variable (S : SymmetricSystem n m)

/-- `L` on test functions. -/
def opTest : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) where
  toFun U := (IsTest.op S (isTest_testFunction U)).toTestFunction
  map_add' U V := TestFunction.ext fun x => congrFun
    (S.op_add (isTest_testFunction U) (isTest_testFunction V)) x
  map_smul' c U := TestFunction.ext fun x => congrFun
    (S.op_const_smul (isTest_testFunction U) c) x

/-- `(S.opTest U : Sp n → St m)` equals `S.op U`. -/
@[simp]
theorem coe_opTest (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    (S.opTest U : Sp n → St m) = S.op U :=
  rfl

/-- `L` on test functions as a densely defined operator on `Hᵏ_w`. -/
def preOpHk (k : ℕ) (w : ContinuousWeight (⊤ : Opens (Sp n))) :
    WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) →ₗ.[ℂ]
      WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m) :=
  ⟨LinearMap.range (testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m)),
    (testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m) ∘ₗ S.opTest) ∘ₗ
      (LinearEquiv.ofInjective (testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m))
        ofTestFunction_injective).symm.toLinearMap⟩

/-- `S.preOpHk k w ⟨ofTestFunction U, ⟨U, rfl⟩⟩` equals `ofTestFunction (S.opTest U)`. -/
theorem preOpHk_apply (k : ℕ) (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    S.preOpHk k w ⟨ofTestFunction U, ⟨U, rfl⟩⟩ = ofTestFunction (S.opTest U) := by
  have h : (LinearEquiv.ofInjective (testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m))
      ofTestFunction_injective).symm ⟨ofTestFunction U, ⟨U, rfl⟩⟩ = U := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  change testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m)
    (S.opTest ((LinearEquiv.ofInjective (testFunctionToWeightedWkpSpace ℂ volume w 2 k (St m))
      ofTestFunction_injective).symm ⟨ofTestFunction U, ⟨U, rfl⟩⟩)) = _
  rw [h]
  rfl

end SymmetricSystem

end HyperbolicEquations

end

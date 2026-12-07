import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Basic
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.WeightedL2.Generation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Commutator
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Norm
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDerivNorm
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry

/-!
# The energy estimate in weighted `Hᵏ`

For a symmetric system `L U = −(Σ_k A_k ∂_k U + B U)` (`SymmetricSystem.op`) with
`‖∂A_k‖, ‖B‖ ≤ C` (`Regular`), derivatives of `A_k` and `B` of orders `1, …, k` bounded
(`CoeffBound`; `A_k` may grow linearly), and a smooth weight `w` compatible with the principal
part (`‖A_k‖ ‖∇w‖ ≤ C w`):

  `Re ⟨L U, U⟩_{Hᵏ_w} ≤ ω ‖U‖²_{Hᵏ_w}`   for test functions `U`   (`exists_re_hkInner_op_le`).

Proof: for each ordered tuple `i` with `|i| ≤ k`, writing `∂ᵢ U x = D^{|i|} U x (e_{i 0}, …)`,
`∂ᵢ(L U) = L(∂ᵢ U) − Σ_k [∂ᵢ, A_k] ∂_k U − [∂ᵢ, B] U` (`iteratedFDeriv_op_apply`). The principal
term satisfies the weighted `L²` energy identity (`Re ⟨L V, V⟩_{L²_w} = ½ ⟨(div A + A·∇w/w − 2B) V,
V⟩`, integration by parts with the weight), bounded by `C ‖V‖²_{L²_w}`. The commutators are
bounded by `integral_commut_le_cst` (`‖[∂ᵢ, a] V‖²_{L²_w} ≤ C' ‖V‖²_{H^{|i|−1}_w}`, from the
basis-free commutator estimate `PDEResLib.norm_iteratedFDeriv_clm_apply_sub_le`), applied with
`V = ∂_k U`. Sum over `i`.

This is the a priori estimate behind generation in `Hᵏ_w` (`Generation.lean`, `Weighted.lean`).
-/

open MeasureTheory Set TopologicalSpace Distributions PDEResLib

open scoped InnerProductSpace ContDiff

noncomputable section

namespace HyperbolicEquations

/-- The tuple `(e_{i 0}, …, e_{i (r-1)})` of coordinate vectors. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single (i l) (1 : ℝ)

variable {n m : ℕ}

/-- `a` is `Cᵏ` with `‖Dʲ a‖ ≤ C` for `1 ≤ j ≤ k` (`a` itself may grow, e.g. linearly). -/
structure CoeffBound (a : Sp n → (St m →L[ℂ] St m)) (k : ℕ) (C : ℝ) : Prop where
  /-- `a` is of differentiability order `k`. -/
  contDiff : ContDiff ℝ k a
  /-- The constant `C` bounds the norms of all derivatives of orders one through `k` at every
  point. -/
  deriv_le : ∀ j, 1 ≤ j → j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ C

namespace SymmetricSystem

variable (S : SymmetricSystem n m)

section Helpers

/-! ### Partial derivatives and iterated derivatives -/

/-- If `F` is smooth, then the partial derivative of `F` in direction `k` is smooth. -/
theorem contDiff_pd_of_contDiff {F : Sp n → St m} (hF : ContDiff ℝ ∞ F) (k : Fin n) :
    ContDiff ℝ ∞ (pd k F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const

/-- If `F` is of differentiability order `r + 1`, then the partial derivative of `F` in direction
`k` is of differentiability order `r`. -/
theorem contDiff_pd_of_contDiff_succ {r : ℕ} {F : Sp n → St m} (hF : ContDiff ℝ (r + 1) F)
    (k : Fin n) : ContDiff ℝ r (pd k F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const

/-- `∂_i ∂_k F = ∂_{(k, i)} F` at a point where `F` is `C^{|i|+1}`. -/
theorem iteratedFDeriv_pd_apply {F : Sp n → St m} {r : ℕ} {x : Sp n}
    (hF : ContDiffAt ℝ (r + 1) F x) (k : Fin n) (i : Fin r → Fin n) :
    iteratedFDeriv ℝ r (pd k F) x 𝐞[i] =
      iteratedFDeriv ℝ (r + 1) F x 𝐞[(Fin.cons k i : Fin (r + 1) → Fin n)] := by
  rw [iteratedFDeriv_cons_apply (hF.differentiableAt_iteratedFDeriv (m := r) (by norm_cast; omega))]
  exact iteratedFDeriv_fderiv_apply_comm hF _ _

/-! ### Commutators and the derivatives of `L U` -/

/-- The commutator `∂ᵢ(a F) − a ∂ᵢF`. -/
def commut (a : Sp n → (St m →L[ℂ] St m)) {r : ℕ} (i : Fin r → Fin n) (F : Sp n → St m)
    (x : Sp n) : St m :=
  iteratedFDeriv ℝ r (fun y => a y (F y)) x 𝐞[i] - a x (iteratedFDeriv ℝ r F x 𝐞[i])

/-- `commut a i F` vanishes. -/
theorem commut_zero (a : Sp n → (St m →L[ℂ] St m)) (i : Fin 0 → Fin n) (F : Sp n → St m) :
    commut a i F = 0 := by
  funext x
  simp [commut]

/-- If `a` is of differentiability order `r` and `F` is of differentiability order `r`, then
`commut a i F` is continuous. -/
theorem continuous_commut {r : ℕ} {a : Sp n → (St m →L[ℂ] St m)} (ha : ContDiff ℝ r a)
    {F : Sp n → St m} (hF : ContDiff ℝ r F) (i : Fin r → Fin n) :
    Continuous (commut a i F) :=
  (continuous_iteratedFDeriv_apply (contDiff_clm_apply_complex_of ha hF) _).sub
    (ha.continuous.clm_apply (continuous_iteratedFDeriv_apply hF _))

/-- If `F` has compact support, then `commut a i F` has compact support. -/
theorem hasCompactSupport_commut (a : Sp n → (St m →L[ℂ] St m)) {F : Sp n → St m}
    (hF : HasCompactSupport F) {r : ℕ} (i : Fin r → Fin n) :
    HasCompactSupport (commut a i F) := by
  refine (hasCompactSupport_iteratedFDeriv_apply (hF.mono fun x hx h0 => hx (by simp [h0])) r
    _).sub ((hasCompactSupport_iteratedFDeriv_apply hF r 𝐞[i]).mono fun x hx h0 =>
      hx (by simp [h0]))

/-- `∂ᵢ(L U) = L(∂ᵢU) − Σₖ [∂ᵢ, Aₖ] ∂ₖU − [∂ᵢ, B] U`. -/
theorem iteratedFDeriv_op_apply {r : ℕ} {U : Sp n → St m} (hU : ContDiff ℝ (r + 1) U)
    (i : Fin r → Fin n) (x : Sp n) :
    iteratedFDeriv ℝ r (S.op U) x 𝐞[i] = S.op (fun y => iteratedFDeriv ℝ r U y 𝐞[i]) x -
      (∑ k, commut (S.A k) i (pd k U) x + commut S.B i U x) := by
  have hf : ∀ k, ContDiff ℝ r (fun y => S.A k y (pd k U y)) := fun k =>
    contDiff_clm_apply_complex_of (contDiff_infty.1 (S.contDiff_A k) r)
      (contDiff_pd_of_contDiff_succ hU k)
  have hg : ContDiff ℝ r (fun y => S.B y (U y)) :=
    contDiff_clm_apply_complex_of (contDiff_infty.1 S.contDiff_B r)
      (hU.of_le (by exact_mod_cast Nat.le_succ r))
  have e : S.op U = -((fun y => ∑ k, S.A k y (pd k U y)) + fun y => S.B y (U y)) := rfl
  have hc : ∀ k, pd k (fun y => iteratedFDeriv ℝ r U y 𝐞[i]) x =
      iteratedFDeriv ℝ r (pd k U) x 𝐞[i] := fun k =>
    (iteratedFDeriv_fderiv_apply_comm hU.contDiffAt _ _).symm
  rw [e, iteratedFDeriv_neg_apply,
    iteratedFDeriv_add_apply (ContDiff.sum fun k _ => hf k).contDiffAt hg.contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun k _ => (hf k).contDiffAt)]
  simp only [_root_.neg_apply, _root_.add_apply, _root_.sum_apply, commut, op, hc,
    Finset.sum_sub_distrib]
  abel

/-! ### Weighted `Hᵏ` norms -/

/-- `hkNormSq k w V` is nonnegative. -/
theorem hkNormSq_nonneg' (k : ℕ) (w : ContinuousWeight (⊤ : Opens (Sp n))) (V : Sp n → St m) :
    0 ≤ hkNormSq k w V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun x => mul_nonneg (w.pos_of_top x).le (sq_nonneg _)

/-- If `j ≤ k`, then `hkNormSq j w V` is bounded above by `hkNormSq k w V`. -/
theorem hkNormSq_mono {j k : ℕ} (hjk : j ≤ k) (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (V : Sp n → St m) : hkNormSq j w V ≤ hkNormSq k w V :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun x => mul_nonneg (w.pos_of_top x).le (sq_nonneg _)

/-- If `j ≤ k`, then `∫ x, w x * ‖iteratedFDeriv ℝ j V x 𝐞[i]‖ ^ 2` is bounded above by `hkNormSq
k w V`. -/
theorem integral_le_hkNormSq {j k : ℕ} (hjk : j ≤ k) (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (i : Fin j → Fin n) (V : Sp n → St m) :
    ∫ x, w x * ‖iteratedFDeriv ℝ j V x 𝐞[i]‖ ^ 2 ≤ hkNormSq k w V := by
  have h0 : ∀ (r : ℕ) (i' : Fin r → Fin n), 0 ≤ ∫ x, w x * ‖iteratedFDeriv ℝ r V x 𝐞[i']‖ ^ 2 :=
    fun _ _ => integral_nonneg fun x => mul_nonneg (w.pos_of_top x).le (sq_nonneg _)
  calc ∫ x, w x * ‖iteratedFDeriv ℝ j V x 𝐞[i]‖ ^ 2
      ≤ ∑ i' : Fin j → Fin n, ∫ x, w x * ‖iteratedFDeriv ℝ j V x 𝐞[i']‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' : Fin j → Fin n =>
          ∫ x, w x * ‖iteratedFDeriv ℝ j V x 𝐞[i']‖ ^ 2) (fun i' _ => h0 j i') (Finset.mem_univ i)
    _ ≤ hkNormSq k w V :=
        Finset.single_le_sum (f := fun r => ∑ i' : Fin r → Fin n,
          ∫ x, w x * ‖iteratedFDeriv ℝ r V x 𝐞[i']‖ ^ 2)
          (fun r _ => Finset.sum_nonneg fun i' _ => h0 r i')
          (Finset.mem_range.2 (by omega : j < k + 1))

/-- `‖∂ₖU‖_{Hʲ_w} ≤ ‖U‖_{H^{j+1}_w}`. -/
theorem hkNormSq_pd_le (j : ℕ) {U : Sp n → St m} (hU : ContDiff ℝ (j + 1) U)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) (k : Fin n) :
    hkNormSq j w (pd k U) ≤ hkNormSq (j + 1) w U := by
  have h0 : ∀ {r : ℕ} (i' : Fin r → Fin n), 0 ≤ ∫ x, w x * ‖iteratedFDeriv ℝ r U x 𝐞[i']‖ ^ 2 :=
    fun _ => integral_nonneg fun x => mul_nonneg (w.pos_of_top x).le (sq_nonneg _)
  rw [hkNormSq, hkNormSq, Finset.sum_range_succ' _ (j + 1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun r hr => ?_)
    (Finset.sum_nonneg fun i' _ => h0 i')
  have hr : r ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have e : ∀ (i : Fin r → Fin n) (x : Sp n), iteratedFDeriv ℝ r (pd k U) x 𝐞[i] =
      iteratedFDeriv ℝ (r + 1) U x 𝐞[(Fin.cons k i : Fin (r + 1) → Fin n)] := fun i x =>
    iteratedFDeriv_pd_apply ((hU.of_le (by exact_mod_cast Nat.succ_le_succ hr)).contDiffAt) k i
  simp_rw [e]
  rw [← Finset.sum_image (s := Finset.univ)
    (f := fun i' : Fin (r + 1) → Fin n => ∫ x, w x * ‖iteratedFDeriv ℝ (r + 1) U x 𝐞[i']‖ ^ 2)
    (g := fun i : Fin r → Fin n => (Fin.cons k i : Fin (r + 1) → Fin n))
    (fun x _ y _ h => Fin.cons_right_injective (α := fun _ => Fin n) k h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i' _ _ => h0 i'

/-! ### Integrability and pointwise inequalities -/

/-- If `f` is continuous and `f` has compact support, then `fun x => w x * ‖f x‖ ^ 2` is
integrable. -/
theorem integrable_weight_mul_norm_sq (w : ContinuousWeight (⊤ : Opens (Sp n)))
    {f : Sp n → St m} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => w x * ‖f x‖ ^ 2) := by
  have hs : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    hc.comp_left (g := fun v : St m => ‖v‖ ^ 2) (by simp)
  exact (w.continuous_of_top.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport hs.mul_left

/-- Assume `F` is continuous, `V` is continuous, and `V` has compact support. Then `fun x => (w x
: ℂ) * ⟪F x, V x⟫_ℂ` is integrable. -/
theorem integrable_weight_inner (w : ContinuousWeight (⊤ : Opens (Sp n))) {F V : Sp n → St m}
    (hF : Continuous F) (hV : Continuous V) (hVc : HasCompactSupport V) :
    Integrable (fun x => (w x : ℂ) * ⟪F x, V x⟫_ℂ) :=
  ((Complex.continuous_ofReal.comp w.continuous_of_top).mul
    (hF.inner hV)).integrable_of_hasCompactSupport
    (hVc.mono fun x hx h0 => hx (by simp [h0]))

/-- The real part of `(w : ℂ) * ⟪u, v⟫_ℂ` equals `w * RCLike.re ⟪u, v⟫_ℂ`. -/
theorem re_ofReal_mul_inner (w : ℝ) (u v : St m) :
    RCLike.re ((w : ℂ) * ⟪u, v⟫_ℂ) = w * RCLike.re ⟪u, v⟫_ℂ := by
  simp

/-- `−Re (w ⟪c, v⟫) ≤ w ‖c‖²/2 + w ‖v‖²/2`. -/
theorem neg_re_mul_inner_le {w : ℝ} (hw : 0 ≤ w) (c v : St m) :
    -RCLike.re ((w : ℂ) * ⟪c, v⟫_ℂ) ≤ w * ‖c‖ ^ 2 / 2 + w * ‖v‖ ^ 2 / 2 := by
  have h2 : -RCLike.re ⟪c, v⟫_ℂ ≤ ‖c‖ * ‖v‖ :=
    (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have h3 : ‖c‖ * ‖v‖ ≤ ‖c‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖c‖ - ‖v‖)]
  rw [re_ofReal_mul_inner]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) hw]

/-- The pointwise inequality behind the energy estimate. -/
theorem re_mul_inner_sub_le {w : ℝ} (hw : 0 ≤ w) (a v b : St m) (c : Fin n → St m) :
    RCLike.re ((w : ℂ) * ⟪a - (∑ l, c l + b), v⟫_ℂ) ≤ RCLike.re ((w : ℂ) * ⟪a, v⟫_ℂ) +
      ∑ l, (w * ‖c l‖ ^ 2 / 2 + w * ‖v‖ ^ 2 / 2) + (w * ‖b‖ ^ 2 / 2 + w * ‖v‖ ^ 2 / 2) := by
  have hs := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => neg_re_mul_inner_le hw (c l) v
  rw [Finset.sum_neg_distrib] at hs
  have hb := neg_re_mul_inner_le hw b v
  simp only [inner_sub_left, inner_add_left, sum_inner, mul_sub, mul_add, Finset.mul_sum,
    map_sub, map_add, map_sum]
  linarith

/-! ### The weighted `L²` energy estimate -/

/-- `Re ∫ w ⟪L V, V⟫ ≤ C₁ ∫ w ‖V‖²`, by conjugation with `√w` and the `L²` estimate. -/
theorem integral_re_weight_inner_op_le {C : ℝ} (hS : S.Regular C) {w : Sp n → ℝ}
    (hg : WeightedL2.Good w) (hW : ∀ j x, ‖S.A j x‖ * ‖fderiv ℝ w x‖ ≤ C * w x)
    {V : Sp n → St m} (hV : IsTest V) :
    ∫ x, RCLike.re ((w x : ℂ) * ⟪S.op V x, V x⟫_ℂ) ≤
      rate n (C + n * C / 2) * ∫ x, w x * ‖V x‖ ^ 2 := by
  have hV' := WeightedL2.isTest_sqrt_smul hg hV
  have h := re_inner_preOp_le (WeightedL2.wSys S hg) (WeightedL2.regular_wSys hS hg hW)
    ⟨testToLp hV', ⟨_, hV', rfl⟩⟩
  change RCLike.re ⟪(WeightedL2.wSys S hg).preOp ⟨testToLp hV', ⟨_, hV', rfl⟩⟩,
    testToLp hV'⟫_ℂ ≤ _ at h
  have hnorm : ‖testToLp hV'‖ ^ 2 = ∫ x, w x * ‖V x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_testToLp, ← integral_re
      (integrable_inner_of_isTest_left hV'.1.continuous hV')]
    congr 1
    funext x
    rw [inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hg.1 x).le]
  rw [preOp_apply, inner_testToLp, ← integral_re (integrable_inner_of_isTest_right
    (hV'.op (WeightedL2.wSys S hg)).1.continuous hV'), WeightedL2.wSys_op S hg hV, hnorm] at h
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) h
  have hs : √(w x) * √(w x) = w x := Real.mul_self_sqrt (hg.1 x).le
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    re_ofReal_mul_inner]
  rw [← mul_assoc, ← Complex.ofReal_mul, hs, re_ofReal_mul_inner]

/-! ### Commutator bounds -/

/-- `∂ₖU` as a test function. -/
def pdT (k : Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)) : 𝓓((⊤ : Opens (Sp n)), St m) :=
  ⟨pd k (U : Sp n → St m), contDiff_pd_of_contDiff U.contDiff k,
    U.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _, by simp⟩

/-- `((pdT k U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m)` equals the partial derivative of `(U
: Sp n → St m)` in direction `k`. -/
@[simp] theorem coe_pdT (k : Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ((pdT k U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) = pd k (U : Sp n → St m) := rfl

/-- **Pointwise commutator estimate**: `‖[∂ᵢ, a] V x‖ ≤ 2^j C Σ_{r < j} ‖D^r V x‖`. -/
theorem norm_commut_le {a : Sp n → (St m →L[ℂ] St m)} {k : ℕ} {C : ℝ} (ha : CoeffBound a k C)
    {j : ℕ} {V : Sp n → St m} (hV : ContDiff ℝ j V) (hjk : j ≤ k) (i : Fin j → Fin n)
    (x : Sp n) :
    ‖commut a i V x‖ ≤ 2 ^ j * C * ∑ r ∈ Finset.range j, ‖iteratedFDeriv ℝ r V x‖ := by
  set L := ContinuousLinearMap.restrictScalarsIsometry ℂ (St m) (St m) ℝ ℝ
  have ha' : ContDiff ℝ j (L ∘ a) :=
    L.toContinuousLinearMap.contDiff.comp (ha.contDiff.of_le (by exact_mod_cast hjk))
  have hC : ∀ r, 1 ≤ r → r ≤ j → ‖iteratedFDeriv ℝ r (L ∘ a) x‖ ≤ C := fun r h1 h2 => by
    rw [L.norm_iteratedFDeriv_comp_left (ha.contDiff.contDiffAt) (by exact_mod_cast h2.trans hjk)]
    exact ha.deriv_le r h1 (h2.trans hjk) x
  have h := norm_iteratedFDeriv_clm_apply_sub_le ha' hV hC
  refine le_trans (le_of_eq_of_le ?_ (norm_apply_single_le_norm _ i)) h
  rfl

/-- `‖A‖² ≤ nʳ Σ_s ‖A (e_s)‖²` for a multilinear map on `(ℝⁿ)ʳ`. -/
theorem norm_sq_le_sum_norm_apply_single_sq {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => Sp n) (St m)) :
    ‖A‖ ^ 2 ≤ n ^ r * ∑ s : Fin r → Fin n, ‖A 𝐞[s]‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_sum_norm_apply_single A) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
  simp

/-- The explicit commutator constant `(2^j C)² j (n + 1)^j`. -/
def commCst (n j : ℕ) (C : ℝ) : ℝ := (2 ^ j * C) ^ 2 * j * (n + 1) ^ j

/-- `commCst n j C` is nonnegative. -/
theorem commCst_nonneg (n j : ℕ) (C : ℝ) : 0 ≤ commCst n j C := by
  unfold commCst; positivity

/-- Pointwise squared commutator bound in terms of the partial derivatives of `V`. -/
theorem norm_commut_sq_le {a : Sp n → (St m →L[ℂ] St m)} {k : ℕ} {C : ℝ} (ha : CoeffBound a k C)
    {j : ℕ} {V : Sp n → St m} (hV : ContDiff ℝ j V) (hjk : j ≤ k) (i : Fin j → Fin n)
    (x : Sp n) :
    ‖commut a i V x‖ ^ 2 ≤ commCst n j C *
      ∑ r ∈ Finset.range j, ∑ i' : Fin r → Fin n, ‖iteratedFDeriv ℝ r V x 𝐞[i']‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_commut_le ha hV hjk i x) 2).trans ?_
  rw [commCst, mul_pow, mul_assoc _ (j : ℝ), mul_assoc]
  gcongr _ * ?_
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  rw [Finset.card_range, mul_assoc (j : ℝ)]
  gcongr (j : ℝ) * ?_
  rw [Finset.mul_sum]
  gcongr with r hr
  refine (norm_sq_le_sum_norm_apply_single_sq (iteratedFDeriv ℝ r V x)).trans ?_
  gcongr
  norm_cast
  exact (Nat.pow_le_pow_left n.le_succ r).trans
    (Nat.pow_le_pow_right n.succ_pos (Finset.mem_range.1 hr).le)

/-- `w ‖∂ᵢ V‖²` is integrable for a test function `V`. -/
theorem integrable_weight_mul_norm_iteratedFDeriv_sq (w : ContinuousWeight (⊤ : Opens (Sp n)))
    (V : 𝓓((⊤ : Opens (Sp n)), St m)) {r : ℕ} (i : Fin r → Fin n) :
    Integrable (fun x => w x * ‖iteratedFDeriv ℝ r V x 𝐞[i]‖ ^ 2) :=
  integrable_weight_mul_norm_sq w
    (continuous_iteratedFDeriv_apply (contDiff_infty.1 V.contDiff r) _)
    (hasCompactSupport_iteratedFDeriv_apply V.hasCompactSupport r _)

/-- **Commutator estimate** `‖[∂ᵢ, a] V‖²_{L²_w} ≤ commCst ‖V‖²_{H^{j−1}_w}`, `|i| = j ≤ k`. -/
theorem integral_commut_le_cst {a : Sp n → (St m →L[ℂ] St m)} {k : ℕ} {C : ℝ}
    (ha : CoeffBound a k C) (w : ContinuousWeight (⊤ : Opens (Sp n))) {j : ℕ} (hjk : j ≤ k)
    (i : Fin j → Fin n) (V : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, w x * ‖commut a i V x‖ ^ 2 ≤ commCst n j C * hkNormSq (j - 1) w V := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp [commut_zero, commCst]
  rw [hkNormSq, Nat.sub_add_cancel hj1]
  have hint := fun {r : ℕ} (i' : Fin r → Fin n) =>
    integrable_weight_mul_norm_iteratedFDeriv_sq w V i'
  have hI : Integrable (fun x => ∑ r ∈ Finset.range j, ∑ i' : Fin r → Fin n,
      w x * ‖iteratedFDeriv ℝ r V x 𝐞[i']‖ ^ 2) :=
    integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun i' _ => hint i'
  have hpt : ∀ x, w x * ‖commut a i V x‖ ^ 2 ≤ commCst n j C * ∑ r ∈ Finset.range j,
      ∑ i' : Fin r → Fin n, w x * ‖iteratedFDeriv ℝ r V x 𝐞[i']‖ ^ 2 := fun x => by
    refine (mul_le_mul_of_nonneg_left (norm_commut_sq_le ha
      (contDiff_infty.1 V.contDiff j) hjk i x) (w.pos_of_top x).le).trans_eq ?_
    simp only [Finset.mul_sum, mul_left_comm (w x)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hI.const_mul _)
    (ae_of_all _ hpt)).trans_eq ?_
  · exact mul_nonneg (w.pos_of_top x).le (sq_nonneg _)
  rw [integral_const_mul, integral_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun i' _ => hint i']
  simp_rw [integral_finsetSum _ fun i' _ => hint i']

/-- `‖[∂ᵢ, a] G U‖²_{L²_w} ≤ C' ‖U‖²_{Hᵏ_w}`, for `|i| ≤ k` and `G` losing at most one
derivative. -/
theorem exists_integral_commut_le {a : Sp n → (St m →L[ℂ] St m)} {k : ℕ} {C : ℝ}
    (ha : CoeffBound a k C) (w : ContinuousWeight (⊤ : Opens (Sp n))) {j : ℕ} (hjk : j ≤ k)
    (G : 𝓓((⊤ : Opens (Sp n)), St m) → 𝓓((⊤ : Opens (Sp n)), St m))
    (hG : 1 ≤ j → ∀ U, hkNormSq (j - 1) w (G U : Sp n → St m) ≤ hkNormSq k w (U : Sp n → St m)) :
    ∃ C', 0 ≤ C' ∧ ∀ (i : Fin j → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)),
      ∫ x, w x * ‖commut a i (G U : Sp n → St m) x‖ ^ 2 ≤
        C' * hkNormSq k w (U : Sp n → St m) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨0, le_rfl, fun i U => by simp [commut_zero]⟩
  refine ⟨commCst n j C, commCst_nonneg n j C, fun i U => ?_⟩
  exact (integral_commut_le_cst ha w hjk i (G U)).trans
    (mul_le_mul_of_nonneg_left (hG hj U) (commCst_nonneg n j C))

/-! ### The estimate for one derivative -/

/-- The constant of the energy estimate for one derivative of order `j`. -/
def iterCst (n j : ℕ) (C : ℝ) : ℝ :=
  rate n (C + n * C / 2) + ∑ _l : Fin n, (commCst n j C / 2 + 1 / 2) +
    (commCst n j C / 2 + 1 / 2)

/-- The constant of the `Hᵏ` energy estimate (depends only on `n, k, C`). -/
def hkCst (n k : ℕ) (C : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ _i : Fin j → Fin n, iterCst n j C

/-- `Re ∫ w ⟪∂ᵢ(L U), ∂ᵢU⟫ ≤ iterCst ‖U‖²_{Hᵏ_w}` for `|i| = j ≤ k`. -/
theorem re_integral_iteratedFDeriv_op_le_cst {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) (hw : ContDiff ℝ ∞ w)
    (hW : ∀ j x, ‖S.A j x‖ * ‖fderiv ℝ w x‖ ≤ C * w x) {j : ℕ} (hjk : j ≤ k)
    (i : Fin j → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    RCLike.re (∫ x, (w x : ℂ) *
        ⟪iteratedFDeriv ℝ j (S.op (U : Sp n → St m)) x 𝐞[i],
          iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]⟫_ℂ) ≤
      iterCst n j C * hkNormSq k w (U : Sp n → St m) := by
  have hGA : ∀ l : Fin n, 1 ≤ j → ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq (j - 1) w (pdT l U : Sp n → St m) ≤ hkNormSq k w (U : Sp n → St m) :=
    fun l hj U => by
      have h := hkNormSq_pd_le (j - 1)
        (by exact_mod_cast contDiff_infty.1 U.contDiff (j - 1 + 1)) w l
      rw [Nat.sub_add_cancel hj] at h
      exact h.trans (hkNormSq_mono hjk w _)
  set CA := commCst n j C
  have hC := hS.nonneg
  set C₁ := rate n (C + n * C / 2)
  have hC₁ : 0 ≤ C₁ := by simp only [C₁, rate]; positivity
  have hU : ContDiff ℝ ∞ (U : Sp n → St m) := U.contDiff
  have hUc := U.hasCompactSupport
  set u : Sp n → St m := (U : Sp n → St m)
  set N := hkNormSq k w u
  set v : Sp n → St m := fun x => iteratedFDeriv ℝ j u x 𝐞[i]
  have hv : ContDiff ℝ ∞ v := contDiff_iteratedFDeriv_apply hU j _
  have hvc : HasCompactSupport v := hasCompactSupport_iteratedFDeriv_apply hUc j _
  have hV : IsTest v := ⟨hv, hvc⟩
  have hwp : ∀ x, 0 ≤ w x := fun x => (w.pos_of_top x).le
  -- the pointwise inequality
  have hpt : ∀ x, RCLike.re ((w x : ℂ) * ⟪iteratedFDeriv ℝ j (S.op u) x 𝐞[i], v x⟫_ℂ) ≤
      RCLike.re ((w x : ℂ) * ⟪S.op v x, v x⟫_ℂ) +
      ∑ l, (w x * ‖commut (S.A l) i (pd l u) x‖ ^ 2 / 2 + w x * ‖v x‖ ^ 2 / 2) +
      (w x * ‖commut S.B i u x‖ ^ 2 / 2 + w x * ‖v x‖ ^ 2 / 2) :=
    fun x => by
      rw [S.iteratedFDeriv_op_apply (by exact_mod_cast contDiff_infty.1 hU (j + 1)) i x]
      exact re_mul_inner_sub_le (hwp x) _ _ _ _
  -- integrability
  have hLU := IsTest.op S ⟨hU, hUc⟩
  have i0 := integrable_weight_inner w (continuous_iteratedFDeriv_apply
    (contDiff_infty.1 hLU.1 j) 𝐞[i]) hv.continuous hvc
  have i1 := (integrable_weight_inner w (hV.op S).1.continuous hv.continuous hvc).re
  have hUj : ContDiff ℝ j u := contDiff_infty.1 hU j
  have iA : ∀ l, Integrable fun x => w x * ‖commut (S.A l) i (pd l u) x‖ ^ 2 :=
    fun l => integrable_weight_mul_norm_sq w
      (continuous_commut (contDiff_infty.1 (S.contDiff_A l) j)
        (contDiff_infty.1 (contDiff_pd_of_contDiff hU l) j) i)
      (hasCompactSupport_commut _ (hUc.fderiv_apply (𝕜 := ℝ) _) i)
  have iB : Integrable fun x => w x * ‖commut S.B i u x‖ ^ 2 :=
    integrable_weight_mul_norm_sq w
      (continuous_commut (contDiff_infty.1 S.contDiff_B j) hUj i)
      (hasCompactSupport_commut _ hUc i)
  have iV : Integrable fun x => w x * ‖v x‖ ^ 2 :=
    integrable_weight_mul_norm_iteratedFDeriv_sq w U i
  have iAV : ∀ l, Integrable fun x => w x * ‖commut (S.A l) i (pd l u) x‖ ^ 2 / 2 +
      w x * ‖v x‖ ^ 2 / 2 := fun l => ((iA l).div_const 2).add (iV.div_const 2)
  have iS : Integrable fun x => ∑ l, (w x * ‖commut (S.A l) i (pd l u) x‖ ^ 2 / 2 +
      w x * ‖v x‖ ^ 2 / 2) := integrable_finsetSum _ fun l _ => iAV l
  have iT : Integrable fun x => w x * ‖commut S.B i u x‖ ^ 2 / 2 + w x * ‖v x‖ ^ 2 / 2 :=
    (iB.div_const 2).add (iV.div_const 2)
  have i1S : Integrable fun x => RCLike.re ((w x : ℂ) * ⟪S.op v x, v x⟫_ℂ) + ∑ l, (w x *
      ‖commut (S.A l) i (pd l u) x‖ ^ 2 / 2 + w x * ‖v x‖ ^ 2 / 2) := i1.add iS
  have iR : Integrable fun x => RCLike.re ((w x : ℂ) * ⟪S.op v x, v x⟫_ℂ) + ∑ l, (w x *
      ‖commut (S.A l) i (pd l u) x‖ ^ 2 / 2 + w x * ‖v x‖ ^ 2 / 2) +
      (w x * ‖commut S.B i u x‖ ^ 2 / 2 + w x * ‖v x‖ ^ 2 / 2) :=
    i1S.add iT
  rw [← integral_re i0]
  refine (integral_mono i0.re iR hpt).trans ?_
  rw [integral_add i1S iT, integral_add i1 iS, integral_add (iB.div_const 2) (iV.div_const 2),
    integral_finsetSum _ fun l _ => iAV l]
  simp only [fun l => integral_add ((iA l).div_const 2) (iV.div_const 2), integral_div]
  -- the bounds
  have hE := S.integral_re_weight_inner_op_le hS ⟨fun x => w.pos_of_top x, hw⟩ hW hV
  have hVN : ∫ x, w x * ‖v x‖ ^ 2 ≤ N := integral_le_hkNormSq hjk w i u
  have hGN : ∀ l : Fin n, CA * hkNormSq (j - 1) w (pdT l U : Sp n → St m) ≤ CA * N := by
    intro l
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [CA, commCst]
    · exact mul_le_mul_of_nonneg_left (hGA l hj U) (commCst_nonneg _ _ _)
  have hAN : ∀ l, ∫ x, w x * ‖commut (S.A l) i (pd l u) x‖ ^ 2 ≤ CA * N := fun l =>
    (integral_commut_le_cst (hA l) w hjk i (pdT l U)).trans (hGN l)
  have hBN : ∫ x, w x * ‖commut S.B i u x‖ ^ 2 ≤ CA * N :=
    (integral_commut_le_cst hB w hjk i U).trans
      (mul_le_mul_of_nonneg_left (hkNormSq_mono (by omega) w _) (commCst_nonneg _ _ _))
  have hsum : ∑ l, ((∫ x, w x * ‖commut (S.A l) i (pd l u) x‖ ^ 2) / 2 +
      (∫ x, w x * ‖v x‖ ^ 2) / 2) ≤ (∑ _l : Fin n, (CA / 2 + 1 / 2)) * N := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => by linarith [hAN l]
  have hE' : C₁ * ∫ x, w x * ‖v x‖ ^ 2 ≤ C₁ * N := by gcongr
  simp only [iterCst]
  nlinarith

/-- `Re ∫ w ⟪∂ᵢ(L U), ∂ᵢU⟫ ≤ K ‖U‖²_{Hᵏ_w}` for `|i| = j ≤ k`. -/
theorem exists_re_integral_iteratedFDeriv_op_le {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) (hw : ContDiff ℝ ∞ w)
    (hW : ∀ j x, ‖S.A j x‖ * ‖fderiv ℝ w x‖ ≤ C * w x) {j : ℕ} (hjk : j ≤ k) :
    ∃ K : ℝ, ∀ (i : Fin j → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)),
      RCLike.re (∫ x, (w x : ℂ) *
          ⟪iteratedFDeriv ℝ j (S.op (U : Sp n → St m)) x 𝐞[i],
            iteratedFDeriv ℝ j (U : Sp n → St m) x 𝐞[i]⟫_ℂ) ≤
        K * hkNormSq k w (U : Sp n → St m) :=
  ⟨iterCst n j C, S.re_integral_iteratedFDeriv_op_le_cst hS hA hB w hw hW hjk⟩

end Helpers

/-! ### The energy estimate -/

/-- **Energy estimate in `Hᵏ_w`** with a constant depending only on `n, k, C`. -/
theorem re_hkInner_op_le_cst {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) (hw : ContDiff ℝ ∞ w)
    (hW : ∀ j x, ‖S.A j x‖ * ‖fderiv ℝ w x‖ ≤ C * w x) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    RCLike.re (hkInner k w (S.op (U : Sp n → St m)) (U : Sp n → St m)) ≤
      hkCst n k C * hkNormSq k w (U : Sp n → St m) := by
  simp only [hkInner, map_sum, hkCst, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ =>
    S.re_integral_iteratedFDeriv_op_le_cst hS hA hB w hw hW
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) i U

/-- **Energy estimate in `Hᵏ_w`.** -/
theorem exists_re_hkInner_op_le {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) (hw : ContDiff ℝ ∞ w)
    (hW : ∀ j x, ‖S.A j x‖ * ‖fderiv ℝ w x‖ ≤ C * w x) :
    ∃ K : ℝ, ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      RCLike.re (hkInner k w (S.op (U : Sp n → St m)) (U : Sp n → St m)) ≤
        K * hkNormSq k w (U : Sp n → St m) :=
  ⟨hkCst n k C, S.re_hkInner_op_le_cst hS hA hB w hw hW⟩

end SymmetricSystem

end HyperbolicEquations

end

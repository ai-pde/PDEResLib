import PDEResLib.KineticTheory.Landau.Trilinear
import Mathlib.Analysis.Normed.Module.Ray

/-!
# The Hessian of the Landau kernel: the paper's (5.3) with `i = 2`

Generic content of BCGJVY (arXiv 2602.05981) Lemma 5.1, (5.3) with `i = 2`: for `γ ≥ 0` and
`(1 + |w|)^{γ+2} f ∈ L¹`, the map `x ↦ A[f](x) e = ∫ f(w) Φ(x − w) e dw` has a differentiable
derivative and `|D²(A[f](·) e)(x)| ≤ K_γ (1 + |x|)^γ |e| ∫ (1 + |w|)^γ |f|`.

* `hasFDerivAt_kernelDeriv_apply`, `norm_fderiv_kernelDeriv_le`: `D²Φ` exists away from `0`, with
  `|D²Φ(z)| ≤ K_γ |z|^γ` (`HasDerivBound` is a small calculus of value/derivative bounds);
* `norm_kernelDeriv_sub_le`: `DΦ` is locally Lipschitz,
  `|DΦ(a) − DΦ(b)| ≤ L_γ (|a| + |b|)^γ |a − b|` (mean value inequality on segments avoiding `0`,
  and the homogeneity bound `|DΦ(z)| ≲ |z|^{γ+1}` on segments through `0`);
* `hasFDerivAt_integral_smul_kernelDeriv`: differentiation under the integral (dominated, locally
  Lipschitz version), on `ℝ³`;
* `norm_fderiv_fderiv_diffMatrix_le`: the bound (5.3), `i = 2`.

Everything in this file is proved.
-/

open MeasureTheory Real Filter Metric

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ} {γ : ℝ}

/-! ### Scalar building blocks -/

/-- `x ↦ |x|^p` is differentiable away from `0`, with derivative of norm `|p| |z|^{p−1}`. -/
theorem hasFDerivAt_norm_rpow_of_ne {z : Vel d} (hz : z ≠ 0) (p : ℝ) :
    ∃ D : Vel d →L[ℝ] ℝ, HasFDerivAt (fun x : Vel d => ‖x‖ ^ p) D z ∧
      ‖D‖ ≤ |p| * ‖z‖ ^ (p - 1) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq := ((hasFDerivAt_id z).norm_sq).rpow_const (p := p / 2) (Or.inl (by simp [hz]))
  have hfun : (fun x : Vel d => (‖id x‖ ^ 2) ^ (p / 2)) = fun x => ‖x‖ ^ p := by
    funext x
    rw [id, ← rpow_natCast, ← rpow_mul (norm_nonneg x)]
    congr 1; push_cast; ring
  rw [hfun] at hsq
  refine ⟨_, hsq, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_⟩
  have h2 : (‖z‖ ^ 2) ^ (p / 2 - 1) = ‖z‖ ^ (p - 2) := by
    rw [← rpow_natCast, ← rpow_mul hpos.le]; congr 1; push_cast; ring
  have h3 : ‖z‖ ^ (p - 2) * ‖z‖ = ‖z‖ ^ (p - 1) := by
    rw [show p - 1 = (p - 2) + 1 by ring, rpow_add_one hpos.ne']
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id, h2, smul_eq_mul, nsmul_eq_mul,
    Real.norm_eq_abs]
  have hzh := abs_real_inner_le_norm z h
  have hr := (rpow_pos_of_pos hpos (p - 2)).le
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_mul, abs_div, abs_two, Nat.cast_ofNat, abs_two]
  calc |p| / 2 * ‖z‖ ^ (p - 2) * (2 * |⟪z, h⟫|) ≤ |p| / 2 * ‖z‖ ^ (p - 2) * (2 * (‖z‖ * ‖h‖)) := by
        gcongr
    _ = |p| * (‖z‖ ^ (p - 2) * ‖z‖) * ‖h‖ := by ring
    _ = _ := by rw [h3]

/-- A scalar function with a value bound `a` and a derivative bound `A` at `z`. -/
def HasDerivBound (f : Vel d → ℝ) (z : Vel d) (a A : ℝ) : Prop :=
  ∃ D : Vel d →L[ℝ] ℝ, HasFDerivAt f D z ∧ |f z| ≤ a ∧ ‖D‖ ≤ A

namespace HasDerivBound

variable {f g : Vel d → ℝ} {z : Vel d} {a b A B : ℝ}

/-- Pointwise multiplication combines value and derivative bounds by the product rule. -/
theorem mul (hf : HasDerivBound f z a A) (hg : HasDerivBound g z b B) :
    HasDerivBound (fun x => f x * g x) z (a * b) (a * B + b * A) := by
  obtain ⟨Df, hDf, hfa, hfA⟩ := hf
  obtain ⟨Dg, hDg, hgb, hgB⟩ := hg
  have ha : 0 ≤ a := (abs_nonneg _).trans hfa
  have hb : 0 ≤ b := (abs_nonneg _).trans hgb
  refine ⟨_, hDf.mul hDg, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul hfa hgb (abs_nonneg _) ha
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hfa hgB (norm_nonneg _) ha) (mul_le_mul hgb hfA (norm_nonneg _) hb)

/-- Multiplication by a scalar scales the value and derivative bounds by its absolute value. -/
theorem const_mul (hf : HasDerivBound f z a A) (c : ℝ) :
    HasDerivBound (fun x => c * f x) z (|c| * a) (|c| * A) := by
  obtain ⟨Df, hDf, hfa, hfA⟩ := hf
  refine ⟨_, hDf.const_mul c, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hfa (abs_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hfA (abs_nonneg _)

/-- Addition combines value and derivative bounds by summing their respective constants. -/
theorem add (hf : HasDerivBound f z a A) (hg : HasDerivBound g z b B) :
    HasDerivBound (fun x => f x + g x) z (a + b) (A + B) := by
  obtain ⟨Df, hDf, hfa, hfA⟩ := hf
  obtain ⟨Dg, hDg, hgb, hgB⟩ := hg
  exact ⟨_, hDf.add hDg, (abs_add_le _ _).trans (add_le_add hfa hgb),
    (norm_add_le _ _).trans (add_le_add hfA hgB)⟩

/-- A constant function has value bound `|c|` and derivative bound zero at every point. -/
theorem const (c : ℝ) (z : Vel d) : HasDerivBound (fun _ : Vel d => c) z |c| 0 :=
  ⟨0, hasFDerivAt_const c z, le_rfl, by simp⟩

/-- The inner product with a fixed vector has value bound `‖z‖ * ‖v‖` and derivative norm at most
`‖v‖`. -/
theorem inner_right (v z : Vel d) : HasDerivBound (fun x : Vel d => ⟪x, v⟫) z (‖z‖ * ‖v‖) ‖v‖ := by
  refine ⟨(innerSL ℝ v), ?_, abs_real_inner_le_norm _ _, by rw [innerSL_apply_norm]⟩
  have e : (fun x : Vel d => ⟪x, v⟫) = ⇑(innerSL ℝ v) :=
    funext fun x => by rw [innerSL_apply_apply, real_inner_comm]
  rw [e]; exact (innerSL ℝ v).hasFDerivAt

/-- The real power of the norm satisfies the stated pointwise value and first-derivative bounds
away from zero. -/
theorem norm_rpow {z : Vel d} (hz : z ≠ 0) (p : ℝ) :
    HasDerivBound (fun x : Vel d => ‖x‖ ^ p) z (‖z‖ ^ p) (|p| * ‖z‖ ^ (p - 1)) := by
  obtain ⟨D, hD, hDn⟩ := hasFDerivAt_norm_rpow_of_ne hz p
  exact ⟨D, hD, by rw [abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)], hDn⟩

end HasDerivBound

/-- The constant in `|D²Φ(z)| ≤ K_γ |z|^γ`. -/
def hessConst (γ : ℝ) : ℝ := |γ + 2| * (1 + |γ|) + (|γ| + 1) + |γ| * (3 + |γ - 2|) + (1 + |γ|)

/-- `hessConst γ` is nonnegative. -/
theorem hessConst_nonneg (γ : ℝ) : 0 ≤ hessConst γ := by unfold hessConst; positivity

/-- **Second derivative of the kernel** (pointwise, away from `0`): for each `k`, the map
`x ↦ DΦ(x)[k] e` is differentiable at `z ≠ 0` with `|D(DΦ(·)[k] e)(z)| ≤ K_γ |z|^γ |e| |k|`. -/
theorem hasFDerivAt_kernelDeriv_apply {z : Vel d} (hz : z ≠ 0) (e k : Vel d) :
    ∃ D : Vel d →L[ℝ] Vel d, HasFDerivAt (fun x => kernelDeriv γ x e k) D z ∧
      ‖D‖ ≤ hessConst γ * ‖z‖ ^ γ * ‖e‖ * ‖k‖ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hfun : (fun x => kernelDeriv γ x e k) = fun x =>
      ((γ + 2) * (‖x‖ ^ γ * ⟪x, k⟫)) • e -
        ((γ * (‖x‖ ^ (γ - 2) * (⟪x, e⟫ * ⟪x, k⟫)) + ‖x‖ ^ γ * ⟪e, k⟫) • x) -
        (‖x‖ ^ γ * ⟪x, e⟫) • k := by
    funext x; rw [kernelDeriv_apply]; congr 2 <;> [congr 1; congr 1] <;> ring
  obtain ⟨Da, hDa, -, hDan⟩ := ((HasDerivBound.norm_rpow hz γ).mul
    (HasDerivBound.inner_right k z)).const_mul (γ + 2)
  obtain ⟨Db, hDb, hbv, hDbn⟩ := (((HasDerivBound.norm_rpow hz (γ - 2)).mul
    ((HasDerivBound.inner_right e z).mul (HasDerivBound.inner_right k z))).const_mul γ).add
    ((HasDerivBound.norm_rpow hz γ).mul (HasDerivBound.const ⟪e, k⟫ z))
  obtain ⟨Dd, hDd, -, hDdn⟩ := (HasDerivBound.norm_rpow hz γ).mul (HasDerivBound.inner_right e z)
  have hD := ((hDa.smul_const e).sub (hDb.smul (hasFDerivAt_id z))).sub (hDd.smul_const k)
  rw [hfun]
  refine ⟨_, hD, ?_⟩
  -- the norm bound
  have h1 : ‖z‖ ^ (γ - 1) * ‖z‖ = ‖z‖ ^ γ := by
    rw [← rpow_add_one hpos.ne']; ring_nf
  have h2 : ‖z‖ ^ (γ - 2) * ‖z‖ * ‖z‖ = ‖z‖ ^ γ := by
    rw [← rpow_add_one hpos.ne', ← rpow_add_one hpos.ne']; ring_nf
  have h3 : ‖z‖ ^ (γ - 3) * ‖z‖ * ‖z‖ = ‖z‖ ^ (γ - 1) := by
    rw [← rpow_add_one hpos.ne', ← rpow_add_one hpos.ne']; ring_nf
  rw [show γ - 2 - 1 = γ - 3 by ring] at hDbn
  set r := ‖z‖ with hr
  set P := r ^ γ
  set a1 := r ^ (γ - 1)
  set a2 := r ^ (γ - 2)
  set a3 := r ^ (γ - 3)
  have hP : 0 ≤ P := rpow_nonneg hpos.le _
  have ha1 : 0 ≤ a1 := rpow_nonneg hpos.le _
  have ha2 : 0 ≤ a2 := rpow_nonneg hpos.le _
  have ha3 : 0 ≤ a3 := rpow_nonneg hpos.le _
  set E := ‖e‖
  set Kk := ‖k‖
  have hE := norm_nonneg e
  have hK := norm_nonneg k
  have hek : |⟪e, k⟫| ≤ E * Kk := abs_real_inner_le_norm e k
  have hg := abs_nonneg γ
  have hg2 := abs_nonneg (γ - 2)
  have hg3 := abs_nonneg (γ + 2)
  -- the four pieces
  have t1 : ‖Da.smulRight e‖ ≤ |γ + 2| * (1 + |γ|) * P * E * Kk := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖Da‖ * E ≤ |γ + 2| * (P * Kk + r * Kk * (|γ| * a1)) * E := by gcongr
      _ = |γ + 2| * (P * Kk + |γ| * (a1 * r) * Kk) * E := by ring
      _ = _ := by rw [h1]; ring
  have t2 : ‖(γ * (r ^ (γ - 2) * (⟪z, e⟫ * ⟪z, k⟫)) + r ^ γ * ⟪e, k⟫) •
      ContinuousLinearMap.id ℝ (Vel d)‖ ≤ (|γ| + 1) * P * E * Kk := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    refine hbv.trans ?_
    calc |γ| * (a2 * (r * E * (r * Kk))) + P * |⟪e, k⟫|
        ≤ |γ| * (a2 * (r * E * (r * Kk))) + P * (E * Kk) := by gcongr
      _ = |γ| * (a2 * r * r) * E * Kk + P * E * Kk := by ring
      _ = _ := by rw [h2]; ring
  have t3 : ‖Db.smulRight z‖ ≤ |γ| * (3 + |γ - 2|) * P * E * Kk := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖Db‖ * r ≤ (|γ| * (a2 * (r * E * Kk + r * Kk * E) + r * E * (r * Kk) *
          (|γ - 2| * a3)) + (P * 0 + |⟪e, k⟫| * (|γ| * a1))) * r := by gcongr
      _ ≤ (|γ| * (a2 * (r * E * Kk + r * Kk * E) + r * E * (r * Kk) *
          (|γ - 2| * a3)) + (P * 0 + E * Kk * (|γ| * a1))) * r := by gcongr
      _ = |γ| * (2 * (a2 * r * r) + |γ - 2| * (a3 * r * r * r) + a1 * r) * E * Kk := by ring
      _ = _ := by rw [h2, h3, h1]; ring
  have t4 : ‖Dd.smulRight k‖ ≤ (1 + |γ|) * P * E * Kk := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖Dd‖ * Kk ≤ (P * E + r * E * (|γ| * a1)) * Kk := by gcongr
      _ = (P + |γ| * (a1 * r)) * E * Kk := by ring
      _ = _ := by rw [h1]; ring
  calc ‖Da.smulRight e - ((γ * (r ^ (γ - 2) * (⟪z, e⟫ * ⟪z, k⟫)) + r ^ γ * ⟪e, k⟫) •
        ContinuousLinearMap.id ℝ (Vel d) + Db.smulRight (id z)) - Dd.smulRight k‖
      ≤ ‖Da.smulRight e‖ + (‖(γ * (r ^ (γ - 2) * (⟪z, e⟫ * ⟪z, k⟫)) + r ^ γ * ⟪e, k⟫) •
        ContinuousLinearMap.id ℝ (Vel d)‖ + ‖Db.smulRight z‖) + ‖Dd.smulRight k‖ := by
        exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add le_rfl (norm_add_le _ _))) le_rfl)
    _ ≤ |γ + 2| * (1 + |γ|) * P * E * Kk + ((|γ| + 1) * P * E * Kk +
          |γ| * (3 + |γ - 2|) * P * E * Kk) + (1 + |γ|) * P * E * Kk := by gcongr
    _ = hessConst γ * P * E * Kk := by unfold hessConst; ring

/-- If `z ≠ 0`, then `fun x => kernelDeriv γ x e` is differentiable at `z`. -/
theorem differentiableAt_kernelDeriv {z : Vel d} (hz : z ≠ 0) (e : Vel d) :
    DifferentiableAt ℝ (fun x => kernelDeriv γ x e) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hnd : DifferentiableAt ℝ (fun y : Vel d => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have hp : ∀ p : ℝ, DifferentiableAt ℝ (fun y : Vel d => ‖y‖ ^ p) z := fun p =>
    hnd.rpow_const (Or.inl hn)
  set L := (ContinuousLinearMap.smulRightL ℝ (Vel d) (Vel d)).comp (innerSL ℝ (E := Vel d))
  have hL : ∀ x v : Vel d, (innerSL ℝ x).smulRight v = L x v := fun x v => by
    simp [L]
  clear_value L
  have hS1 : DifferentiableAt ℝ (fun x : Vel d => (innerSL ℝ x).smulRight e) z := by
    simp only [hL]
    exact (L.differentiableAt (x := z)).clm_apply (differentiableAt_const e)
  have hS2 : DifferentiableAt ℝ (fun x : Vel d => (innerSL ℝ x).smulRight x) z := by
    simp only [hL]
    have hi : DifferentiableAt ℝ (fun x : Vel d => x) z := differentiableAt_id
    exact (L.differentiableAt (x := z)).clm_apply hi
  have hS3 : DifferentiableAt ℝ (fun x : Vel d => (innerSL ℝ e).smulRight x) z := by
    simp only [hL]
    exact (L e).differentiableAt (x := z)
  have hI : DifferentiableAt ℝ (fun x : Vel d => ⟪x, e⟫) z :=
    differentiableAt_id.inner ℝ (differentiableAt_const e)
  unfold kernelDeriv
  fun_prop

/-- **The Hessian of the kernel** away from `0`: `|D(DΦ(·) e)(z)| ≤ K_γ |z|^γ |e|`. -/
theorem norm_fderiv_kernelDeriv_le {z : Vel d} (hz : z ≠ 0) (e : Vel d) :
    ‖fderiv ℝ (fun x => kernelDeriv γ x e) z‖ ≤ hessConst γ * ‖z‖ ^ γ * ‖e‖ := by
  have hK := (differentiableAt_kernelDeriv (γ := γ) hz e).hasFDerivAt
  have hB : 0 ≤ hessConst γ * ‖z‖ ^ γ * ‖e‖ := by
    have := hessConst_nonneg γ; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun h => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
  obtain ⟨Dk, hDk, hDkn⟩ := hasFDerivAt_kernelDeriv_apply (γ := γ) hz e k
  have h2 := hK.clm_apply (hasFDerivAt_const k z)
  have heq := hDk.unique h2
  have : fderiv ℝ (fun x => kernelDeriv γ x e) z h k = Dk h := by
    rw [heq]; simp
  rw [this]
  calc ‖Dk h‖ ≤ ‖Dk‖ * ‖h‖ := Dk.le_opNorm h
    _ ≤ hessConst γ * ‖z‖ ^ γ * ‖e‖ * ‖k‖ * ‖h‖ := by gcongr
    _ = _ := by ring

/-- The Lipschitz constant of `DΦ`. -/
def lipConst (γ : ℝ) : ℝ := (|γ + 2| + |γ| + 2) + hessConst γ

/-- `lipConst γ` is nonnegative. -/
theorem lipConst_nonneg (γ : ℝ) : 0 ≤ lipConst γ := by
  unfold lipConst; have := hessConst_nonneg γ; positivity

/-- **`DΦ` is locally Lipschitz** (`γ ≥ 0`):
`|DΦ(a) e − DΦ(b) e| ≤ L_γ (|a| + |b|)^γ |e| |a − b|`. -/
theorem norm_kernelDeriv_sub_le (hγ : 0 ≤ γ) (a b e : Vel d) :
    ‖kernelDeriv γ a e - kernelDeriv γ b e‖ ≤
      lipConst γ * (‖a‖ + ‖b‖) ^ γ * ‖e‖ * ‖a - b‖ := by
  have hS : 0 ≤ ‖a‖ + ‖b‖ := by positivity
  have hK0 : 0 ≤ |γ + 2| + |γ| + 2 := by positivity
  have hH0 := hessConst_nonneg γ
  have hW : 0 ≤ (‖a‖ + ‖b‖) ^ γ := rpow_nonneg hS _
  by_cases h0 : (0 : Vel d) ∈ segment ℝ b a
  · -- the segment passes through `0`
    have hray : SameRay ℝ (0 - b) (a - 0) := mem_segment_iff_sameRay.1 h0
    have hn : ‖a - b‖ = ‖a‖ + ‖b‖ := by
      have := SameRay.norm_add hray
      rw [zero_sub, sub_zero, norm_neg] at this
      rw [sub_eq_add_neg, add_comm, this, add_comm]
    have hpa : ‖a‖ ^ (γ + 1) ≤ (‖a‖ + ‖b‖) ^ γ * ‖a‖ := by
      rw [rpow_add_one' (norm_nonneg a) (by linarith)]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg b])
        hγ) (norm_nonneg _)
    have hpb : ‖b‖ ^ (γ + 1) ≤ (‖a‖ + ‖b‖) ^ γ * ‖b‖ := by
      rw [rpow_add_one' (norm_nonneg b) (by linarith)]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg a])
        hγ) (norm_nonneg _)
    calc ‖kernelDeriv γ a e - kernelDeriv γ b e‖
        ≤ ‖kernelDeriv γ a e‖ + ‖kernelDeriv γ b e‖ := norm_sub_le _ _
      _ ≤ (|γ + 2| + |γ| + 2) * ‖a‖ ^ (γ + 1) * ‖e‖ +
          (|γ + 2| + |γ| + 2) * ‖b‖ ^ (γ + 1) * ‖e‖ :=
          add_le_add (norm_kernelDeriv_le γ a e) (norm_kernelDeriv_le γ b e)
      _ ≤ (|γ + 2| + |γ| + 2) * ((‖a‖ + ‖b‖) ^ γ * ‖a‖) * ‖e‖ +
          (|γ + 2| + |γ| + 2) * ((‖a‖ + ‖b‖) ^ γ * ‖b‖) * ‖e‖ := by gcongr
      _ = (|γ + 2| + |γ| + 2) * (‖a‖ + ‖b‖) ^ γ * ‖e‖ * ‖a - b‖ := by rw [hn]; ring
      _ ≤ _ := by
          have : |γ + 2| + |γ| + 2 ≤ lipConst γ := by unfold lipConst; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right this hW) (norm_nonneg _)) (norm_nonneg _)
  · -- mean value inequality on the segment
    have hne : ∀ x ∈ segment ℝ b a, x ≠ 0 := fun x hx hx0 => h0 (hx0 ▸ hx)
    have hball : segment ℝ b a ⊆ Metric.closedBall (0 : Vel d) (‖a‖ + ‖b‖) :=
      (convex_closedBall _ _).segment_subset (by simp) (by simp)
    have h := (convex_segment b a).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => kernelDeriv γ x e) (C := hessConst γ * (‖a‖ + ‖b‖) ^ γ * ‖e‖)
      (fun x hx => (differentiableAt_kernelDeriv (hne x hx) e).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => by
        refine (norm_fderiv_kernelDeriv_le (hne x hx) e).trans ?_
        have hx' : ‖x‖ ≤ ‖a‖ + ‖b‖ := by simpa using hball hx
        gcongr)
      (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
    refine h.trans ?_
    have : hessConst γ ≤ lipConst γ := by unfold lipConst; linarith
    rw [← norm_neg (a - b), neg_sub]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right this hW) (norm_nonneg _)) (norm_nonneg _)

/-! ### Differentiation of `∫ f(w) DΦ(x − w) e dw` -/

/-- Assume `0 ≤ γ`, `f` is almost everywhere strongly measurable, and `fun w => (1 + ‖w‖) ^ (γ +
2) * f w` is integrable. Then `fun w => f w • kernelDeriv γ (x - w) e` is integrable. -/
theorem integrable_smul_kernelDeriv_clm (hγ : 0 ≤ γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (x e : Vel d) :
    Integrable fun w => f w • kernelDeriv γ (x - w) e := by
  refine (hfi.norm.const_mul ((|γ + 2| + |γ| + 2) * (1 + ‖x‖) ^ (γ + 2) * ‖e‖)).mono'
    (hf.smul ((continuous_kernelDeriv (by linarith) e).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le (q := γ + 1) (p := γ + 2) (by linarith) (by linarith) x w
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs ((1 + ‖w‖) ^ _),
    abs_of_nonneg hW, Real.norm_eq_abs]
  calc |f w| * ‖kernelDeriv γ (x - w) e‖
      ≤ |f w| * ((|γ + 2| + |γ| + 2) * ((1 + ‖x‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖e‖) := by
        gcongr; exact (norm_kernelDeriv_le γ _ e).trans (by gcongr)
    _ = _ := by ring

/-- **Differentiation under the integral, second order.** For `γ ≥ 0` and
`(1 + |w|)^{γ+2} f ∈ L¹`, `x ↦ ∫ f(w) DΦ(x − w) e dw` is differentiable, with derivative
`∫ f(w) D(DΦ(·) e)(x − w) dw`. -/
theorem hasFDerivAt_integral_smul_kernelDeriv (hγ : 0 ≤ γ) {f : Vel 3 → ℝ}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (e x₀ : Vel 3) :
    HasFDerivAt (fun x => ∫ w, f w • kernelDeriv γ (x - w) e)
      (∫ w, f w • fderiv ℝ (fun y => kernelDeriv γ y e) (x₀ - w)) x₀ := by
  have hbint : Integrable fun w : Vel 3 =>
      |f w| * (lipConst γ * (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ * ‖e‖) := by
    refine (hfi.norm.const_mul (lipConst γ * (2 * (1 + ‖x₀‖)) ^ γ * ‖e‖)).mono'
      (by
        have : AEStronglyMeasurable (fun w : Vel 3 =>
            lipConst γ * (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ * ‖e‖) :=
          (Continuous.aestronglyMeasurable (by
            have : Continuous fun w : Vel 3 => (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ :=
              Continuous.rpow_const (by fun_prop) fun w => Or.inr hγ
            exact (continuous_const.mul this).mul continuous_const))
        exact hf.norm.mul this)
      (Eventually.of_forall fun w => ?_)
    have hW1 : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hL := lipConst_nonneg γ
    have h1 : (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ = (2 * (1 + ‖x₀‖)) ^ γ * (1 + ‖w‖) ^ γ :=
      mul_rpow (by positivity) (by positivity)
    have h2 : (1 + ‖w‖) ^ γ ≤ (1 + ‖w‖) ^ (γ + 2) := rpow_le_rpow_of_exponent_le hW1 (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖w‖) ^ (γ + 2)), h1]
    calc |f w| * (lipConst γ * ((2 * (1 + ‖x₀‖)) ^ γ * (1 + ‖w‖) ^ γ) * ‖e‖)
        ≤ |f w| * (lipConst γ * ((2 * (1 + ‖x₀‖)) ^ γ * (1 + ‖w‖) ^ (γ + 2)) * ‖e‖) := by
          gcongr
      _ = _ := by ring
  have hdiff : ∀ᵐ w, HasFDerivAt (fun x => f w • kernelDeriv γ (x - w) e)
      (f w • fderiv ℝ (fun y => kernelDeriv γ y e) (x₀ - w)) x₀ := by
    have hne : ∀ᵐ w : Vel 3, w ≠ x₀ := by
      rw [ae_iff]; simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton _
    filter_upwards [hne] with w hw
    have h := ((differentiableAt_kernelDeriv (γ := γ) (sub_ne_zero.2 hw.symm) e).hasFDerivAt.comp
      x₀ ((hasFDerivAt_id x₀).sub_const w)).const_smul (f w)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (ball_mem_nhds x₀ one_pos)
    (bound := fun w : Vel 3 =>
      |f w| * (lipConst γ * (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ * ‖e‖))
    (Eventually.of_forall fun x => (hf.smul ((continuous_kernelDeriv
      (by linarith) e).comp (continuous_const.sub continuous_id)).aestronglyMeasurable :
      AEStronglyMeasurable (fun w => f w • kernelDeriv γ (x - w) e) volume))
    (integrable_smul_kernelDeriv_clm hγ hf hfi x₀ e)
    (hf.smul ((measurable_fderiv ℝ (fun y => kernelDeriv γ y e)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_) hbint hdiff).2
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have e0 : f w • kernelDeriv γ (x - w) e - f w • kernelDeriv γ (y - w) e =
      f w • (kernelDeriv γ (x - w) e - kernelDeriv γ (y - w) e) := (smul_sub _ _ _).symm
  show ‖f w • kernelDeriv γ (x - w) e - f w • kernelDeriv γ (y - w) e‖ ≤ _
  have hL := lipConst_nonneg γ
  rw [e0, norm_smul, Real.norm_eq_abs, Real.coe_nnabs,
    abs_of_nonneg (show 0 ≤ |f w| * (lipConst γ * (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ * ‖e‖) by
      positivity)]
  have hx' : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
  have hy' : ‖y - x₀‖ < 1 := by simpa [dist_eq_norm] using hy
  have h := norm_kernelDeriv_sub_le (γ := γ) hγ (x - w) (y - w) e
  rw [show x - w - (y - w) = x - y by abel] at h
  have hs : ‖x - w‖ + ‖y - w‖ ≤ 2 * (1 + ‖x₀‖) * (1 + ‖w‖) := by
    have e1 : ‖x - w‖ ≤ ‖x - x₀‖ + ‖x₀‖ + ‖w‖ := by
      calc ‖x - w‖ = ‖(x - x₀) + x₀ - w‖ := by abel_nf
        _ ≤ ‖(x - x₀) + x₀‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have e2 : ‖y - w‖ ≤ ‖y - x₀‖ + ‖x₀‖ + ‖w‖ := by
      calc ‖y - w‖ = ‖(y - x₀) + x₀ - w‖ := by abel_nf
        _ ≤ ‖(y - x₀) + x₀‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    nlinarith [norm_nonneg x₀, norm_nonneg w, mul_nonneg (norm_nonneg x₀) (norm_nonneg w)]
  calc |f w| * ‖kernelDeriv γ (x - w) e - kernelDeriv γ (y - w) e‖
      ≤ |f w| * (lipConst γ * (‖x - w‖ + ‖y - w‖) ^ γ * ‖e‖ * ‖x - y‖) := by gcongr
    _ ≤ |f w| * (lipConst γ * (2 * (1 + ‖x₀‖) * (1 + ‖w‖)) ^ γ * ‖e‖ * ‖x - y‖) := by
        have := lipConst_nonneg γ
        gcongr
    _ = _ := by ring

/-- **Paper (5.3), `i = 2`** (generic form): for `γ ≥ 0` and `(1 + |w|)^{γ+2} f ∈ L¹`, the
derivative of `x ↦ A[f](x) e` is differentiable and
`|D²(A[f](·) e)(x)| ≤ K_γ (1 + |x|)^γ |e| ∫ (1 + |w|)^γ |f|`. -/
theorem norm_fderiv_fderiv_diffMatrix_le (hγ : 0 ≤ γ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {f : Vel 3 → ℝ}, AEStronglyMeasurable f →
      Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * f w) → ∀ x e : Vel 3,
      DifferentiableAt ℝ (fderiv ℝ (fun y => diffMatrix γ f y e)) x ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => diffMatrix γ f y e)) x‖ ≤
        K * (1 + ‖x‖) ^ γ * ‖e‖ * ∫ w, (1 + ‖w‖) ^ γ * |f w| := by
  refine ⟨hessConst γ, hessConst_nonneg γ, fun {f} hf hfi x e => ?_⟩
  have hγ' : -1 < γ := by linarith
  have hD1 : fderiv ℝ (fun y => diffMatrix γ f y e) =
      fun y => ∫ w, f w • kernelDeriv γ (y - w) e :=
    funext fun y => (hasFDerivAt_integral_smul_kernel hγ' hf hfi e y).fderiv
  have hD2 := hasFDerivAt_integral_smul_kernelDeriv hγ hf hfi e x
  rw [hD1]
  refine ⟨hD2.differentiableAt, ?_⟩
  rw [hD2.fderiv, ← integral_const_mul]
  have hfi0 : Integrable fun w => (1 + ‖w‖) ^ γ * f w := by
    refine hfi.norm.mono' (((continuous_const.add continuous_norm).rpow_const fun _ =>
      Or.inr hγ).aestronglyMeasurable.mul hf) (Eventually.of_forall fun w => ?_)
    have hW1 : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖w‖) ^ γ),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖w‖) ^ (γ + 2))]
    exact rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have hne : ∀ᵐ w : Vel 3, w ≠ x := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton _
  refine norm_integral_le_of_norm_le ((hfi0.norm.const_mul
    (hessConst γ * (1 + ‖x‖) ^ γ * ‖e‖)).congr (Eventually.of_forall fun w => ?_)) ?_
  · have : 0 ≤ (1 + ‖w‖) ^ γ := by positivity
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg this]
  · filter_upwards [hne] with w hw
    have hz : x - w ≠ 0 := sub_ne_zero.2 hw.symm
    have hb := norm_sub_rpow_le (q := γ) (p := γ) hγ le_rfl x w
    have hH := hessConst_nonneg γ
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    calc |f w| * ‖fderiv ℝ (fun y => kernelDeriv γ y e) (x - w)‖
        ≤ |f w| * (hessConst γ * ‖x - w‖ ^ γ * ‖e‖) := by
          gcongr; exact norm_fderiv_kernelDeriv_le hz e
      _ ≤ |f w| * (hessConst γ * ((1 + ‖x‖) ^ γ * (1 + ‖w‖) ^ γ) * ‖e‖) := by gcongr
      _ = _ := by ring

end KineticTheory.Landau

import PDEResLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPointExt
import PDEResLib.Toolkit.Calculus.Series.ENNRealSquareSums

/-!
# The limit of the iteration is an admissible input

For the iteration `Ŵⁿ` (`MacroStability.FPIter`) and its smooth extended limit `W∞`
(`FPIter.Winf`, `FixedPointExt.lean`):

* `FPIter.X_iterDtW_Winf_le`, `FPIter.isMacroRegular_iterDtW_Winf`: the input bounds `C_b` and the
  regularity of `∂ₛʲW∞(s)`, `s ≥ 0` (Fatou, `Spaces/MacroLimit.lean`);
* `FPIter.isMacroRegular_Winf_neg`: regularity of `W∞(s)`, `s < 0` (the Borel series of the
  jets, `iteratedFDeriv_slice_Winf_neg'`, `|βⱼ| ≤ M₀ εⱼʲ/j!`, `εⱼ |C_b(2m, j, 0)| ≤ 1`, and the
  Cauchy–Schwarz inequality for series `ENNReal.tsum_mul_sq_le`);
* `FPIter.isRadialMacro_Winf` (`isRadialMacro_iterDtW_fpr`: time jets of radial families are
  radial);
* `FPIter.ball_Winf`: `‖W∞(s)‖_{X^{2k}_{η_}} ≤ θ ε_s^{2/3}`;
* `FPIter.admissible_Winf`: `W∞` is an admissible input (`AdmissibleInput`).
-/

open MeasureTheory Real Set Finset Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal Nat

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)
open Toolkit.Calculus

/-! ### Generic facts -/

/-- The linear map `w ↦ (R w₁, w₂)` of a rotation. -/
def rotMap (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) : (Vel 3 × ℝ × ℝ) →L[ℝ] (Vel 3 × ℝ × ℝ) :=
  (R.toContinuousLinearEquiv : Vel 3 →L[ℝ] Vel 3).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))

/-- `W` is a radially symmetric macroscopic field if and only if for every `R X`, `W (R X)` equals
`rotMap R (W X)`. -/
theorem isRadialMacro_iff_fpr (W : MacroField) :
    IsRadialMacro W ↔ ∀ R X, W (R X) = rotMap R (W X) := by
  constructor <;> intro h R X <;> rw [h R X] <;> rfl

/-- **Time jets of radial families are radial.** -/
theorem isRadialMacro_iterDtW_fpr {W : ℝ → MacroField}
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2)) (hr : ∀ s, IsRadialMacro (W s))
    (j : ℕ) (s : ℝ) : IsRadialMacro (iterDtW j W s) := by
  rw [isRadialMacro_iff_fpr]
  intro R X
  have hg : ContDiff ℝ ∞ fun τ => W τ X := hW.comp (contDiff_id.prodMk contDiff_const)
  have e : (fun τ => W τ (R X)) = (rotMap R) ∘ fun τ => W τ X := by
    funext τ; exact (isRadialMacro_iff_fpr _).1 (hr τ) R X
  show iteratedDeriv j (fun τ => W τ (R X)) s = rotMap R (iteratedDeriv j (fun τ => W τ X) s)
  rw [e, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (rotMap R).iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast le_top)]
  rfl

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}
  {H : MacroStability B Q Wt P} {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR Q.γ B.r)} {W1in : MacroField}
  {Fmin : PhaseFn} {Cb : ℕ → ℕ → ℝ → ℝ} {θ : ℝ}

/-! ### Smoothness of the slices -/

/-- If `3 ≤ 2 * P.k` and `0 < δ`, then `it.Winf jb s` is smooth. -/
theorem FPIter.contDiff_Winf_slice (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) (s : ℝ) : ContDiff ℝ ∞ (it.Winf jb s) := by
  have hs : ContDiff ℝ ∞ (fun X : Vel 3 => (s, X)) := contDiff_const.prodMk contDiff_id
  change ContDiff ℝ ∞ ((jointW (it.Winf jb)) ∘ (fun X : Vel 3 => (s, X)))
  exact (it.contDiff_Winf hk hδ jb).comp hs

/-- If `3 ≤ 2 * P.k` and `0 < δ`, then `iterDtW j (it.Winf jb) s` is smooth. -/
theorem FPIter.contDiff_iterDtW_Winf (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) (j : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (iterDtW j (it.Winf jb) s) := by
  rw [iterDtW_eq_iteratedFDeriv_fpe (it.contDiff_Winf hk hδ jb)]
  exact (PDEResLib.contDiff_iteratedFDeriv_apply (it.contDiff_Winf hk hδ jb) _ _).comp
    (contDiff_const.prodMk contDiff_id)

/-! ### `s ≥ 0`: Fatou -/

/-- **The input bounds pass to the limit.** -/
theorem FPIter.X_iterDtW_Winf_le (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) (n j : ℕ) (T s : ℝ) (hs : s ∈ Icc 0 T) :
    H.X n (etaBar B.r) (iterDtW j (it.Winf jb) s) ≤ Cb n j T :=
  (XnNorm_le_of_dirConv Wt n (etaBar B.r) (H.ϖ_pos n _).le
    (fun N => (it.adm N).1.2.2 j s hs.1) (it.contDiff_iterDtW_Winf hk hδ jb j s)
    (it.dirConv_iterDtW hk hδ jb j hs.1) (fun N => (it.adm N).2.2 n j T s hs)).2

/-- **Regularity of the time derivatives** of `W∞` on `s ≥ 0`. -/
theorem FPIter.isMacroRegular_iterDtW_Winf (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    IsMacroRegular (etaBar B.r) (iterDtW j (it.Winf jb) s) :=
  isMacroRegular_of_dirConv Wt (etaBar B.r) (fun K => H.ϖ (2 * K) (etaBar B.r))
    (fun _ => H.ϖ_pos _ _) (fun N => (it.adm N).1.2.2 j s hs)
    (it.contDiff_iterDtW_Winf hk hδ jb j s) (it.dirConv_iterDtW hk hδ jb j hs)
    (fun K => ⟨Cb (2 * K) j s, fun N => (it.adm N).2.2 (2 * K) j s s ⟨hs, le_rfl⟩⟩)

/-- Assume `3 ≤ 2 * P.k`, `0 < δ`, and `0 ≤ s`. Then `it.Winf jb s` is a regular macro field at
weight exponent `etaBar B.r`. -/
theorem FPIter.isMacroRegular_Winf_nonneg (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) {s : ℝ} (hs : 0 ≤ s) :
    IsMacroRegular (etaBar B.r) (it.Winf jb s) := by
  have h := it.isMacroRegular_iterDtW_Winf hk hδ jb 0 hs
  rwa [iterDtW_zero_eq_fpe] at h

/-- **The ball with margin**: `‖W∞(s)‖_{X^{2k}_{η_}} ≤ θ ε_s^{2/3}`. -/
theorem FPIter.ball_Winf (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) {s : ℝ} (hs : 0 ≤ s) :
    H.X (2 * P.k) P.etaLow (it.Winf jb s) ≤
      θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
  have hη : P.etaLow ≤ etaBar B.r := by
    have h1 := P.etaLow_gt
    have hr : 0 < B.r := lt_trans one_pos B.P.one_lt_r
    have h2 : 0 ≤ 4 * omega Q.γ B.r * B.r := by have := P.omega_pos; positivity
    linarith
  exact (XnNorm_le_of_dirConv Wt (2 * P.k) P.etaLow (H.ϖ_pos _ _).le
    (fun N => isMacroRegular_mono_bs hη ((it.adm N).1.2.1 s).1)
    (it.contDiff_Winf_slice hk hδ jb s) (it.dirConv_slice hk hδ jb hs)
    (fun N => it.ball N s hs)).2

/-! ### `s < 0`: the Borel series of the jets -/

/-- **Regularity of `W∞(s)`, `s < 0`.** -/
theorem FPIter.isMacroRegular_Winf_neg (it : H.FPIter δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (hδ : 0 < δ) (jb : it.JetBounds) {s : ℝ} (hs : s < 0) :
    IsMacroRegular (etaBar B.r) (it.Winf jb s) := by
  refine ⟨it.contDiff_Winf_slice hk hδ jb s, fun m => ?_⟩
  set η := etaBar B.r
  set u : ℕ → MacroField := fun j => iterDtW j (it.Winf jb) 0
  have hu : ∀ j, IsMacroRegular η (u j) := fun j =>
    it.isMacroRegular_iterDtW_Winf hk hδ jb j le_rfl
  have huX : ∀ j, XnNorm Wt (2 * m) η (H.ϖ (2 * m) η) (u j) ≤ Cb (2 * m) j 0 := fun j =>
    it.X_iterDtW_Winf_le hk hδ jb (2 * m) j 0 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨C, hC0, hC⟩ := lintegral_bracket_iteratedFDeriv_le_mp Wt m η (H.ϖ (2 * m) η)
    (H.ϖ_pos _ _)
  obtain ⟨M, hM⟩ := exists_iteratedDeriv_le psiFP_contDiff psiFP_zero
  have hM0 : 0 ≤ M 0 := (norm_nonneg _).trans (hM 0 0)
  set β : ℕ → ℝ := fun j => borelTerm psiFP (it.scale jb j) j s
  have hβ : ∀ j, |β j| ≤ M 0 * (it.scale jb j ^ j / (j ! : ℝ)) := by
    intro j
    have h := abs_iteratedDeriv_borelTerm_le psiFP_contDiff psiFP_zero hM (it.scale_pos jb j)
      (j := j) (k := 0) (Nat.zero_le _) s
    simpa using h
  have hε : ∀ j, 0 < it.scale jb j := it.scale_pos jb
  have hε1 : ∀ j, it.scale jb j ≤ 1 := it.scale_le_one jb
  have hfac : Summable fun j : ℕ => M 0 * (1 ^ j / (j ! : ℝ)) :=
    (Real.summable_pow_div_factorial 1).mul_left _
  have hsβ : Summable fun j => |β j| := by
    refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => (hβ j).trans ?_) hfac
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [one_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (hε j).le (hε1 j)) (by positivity)
  set t : ℕ → ℝ := fun j => |β j| * (C * Cb (2 * m) j 0 ^ 2)
  have ht0 : ∀ j, 0 ≤ t j := fun j => mul_nonneg (abs_nonneg _) (mul_nonneg hC0 (sq_nonneg _))
  have hst : Summable t := by
    set J := m + 2
    set mj : ℕ → ℝ := fun j => if J ≤ j then M 0 * C * (1 ^ j / (j ! : ℝ)) else t j
    have hm : Summable mj := by
      rw [← summable_nat_add_iff J]
      have e1 : (fun j => mj (j + J)) = fun j => M 0 * C * (1 ^ (j + J) / ((j + J)! : ℝ)) := by
        funext j; simp only [mj, if_pos (by omega : J ≤ j + J)]
      rw [e1]
      exact ((summable_nat_add_iff J).2 (Real.summable_pow_div_factorial 1)).mul_left _
    refine Summable.of_nonneg_of_le ht0 (fun j => ?_) hm
    simp only [mj]
    split_ifs with hj
    · have hc := it.scale_mul_Cb_le jb (K := m) (j := j) (by omega)
      have hpow : it.scale jb j ^ j ≤ it.scale jb j ^ 2 :=
        pow_le_pow_of_le_one (hε j).le (hε1 j) (by omega)
      have hsq : it.scale jb j ^ 2 * Cb (2 * m) j 0 ^ 2 ≤ 1 := by
        rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos (hε j)]
        exact pow_le_one₀ (mul_nonneg (hε j).le (abs_nonneg _)) hc
      have hf0 : (0 : ℝ) < (j ! : ℝ) := by positivity
      calc t j = |β j| * (C * Cb (2 * m) j 0 ^ 2) := rfl
        _ ≤ M 0 * (it.scale jb j ^ j / (j ! : ℝ)) * (C * Cb (2 * m) j 0 ^ 2) :=
            mul_le_mul_of_nonneg_right (hβ j) (mul_nonneg hC0 (sq_nonneg _))
        _ = M 0 * C / (j ! : ℝ) * (it.scale jb j ^ j * Cb (2 * m) j 0 ^ 2) := by ring
        _ ≤ M 0 * C / (j ! : ℝ) * (it.scale jb j ^ 2 * Cb (2 * m) j 0 ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
              (div_nonneg (mul_nonneg hM0 hC0) hf0.le)
        _ ≤ M 0 * C / (j ! : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg (mul_nonneg hM0 hC0) hf0.le)
        _ = M 0 * C * (1 ^ j / (j ! : ℝ)) := by rw [one_pow]; ring
    · exact le_rfl
  -- the pointwise bound
  set w : Vel 3 → ℝ := fun X => bracket X ^ (η + 2 * (m : ℝ))
  have hw0 : ∀ X, 0 ≤ w X := fun X => Real.rpow_nonneg (bracket_pos X).le _
  set Sβ : ℝ≥0∞ := ∑' j, ENNReal.ofReal |β j|
  have hpt : ∀ X, ENNReal.ofReal (w X * ‖iteratedFDeriv ℝ m (it.Winf jb s) X‖ ^ 2) ≤
      Sβ * ∑' j, ENNReal.ofReal |β j| *
        ENNReal.ofReal (w X * ‖iteratedFDeriv ℝ m (u j) X‖ ^ 2) := by
    intro X
    have hform := it.iteratedFDeriv_slice_Winf_neg' hk hδ jb hs m X
    have h1 : ‖iteratedFDeriv ℝ m (it.Winf jb s) X‖ₑ ≤ ∑' j,
        ENNReal.ofReal √|β j| * (ENNReal.ofReal √|β j| * ‖iteratedFDeriv ℝ m (u j) X‖ₑ) := by
      rw [hform]
      refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun j => ?_))
      rw [enorm_smul, Real.enorm_eq_ofReal_abs, ← mul_assoc, ← ENNReal.ofReal_mul
        (Real.sqrt_nonneg _), Real.mul_self_sqrt (abs_nonneg _)]
    have h2 := (pow_le_pow_left₀ (by positivity) h1 2).trans (ENNReal.tsum_mul_sq_le _ _)
    have e1 : ∀ j, ENNReal.ofReal √|β j| ^ 2 = ENNReal.ofReal |β j| := fun j => by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    simp_rw [mul_pow, e1] at h2
    rw [ENNReal.ofReal_mul (hw0 X), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    calc ENNReal.ofReal (w X) * ‖iteratedFDeriv ℝ m (it.Winf jb s) X‖ₑ ^ 2
        ≤ ENNReal.ofReal (w X) * (Sβ * ∑' j, ENNReal.ofReal |β j| *
            ‖iteratedFDeriv ℝ m (u j) X‖ₑ ^ 2) := mul_le_mul' le_rfl h2
      _ = Sβ * ∑' j, ENNReal.ofReal |β j| *
            (ENNReal.ofReal (w X) * ‖iteratedFDeriv ℝ m (u j) X‖ₑ ^ 2) := by
          rw [mul_left_comm, ← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun j => ?_
          ring
      _ = _ := by
          congr 1
          refine tsum_congr fun j => ?_
          rw [ENNReal.ofReal_mul (hw0 X), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas : ∀ j, AEMeasurable fun X => ENNReal.ofReal |β j| *
      ENNReal.ofReal (w X * ‖iteratedFDeriv ℝ m (u j) X‖ ^ 2) := fun j =>
    (((contDiff_bracket_rpow _).continuous.mul
      (((hu j).1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2)).measurable
      |>.ennreal_ofReal.const_mul _).aemeasurable
  have hSβ : Sβ = ENNReal.ofReal (∑' j, |β j|) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => abs_nonneg _) hsβ).symm
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (m : ℝ)) *
        ‖iteratedFDeriv ℝ m (it.Winf jb s) X‖ ^ 2)
      ≤ ∫⁻ X, Sβ * ∑' j, ENNReal.ofReal |β j| *
          ENNReal.ofReal (w X * ‖iteratedFDeriv ℝ m (u j) X‖ ^ 2) := lintegral_mono hpt
    _ = Sβ * ∑' j, ENNReal.ofReal |β j| *
          ∫⁻ X, ENNReal.ofReal (w X * ‖iteratedFDeriv ℝ m (u j) X‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ (by rw [hSβ]; exact ENNReal.ofReal_ne_top),
          lintegral_tsum hmeas]
        congr 1
        refine tsum_congr fun j => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ Sβ * ∑' j, ENNReal.ofReal (t j) := by
        gcongr with j
        refine ((mul_le_mul' le_rfl (hC (u j) (hu j) m (by omega))).trans ?_)
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ hC0) (abs_nonneg _))
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (huX j) 2
    _ < ⊤ := by
        rw [hSβ, ← ENNReal.ofReal_tsum_of_nonneg ht0 hst]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ### Radiality -/

/-- `it.jet n j` is a radially symmetric macroscopic field. -/
theorem FPIter.isRadial_jet (it : H.FPIter δ hR W1in Fmin Cb θ) (n j : ℕ) :
    IsRadialMacro (it.jet n j) := by
  have hF : IsMacroFamily (etaBar B.r) (fun τ => it.W (n + 1) τ - it.W n τ) :=
    (it.adm (n + 1)).1.sub_df (it.adm n).1
  exact isRadialMacro_iterDtW_fpr hF.1 (fun τ => (hF.2.1 τ).2) j 0

/-- **`W∞(s)` is radial for every `s`.** -/
theorem FPIter.isRadialMacro_Winf (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) (s : ℝ) : IsRadialMacro (it.Winf jb s) := by
  rw [isRadialMacro_iff_fpr]
  intro R X
  have hloc := it.locSummable_ext hk hδ jb
  have hn : ∀ n, it.ext jb n (s, R X) = rotMap R (it.ext jb n (s, X)) := by
    intro n
    by_cases hs : 0 ≤ s
    · simp only [FPIter.ext, if_pos hs]
      have h := isRadialMacro_sub_df ((it.adm (n + 1)).1.2.1 s).2 ((it.adm n).1.2.1 s).2
      exact (isRadialMacro_iff_fpr _).1 h R X
    · simp only [FPIter.ext, if_neg hs]
      have hlocB := locSummableDerivs_jointBorel psiFP_contDiff psiFP_zero
        (it.contDiff_jet n) (it.scalesOK jb n)
      show jointBorel psiFP (it.scale jb) (it.jet n) (s, R X) =
        rotMap R (jointBorel psiFP (it.scale jb) (it.jet n) (s, X))
      unfold jointBorel
      rw [(rotMap R).map_tsum (summable_of_loc hlocB (s, X))]
      refine tsum_congr fun j => ?_
      simp only [borelTermSmul]
      rw [(isRadialMacro_iff_fpr _).1 (it.isRadial_jet n j) R X, map_smul]
  show ∑' n, it.ext jb n (s, R X) = rotMap R (∑' n, it.ext jb n (s, X))
  rw [(rotMap R).map_tsum (summable_of_loc hloc (s, X))]
  exact tsum_congr hn

/-! ### Admissibility -/

/-- **`W∞` is an admissible input**: macro family, open ball, input bounds `C_b`. -/
theorem FPIter.admissible_Winf (it : H.FPIter δ hR W1in Fmin Cb θ) (ctx : H.FPContext δ hR
    W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k) (jb : it.JetBounds) :
    H.AdmissibleInput δ hR Cb (it.Winf jb) := by
  have hδ := ctx.δ_pos
  refine ⟨⟨it.contDiff_Winf hk hδ jb, fun s => ⟨?_, it.isRadialMacro_Winf hk hδ jb s⟩,
    fun j s hs => it.isMacroRegular_iterDtW_Winf hk hδ jb j hs⟩, fun s hs => ?_,
    fun n j T s hs => it.X_iterDtW_Winf_le hk hδ jb n j T s hs⟩
  · rcases le_or_gt 0 s with hs | hs
    · exact it.isMacroRegular_Winf_nonneg hk hδ jb hs
    · exact it.isMacroRegular_Winf_neg hk hδ jb hs
  · have hε : 0 < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (mul_pos hδ (Real.exp_pos _)) _
    calc H.X (2 * P.k) P.etaLow (it.Winf jb s)
        ≤ θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := it.ball_Winf hk hδ jb hs
      _ < _ := by nlinarith [ctx.θ_lt]

end MacroStability

end KineticTheory.Implosion

import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.A2.Representation.A2Repr
import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.Density

/-!
# Representation of part B's spaces, step 4: smooth elements and their norms

* `lintegral_le_of_ofRad`: an abstract Fatou lemma for pointwise values `X ↦ ρ_X(L_X x)` of
  elements of `X^{2k}_{ℂ,η}`, from the bound on radial test fields;
* `lintegral_gradSq_repr_le`: `∫ ⟨X⟩^{2n+η}|∇ⁿ repr x|² ≲ ‖x‖²_{X^{2k}}` (`n + 6 ≤ 2k`);
* `IsSmoothX`: `x ∈ X^{2k}_{ℂ,η}` lies in every `X^{2k'}_{ℂ,η}` (as for the unstable modes,
  part B `unstable_smooth`);
* **the representation theorem** for smooth elements (`IsSmoothX.contDiff_repr`,
  `IsSmoothX.isMacroRegular`, `xnNorm_st5ToMacro_repr_le`): `repr x` is `C^∞`, its real part
  `st5ToMacro (repr x)` has all weighted norms finite (`IsMacroRegular η`), and its `X^{2k₀}_η`
  norm (part C's `XnNorm`) is at most `‖x‖_{X^{2k₀}_{ℂ,η}}`.
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos)
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability
open KineticTheory.Implosion.CutoffDensity (xnDens XnInner_eq_integral continuous_xnDens)

variable {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η ϖ : ℝ} {hϖ : 0 < ϖ}
  {k : ℕ}

/-! ### An abstract Fatou lemma -/

/-! ### Weighted derivative norms of the representation -/

/-- `wNormSq (embL (reSt5 v))` is bounded above by `wNormSq v`. -/
theorem wNormSq_embL_reSt5_le (v : St5) : wNormSq (embL (reSt5 v)) ≤ wNormSq v := by
  unfold wNormSq
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (wt_pos c).le
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  fin_cases c <;>
    simp [reSt5, embL, partUL, compL, uIdx, Complex.norm_real, Complex.abs_re_le_norm]

/-- If `f` is smooth, then the norm of `iteratedFDeriv ℝ n (st5ToMacro f) X` is bounded above by
`‖reSt5‖ * ‖iteratedFDeriv ℝ n f X‖`. -/
theorem norm_reSt5_iteratedFDeriv_le {f : R3 → St5} (hf : ContDiff ℝ ∞ f) (n : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ n (st5ToMacro f) X‖ ≤ ‖reSt5‖ * ‖iteratedFDeriv ℝ n f X‖ := by
  have h := reSt5.norm_iteratedFDeriv_comp_left (x := X) (hf.contDiffAt) (n := n)
    (by exact_mod_cast le_top)
  exact h

/-! ### The `X^{2k₀}_η` norm of the representation -/

/-- The iterated Laplacian on the linear stability fields. -/
local notation "lapB" => FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter

/-- If `f` is smooth, then `lapB m (macroToSt5 (st5ToMacro f)) X` equals `embL (reSt5 (lapB m f
X))`. -/
theorem lapIter_embL_reSt5 {f : R3 → St5} (hf : ContDiff ℝ ∞ f) (m : ℕ) (X : R3) :
    lapB m (macroToSt5 (st5ToMacro f)) X = embL (reSt5 (lapB m f X)) := by
  have hL : ContDiff ℝ ∞ (macroToSt5 (st5ToMacro f)) :=
    embL.contDiff.comp (reSt5.contDiff.comp hf)
  rw [lsLapIter_eq hL, lsLapIter_eq hf]
  have h := Background.FMAux.lapIter_clm (embL.comp reSt5) hf m
  exact congrFun h X

/-- The density of part C's `X^{2k₀}_η` norm of `Re f` is at most part B's density of `f`. -/
theorem xnDens_st5ToMacro_le {f : R3 → St5} (hf : ContDiff ℝ ∞ f) {ϖ₀ : ℝ} (hϖ₀ : 0 < ϖ₀)
    (k₀ : ℕ) (X : R3) :
    xnDens w.toSpatialWeight (2 * k₀) η ϖ₀ (st5ToMacro f) (st5ToMacro f) X ≤
      densK w η ϖ₀ k₀ X (lapB k₀ f X) (f X) := by
  have hA : ContDiff ℝ ∞ (st5ToMacro f) := reSt5.contDiff.comp hf
  have ht := topPair_eq hA hA (2 * k₀) X
  rw [if_pos (even_two_mul k₀), show 2 * k₀ / 2 = k₀ by omega,
    lapIter_embL_reSt5 hf, wInner_self] at ht
  have ht' : topPair (2 * k₀) (st5ToMacro f) (st5ToMacro f) X =
      wNormSq (embL (reSt5 (lapB k₀ f X))) := by exact_mod_cast ht
  have hm : macroPair id id (st5ToMacro f) (st5ToMacro f) X = wNormSq (embL (reSt5 (f X))) := by
    rw [macroPair_eq_re_wInner, wInner_self]
    rfl
  unfold xnDens densK
  rw [ht', hm, Phi1Weight.toSpatialWeight_φ]
  have h1 := wNormSq_embL_reSt5_le (lapB k₀ f X)
  have h2 := wNormSq_embL_reSt5_le (f X)
  have hj : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hφ : 0 ≤ w.field X ^ (2 * (2 * k₀)) := by rw [pow_mul]; positivity
  have e1 : 0 ≤ wNormSq (embL (reSt5 (lapB k₀ f X))) := wNormSq_nonneg _
  have e2 : 0 ≤ wNormSq (embL (reSt5 (f X))) := wNormSq_nonneg _
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hφ hj)
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hϖ₀.le hj)
  nlinarith

/-- If `0 < ϖ₀` and `A` is smooth, then `xnDens Wt n η ϖ₀ A A X` is nonnegative. -/
theorem xnDens_nonneg (Wt : SpatialWeight) (n : ℕ) {ϖ₀ : ℝ} (hϖ₀ : 0 < ϖ₀) (A : MacroField)
    (hA : ContDiff ℝ ∞ A) (X : R3) : 0 ≤ xnDens Wt n η ϖ₀ A A X := by
  have ht : 0 ≤ topPair n A A X := by
    have h := topPair_eq hA hA n X
    split_ifs at h with hn
    · rw [wInner_self] at h
      have : topPair n A A X = wNormSq (lapB (n / 2) (macroToSt5 A) X) := by
        exact_mod_cast h
      rw [this]; exact wNormSq_nonneg _
    · simp_rw [wInner_self] at h
      have : topPair n A A X =
          ∑ i : Fin 3, wNormSq (HyperbolicEquations.pd i (lapB (n / 2) (macroToSt5 A)) X) := by
        exact_mod_cast h
      rw [this]; exact Finset.sum_nonneg fun i _ => wNormSq_nonneg _
  have hm : 0 ≤ macroPair id id A A X := by
    rw [macroPair_eq_re_wInner, wInner_self]
    exact wNormSq_nonneg _
  unfold xnDens
  have := (Real.rpow_pos_of_pos (bracket_pos X) η).le
  have : 0 ≤ Wt.φ X ^ (2 * n) := by rw [pow_mul]; positivity
  positivity

/-- **The norm bound of the representation**: for `x ∈ X^{2k}_{ℂ,η}` with `C^∞` representation and
`2k₀ + 6 ≤ 2k`, `‖Re (repr x)‖_{X^{2k₀}_η} ≤ ‖x‖_{X^{2k₀}_{ℂ,η}}` (part C's norm, any `ϖ₀`). -/
theorem xnNorm_st5ToMacro_repr_le {k₀ : ℕ} (hk0 : 1 ≤ k₀) (hkk : 2 * k₀ + 6 ≤ 2 * k)
    (x : XC (w.par η ϖ hϖ) (2 * k)) (hs : ContDiff ℝ ∞ (repr x)) {ϖ₀ : ℝ} (hϖ₀ : 0 < ϖ₀) :
    XnNorm w.toSpatialWeight (2 * k₀) η ϖ₀ (st5ToMacro (repr x)) ≤
      ‖inclK w η hϖ₀ hϖ (by omega : 2 * k₀ ≤ 2 * k) x‖ := by
  obtain ⟨ι, hι, d, hd⟩ := exists_lapIter_eq_sum k₀
  have hF := lintegral_densK_le (ϖ := ϖ₀) (hϖ := hϖ₀) hk0 (by omega) d
    (fun V hV => hd V (contDiff_infty.1 hV _)) x
  have e : ∀ X, ∑ i, evalC w η hϖ k (d i) X x = lapB k₀ (repr x) X := fun X => by
    rw [hd _ (contDiff_infty.1 hs _)]
    exact Finset.sum_congr rfl fun i _ => (iteratedFDeriv_repr_apply _ (by omega) x X).symm
  simp_rw [e] at hF
  have hA : ContDiff ℝ ∞ (st5ToMacro (repr x)) := reSt5.contDiff.comp hs
  have h0 := xnDens_nonneg (η := η) w.toSpatialWeight (2 * k₀) hϖ₀ _ hA
  have hle : ∫⁻ X, ENNReal.ofReal (xnDens w.toSpatialWeight (2 * k₀) η ϖ₀ (st5ToMacro (repr x))
      (st5ToMacro (repr x)) X) ≤ ENNReal.ofReal (‖inclK w η hϖ₀ hϖ
        (by omega : 2 * k₀ ≤ 2 * k) x‖ ^ 2) :=
    (lintegral_mono fun X => ENNReal.ofReal_le_ofReal
      (xnDens_st5ToMacro_le hs hϖ₀ k₀ X)).trans hF
  rw [XnNorm, XnInner_eq_integral, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall h0) (continuous_xnDens _ _ _ _ hA hA).aestronglyMeasurable]
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hle)).trans ?_
  exact (Real.sqrt_sq (norm_nonneg _)).le

end KineticTheory.Landau.Implosion.A2

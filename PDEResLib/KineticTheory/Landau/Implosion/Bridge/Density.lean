import PDEResLib.KineticTheory.Landau.Implosion.Bridge.Fields
import PDEResLib.KineticTheory.Implosion.Calculus.Density
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Jets

/-!
# The bridge, part 2: approximation of regular fields by radial test fields

Part B proves its estimates on real radial test fields (`radialTest`); the kinetic framework
states them on `IsMacroRegular` fields (smooth, `⟨X⟩^{η/2+n}∇ⁿW ∈ L²`). This file provides the
approximation used to pass to the limit:

* `cutApprox χ f n = χ(X/(n+1)) f` (a smooth radial cutoff): smooth, compactly supported, radial,
  real (`macroToSt5_cutApprox_mem`), equal to `f` near any `X` for `n` large
  (`eventually_cutApprox`), with weighted jets bounded uniformly in `n` (`jet_cutApprox_le`).
* **Dominated convergence for `XnInner`** (`tendsto_XnInner`): if `Aₙ → A`, `Bₙ → B` locally
  (eventually equal near every point) and the weighted jets of `Aₙ, Bₙ` (part B's `jet`) are
  bounded by fixed `a, b` with `⟨X⟩^η a², ⟨X⟩^η b²` integrable, then
  `⟨Aₙ, Bₙ⟩_{X^N_η} → ⟨A, B⟩_{X^N_η}`. The pointwise bound of the integrand is
  `abs_XnIntegrand_le` (`|topPair| ≲ |DⁿA||DⁿB|`, `φ₁ ≲ ⟨X⟩`).
* `integrable_jet_sq`: the jets of a regular field are square integrable with the weight.

The integrand `xnDens` of `XnInner`, its continuity and locality, and `integrable_wsq_add` are
the framework's (`Calculus/Density.lean`, namespace `CutoffDensity`).
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos continuous_bracket continuous_bracket_rpow one_le_bracket)
open scoped RealInnerProductSpace ContDiff ComplexConjugate Laplacian

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3 cutoffR)
open FluidEquations.CompressibleEuler.Implosion.LinearStability (St5 embL radialTest IsRealField
  IsRadialField IsRadialCutoff wInner jet jet_nonneg le_jet jet_bil_le leibC leibC_nonneg
  IsEqv embL_u embL_3 embL_4 contDiff_cutoffR exists_symb_cutoffR norm_wInner_le
  norm_lapIter_le norm_iteratedFDeriv_lapIter_le norm_iteratedFDeriv_comp_clm_le
  continuous_wInner contDiff_pd)
open KineticTheory.Implosion.CutoffDensity (xnDens XnInner_eq_integral continuous_xnDens
  xnDens_congr integrable_of_lintegral_ofReal integrable_wsq_add)

/-! ### The cutoff approximation -/

section Cutoff

variable {χ : R3 → ℝ}

/-- `fₙ = χ(X/(n+1)) f`. -/
def cutApprox (χ : R3 → ℝ) (f : MacroField) (n : ℕ) : MacroField :=
  fun X => cutoffR χ ((n : ℝ) + 1) X • f X

/-- Assume `IsRadialCutoff χ`, `0 < R`, and `‖X‖ ≤ R`. Then `cutoffR χ R X` equals one. -/
theorem cutoffR_eq_one (hχ : IsRadialCutoff χ) {R : ℝ} (hR : 0 < R) {X : R3} (hX : ‖X‖ ≤ R) :
    cutoffR χ R X = 1 := by
  refine hχ.eq_one _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hX

/-- Assume `IsRadialCutoff χ`, `0 < R`, and `2 * R ≤ ‖X‖`. Then `cutoffR χ R X` vanishes. -/
theorem cutoffR_eq_zero (hχ : IsRadialCutoff χ) {R : ℝ} (hR : 0 < R) {X : R3}
    (hX : 2 * R ≤ ‖X‖) : cutoffR χ R X = 0 := by
  refine hχ.eq_zero _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, le_inv_mul_iff₀ hR]
  linarith

/-- If `IsRadialCutoff χ`, then `cutoffR χ R X` is nonnegative and `cutoffR χ R X` is bounded
above by `1`. -/
theorem cutoffR_mem_Icc (hχ : IsRadialCutoff χ) (R : ℝ) (X : R3) :
    0 ≤ cutoffR χ R X ∧ cutoffR χ R X ≤ 1 :=
  ⟨hχ.nonneg _, hχ.le_one _⟩

/-- If `IsRadialCutoff χ` and `f` is smooth, then `cutApprox χ f n` is smooth. -/
theorem contDiff_cutApprox (hχ : IsRadialCutoff χ) {f : MacroField} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) : ContDiff ℝ ∞ (cutApprox χ f n) :=
  (contDiff_cutoffR hχ _).smul hf

/-- If `IsRadialCutoff χ`, then `cutApprox χ f n` has compact support. -/
theorem hasCompactSupport_cutApprox (hχ : IsRadialCutoff χ) (f : MacroField) (n : ℕ) :
    HasCompactSupport (cutApprox χ f n) := by
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (2 * ((n : ℝ) + 1)))
    fun X hX => ?_
  have h : 2 * ((n : ℝ) + 1) ≤ ‖X‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hX; exact hX.le
  simp [cutApprox, cutoffR_eq_zero hχ hR h]

/-- If `IsRadialCutoff χ` and `‖X‖ < (n : ℝ) + 1`, then `cutApprox χ f n` agrees with `f`
eventually along `𝓝 X`. -/
theorem cutApprox_eventuallyEq (hχ : IsRadialCutoff χ) (f : MacroField) {n : ℕ} {X : R3}
    (h : ‖X‖ < (n : ℝ) + 1) : cutApprox χ f n =ᶠ[𝓝 X] f := by
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with Y hY
  simp only [cutApprox, cutoffR_eq_one hχ hR (le_of_lt hY), one_smul]

/-- If `IsRadialCutoff χ`, then eventually along `atTop` in the variable `n`, `cutApprox χ f n`
agrees with `f` eventually along `𝓝 X`. -/
theorem eventually_cutApprox (hχ : IsRadialCutoff χ) (f : MacroField) (X : R3) :
    ∀ᶠ n in atTop, cutApprox χ f n =ᶠ[𝓝 X] f := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖X‖
  filter_upwards [eventually_ge_atTop N] with n hn
  refine cutApprox_eventuallyEq hχ f ?_
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- If `IsRadialCutoff χ` and `f` is a radially symmetric macroscopic field, then `cutApprox χ f
n` is a radially symmetric macroscopic field. -/
theorem isRadialMacro_cutApprox (hχ : IsRadialCutoff χ) {f : MacroField} (hf : IsRadialMacro f)
    (n : ℕ) : IsRadialMacro (cutApprox χ f n) := by
  intro R X
  have hc : cutoffR χ ((n : ℝ) + 1) (R X) = cutoffR χ ((n : ℝ) + 1) X := by
    unfold cutoffR
    refine hχ.radial _ _ ?_
    rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map]
  simp only [cutApprox, hc, hf R X]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [map_smul]

/-- The `ℂ⁵` form of a radial macro field is radial in part B's sense. -/
theorem isRadialField_macroToSt5 {f : MacroField} (hf : IsRadialMacro f) :
    IsRadialField (macroToSt5 f) := by
  have hE : IsEqv (fun X => (f X).1) (fun X => (f X).2.1) (fun X => (f X).2.2) := fun Q X => by
    have := hf Q X
    exact ⟨congrArg Prod.fst this, congrArg (fun p => p.2.1) this,
      congrArg (fun p => p.2.2) this⟩
  obtain ⟨u, p, b, h⟩ := hE.isRadT
  refine ⟨fun ξ => (u ξ : ℂ), fun ξ => (p ξ : ℂ), fun ξ => (b ξ : ℂ),
    fun X => ⟨fun i => ?_, ?_, ?_⟩⟩
  · have h1 : (f X).1 = (u ‖X‖ / ‖X‖) • X := (h X).1
    rw [macroToSt5, embL_u, h1]
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  · have h1 : (f X).2.1 = p ‖X‖ := (h X).2.1
    rw [macroToSt5, embL_3, h1]
  · have h1 : (f X).2.2 = b ‖X‖ := (h X).2.2
    rw [macroToSt5, embL_4, h1]

/-- `macroToSt5 f` is real-valued. -/
theorem isRealField_macroToSt5 (f : MacroField) : IsRealField (macroToSt5 f) := by
  intro X c
  fin_cases c <;> simp [macroToSt5, embL]

/-- The approximations are (the real parts of) real radial test fields. -/
theorem macroToSt5_cutApprox_mem (hχ : IsRadialCutoff χ) {f : MacroField} (hf : ContDiff ℝ ∞ f)
    (hr : IsRadialMacro f) (n : ℕ) :
    macroToSt5 (cutApprox χ f n) ∈ radialTest ∧ IsRealField (macroToSt5 (cutApprox χ f n)) :=
  ⟨⟨embL.contDiff.comp (contDiff_cutApprox hχ hf n),
    (hasCompactSupport_cutApprox hχ f n).comp_left (map_zero embL),
    isRadialField_macroToSt5 (isRadialMacro_cutApprox hχ hr n)⟩, isRealField_macroToSt5 _⟩

end Cutoff

/-! ### Jets of macro fields -/

/-- If `g` is smooth, then `jet N g` is continuous. -/
theorem continuous_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : R3 → F}
    (hg : ContDiff ℝ ∞ g) (N : ℕ) : Continuous (jet N g) :=
  continuous_finsetSum _ fun i _ => (continuous_bracket.pow i).mul
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm

/-- If `f` is smooth and `g` is smooth, then `jet N (f - g) X` is bounded above by `jet N f X +
jet N g X`. -/
theorem jet_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : R3 → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (N : ℕ) (X : R3) :
    jet N (f - g) X ≤ jet N f X + jet N g X := by
  have := FluidEquations.CompressibleEuler.Implosion.LinearStability.jet_add_le hf hg.neg N X
  rw [FluidEquations.CompressibleEuler.Implosion.LinearStability.jet_neg] at this
  rw [sub_eq_add_neg]
  exact this

/-- **Uniform jet bound of the cutoff approximation**: `jet N (fₙ) ≤ C jet N f`, `C`
independent of `n`. -/
theorem jet_cutApprox_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : MacroField, ContDiff ℝ ∞ f → ∀ (n : ℕ) (X : R3),
      jet N (macroToSt5 (cutApprox χ f n)) X ≤ C * jet N (macroToSt5 f) X := by
  obtain ⟨K, hK0, hK⟩ := exists_symb_cutoffR hχ
  set B : ℝ →L[ℝ] St5 →L[ℝ] St5 := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨‖B‖ * leibC K N * 1, by have := leibC_nonneg hK0 N; positivity,
    fun f hf n X => ?_⟩
  have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have e : macroToSt5 (cutApprox χ f n) =
      fun Y => B (cutoffR χ ((n : ℝ) + 1) Y) (macroToSt5 f Y) := by
    funext Y
    simp [B, macroToSt5, cutApprox, map_smul]
  rw [e]
  exact jet_bil_le B (contDiff_cutoffR hχ _) (embL.contDiff.comp hf) hK0 zero_le_one
    (hK _ hR X).1 N

/-! ### The integrand of `XnInner` -/

/-- `macroPair id id A B X` equals the real part of `wInner (macroToSt5 A X) (macroToSt5 B X)`. -/
theorem macroPair_eq_re_wInner (A B : MacroField) (X : Vel 3) :
    macroPair id id A B X = RCLike.re (wInner (macroToSt5 A X) (macroToSt5 B X)) := by
  rw [macroToSt5, macroToSt5, wInner_embL, RCLike.re_to_complex, Complex.ofReal_re]
  rfl

/-- The norm of `HyperbolicEquations.pd i F X` is bounded above by the norm of `iteratedFDeriv ℝ 1
F X`. -/
theorem norm_pd_le {F : R3 → St5} (i : Fin 3) (X : R3) :
    ‖HyperbolicEquations.pd i F X‖ ≤ ‖iteratedFDeriv ℝ 1 F X‖ := by
  rw [norm_iteratedFDeriv_one]
  refine ((fderiv ℝ F X).le_opNorm _).trans (le_of_eq ?_)
  simp

/-- `|topPair n A B| ≤ 5 · 9ⁿ |DⁿA| |DⁿB|` (via part B's form, `topPair_eq`). -/
theorem abs_topPair_le {A B : MacroField} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (n : ℕ)
    (X : Vel 3) :
    |topPair n A B X| ≤ 5 * 9 ^ n * (‖iteratedFDeriv ℝ n (macroToSt5 A) X‖ *
      ‖iteratedFDeriv ℝ n (macroToSt5 B) X‖) := by
  have hA' : ContDiff ℝ ∞ (macroToSt5 A) := embL.contDiff.comp hA
  have hB' : ContDiff ℝ ∞ (macroToSt5 B) := embL.contDiff.comp hB
  have h := topPair_eq hA hB n X
  set a := ‖iteratedFDeriv ℝ n (macroToSt5 A) X‖
  set b := ‖iteratedFDeriv ℝ n (macroToSt5 B) X‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h9 : (9 : ℝ) ^ (n / 2) ≤ 9 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n 2)
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
  split_ifs with hn
  · obtain ⟨k, hk⟩ := hn
    have hk2 : n / 2 = k := by omega
    have e : 2 * (n / 2) = n := by omega
    have h1 := norm_lapIter_le (n / 2) hA' X
    have h2 := norm_lapIter_le (n / 2) hB' X
    rw [e] at h1 h2
    refine (norm_wInner_le _ _).trans ?_
    have h3 : (3 : ℝ) ^ (n / 2) * 3 ^ (n / 2) = 9 ^ (n / 2) := by
      rw [← mul_pow]; norm_num
    calc 3 / 2 * (‖FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
            (macroToSt5 A) X‖ *
          ‖FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
            (macroToSt5 B) X‖)
        ≤ 3 / 2 * ((3 ^ (n / 2) * a) * (3 ^ (n / 2) * b)) := by gcongr
      _ = 3 / 2 * 9 ^ (n / 2) * (a * b) := by rw [← h3]; ring
      _ ≤ 5 * 9 ^ n * (a * b) := by gcongr; norm_num
  · have e : 1 + 2 * (n / 2) = n := by
      rcases Nat.even_or_odd n with h' | h'
      · exact absurd h' hn
      · obtain ⟨k, hk⟩ := h'; omega
    have hpd : ∀ (F : R3 → St5), ContDiff ℝ ∞ F → ∀ i : Fin 3,
        ‖HyperbolicEquations.pd i
          (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2) F) X‖ ≤
          3 ^ (n / 2) * ‖iteratedFDeriv ℝ n F X‖ := fun F hF i => by
      refine (norm_pd_le i X).trans ?_
      have := norm_iteratedFDeriv_lapIter_le (n / 2) hF 1 X
      rwa [e] at this
    refine (norm_sum_le _ _).trans ?_
    have h3 : (3 : ℝ) ^ (n / 2) * 3 ^ (n / 2) = 9 ^ (n / 2) := by
      rw [← mul_pow]; norm_num
    calc ∑ i : Fin 3, ‖wInner (HyperbolicEquations.pd i
            (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
              (macroToSt5 A)) X)
          (HyperbolicEquations.pd i
            (FluidEquations.CompressibleEuler.Implosion.LinearStability.lapIter (n / 2)
              (macroToSt5 B)) X)‖
        ≤ ∑ _i : Fin 3, 3 / 2 * ((3 ^ (n / 2) * a) * (3 ^ (n / 2) * b)) := by
          refine Finset.sum_le_sum fun i _ => (norm_wInner_le _ _).trans ?_
          gcongr
          · exact hpd _ hA' i
          · exact hpd _ hB' i
      _ = 9 / 2 * 9 ^ (n / 2) * (a * b) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← h3]; push_cast; ring
      _ ≤ 5 * 9 ^ n * (a * b) := by gcongr; norm_num

/-- **The pointwise bound of the `X^N_η` integrand** by the weighted jets. -/
theorem abs_xnDens_le (Wt : SpatialWeight) (N : ℕ) (η ϖ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : MacroField, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → ∀ X,
      |xnDens Wt N η ϖ A B X| ≤
        C * (bracket X ^ η * (jet N (macroToSt5 A) X * jet N (macroToSt5 B) X)) := by
  obtain ⟨c, K, hc, hK⟩ := Wt.comparable
  have hK0 : 0 ≤ K := by
    have h := hK 0
    nlinarith [bracket_pos (0 : Vel 3), h.1, h.2]
  refine ⟨K ^ (2 * N) * (5 * 9 ^ N) + |ϖ| * (3 / 2), by positivity, fun A B hA hB X => ?_⟩
  have hj := bracket_pos X
  have hjη : 0 < bracket X ^ η := Real.rpow_pos_of_pos hj _
  set a := jet N (macroToSt5 A) X
  set b := jet N (macroToSt5 B) X
  have ha := jet_nonneg N (macroToSt5 A) X
  have hb := jet_nonneg N (macroToSt5 B) X
  have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) (hK X).1
  -- the top-order term
  have hT : |Wt.φ X ^ (2 * N) * topPair N A B X| ≤ K ^ (2 * N) * (5 * 9 ^ N) * (a * b) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0 _)]
    have h1 := abs_topPair_le hA hB N X
    have h2 : Wt.φ X ^ (2 * N) ≤ K ^ (2 * N) * (bracket X ^ N * bracket X ^ N) := by
      rw [← pow_add, ← two_mul, ← mul_pow]
      exact pow_le_pow_left₀ hφ0 (by linarith [(hK X).2]) _
    have h3 : bracket X ^ N * ‖iteratedFDeriv ℝ N (macroToSt5 A) X‖ ≤ a := le_jet le_rfl _ X
    have h4 : bracket X ^ N * ‖iteratedFDeriv ℝ N (macroToSt5 B) X‖ ≤ b := le_jet le_rfl _ X
    calc Wt.φ X ^ (2 * N) * |topPair N A B X|
        ≤ K ^ (2 * N) * (bracket X ^ N * bracket X ^ N) * (5 * 9 ^ N *
            (‖iteratedFDeriv ℝ N (macroToSt5 A) X‖ * ‖iteratedFDeriv ℝ N (macroToSt5 B) X‖)) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = K ^ (2 * N) * (5 * 9 ^ N) * ((bracket X ^ N * ‖iteratedFDeriv ℝ N (macroToSt5 A) X‖) *
            (bracket X ^ N * ‖iteratedFDeriv ℝ N (macroToSt5 B) X‖)) := by ring
      _ ≤ K ^ (2 * N) * (5 * 9 ^ N) * (a * b) := by
          gcongr
  -- the `L²` term
  have hM : |ϖ * macroPair id id A B X| ≤ |ϖ| * (3 / 2) * (a * b) := by
    rw [abs_mul, macroPair_eq_re_wInner, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (RCLike.abs_re_le_norm _).trans ((norm_wInner_le _ _).trans ?_)
    have h3 := le_jet (Nat.zero_le N) (macroToSt5 A) X
    have h4 := le_jet (Nat.zero_le N) (macroToSt5 B) X
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h3 h4
    gcongr
  unfold xnDens
  rw [abs_mul, abs_of_pos hjη]
  calc bracket X ^ η * |Wt.φ X ^ (2 * N) * topPair N A B X + ϖ * macroPair id id A B X|
      ≤ bracket X ^ η * (K ^ (2 * N) * (5 * 9 ^ N) * (a * b) + |ϖ| * (3 / 2) * (a * b)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hT hM)) hjη.le
    _ = _ := by ring

/-! ### Dominated convergence -/

/-- **Dominated convergence for the `X^N_η` pairings** under local convergence and uniform jet
bounds. -/
theorem tendsto_XnInner (Wt : SpatialWeight) (N : ℕ) (η ϖ : ℝ) {A B : ℕ → MacroField}
    {A0 B0 : MacroField} (hA : ∀ n, ContDiff ℝ ∞ (A n)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hAe : ∀ X, ∀ᶠ n in atTop, A n =ᶠ[𝓝 X] A0) (hBe : ∀ X, ∀ᶠ n in atTop, B n =ᶠ[𝓝 X] B0)
    {a b : Vel 3 → ℝ} (ha : ∀ n X, jet N (macroToSt5 (A n)) X ≤ a X)
    (hb : ∀ n X, jet N (macroToSt5 (B n)) X ≤ b X)
    (hai : Integrable fun X => bracket X ^ η * a X ^ 2)
    (hbi : Integrable fun X => bracket X ^ η * b X ^ 2) :
    Tendsto (fun n => XnInner Wt N η ϖ (A n) (B n)) atTop (𝓝 (XnInner Wt N η ϖ A0 B0)) := by
  obtain ⟨C, hC0, hC⟩ := abs_xnDens_le Wt N η ϖ
  let bound (X : Vel 3) := C * ((bracket X ^ η * a X ^ 2 + bracket X ^ η * b X ^ 2) / 2)
  have hi : Integrable bound := ((hai.add hbi).div_const 2).const_mul C
  have hm (n : ℕ) : AEStronglyMeasurable (xnDens Wt N η ϖ (A n) (B n)) volume :=
    (continuous_xnDens Wt N η ϖ (hA n) (hB n)).aestronglyMeasurable
  simp only [XnInner_eq_integral]
  refine tendsto_integral_of_dominated_convergence bound hm hi
    (fun n => Eventually.of_forall fun X => ?_) (Eventually.of_forall fun X => ?_)
  · rw [Real.norm_eq_abs]
    refine (hC _ _ (hA n) (hB n) X).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    have h1 := jet_nonneg N (macroToSt5 (A n)) X
    have h2 := jet_nonneg N (macroToSt5 (B n)) X
    have h3 := ha n X
    have h4 := hb n X
    have h5 : jet N (macroToSt5 (A n)) X * jet N (macroToSt5 (B n)) X ≤ a X * b X :=
      mul_le_mul h3 h4 h2 (h1.trans h3)
    have h6 : a X * b X ≤ (a X ^ 2 + b X ^ 2) / 2 := by nlinarith [sq_nonneg (a X - b X)]
    calc bracket X ^ η * (jet N (macroToSt5 (A n)) X * jet N (macroToSt5 (B n)) X)
        ≤ bracket X ^ η * ((a X ^ 2 + b X ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (h5.trans h6) hjη
      _ = _ := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hAe X, hBe X] with n h1 h2
    exact (xnDens_congr Wt N η ϖ h1 h2).symm

/-! ### Integrability of the jets of regular fields -/

/-- **The weighted jets of a regular field are square integrable**: `⟨X⟩^η jet N (f)² ∈ L¹`
for `f ∈ IsMacroRegular η'`, `η ≤ η'`. -/
theorem integrable_jet_sq {η η' : ℝ} (hη : η ≤ η') {f : MacroField} (hf : IsMacroRegular η' f)
    (N : ℕ) : Integrable fun X => bracket X ^ η * jet N (macroToSt5 f) X ^ 2 := by
  have hf' : ContDiff ℝ ∞ (macroToSt5 f) := embL.contDiff.comp hf.1
  set G : ℕ → Vel 3 → ℝ := fun i X => bracket X ^ (η' + 2 * (i : ℝ)) *
    ‖iteratedFDeriv ℝ i f X‖ ^ 2
  have hG : ∀ i, Integrable (G i) := fun i =>
    integrable_of_lintegral_ofReal
      ((continuous_bracket_rpow _).mul
        ((hf.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2))
      (fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (sq_nonneg _)) (hf.2 i)
  set c : ℝ := ((N : ℝ) + 1) * ‖(embL : (Vel 3 × ℝ × ℝ) →L[ℝ] St5)‖ ^ 2
  refine (integrable_finsetSum (Finset.range (N + 1)) fun i _ => (hG i).const_mul c).mono'
    (((continuous_bracket_rpow _).mul
      ((continuous_jet hf' N).pow 2)).aestronglyMeasurable) (Eventually.of_forall fun X => ?_)
  have hj := bracket_pos X
  have hjη : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos hj _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hjη (sq_nonneg _))]
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + 1))
    (f := fun i => bracket X ^ i * ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖)
  rw [Finset.card_range] at hCS
  have hterm : ∀ i ∈ Finset.range (N + 1),
      bracket X ^ η * (bracket X ^ i * ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖) ^ 2 ≤
        ‖(embL : (Vel 3 × ℝ × ℝ) →L[ℝ] St5)‖ ^ 2 * G i X := by
    intro i _
    have h1 : ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖ ≤
        ‖(embL : (Vel 3 × ℝ × ℝ) →L[ℝ] St5)‖ * ‖iteratedFDeriv ℝ i f X‖ :=
      norm_iteratedFDeriv_comp_clm_le hf.1 embL i X
    have h2 : bracket X ^ η * (bracket X ^ i) ^ 2 ≤ bracket X ^ (η' + 2 * (i : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hj]
      refine Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) ?_
      push_cast; linarith
    have hn := norm_nonneg (iteratedFDeriv ℝ i (macroToSt5 f) X)
    calc bracket X ^ η * (bracket X ^ i * ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖) ^ 2
        = (bracket X ^ η * (bracket X ^ i) ^ 2) * ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖ ^ 2 :=
            by ring
      _ ≤ bracket X ^ (η' + 2 * (i : ℝ)) * (‖(embL : (Vel 3 × ℝ × ℝ) →L[ℝ] St5)‖ *
            ‖iteratedFDeriv ℝ i f X‖) ^ 2 :=
          mul_le_mul h2 (pow_le_pow_left₀ hn h1 2) (sq_nonneg _)
            (Real.rpow_pos_of_pos hj _).le
      _ = _ := by simp only [G]; ring
  calc bracket X ^ η * jet N (macroToSt5 f) X ^ 2
      ≤ bracket X ^ η * (((N + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (N + 1),
          (bracket X ^ i * ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS hjη
    _ = ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1),
          bracket X ^ η * (bracket X ^ i * ‖iteratedFDeriv ℝ i (macroToSt5 f) X‖) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1),
          ‖(embL : (Vel 3 × ℝ × ℝ) →L[ℝ] St5)‖ ^ 2 * G i X :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = ∑ i ∈ Finset.range (N + 1), c * G i X := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c]; ring

/-- If `fun X => bracket X ^ η * x X ^ 2` is integrable, then `fun X => bracket X ^ η * (C * x X)
^ 2` is integrable. -/
theorem integrable_wsq_const_mul {x : Vel 3 → ℝ} (η C : ℝ)
    (hxi : Integrable fun X => bracket X ^ η * x X ^ 2) :
    Integrable fun X => bracket X ^ η * (C * x X) ^ 2 := by
  have := hxi.const_mul (C ^ 2)
  refine this.congr (Eventually.of_forall fun X => ?_)
  simp only; ring

end KineticTheory.Landau.Implosion

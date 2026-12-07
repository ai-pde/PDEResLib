import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.A2.A2Coef

/-!
# Macro families from smooth functions with locally uniform compact support

* `st5ToMacro_LE`: `Re (L_E U) = L_E (Re U)` (`L_E` has real coefficients; `U = Re U + i Re(−iU)`);
* `isMacroFamilyLoc_of_supp`, `isMacroRegular_iterDtW_of_supp`: a jointly `C^∞` family `W(s, X)`
  that vanishes off a ball on every bounded time interval is `IsMacroFamilyLoc η` and all its time
  derivatives are `IsMacroRegular η`, for every `η`.
-/

open MeasureTheory Set Filter Topology
open PDEResLib (bracket continuous_bracket_rpow)
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open KineticTheory.Landau.Implosion (st5ToMacro reSt5 macroToSt5 reSt5_embL eulerOp
  macroToSt5_eulerOp isMacroRegular_of_compact)
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

/-! ### Real parts commute with `L_E` -/

/-- `embL (reSt5 v) c` equals `((v c).re : ℂ)`. -/
theorem embL_reSt5_apply (v : St5) (c : Fin 5) : embL (reSt5 v) c = ((v c).re : ℂ) := by
  fin_cases c <;> simp [embL, reSt5, partUL, compL, uIdx]

/-- `v` equals `embL (reSt5 v) + Complex.I • embL (reSt5 (-Complex.I • v))`. -/
theorem st5_decomp (v : St5) : v = embL (reSt5 v) + Complex.I • embL (reSt5 (-Complex.I • v)) := by
  ext c
  simp only [PiLp.add_apply, PiLp.smul_apply, embL_reSt5_apply, smul_eq_mul]
  apply Complex.ext <;> simp

/-- `reSt5 (Complex.I • embL t)` vanishes. -/
theorem reSt5_I_smul_embL (t : R3 × ℝ × ℝ) : reSt5 (Complex.I • embL t) = 0 := by
  have h : embL (reSt5 (Complex.I • embL t)) = 0 := by
    ext c
    rw [embL_reSt5_apply, PiLp.smul_apply, smul_eq_mul]
    have hr : embL t c = ((embL t c).re : ℂ) := by
      conv_lhs => rw [← reSt5_embL t]
      exact embL_reSt5_apply _ c
    rw [hr]
    simp
  have := congrArg reSt5 h
  rwa [reSt5_embL, map_zero] at this

/-- **`Re (L_E U) = L_E (Re U)`.** -/
theorem st5ToMacro_LE (P : ImplodingProfile) {U : R3 → St5} (hU : ContDiff ℝ ∞ U) :
    st5ToMacro (LE P U) = eulerOp (limBg P) 0 (st5ToMacro U) := by
  set g₁ := st5ToMacro U
  set g₂ := st5ToMacro (fun X => -Complex.I • U X)
  have hg₁ : ContDiff ℝ ∞ g₁ := reSt5.contDiff.comp hU
  have hg₂ : ContDiff ℝ ∞ g₂ := reSt5.contDiff.comp (hU.const_smul (-Complex.I))
  have hd : ∀ {g : MacroField}, ContDiff ℝ ∞ g → Differentiable ℝ (macroToSt5 g) := fun hg =>
    (embL.contDiff.comp hg).differentiable (by simp)
  have eU : U = macroToSt5 g₁ + Complex.I • macroToSt5 g₂ := by
    funext X
    exact st5_decomp (U X)
  have eL : LE P U = macroToSt5 (eulerOp (limBg P) 0 g₁) +
      Complex.I • macroToSt5 (eulerOp (limBg P) 0 g₂) := by
    rw [eU, FluidEquations.CompressibleEuler.Implosion.LinearStability.LE,
      opE_add' _ _ (hd hg₁) ((hd hg₂).const_smul _), opE_smul' _ _ (hd hg₂),
      macroToSt5_eulerOp _ _ (ContDiff.differentiable hg₁ (by simp)),
      macroToSt5_eulerOp _ _ (ContDiff.differentiable hg₂ (by simp))]
  funext X
  rw [eL]
  change reSt5 (embL _ + Complex.I • embL _) = _
  rw [map_add, reSt5_embL, reSt5_I_smul_embL, add_zero]

/-! ### Slices of jointly smooth functions -/

section Slice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- If `fun q : ℝ × E => F q.1 q.2` is smooth, then `fun q : ℝ × E => iteratedFDeriv ℝ n (F q.1)
q.2` is smooth. -/
theorem contDiff_iteratedFDeriv_slice {F : ℝ → E → V}
    (hF : ContDiff ℝ ∞ fun q : ℝ × E => F q.1 q.2) (n : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × E => iteratedFDeriv ℝ n (F q.1) q.2 := by
  induction n with
  | zero =>
    have e : (fun q : ℝ × E => iteratedFDeriv ℝ 0 (F q.1) q.2) =
        fun q => (continuousMultilinearCurryFin0 ℝ E V).symm (F q.1 q.2) := by
      funext q
      ext v
      simp
    rw [e]
    exact (continuousMultilinearCurryFin0 ℝ E V).symm.contDiff.comp hF
  | succ n ih =>
    have e : (fun q : ℝ × E => iteratedFDeriv ℝ (n + 1) (F q.1) q.2) =
        fun q => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) V).symm
          (fderiv ℝ (fun X => iteratedFDeriv ℝ n (F q.1) X) q.2) := by
      funext q
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    rw [e]
    have hf : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × E) (X : E) =>
        iteratedFDeriv ℝ n (F q.1) X) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) V).symm.contDiff.comp
      (hf.fderiv (n := ∞) (g := fun q : ℝ × E => q.2) contDiff_snd
        (by exact_mod_cast le_top))

end Slice

/-! ### Families with locally uniform compact support -/

variable {W : ℝ → MacroField}

/-- If `∀ X : Vel 3, R < ‖X‖ → f X = 0` and `R < ‖X‖`, then `iteratedFDeriv ℝ n f X` vanishes. -/
theorem iteratedFDeriv_eq_zero_far {f : Vel 3 → Vel 3 × ℝ × ℝ} {R : ℝ}
    (hf : ∀ X : Vel 3, R < ‖X‖ → f X = 0) (n : ℕ) {X : Vel 3} (hX : R < ‖X‖) :
    iteratedFDeriv ℝ n f X = 0 := by
  have ho : IsOpen {Y : Vel 3 | R < ‖Y‖} := isOpen_lt continuous_const continuous_norm
  have hev : f =ᶠ[𝓝 X] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hX] with Y hY using hf Y hY
  rw [hev.iteratedFDeriv ℝ n |>.eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

/-- Assume `∀ s ∈ Icc (-T) T, ∀ X : Vel 3, R < ‖X‖ → W s X = 0`, `s ∈ Ioo (-T) T`, and `R < ‖X‖`.
Then `iterDtW j W s X` vanishes. -/
theorem iterDtW_eq_zero_far {T R : ℝ} (hsupp : ∀ s ∈ Icc (-T) T, ∀ X : Vel 3, R < ‖X‖ → W s X = 0)
    (j : ℕ) {s : ℝ} (hs : s ∈ Ioo (-T) T) (X : Vel 3) (hX : R < ‖X‖) : iterDtW j W s X = 0 := by
  have hev : (fun τ => W τ X) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ using hsupp τ ⟨hτ.1.le, hτ.2.le⟩ X hX
  simp only [iterDtW]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

/-- **Time derivatives of compactly supported smooth families are regular.** -/
theorem isMacroRegular_iterDtW_of_supp (hW : ContDiff ℝ ∞ fun q : ℝ × Vel 3 => W q.1 q.2)
    (hsupp : ∀ T : ℝ, ∃ R : ℝ, ∀ s ∈ Icc (-T) T, ∀ X : Vel 3, R < ‖X‖ → W s X = 0) (η : ℝ)
    (j : ℕ) (s : ℝ) : IsMacroRegular η (iterDtW j W s) := by
  obtain ⟨R, hR⟩ := hsupp (|s| + 1)
  have hD := contDiff_iteratedDeriv_fst hW j
  have hc : ContDiff ℝ ∞ (iterDtW j W s) :=
    hD.comp (contDiff_const.prodMk contDiff_id)
  refine isMacroRegular_of_compact hc ?_ η
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vel 3) R) fun X hX => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hX
  exact iterDtW_eq_zero_far hR j ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩ X hX

/-- **Compactly supported smooth families are `IsMacroFamilyLoc`.** -/
theorem isMacroFamilyLoc_of_supp (hW : ContDiff ℝ ∞ fun q : ℝ × Vel 3 => W q.1 q.2)
    (hsupp : ∀ T : ℝ, ∃ R : ℝ, ∀ s ∈ Icc (-T) T, ∀ X : Vel 3, R < ‖X‖ → W s X = 0) (η : ℝ) :
    IsMacroFamilyLoc η W := by
  refine ⟨hW, fun T n => ?_⟩
  obtain ⟨R, hR⟩ := hsupp (|T| + 1)
  have hD1 : ContDiff ℝ ∞ fun q : ℝ × Vel 3 => dtW W q.1 q.2 := by
    have := contDiff_iteratedDeriv_fst hW 1
    have e : (fun q : ℝ × Vel 3 => iteratedDeriv 1 (fun τ => W τ q.2) q.1) =
        fun q => dtW W q.1 q.2 := funext fun q => by rw [iteratedDeriv_one]; rfl
    rw [e] at this
    exact this
  set g : ℝ × Vel 3 → ℝ := fun q => bracket q.2 ^ (η + 2 * (n : ℝ)) *
    (‖iteratedFDeriv ℝ n (W q.1) q.2‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W q.1) q.2‖ ^ 2)
  have hg : Continuous g :=
    ((continuous_bracket_rpow _).comp continuous_snd).mul
      (((contDiff_iteratedFDeriv_slice hW n).continuous.norm.pow 2).add
        ((contDiff_iteratedFDeriv_slice hD1 n).continuous.norm.pow 2))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -T) (b := T)).prod
    (isCompact_closedBall (0 : Vel 3) R)).exists_bound_of_continuousOn hg.continuousOn
  have hTT : ∀ s ∈ Icc (-T) T, s ∈ Ioo (-(|T| + 1)) (|T| + 1) := fun s hs =>
    ⟨by linarith [hs.1, le_abs_self T], by linarith [hs.2, le_abs_self T]⟩
  have hbound : ∀ X : Vel 3, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (g (s, X)) ≤
      (Metric.closedBall (0 : Vel 3) R).indicator (fun _ => ENNReal.ofReal C) X := by
    intro X
    refine iSup₂_le fun s hs => ?_
    by_cases hX : X ∈ Metric.closedBall (0 : Vel 3) R
    · rw [indicator_of_mem hX]
      refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      have := hC (s, X) ⟨hs, hX⟩
      rwa [Real.norm_eq_abs] at this
    · rw [indicator_of_notMem hX]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hX
      have h1 : iteratedFDeriv ℝ n (W s) X = 0 :=
        iteratedFDeriv_eq_zero_far (fun Y hY => by
          have := iterDtW_eq_zero_far hR 0 (hTT s hs) Y hY
          simpa [iterDtW] using this) n hX
      have h2 : iteratedFDeriv ℝ n (dtW W s) X = 0 :=
        iteratedFDeriv_eq_zero_far (fun Y hY => by
          have := iterDtW_eq_zero_far hR 1 (hTT s hs) Y hY
          simpa [iterDtW, dtW, iteratedDeriv_one] using this) n hX
      simp [g, h1, h2]
  calc ∫⁻ X, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        (‖iteratedFDeriv ℝ n (W s) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W s) X‖ ^ 2))
      ≤ ∫⁻ X, (Metric.closedBall (0 : Vel 3) R).indicator (fun _ => ENNReal.ofReal C) X :=
        lintegral_mono hbound
    _ < ⊤ := by
        rw [lintegral_indicator_const measurableSet_closedBall]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

end KineticTheory.Landau.Implosion.A2

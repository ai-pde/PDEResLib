import PDEResLib.Toolkit.MeasureTheory.Convolution.KernelYoung

/-!
# Minkowski's integral inequality

For a measurable `F : α × β → ℝ≥0∞` on a product of σ-finite measure spaces and `1 ≤ p < ∞`,

  `(∫ (∫ F(x,y) dν(y))^p dμ(x))^{1/p} ≤ ∫ (∫ F(x,y)^p dμ(x))^{1/p} dν(y)`

(`MinkowskiIntegral.lintegral_rpow_lintegral_le`), i.e. `‖∫ F(·,y) dy‖_{L^p_x} ≤ ∫ ‖F(·,y)‖_{L^p_x}
dy`. For vector-valued `f` this gives (`MinkowskiIntegral.eLpNorm_integral_le`)

  `‖x ↦ ∫ f(x,y) dν(y)‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν(y)`.

With `w(y) = ‖F(·,y)‖_{L^p}` and `R = ∫ w dν < ∞`, Hölder's inequality for the weight `w` gives
`(∫ F(x,y) dν(y))^p = (∫ w (F/w) dν)^p ≤ R^{p-1} ∫ w(y) (F(x,y)/w(y))^p dν(y)`, and integration
in `x` (Tonelli) bounds the right side by `R^{p-1} ∫ w dν = R^p`.
-/

open MeasureTheory ENNReal
open scoped ENNReal

namespace MinkowskiIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-! ### Truncation of a nonnegative function on a σ-finite space -/

section Truncation

variable [SigmaFinite μ]

/-- The truncation `H_N = min(H, N) 𝟙_{S_N}` of `H`, with `S_N` the spanning sets of `μ`. -/
noncomputable def trunc (μ : Measure α) [SigmaFinite μ] (H : α → ℝ≥0∞) (N : ℕ) : α → ℝ≥0∞ :=
  (spanningSets μ N).indicator fun x ↦ min (H x) N

/-- The truncation is at most the function. -/
theorem trunc_le (H : α → ℝ≥0∞) (N : ℕ) (x : α) : trunc μ H N x ≤ H x := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · rw [Set.indicator_of_mem hx]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- The truncation at level `N` is at most `N`. -/
theorem trunc_le_nat (H : α → ℝ≥0∞) (N : ℕ) (x : α) : trunc μ H N x ≤ N := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · rw [Set.indicator_of_mem hx]; exact min_le_right _ _
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- The truncation of a measurable function is measurable. -/
theorem measurable_trunc {H : α → ℝ≥0∞} (hH : Measurable H) (N : ℕ) :
    Measurable (trunc μ H N) :=
  (hH.min measurable_const).indicator (measurableSet_spanningSets μ N)

/-- The truncations increase with the level. -/
theorem trunc_mono (H : α → ℝ≥0∞) {N M : ℕ} (hNM : N ≤ M) (x : α) :
    trunc μ H N x ≤ trunc μ H M x := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · have hxM : x ∈ spanningSets μ M := monotone_spanningSets μ hNM hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxM]
    exact min_le_min le_rfl (by exact_mod_cast hNM)
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- `∫ H_N^p ≤ N^p μ(S_N) < ∞`. -/
theorem lintegral_trunc_rpow_lt_top (H : α → ℝ≥0∞) (N : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, trunc μ H N x ^ p ∂μ < ∞ := by
  have hle : ∀ x, trunc μ H N x ^ p ≤ (spanningSets μ N).indicator (fun _ ↦ (N : ℝ≥0∞) ^ p) x := by
    intro x
    by_cases hx : x ∈ spanningSets μ N
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (trunc_le_nat H N x) hp.le
    · rw [Set.indicator_of_notMem hx]
      have : trunc μ H N x = 0 := by
        unfold trunc; rw [Set.indicator_of_notMem hx]
      rw [this, ENNReal.zero_rpow_of_pos hp]
  calc ∫⁻ x, trunc μ H N x ^ p ∂μ
      ≤ ∫⁻ x, (spanningSets μ N).indicator (fun _ ↦ (N : ℝ≥0∞) ^ p) x ∂μ := lintegral_mono hle
    _ = (N : ℝ≥0∞) ^ p * μ (spanningSets μ N) := by
        rw [lintegral_indicator (measurableSet_spanningSets μ N), setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (by simp))
        (measure_spanningSets_lt_top μ N)

/-- Pointwise, `H^p ≤ ⨆ N, H_N^p` (for `p ≥ 1`). -/
theorem rpow_le_iSup_trunc_rpow (H : α → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) (x : α) :
    H x ^ p ≤ ⨆ N, trunc μ H N x ^ p := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, x ∈ spanningSets μ N₀ :=
    Set.mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial)
  calc H x ^ p = (⨆ N : ℕ, min (H x) N) ^ p := by
        rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    _ = ⨆ N : ℕ, min (H x) N ^ p := (ENNReal.orderIsoRpow p (by linarith)).map_iSup _
    _ ≤ ⨆ N, trunc μ H N x ^ p := iSup_le fun N ↦ le_iSup_of_le (max N N₀) ?_
  rw [trunc, Set.indicator_of_mem (monotone_spanningSets μ (le_max_right N N₀) hN₀)]
  gcongr
  exact le_max_left N N₀

end Truncation

/-! ### Minkowski's integral inequality, `ℝ≥0∞` version -/

section Main

variable [SigmaFinite μ] [SFinite ν]

/-- **Minkowski's integral inequality** (`ℝ≥0∞` version, `1 ≤ p < ∞`): for measurable
`F : α × β → ℝ≥0∞`,
`(∫ (∫ F(x,y) dν)^p dμ)^{1/p} ≤ ∫ (∫ F(x,y)^p dμ)^{1/p} dν`. -/
theorem lintegral_rpow_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp0 : 0 < p := by linarith
  set w : β → ℝ≥0∞ := fun y ↦ (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p)
  have hw : Measurable w := (hF.pow_const p).lintegral_prod_left'.pow_const _
  rcases eq_or_ne (∫⁻ y, w y ∂ν) ∞ with hR | hR
  · exact le_top.trans_eq hR.symm
  have hwp (y) : w y ^ p = ∫⁻ x, F (x, y) ^ p ∂μ := by
    simp only [w, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  -- `F = w (F / w)` almost everywhere
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F (x, y) ≤ w y * (F (x, y) / w y) := by
    refine (Measure.ae_ae_comm (p := fun x y ↦ F (x, y) ≤ w y * (F (x, y) / w y))
      (measurableSet_le hF (by fun_prop))).2 ?_
    filter_upwards [ae_lt_top hw hR] with y hy
    rcases eq_or_ne (w y) 0 with h0 | h0
    · have h : ∫⁻ x, F (x, y) ^ p ∂μ = 0 := by rw [← hwp, h0, ENNReal.zero_rpow_of_pos hp0]
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h] with x hx
      simp [(ENNReal.rpow_eq_zero_iff_of_pos hp0).1 hx]
    · exact .of_forall fun x ↦ (ENNReal.mul_div_cancel h0 hy.ne).ge
  have h2 (y) : ∫⁻ x, (F (x, y) / w y) ^ p ∂μ ≤ 1 := by
    simp only [ENNReal.div_rpow_of_nonneg _ _ hp0.le, hwp]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_inv_le_one _
  rw [one_div, ENNReal.rpow_inv_le_iff hp0]
  calc ∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, (∫⁻ y, w y ∂ν) ^ (p - 1) * ∫⁻ y, w y * (F (x, y) / w y) ^ p ∂ν ∂μ :=
        lintegral_mono_ae (h1.mono fun x hx ↦ (ENNReal.rpow_le_rpow (lintegral_mono_ae hx)
          hp0.le).trans (PDEResLib.lintegral_mul_rpow_le_lintegral_rpow_mul hw.aemeasurable
            (by fun_prop) hp))
    _ = (∫⁻ y, w y ∂ν) ^ (p - 1) * ∫⁻ y, w y * ∫⁻ x, (F (x, y) / w y) ^ p ∂μ ∂ν := by
        rw [lintegral_const_mul _ (Measurable.lintegral_prod_right (by fun_prop)),
          lintegral_lintegral_swap (by fun_prop)]
        exact congrArg _ (lintegral_congr fun y ↦ lintegral_const_mul _ (by fun_prop))
    _ ≤ (∫⁻ y, w y ∂ν) ^ (p - 1) * ∫⁻ y, w y ∂ν := by
        gcongr with y
        exact mul_le_of_le_one_right' (h2 y)
    _ = (∫⁻ y, w y ∂ν) ^ p := by
        nth_rw 2 [← ENNReal.rpow_one (∫⁻ y, w y ∂ν)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

/-- The core estimate: with `T = H_N` a truncation of `H(x) = ∫ F(x,y) dν`,
`∫ T^p ≤ (∫ T^p)^{1/q} · ∫ (∫ F(·,y)^p dμ)^{1/p} dν`. -/
theorem lintegral_trunc_rpow_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q) (N : ℕ) :
    ∫⁻ x, trunc μ (fun x ↦ ∫⁻ y, F (x, y) ∂ν) N x ^ p ∂μ ≤
      (∫⁻ x, trunc μ (fun x ↦ ∫⁻ y, F (x, y) ∂ν) N x ^ p ∂μ) ^ (1 / q) *
        ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hsplit (I : ℝ≥0∞) : I = I ^ (1 / q) * I ^ (1 / p) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.2 hpq.symm.nonneg)
      (one_div_nonneg.2 hpq.nonneg), one_div, one_div, hpq.symm.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  refine (hsplit _).trans_le (mul_le_mul_right (le_trans ?_
    (lintegral_rpow_lintegral_le hF hpq.lt.le)) _)
  have := hpq.nonneg
  gcongr with x
  exact trunc_le _ N x

end Main

/-! ### The case `p = ∞` -/

section Top

variable [SFinite μ] [SFinite ν]

/-- The value `(q : ℝ).toNNReal` of a rational, as an element of `ℝ≥0∞`. -/
noncomputable def ratVal (q : ℚ) : ℝ≥0∞ := ((q : ℝ).toNNReal : ℝ≥0∞)

open Classical in
/-- An upward-closed set of `ℝ≥0∞` has the same infimum as its rational members. -/
theorem sInf_eq_iInf_ratVal {S : Set ℝ≥0∞} (hS : ∀ a ∈ S, ∀ b, a ≤ b → b ∈ S) :
    sInf S = ⨅ q : ℚ, (if ratVal q ∈ S then ratVal q else ⊤) := by
  apply le_antisymm
  · refine le_iInf fun q ↦ ?_
    split_ifs with h
    · exact sInf_le h
    · exact le_top
  · refine le_sInf fun a ha ↦ ?_
    refine le_of_forall_gt_imp_ge_of_dense fun b hab ↦ ?_
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hab
    have hqS : ratVal q ∈ S := hS a ha _ hq1.le
    refine (iInf_le _ q).trans ?_
    rw [ite_eq_left hqS]
    exact hq2.le

omit [SFinite ν] in
open Classical in
/-- `y ↦ ess sup_x F(x, y)` is measurable for measurable `F` (σ-finite `μ`). -/
theorem measurable_essSup_section {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun y ↦ essSup (fun x ↦ F (x, y)) μ := by
  have hrepr : ∀ y, essSup (fun x ↦ F (x, y)) μ =
      ⨅ q : ℚ, (if μ {x | ratVal q < F (x, y)} = 0 then ratVal q else ⊤) := by
    intro y
    rw [essSup_eq_sInf]
    have hup : ∀ a ∈ {a : ℝ≥0∞ | μ {x | a < F (x, y)} = 0}, ∀ b, a ≤ b →
        b ∈ {a : ℝ≥0∞ | μ {x | a < F (x, y)} = 0} := by
      intro a ha b hab
      have hsub : {x | b < F (x, y)} ⊆ {x | a < F (x, y)} := fun x hx ↦ lt_of_le_of_lt hab hx
      exact measure_mono_null hsub ha
    convert sInf_eq_iInf_ratVal hup using 4
  simp_rw [hrepr]
  refine Measurable.iInf fun q ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have hs : MeasurableSet {z : α × β | ratVal q < F z} := measurableSet_lt measurable_const hF
  exact measurable_measure_prodMk_right hs (measurableSet_singleton 0)

/-- **Minkowski's integral inequality for `p = ∞`**: `ess sup_x ∫ F(x,y) dν ≤ ∫ ess sup_x F(x,y)
dν`. -/
theorem essSup_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    essSup (fun x ↦ ∫⁻ y, F (x, y) ∂ν) μ ≤ ∫⁻ y, essSup (fun x ↦ F (x, y)) μ ∂ν := by
  set M : β → ℝ≥0∞ := fun y ↦ essSup (fun x ↦ F (x, y)) μ with hM
  have hMm : Measurable M := measurable_essSup_section hF
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F (x, y) ≤ M y :=
    Filter.Eventually.of_forall fun y ↦ ENNReal.ae_le_essSup _
  have hset : MeasurableSet {z : α × β | F (z.1, z.2) ≤ M z.2} :=
    measurableSet_le hF (hMm.comp measurable_snd)
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F (x, y) ≤ M y :=
    (Measure.ae_ae_comm (p := fun x y ↦ F (x, y) ≤ M y) hset).mpr h1
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h2] with x hx
  exact lintegral_mono_ae hx

end Top

/-! ### The `L^p`-norm formulation -/

section Lp

variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Minkowski's integral inequality** for measurable `F ≥ 0`, all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ F(x,y) dν‖_{L^p(μ)} ≤ ∫ ‖F(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, F (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ F (x, y)) p μ ∂ν := by
  have hH : AEStronglyMeasurable (fun x ↦ ∫⁻ y, F (x, y) ∂ν) μ :=
    hF.lintegral_prod_right'.aestronglyMeasurable
  have hs (y) : AEStronglyMeasurable (fun x ↦ F (x, y)) μ :=
    (hF.comp measurable_prodMk_right).aestronglyMeasurable
  by_cases hp_top : p = ∞
  · subst hp_top
    simpa only [eLpNorm_exponent_top hH, eLpNorm_exponent_top (hs _)] using! essSup_lintegral_le hF
  · have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
    simpa only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hH,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hs _), eNorm_eq_self] using
      lintegral_rpow_lintegral_le hF (by simpa using ENNReal.toReal_mono hp_top hp)

/-- **Minkowski's integral inequality**, all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
  refine (eLpNorm_mono_eNorm hf.integral_prod_right'.aestronglyMeasurable
    fun x ↦ eNorm_integral_le_lintegral_eNorm _).trans ((eLpNorm_lintegral_le hf.eNorm hp).trans_eq
      (lintegral_congr fun y ↦ ?_))
  exact eLpNorm_eNorm _ (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable

/-- **Minkowski's integral inequality** for vector-valued functions, `1 ≤ p < ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_ne_top {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
  have _ := hp_top -- the case of finite exponents
  exact eLpNorm_integral_le hf hp

/-- **Minkowski's integral inequality** for vector-valued functions, `p = ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^∞(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^∞(μ)} dν`. -/
theorem eLpNorm_integral_le_top {f : α × β → E} (hf : StronglyMeasurable f) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) ∞ μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) ∞ μ ∂ν :=
  eLpNorm_integral_le hf le_top

end Lp

/-! ### Consequences: the inner integral is genuine a.e., and the a.e.-measurable version -/

section Consequences

variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E]

/-- If the right side of Minkowski's integral inequality is finite,
`∫ ‖f(·,y)‖_{L^p(μ)} dν(y) < ∞` for some `1 ≤ p ≤ ∞`, then `∫ ‖f(x,y)‖ dν(y) < ∞` for `μ`-a.e.
`x`.  (Apply the inequality to `‖f‖`; for `p < ∞` the `L^p(μ)` norm of `x ↦ ∫ ‖f(x,y)‖ dν` is
finite, for `p = ∞` its essential supremum is.) -/
theorem ae_lintegral_enorm_lt_top {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν < ∞) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖f (x, y)‖ₑ ∂ν < ∞ := by
  refine PDEResLib.ae_lt_top_of_eLpNorm_ne_top (one_pos.trans_le hp).ne'
    ((eLpNorm_lintegral_le hf.eNorm hp).trans_lt (lt_of_eq_of_lt ?_ hfin)).ne
  exact lintegral_congr fun y ↦
    eLpNorm_eNorm _ (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable

/-- If `∫ ‖f(·,y)‖_{L^p(μ)} dν(y) < ∞` for some `1 ≤ p ≤ ∞`, then `y ↦ f(x,y)` is `ν`-integrable
for `μ`-a.e. `x`, so the inner integral `∫ f(x,y) dν(y)` of Minkowski's inequality is a genuine
Bochner integral a.e. -/
theorem ae_integrable_section {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν < ∞) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  filter_upwards [ae_lintegral_enorm_lt_top hf hp hfin] with x hx
  exact ⟨(hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable, hx⟩

omit [SigmaFinite μ] in
/-- Sections of `μ.prod ν`-a.e. equal functions agree `ν`-a.e. in `y`, for `μ`-a.e. `x`. -/
theorem ae_ae_eq_section_left {γ : Type*} {f g : α × β → γ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ x ∂μ, (fun y ↦ f (x, y)) =ᵐ[ν] fun y ↦ g (x, y) :=
  Measure.ae_ae_eq_curry_of_prod h

/-- Sections of `μ.prod ν`-a.e. equal functions agree `μ`-a.e. in `x`, for `ν`-a.e. `y`. -/
theorem ae_ae_eq_section_right {γ : Type*} {f g : α × β → γ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ y ∂ν, (fun x ↦ f (x, y)) =ᵐ[μ] fun x ↦ g (x, y) := by
  have h' : (fun z : β × α ↦ f z.swap) =ᵐ[ν.prod μ] fun z ↦ g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_eq_curry_of_prod h'

/-- The right side of Minkowski's inequality only depends on the `μ.prod ν`-a.e. class of `f`. -/
theorem lintegral_eLpNorm_section_congr_ae {f g : α × β → E} (hfg : f =ᵐ[μ.prod ν] g)
    (p : ℝ≥0∞) :
    ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν = ∫⁻ y, eLpNorm (fun x ↦ g (x, y)) p μ ∂ν := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ae_eq_section_right hfg] with y hy
  exact eLpNorm_congr_ae hy

/-- **Minkowski's integral inequality** for `f` merely a.e.-strongly measurable with respect to
the product measure (e.g. a Lebesgue measurable function on `Ω₁ × Ω₂`), all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_aestronglyMeasurable [NormedSpace ℝ E] {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hL : eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ =
      eLpNorm (fun x ↦ ∫ y, g (x, y) ∂ν) p μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_ae_eq_section_left hfg] with x hx
    exact integral_congr_ae hx
  rw [hL, lintegral_eLpNorm_section_congr_ae hfg p]
  exact eLpNorm_integral_le hg hp

/-- A.e.-strongly measurable version of `ae_integrable_section`: when the right side of
Minkowski's inequality is finite, `y ↦ f(x,y)` is `ν`-integrable for `μ`-a.e. `x`. -/
theorem ae_integrable_section_of_aestronglyMeasurable {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfin : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν < ∞) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  rw [lintegral_eLpNorm_section_congr_ae hfg p] at hfin
  filter_upwards [ae_ae_eq_section_left hfg, ae_integrable_section hg hp hfin] with x hx hint
  exact hint.congr hx.symm

end Consequences

end MinkowskiIntegral

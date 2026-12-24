import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Density of test functions in `W^{k,p}(E)`; compactly supported Sobolev functions

For a finite-dimensional real normed space `E` with an additive Haar measure `μ`, a real Banach
space `F` and `1 ≤ p < ∞`, every `f ∈ W^{k,p}(E; F)` is the limit of test functions
`φ n ∈ 𝓓(E, F)` (Mathlib's `TestFunction` on `⊤ : Opens E`) in the sense that
`D^j φ n → D^j f` in `Lᵖ(E)` for all `j ≤ k`, where `D^j φ n` is the classical and `D^j f` the
weak `j`-th differential (`PDEResLib.weakIteratedFDeriv`). In other words `W^{k,p}_0(E) =
W^{k,p}(E)`.

## Main results

* `PDEResLib.tendsto_eLpNorm_indicator_le_norm`: `‖1_{‖x‖ ≥ m + 1} h‖_p → 0` for `h ∈ Lᵖ`, `p < ∞`.
* `PDEResLib.tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub`: cutting off at infinity, for a smooth
  `g` with `D^i g ∈ Lᵖ` (`i ≤ n`) and a smooth compactly supported `χ = 1` on the unit ball,
  `D^j (χ(·/R) g) → D^j g` in `Lᵖ` as `R → ∞`, by the Leibniz bound
  `norm_iteratedFDeriv_smul_le` and `‖D^i (χ(·/R))‖ ≤ ‖D^i χ‖_∞` for `R ≥ 1`.
* `PDEResLib.MemWkp.exists_testFunction_eLpNorm_sub_le`,
  `PDEResLib.MemWkp.exists_testFunction_tendsto`: density of test functions in `W^{k,p}(E)`, by
  mollification (`PDEResLib.MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub`)
  followed by a cutoff; hence `PDEResLib.MemWkp.memWkpZero_top`: `W^{k,p}(E) = W₀^{k,p}(E)`.
* `PDEResLib.MemWkp.memWkpZero_of_ae_eq_zero`: a function of `W^{k,p}(Ω; F)`, `1 ≤ p < ∞`,
  vanishing a.e. outside a compact subset `K ⊆ Ω` is in `W₀^{k,p}(Ω; F)` (its mollifications are
  test functions converging in `W^{k,p}(Ω)`).
* Extension by zero of compactly supported functions, for every `p` and every open `Ω'`:
  `PDEResLib.HasWeakLineDeriv.indicator_of_ae_eq_zero`,
  `PDEResLib.HasWeakFDeriv.indicator_of_ae_eq_zero` and
  `PDEResLib.MemWkp.memWkp_indicator_of_ae_eq_zero` (`1_Ω f ∈ W^{k,p}(Ω'; F)`).

## Implementation notes

Mollifying first and cutting off afterwards only needs the Leibniz rule for smooth functions
(Mathlib's `norm_iteratedFDeriv_smul_le`), not a Leibniz rule for weak derivatives.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-! ### Cutoff at infinity -/

section Cutoff

variable [OpensMeasurableSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] in
/-- For `h ∈ Lᵖ`, `p < ∞`, the `Lᵖ` norm of `h` outside the ball of radius `m + 1` tends to `0`. -/
theorem tendsto_eLpNorm_indicator_le_norm {G : Type*} [NormedAddCommGroup G] {h : E → G}
    (hh : MemLp h p μ) (hp' : p ≠ ⊤) :
    Tendsto (fun m : ℕ => eLpNorm ({x : E | (m : ℝ) + 1 ≤ ‖x‖}.indicator h) p μ) atTop
      (𝓝 0) := by
  have hS : ∀ m : ℕ, MeasurableSet {x : E | (m : ℝ) + 1 ≤ ‖x‖} := fun m =>
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hm (m : ℕ) := hh.aestronglyMeasurable.indicator (hS m)
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa only [eLpNorm_exponent_zero (hm _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have key : Tendsto (fun m : ℕ => ∫⁻ x, ‖{x : E | (m : ℝ) + 1 ≤ ‖x‖}.indicator h x‖ₑ ^ p.toReal
      ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖h x‖ₑ ^ p.toReal)
      (fun m => ((hm m).enorm.pow_const _))
      (fun m => ae_of_all _ fun x => ?_)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp' hh.eLpNorm_lt_top).ne (ae_of_all _ fun x => ?_)
    · exact ENNReal.rpow_le_rpow (enorm_indicator_le_enorm_self _ _) (by positivity)
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hx : x ∉ {x : E | (m : ℝ) + 1 ≤ ‖x‖} := by
        simp only [mem_setOf_eq, not_le]
        have : (N : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [indicator_of_notMem hx, enorm_zero,
        ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp')]
  rw [lintegral_zero] at key
  have := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp key
  rw [ENNReal.zero_rpow_of_pos (by have := ENNReal.toReal_pos hp0 hp'; positivity)] at this
  refine this.congr fun m => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hm m)]
  rfl

/-- **Cutting off at infinity**: let `χ` be smooth, compactly supported, `= 1` on the closed unit
ball, and `g` smooth with `D^i g ∈ Lᵖ` for `i ≤ n`, `p < ∞`. Then for `j ≤ n`,
`D^j (χ(·/R) g) → D^j g` in `Lᵖ` as `R = m + 1 → ∞`. -/
theorem tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hp' : p ≠ ⊤) {n : ℕ} (hgp : ∀ i ≤ n, MemLp (iteratedFDeriv ℝ i g) p μ)
    {j : ℕ} (hj : j ≤ n) :
    Tendsto (fun m : ℕ => eLpNorm (fun x => iteratedFDeriv ℝ j
      (fun y => χ (((m : ℝ) + 1)⁻¹ • y) • g y) x - iteratedFDeriv ℝ j g x) p μ) atTop (𝓝 0) := by
  -- bounds for the derivatives of `χ`
  have hB : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (hχ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
      |>.bounded_above_of_compact_support (hχc.iteratedFDeriv i)
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  choose B hB0 hB using hB
  set C : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hB0 i)
  set H : E → ℝ := fun x => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i g x‖
  have hH0 : ∀ x, 0 ≤ H x := fun x => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hHle : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ H x := fun i hi x =>
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hHp : MemLp (fun x => (C + 1) * H x) p μ :=
    (memLp_finsetSum _ fun i hi =>
      (hgp i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).norm).const_mul (C + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_indicator_le_norm hHp hp') (fun _ => bot_le) fun m => ?_
  set R : ℝ := (m : ℝ) + 1
  have hR : 1 ≤ R := by simp [R]
  have hR0 : 0 < R := by linarith
  have hχR : ContDiff ℝ ∞ fun y : E => χ (R⁻¹ • y) := hχ.comp (contDiff_const_smul _)
  have hmχ : AEStronglyMeasurable (iteratedFDeriv ℝ j (fun y : E => χ (R⁻¹ • y) • g y)) μ :=
    ((hχR.smul hg).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
      |>.stronglyMeasurable_of_hasCompactSupport
        (((hχc.comp_smul (inv_ne_zero hR0.ne')).smul_right).iteratedFDeriv j)).aestronglyMeasurable
  refine eLpNorm_mono_real (hmχ.sub (hgp j hj).aestronglyMeasurable) fun x => ?_
  by_cases hx : R ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {x : E | (m : ℝ) + 1 ≤ ‖x‖} from hx)]
    refine (norm_sub_le _ _).trans ?_
    have hL := norm_iteratedFDeriv_smul_le hχR hg x (n := j) (WithTop.coe_le_coe.2 le_top)
    have hD : ∀ i, ‖iteratedFDeriv ℝ i (fun y : E => χ (R⁻¹ • y)) x‖ ≤ B i := fun i => by
      rw [iteratedFDeriv_comp_const_smul _ (hχ.of_le (WithTop.coe_le_coe.2 le_top)), norm_smul,
        norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
      calc (R⁻¹) ^ i * ‖iteratedFDeriv ℝ i χ (R⁻¹ • x)‖ ≤ 1 * B i := by
            gcongr
            · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
            · exact hB i _
        _ = B i := one_mul _
    have h1 : ‖iteratedFDeriv ℝ j (fun y => χ (R⁻¹ • y) • g y) x‖ ≤ C * H x := by
      refine hL.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD i) (Nat.cast_nonneg _))
        (hHle _ (by omega) x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
    calc _ ≤ C * H x + H x := add_le_add h1 (hHle j hj x)
      _ = (C + 1) * H x := by ring
  · have heq : (fun y => χ (R⁻¹ • y) • g y) =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds (not_le.1 hx)]
        with y hy
      rw [hχ1 _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, inv_mul_le_one₀ hR0]
        exact hy.le), one_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds, sub_self, norm_zero]
    exact (indicator_nonneg (fun x _ => mul_nonneg (by linarith) (hH0 x)) x)

end Cutoff

/-! ### Density of test functions -/

section Global

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [CompleteSpace F] {k : ℕ} {f : E → F}

/-- **Test functions are dense in `W^{k,p}(E)`**, quantitative form: for `f ∈ W^{k,p}(E)`,
`1 ≤ p < ∞`, and `ε > 0` there is a test function `ψ ∈ 𝓓(E)` with `‖D^j ψ - D^j f‖_p ≤ ε` for all
`j ≤ k` (mollify, then cut off at infinity). -/
theorem MemWkp.exists_testFunction_eLpNorm_sub_le (hf : MemWkp μ ⊤ p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ψ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      eLpNorm (fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p μ ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- mollification
  have hmoll : Tendsto (fun n : ℕ => (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨i, hi⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj =>
    ENNReal.tendsto_nhds_zero.1 (hf.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub hp hp'
      hmoll (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2).exists
  set g := (bumpOfRadius E (1 / ((i : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hg : ContDiff ℝ ∞ g := hf.contDiff_normed_convolution hp _
  have hgp : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j g) p μ := fun j hj =>
    hf.memLp_iteratedFDeriv_normed_convolution hp hp' _ hj
  -- cutoff
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ x : E, ‖x‖ ≤ 1 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by simpa [χ] using hx)
  obtain ⟨m, hm⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj =>
    ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub (μ := μ)
      χ.contDiff χ.hasCompactSupport hχ1 hg hp' hgp
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2).exists
  set R : ℝ := (m : ℝ) + 1
  have hR : R⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  let ψ : 𝓓((⊤ : Opens E), F) := ⟨fun y => χ (R⁻¹ • y) • g y,
    (χ.contDiff.comp (contDiff_const_smul _)).smul hg,
    (χ.hasCompactSupport.comp_smul hR).smul_right, subset_univ _⟩
  refine ⟨ψ, fun j hj => ?_⟩
  have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  let Dψ : E → E [×j]→L[ℝ] F := iteratedFDeriv ℝ j ψ
  let Dg : E → E [×j]→L[ℝ] F := iteratedFDeriv ℝ j g
  let Df : E → E [×j]→L[ℝ] F := weakIteratedFDeriv μ ⊤ j f
  change eLpNorm (Dψ - Df) p μ ≤ ε
  have hψg : eLpNorm (Dψ - Dg) p μ ≤ ε / 2 := hm j hj'
  have hgf : eLpNorm (Dg - Df) p μ ≤ ε / 2 := hi j hj'
  have hadd : eLpNorm (Dψ - Dg + (Dg - Df)) p μ ≤
      eLpNorm (Dψ - Dg) p μ + eLpNorm (Dg - Df) p μ :=
    eLpNorm_add_le (f := Dψ - Dg) (g := Dg - Df) hp
  rw [← sub_add_sub_cancel Dψ Dg Df]
  exact hadd.trans ((add_le_add hψg hgf).trans_eq (ENNReal.add_halves ε))

/-- **Test functions are dense in `W^{k,p}(E)`** (`W^{k,p}_0(E) = W^{k,p}(E)`): for
`f ∈ W^{k,p}(E)` and `1 ≤ p < ∞` there are test functions `φ n ∈ 𝓓(E)` whose derivatives of every
order `j ≤ k` converge in `Lᵖ` to the weak derivatives of `f`. -/
theorem MemWkp.exists_testFunction_tendsto (hf : MemWkp μ ⊤ p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0) := by
  choose φ hφ using fun n : ℕ => hf.exists_testFunction_eLpNorm_sub_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ)))
  refine ⟨φ, fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) fun n => hφ n j hj⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **`W^{k,p}(E) = W₀^{k,p}(E)`** for `1 ≤ p < ∞`: test functions are dense in `W^{k,p}(E)`. -/
theorem MemWkp.memWkpZero_top (hf : MemWkp μ ⊤ p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    MemWkpZero μ ⊤ p k f := by
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto hp hp'
  exact ⟨hf, φ, by simpa only [restrict_top_eq] using hφ⟩

end Global

/-! ### Compact support in `Ω` -/

section CompactSupport

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [CompleteSpace F] {Ω : Opens E} {k : ℕ} {f : E → F}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- If `h = 1_s h'` a.e. on `t ⊇ s`, the `Lᵖ(t)` norm of `h` is the `Lᵖ(s)` norm of `h'`. -/
private theorem eLpNorm_restrict_eq_of_ae_eq_indicator {G : Type*} [NormedAddCommGroup G]
    {h h' : E → G} {s t : Set E} (hs : MeasurableSet s) (hst : s ⊆ t)
    (hh : h =ᵐ[μ.restrict t] s.indicator h') :
    eLpNorm h p (μ.restrict t) = eLpNorm h' p (μ.restrict s) := by
  rw [eLpNorm_congr_ae hh, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    Measure.restrict_restrict hs, inter_eq_left.2 hst]

omit [μ.IsAddHaarMeasure] in
/-- The weak differentials of a Sobolev function vanish a.e. where the function vanishes, off a
closed set `K`. -/
theorem MemWkp.ae_weakIteratedFDeriv_eq_zero (hf : MemWkp μ Ω p k f) {K : Set E}
    (hK : IsClosed K) (hfK : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → f x = 0) {j : ℕ} (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, x ∉ K → weakIteratedFDeriv μ Ω j f x = 0 := by
  set U : Opens E := Ω ⊓ ⟨Kᶜ, hK.isOpen_compl⟩
  have hU : U ≤ Ω := inf_le_left
  have hfU : f =ᵐ[μ.restrict U] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU hfK,
      ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 using h1 h2.2
  have h1 : ∀ᵐ x ∂μ.restrict U, weakIteratedFDeriv μ Ω j f x = 0 :=
    (hf.hasWeakFTaylorSeriesUpTo.mono_set hU).ae_eq_of_ae_eq HasWeakFTaylorSeriesUpTo.zero hfU hj
  rw [ae_restrict_iff' U.isOpen.measurableSet] at h1
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_restrict_of_ae h1] with x hxΩ hx hxK
  exact hx ⟨hxΩ, hxK⟩

/-- **Compactly supported Sobolev functions are in `W₀^{k,p}`**: if `f ∈ W^{k,p}(Ω; F)`,
`1 ≤ p < ∞`, vanishes a.e. on `Ω` outside a compact set `K ⊆ Ω`, then `f ∈ W₀^{k,p}(Ω; F)`. -/
theorem MemWkp.memWkpZero_of_ae_eq_zero (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hf : MemWkp μ Ω p k f)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfK : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → f x = 0) :
    MemWkpZero μ Ω p k f := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set K' := cthickening δ K
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := self_subset_cthickening K
  -- the extension of `f` by zero, and its mollifications
  set g : E → F := (Ω : Set E).indicator f
  have hgloc : LocallyIntegrable g μ :=
    ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hf.memLp).locallyIntegrable hp
  have hgK : g =ᵐ[μ] K.indicator g := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hfK] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK]
      by_cases hxΩ : x ∈ (Ω : Set E)
      · simp [g, hxΩ, hx hxΩ hxK]
      · simp [g, hxΩ]
  have hmoll : Tendsto (fun n : ℕ => (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hmoll.eventually
    (gt_mem_nhds hδ)).and (hmoll.eventually
      (hK'.eventually_subset_shrinkOpens (hδΩ))))
  set ρ : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    hmoll.comp (tendsto_add_atTop_nat N)
  have hρN : ∀ n, (ρ n).rOut < δ ∧ K' ⊆ shrinkOpens Ω (ρ n).rOut := fun n =>
    hN (n + N) (Nat.le_add_left N n)
  set φ : ℕ → E → F := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hφs : ∀ n, ContDiff ℝ ∞ (φ n) := fun n => by
    have h := contDiffOn_normed_convolution (μ := μ) (Ω := ⊤) (ρ n)
      (hgloc.locallyIntegrableOn _)
    rw [shrinkOpens_top, Opens.coe_top] at h
    exact contDiffOn_univ.1 h
  have hφsupp : ∀ n, tsupport (φ n) ⊆ K' := fun n => by
    have h1 : support (φ n) ⊆ thickening (ρ n).rOut K := fun x hx => by
      rw [show φ n = (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator g from
        convolution_congr _ (ae_eq_refl _) hgK] at hx
      obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
      rw [(ρ n).support_normed_eq, mem_ball, dist_zero_right] at ht
      refine mem_thickening_iff.2 ⟨y, ?_, ?_⟩
      · by_contra hyK
        exact hy (indicator_of_notMem hyK _)
      · rwa [dist_eq_norm, add_sub_cancel_right]
    exact (closure_mono h1).trans ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_mono (hρN n).1.le K))
  -- the test functions
  set T : ℕ → 𝓓(Ω, F) := fun n => ⟨φ n, hφs n,
    IsCompact.of_isClosed_subset hK' (isClosed_tsupport _) (hφsupp n),
    (hφsupp n).trans hδΩ⟩
  refine ⟨hf, T, fun j hj => ?_⟩
  -- on `K'`, the derivatives of `T n` are those of the mollification of `f`
  have hder : ∀ n, ∀ x ∈ K', iteratedFDeriv ℝ j (φ n) x =
      iteratedFDeriv ℝ j ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x := by
    intro n x hx
    have hxU := (hρN n).2 hx
    refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j).eq_of_nhds
    filter_upwards [(shrinkOpens Ω (ρ n).rOut).isOpen.mem_nhds hxU] with y hy
    refine convolution_eq_of_eqOn _ (support_normed_subset_closedBall (ρ n)) fun z hz => ?_
    exact indicator_of_mem ((mem_shrinkOpens.1 hy) hz) f
  have hvan := hf.ae_weakIteratedFDeriv_eq_zero hK.isClosed hfK hj
  have hbound : ∀ n, eLpNorm (fun x => iteratedFDeriv ℝ j (T n) x - weakIteratedFDeriv μ Ω j f x)
      p (μ.restrict Ω) = eLpNorm (fun x => iteratedFDeriv ℝ j
        ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x -
          weakIteratedFDeriv μ Ω j f x) p (μ.restrict K') := by
    intro n
    have hcongr : (fun x => iteratedFDeriv ℝ j (T n) x - weakIteratedFDeriv μ Ω j f x)
        =ᵐ[μ.restrict Ω] K'.indicator (fun x => iteratedFDeriv ℝ j
          ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x -
            weakIteratedFDeriv μ Ω j f x) := by
      filter_upwards [hvan] with x hx
      by_cases hxK' : x ∈ K'
      · rw [indicator_of_mem hxK']
        exact congrArg (· - _) (hder n x hxK')
      · rw [indicator_of_notMem hxK', hx fun h => hxK' (hKK' h)]
        have : x ∉ tsupport (φ n) := fun h => hxK' (hφsupp n h)
        rw [show iteratedFDeriv ℝ j (T n) x = 0 from
          notMem_support.1 fun h => this (support_iteratedFDeriv_subset j h), sub_zero]
    exact eLpNorm_restrict_eq_of_ae_eq_indicator hK'.isClosed.measurableSet hδΩ hcongr
  simp only [hbound]
  exact hf.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp hp' hK'
    (hδΩ) hρ hj

/-! #### Extension by zero -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A function locally integrable on `Ω` and vanishing a.e. on `Ω` off a compact `K ⊆ Ω` is, after
extension by zero, a.e. equal to its restriction to `K`, which is integrable. -/
private theorem indicator_ae_eq_and_integrable [OpensMeasurableSpace E] {G : Type*}
    [NormedAddCommGroup G] {h : E → G}
    (hh : LocallyIntegrableOn h Ω μ) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hhK : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → h x = 0) :
    (Ω : Set E).indicator h =ᵐ[μ] K.indicator h ∧ Integrable (K.indicator h) μ := by
  refine ⟨?_, (hh.integrableOn_compact_subset hKΩ hK).integrable_indicator hK.measurableSet⟩
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hhK] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, indicator_of_mem (hKΩ hxK)]
  · rw [indicator_of_notMem hxK]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, hx hxΩ hxK]
    · rw [indicator_of_notMem hxΩ]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Extension by zero of a weak derivative**: if `g'` is a weak derivative of `g` along `v` on
`Ω` and both vanish a.e. on `Ω` off a compact set `K ⊆ Ω`, then the extension by zero of `g'` is
a weak derivative of the extension by zero of `g` on every open set `Ω'` (for instance `E`). -/
theorem HasWeakLineDeriv.indicator_of_ae_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [OpensMeasurableSpace E] {g g' : E → G} {v : E}
    (h : HasWeakLineDeriv μ Ω g v g') {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hg : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → g x = 0) (hg' : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → g' x = 0)
    (Ω' : Opens E) :
    HasWeakLineDeriv μ Ω' ((Ω : Set E).indicator g) v ((Ω : Set E).indicator g') := by
  obtain ⟨hgK, hgi⟩ := indicator_ae_eq_and_integrable h.1 hK hKΩ hg
  obtain ⟨hg'K, hg'i⟩ := indicator_ae_eq_and_integrable h.2.1 hK hKΩ hg'
  refine ⟨(hgi.locallyIntegrable.locallyIntegrableOn _).congr (ae_restrict_of_ae hgK.symm),
    (hg'i.locallyIntegrable.locallyIntegrableOn _).congr (ae_restrict_of_ae hg'K.symm),
    fun φ => ?_⟩
  -- a cutoff `χ = 1` near `K`, supported in `Ω`
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, -⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc
    hK.cthickening Ω.isOpen hδΩ
  set ψ : 𝓓(Ω, ℝ) := ⟨fun x => χ x * φ x, hχ.mul φ.contDiff, hχc.mul_right,
    (tsupport_mul_subset_left).trans hχΩ⟩
  have hψK : ∀ x ∈ K, (ψ : E → ℝ) =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)] with y hy
    change χ y * φ y = φ y
    rw [hχ1 (thickening_subset_cthickening δ K hy), Pi.one_apply, one_mul]
  have hψΩ : ∀ x ∉ (Ω : Set E), x ∉ tsupport ψ := fun x hx h => hx (ψ.tsupport_subset h)
  have h1 : ∫ x, fderiv ℝ φ x v • (Ω : Set E).indicator g x ∂μ =
      ∫ x, fderiv ℝ ψ x v • g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hg] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem (hKΩ hxK), (hψK x hxK).fderiv_eq]
    · by_cases hxΩ : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hxΩ, hx hxΩ hxK, smul_zero, smul_zero]
      · rw [indicator_of_notMem hxΩ, fderiv_of_notMem_tsupport ℝ (hψΩ x hxΩ), smul_zero,
          zero_apply, zero_smul]
  have h2 : ∫ x, ψ x • g' x ∂μ = ∫ x, φ x • (Ω : Set E).indicator g' x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hg'] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem (hKΩ hxK), (hψK x hxK).eq_of_nhds]
    · by_cases hxΩ : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hxΩ, hx hxΩ hxK, smul_zero, smul_zero]
      · rw [indicator_of_notMem hxΩ, image_eq_zero_of_notMem_tsupport (hψΩ x hxΩ), smul_zero,
          zero_smul]
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral,
    h1, h.integral_fderiv_smul_eq ψ, h2]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Extension by zero of a weak differential**: if `Dg` is a weak differential of `g` on `Ω` and
both vanish a.e. on `Ω` off a compact set `K ⊆ Ω`, then the extensions by zero are a function and
its weak differential on every open set `Ω'` (for instance `E`). -/
theorem HasWeakFDeriv.indicator_of_ae_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [OpensMeasurableSpace E] {g : E → G}
    {Dg : E → E →L[ℝ] G} (h : HasWeakFDeriv μ Ω g Dg) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hg : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → g x = 0)
    (hDg : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → Dg x = 0) (Ω' : Opens E) :
    HasWeakFDeriv μ Ω' ((Ω : Set E).indicator g) ((Ω : Set E).indicator Dg) := by
  obtain ⟨hDgK, hDgi⟩ := indicator_ae_eq_and_integrable h.1 hK hKΩ hDg
  refine ⟨(hDgi.locallyIntegrable.locallyIntegrableOn _).congr (ae_restrict_of_ae hDgK.symm),
    fun v => ?_⟩
  have := (h.2 v).indicator_of_ae_eq_zero hK hKΩ hg
    (hDg.mono fun x hx hxK => by rw [hx hxK, zero_apply]) Ω'
  convert this using 1
  ext x
  by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

omit [μ.IsAddHaarMeasure] in
/-- **Extension by zero of compactly supported Sobolev functions**: if `f ∈ W^{k,p}(Ω; F)`
vanishes a.e. on `Ω` outside a compact set `K ⊆ Ω`, then its extension by zero is in
`W^{k,p}(Ω'; F)` for every open `Ω'` (for `Ω' = ⊤`: in `W^{k,p}(E; F)`). No restriction on
`p`. -/
theorem MemWkp.memWkp_indicator_of_ae_eq_zero (hf : MemWkp μ Ω p k f) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfK : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → f x = 0)
    (Ω' : Opens E) : MemWkp μ Ω' p k ((Ω : Set E).indicator f) := by
  have hmem : ∀ j ≤ k, MemLp ((Ω : Set E).indicator (weakIteratedFDeriv μ Ω j f)) p
      (μ.restrict Ω') := fun j hj => by
    refine (memLp_indicator_iff_restrict (μ := μ.restrict Ω') (f := weakIteratedFDeriv μ Ω j f)
      Ω.isOpen.measurableSet.nullMeasurableSet).2 ?_
    rw [Measure.restrict_comm Ω.isOpen.measurableSet]
    exact (hf.memLp_weakIteratedFDeriv hj).restrict _
  refine ⟨fun j => (Ω : Set E).indicator (weakIteratedFDeriv μ Ω j f), fun x => ?_, hmem,
    fun j hj => ?_⟩
  · simp only
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, weakIteratedFDeriv_zero]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  · have h := (hf.hasWeakFDeriv_weakIteratedFDeriv hj).indicator_of_ae_eq_zero hK hKΩ
      (hf.ae_weakIteratedFDeriv_eq_zero hK.isClosed hfK hj.le)
      ((hf.ae_weakIteratedFDeriv_eq_zero hK.isClosed hfK (Nat.succ_le_of_lt hj)).mono
        fun x hx hxK => by rw [hx hxK, LinearIsometryEquiv.map_zero]) Ω'
    convert h using 1
    ext x
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

end CompactSupport

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.KernelBounds
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates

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
  vanishing a.e. outside a compact subset `K ⊆ Ω` is in `W₀^{k,p}(Ω; F)` (its extension by zero is
  in `W^{k,p}(E; F)`, so the next result applies).
* `PDEResLib.MemWkp.exists_testFunction_tendsto_of_ae_eq_zero`: a function of `W^{k,p}(E; F)`
  vanishing a.e. outside a compact `K ⊆ Ω` is the limit in `W^{k,p}(E; F)` of test functions on
  `Ω` (its mollifications), and the limit is uniform if the function is uniformly continuous.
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
    Tendsto (fun m : ℕ ↦ eLpNorm ({x : E | (m : ℝ) + 1 ≤ ‖x‖}.indicator h) p μ) atTop
      (𝓝 0) := by
  refine tendsto_eLpNorm_indicator_zero hh hp'
    (fun m ↦ (isClosed_le continuous_const continuous_norm).measurableSet) (ae_of_all _ fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with m hm
  have : (N : ℝ) ≤ m := by exact_mod_cast hm
  exact not_le.2 (by linarith)

/-- **Cutting off at infinity**: let `χ` be smooth, compactly supported, `= 1` on the closed unit
ball, and `g` smooth with `D^i g ∈ Lᵖ` for `i ≤ n`, `p < ∞`. Then for `j ≤ n`,
`D^j (χ(·/R) g) → D^j g` in `Lᵖ` as `R = m + 1 → ∞`. -/
theorem tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hp' : p ≠ ⊤) {n : ℕ} (hgp : ∀ i ≤ n, MemLp (iteratedFDeriv ℝ i g) p μ)
    {j : ℕ} (hj : j ≤ n) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • g y) x - iteratedFDeriv ℝ j g x) p μ) atTop (𝓝 0) := by
  have hB : ∀ i : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B := fun i ↦
    (hχ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv i)
  choose B hB using hB
  have hHp : MemLp (fun x ↦ (∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * B i * ‖iteratedFDeriv ℝ (j - i) g x‖) + ‖iteratedFDeriv ℝ j g x‖) p μ :=
    (memLp_finsetSum _ fun i _ ↦ (hgp _ ((j.sub_le i).trans hj)).norm.const_mul _).add
      (hgp j hj).norm
  have hR (m : ℕ) : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hχR (m : ℕ) : ContDiff ℝ ∞ fun y : E ↦ χ (((m : ℝ) + 1)⁻¹ • y) :=
    hχ.comp (contDiff_const_smul _)
  refine tendsto_eLpNorm_zero_of_dominated hp' (fun m ↦ ?_) hHp (fun m ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ?_)
  · exact (((hχR m).smul hg).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
      |>.stronglyMeasurable_of_hasCompactSupport (((hχc.comp_smul
        (inv_ne_zero (hR m).ne')).smul_right).iteratedFDeriv j)).aestronglyMeasurable.sub
          (hgp j hj).aestronglyMeasurable
  · refine (norm_sub_le _ _).trans (add_le_add_left ((norm_iteratedFDeriv_smul_le (hχR m) hg x
      (WithTop.coe_le_coe.2 le_top)).trans (Finset.sum_le_sum fun i _ ↦ ?_)) _)
    gcongr
    rw [iteratedFDeriv_comp_const_smul _ (hχ.of_le (WithTop.coe_le_coe.2 le_top)), norm_smul,
      norm_pow, norm_inv, Real.norm_of_nonneg (hR m).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by simp)))).trans (hB i _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with m hm
    have heq : (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • g y) =ᶠ[𝓝 x] g := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hm)] with y hy
      rw [hχ1 _ (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR m).le, inv_mul_le_one₀ (hR m)]
        exact hy.le.trans (by simp)), one_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds, sub_self]

/-- The cut-off at infinity `y ↦ χ (y / (m + 1)) • v y` of a smooth `v`, as a test function on
`E`. -/
def cutoffAtInfinity {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {v : E → F}
    (hv : ContDiff ℝ ∞ v) (m : ℕ) : 𝓓((⊤ : Opens E), F) :=
  ⟨fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • v y, (hχ.comp (contDiff_const_smul _)).smul hv,
    (hχc.comp_smul (inv_ne_zero (by positivity))).smul_right, subset_univ _⟩

variable (E) in
omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- There is a smooth compactly supported `χ` with `χ = 1` on the closed unit ball. -/
theorem exists_contDiff_eq_one_of_norm_le_one [FiniteDimensional ℝ E] :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x, ‖x‖ ≤ 1 → χ x = 1 :=
  ⟨(⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)), ContDiffBump.contDiff _,
    ContDiffBump.hasCompactSupport _, fun x hx ↦
      ContDiffBump.one_of_mem_closedBall _ (by simpa using hx)⟩

end Cutoff

/-! ### Density of test functions -/

section Global

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [CompleteSpace F] {k : ℕ} {f : E → F}

/-- **Test functions are dense in `W^{k,p}(E)`**, quantitative form: for `f ∈ W^{k,p}(E)`,
`1 ≤ p < ∞`, and `ε ≠ 0` there is a test function `ψ ∈ 𝓓(E)` with `‖D^j ψ - D^j f‖_p ≤ ε` for all
`j ≤ k` (mollify, then cut off at infinity). -/
theorem MemWkp.exists_testFunction_eLpNorm_sub_le (hf : MemWkp μ ⊤ p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      eLpNorm (fun x ↦ iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p μ ≤ ε := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_contDiff_eq_one_of_norm_le_one E
  have hv := fun i : ℕ ↦ hf.contDiff_normed_convolution hp (bumpOfRadius E (1 / ((i : ℝ) + 1)))
  obtain ⟨i, m, h⟩ := exists_add_le_of_tendsto_zero (finite_Iic k)
    (c := fun j i m ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (cutoffAtInfinity hχ hχc (hv i) m) x -
      iteratedFDeriv ℝ j ((bumpOfRadius E (1 / ((i : ℝ) + 1))).normed μ ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x) p μ)
    (fun j hj ↦ hf.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub hp hp'
      (tendsto_bumpOfRadius_one_div_rOut E) hj)
    (fun i j hj ↦ tendsto_eLpNorm_iteratedFDeriv_cutoff_smul_sub hχ hχc hχ1 (hv i) hp'
      (fun _ ↦ hf.memLp_iteratedFDeriv_normed_convolution hp _) hj) hε
  exact ⟨cutoffAtInfinity hχ hχc (hv i) m, fun j hj ↦
    (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ _ _).trans
      ((add_comm _ _).trans_le (h j hj))⟩

/-- **Test functions are dense in `W^{k,p}(E)`** (`W^{k,p}_0(E) = W^{k,p}(E)`): for
`f ∈ W^{k,p}(E)` and `1 ≤ p < ∞` there are test functions `φ n ∈ 𝓓(E)` whose derivatives of every
order `j ≤ k` converge in `Lᵖ` to the weak derivatives of `f`. -/
theorem MemWkp.exists_testFunction_tendsto (hf : MemWkp μ ⊤ p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0) :=
  exists_seq_tendsto_zero_of_forall_exists_le (s := Iic k) fun _ hε ↦
    hf.exists_testFunction_eLpNorm_sub_le hp hp' hε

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

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `∫ a • 1_Ω g = ∫ b • g` if `g` vanishes a.e. on `Ω` off `K ⊆ Ω`, `a = b` on `K` and `b = 0` off
`Ω`. -/
private theorem integral_smul_indicator_eq [OpensMeasurableSpace E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {K : Set E} (hKΩ : K ⊆ Ω)
    (hg : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → g x = 0) {a b : E → ℝ} (hab : ∀ x ∈ K, a x = b x)
    (hb : ∀ x ∉ (Ω : Set E), b x = 0) :
    ∫ x, a x • (Ω : Set E).indicator g x ∂μ = ∫ x, b x • g x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hg] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem (hKΩ hxK), hab x hxK]
  · by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, hx hxΩ hxK, smul_zero, smul_zero]
    · rw [indicator_of_notMem hxΩ, hb x hxΩ, smul_zero, zero_smul]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Extension by zero of a weak derivative**: if `g'` is a weak derivative of `g` along `v` on
`Ω` and both vanish a.e. on `Ω` off a compact set `K ⊆ Ω`, then the extension by zero of `g'` is
a weak derivative of the extension by zero of `g` on every open set `Ω'` (for instance `E`). -/
theorem HasWeakLineDeriv.indicator_of_ae_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [OpensMeasurableSpace E] {g g' : E → G} {v : E}
    (h : HasWeakLineDeriv μ Ω g v g') {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hg : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → g x = 0) (hg' : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → g' x = 0)
    (Ω' : Opens E) :
    HasWeakLineDeriv μ Ω' ((Ω : Set E).indicator g) v ((Ω : Set E).indicator g') := by
  obtain ⟨hgK, hgi⟩ := indicator_ae_eq_and_integrable h.1 hK hKΩ hg
  obtain ⟨hg'K, hg'i⟩ := indicator_ae_eq_and_integrable h.2.1 hK hKΩ hg'
  refine ⟨(hgi.locallyIntegrable.locallyIntegrableOn _).congr (ae_restrict_of_ae hgK.symm),
    (hg'i.locallyIntegrable.locallyIntegrableOn _).congr (ae_restrict_of_ae hg'K.symm),
    fun φ ↦ ?_⟩
  -- a cutoff `χ = 1` near `K`, supported in `Ω`
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, -⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc
    hK.cthickening Ω.isOpen hδΩ
  set ψ : 𝓓(Ω, ℝ) := ⟨fun x ↦ χ x * φ x, hχ.mul φ.contDiff, hχc.mul_right,
    (tsupport_mul_subset_left).trans hχΩ⟩
  have hψK : ∀ x ∈ K, (ψ : E → ℝ) =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)] with y hy
    change χ y * φ y = φ y
    rw [hχ1 (thickening_subset_cthickening δ K hy), Pi.one_apply, one_mul]
  have hψΩ : ∀ x ∉ (Ω : Set E), x ∉ tsupport ψ := fun x hx h ↦ hx (ψ.tsupport_subset h)
  have h1 := integral_smul_indicator_eq hKΩ hg (a := fun x ↦ fderiv ℝ φ x v)
    (b := fun x ↦ fderiv ℝ ψ x v) (fun x hx ↦ by rw [(hψK x hx).fderiv_eq]) fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ (hψΩ x hx), zero_apply]
  have h2 := integral_smul_indicator_eq hKΩ hg' (a := φ) (b := ψ)
    (fun x hx ↦ (hψK x hx).eq_of_nhds.symm) fun x hx ↦ image_eq_zero_of_notMem_tsupport (hψΩ x hx)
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
    fun v ↦ ?_⟩
  have := (h.2 v).indicator_of_ae_eq_zero hK hKΩ hg
    (hDg.mono fun x hx hxK ↦ by rw [hx hxK, zero_apply]) Ω'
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
      (μ.restrict Ω') := fun j hj ↦ by
    refine (memLp_indicator_iff_restrict (μ := μ.restrict Ω') (f := weakIteratedFDeriv μ Ω j f)
      Ω.isOpen.measurableSet.nullMeasurableSet).2 ?_
    rw [Measure.restrict_comm Ω.isOpen.measurableSet]
    exact (hf.memLp_weakIteratedFDeriv hj).restrict _
  refine ⟨fun j ↦ (Ω : Set E).indicator (weakIteratedFDeriv μ Ω j f), fun x ↦ ?_, hmem,
    fun j hj ↦ ?_⟩
  · simp only
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, weakIteratedFDeriv_zero]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  · have h := (hf.hasWeakFDeriv_weakIteratedFDeriv hj).indicator_of_ae_eq_zero hK hKΩ
      (hf.ae_weakIteratedFDeriv_eq_zero hK.isClosed hfK hj.le)
      ((hf.ae_weakIteratedFDeriv_eq_zero hK.isClosed hfK (Nat.succ_le_of_lt hj)).mono
        fun x hx hxK ↦ by rw [hx hxK, LinearIsometryEquiv.map_zero]) Ω'
    convert h using 1
    ext x
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

/-! #### Approximation by test functions supported in `Ω` -/

/-- **Mollification of compactly supported Sobolev functions**: let `f ∈ W^{k,p}(E; F)`,
`1 ≤ p < ∞`, vanish a.e. outside a compact set `K ⊆ Ω`. There are test functions
`φ n ∈ 𝓓(Ω, F)` with `D^j φ n → D^j f` in `Lᵖ(E)` for `j ≤ k`, and if `f` is uniformly continuous
then also `φ n → f` uniformly on `E`. -/
theorem MemWkp.exists_testFunction_tendsto_of_ae_eq_zero (hf : MemWkp μ ⊤ p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    ∃ φ : ℕ → 𝓓(Ω, F), (∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (fun x ↦
      iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0)) ∧
      (UniformContinuous f → TendstoUniformly (fun n ↦ ⇑(φ n)) f atTop) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  have hmoll := tendsto_bumpOfRadius_one_div_rOut E
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually (gt_mem_nhds hδ))
  let ρ (n : ℕ) : ContDiffBump (0 : E) := bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := hmoll.comp (tendsto_add_atTop_nat N)
  have hfK' : f =ᵐ[μ] K.indicator f := hfK.mono fun x hx ↦ by
    by_cases hxK : x ∈ K <;> simp [hxK, hx]
  have hsupp (n : ℕ) : tsupport ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ⊆
      cthickening δ K := by
    rw [convolution_congr _ ae_eq_rfl hfK']
    exact closure_minimal ((support_normed_convolution_subset (ρ n) _).trans <|
      (cthickening_mono (hN _ (Nat.le_add_left N n)).le _).trans
        (cthickening_subset_of_subset _ support_indicator_subset)) isClosed_cthickening
  exact ⟨fun n ↦ ⟨_, hf.contDiff_normed_convolution hp (ρ n),
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) (hsupp n), (hsupp n).trans hsub⟩,
    fun j hj ↦ hf.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub hp hp' hρ hj,
    fun h ↦ tendstoUniformly_normed_convolution h hρ⟩

/-- **Compactly supported Sobolev functions are in `W₀^{k,p}`**: if `f ∈ W^{k,p}(Ω; F)`,
`1 ≤ p < ∞`, vanishes a.e. on `Ω` outside a compact set `K ⊆ Ω`, then `f ∈ W₀^{k,p}(Ω; F)`. -/
theorem MemWkp.memWkpZero_of_ae_eq_zero (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hf : MemWkp μ Ω p k f)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfK : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → f x = 0) :
    MemWkpZero μ Ω p k f := by
  have hg := hf.memWkp_indicator_of_ae_eq_zero hK hKΩ hfK ⊤
  obtain ⟨φ, hφ, -⟩ := hg.exists_testFunction_tendsto_of_ae_eq_zero hp hp' hK hKΩ <| by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hfK] with x hx hxK
    exact indicator_apply_eq_zero.2 fun hxΩ ↦ hx hxΩ hxK
  refine ⟨hf, φ, fun j hj ↦ (tendsto_eLpNorm_mono_measure Measure.restrict_le_self
    (hφ j hj)).congr fun n ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [hg.weakIteratedFDeriv_mono_set_ae_eq le_top hj, weakIteratedFDeriv_congr_ae
    (j := j) (indicator_ae_eq_restrict (f := f) (μ := μ)
      Ω.isOpen.measurableSet.nullMeasurableSet)] with x h1 h2
  rw [← h1, h2]

end CompactSupport

end PDEResLib

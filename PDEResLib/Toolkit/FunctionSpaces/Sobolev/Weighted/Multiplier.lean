import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-!
# Smooth multipliers on weighted Sobolev spaces

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`w` a continuous weight on `Ω` and `F` a real Banach space. For `ψ ∈ C^k(Ω)` with
`‖D^i ψ‖ ≤ M` on `Ω` (`i ≤ k`), multiplication by `ψ` maps `W^{k,p}(Ω, w; F)` to itself, by the
Leibniz rule for weak derivatives (`Sobolev/Calculus/Leibniz/Leibniz.lean`); the weight plays no
role, since the Leibniz formula is pointwise.

## Main results

* `PDEResLib.MemWeightedWkp.contDiffOn_smul`: `ψ • f ∈ W^{k,p}(Ω, w; F)`.
* `PDEResLib.MemWeightedWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le`: the Leibniz
  estimate `‖D^j (ψ • f)‖_{Lᵖ(w μ)} ≤ M Σ_{s ⊆ Fin j} ‖D^{|sᶜ|} f‖_{Lᵖ(w μ)}`, `1 ≤ p`.
* `PDEResLib.MemWeightedWkp.contDiff_smul_of_hasCompactSupport` (compactly supported smooth
  multipliers on `E`) and
  `PDEResLib.MemWeightedWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub`: **cutting off at
  infinity** in `W^{k,p}(Ω, w)`, `D^j (χ(·/R) f) → D^j f` in `Lᵖ(w μ)`, for every continuous
  weight and every open `Ω`.
* `PDEResLib.WeightedWkpSpace.smulCLM`: `u ↦ ψ • u` as a continuous linear map on
  `W^{k,p}(Ω, w; F)` (inner-product space `E`; `𝕜`-linear, `𝕜 = ℝ` or `ℂ`), with
  `WeightedWkpSpace.coeFn_smulCLM` and the bound
  `WeightedWkpSpace.norm_smulCLM_apply_le`:
  `‖ψ • u‖ ≤ (Σ_{j ≤ k} 2^j √(n^j)) max(M, 0) ‖u‖`, `n = dim E`.
-/

open MeasureTheory TopologicalSpace Filter Module Finset
open scoped ENNReal

noncomputable section

namespace PDEResLib

attribute [local irreducible] leibniz

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {w : ContinuousWeight Ω} {p : ℝ≥0∞} {k j : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
  {ψ : E → ℝ} {M : ℝ}

omit [CompleteSpace F] in
/-- The Leibniz family of `ψ • f` is a.e. strongly measurable for the weighted measure. -/
private theorem aestronglyMeasurable_leibniz_weighted (hψ : ContDiffOn ℝ k ψ Ω)
    {Q : (i : ℕ) → E → E [×i]→L[ℝ] F} (hj : j ≤ k)
    (hQ : ∀ i ≤ j, AEStronglyMeasurable (Q i) (w.measure μ)) :
    AEStronglyMeasurable (fun x ↦ leibniz j (fun i ↦ iteratedFDeriv ℝ i ψ x)
      (fun i ↦ Q i x)) (w.measure μ) := by
  simp only [leibniz_eq_sum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ ↦ ?_
  have hc : ContinuousOn (iteratedFDeriv ℝ #s ψ) Ω :=
    (contDiffOn_iteratedFDeriv_of_isOpen hψ Ω.isOpen (m := 0)
      (by have := card_finset_fin_le s; omega)).continuousOn
  exact (leibnizTermCLM E F s).aestronglyMeasurable_comp₂
    ((hc.aestronglyMeasurable Ω.isOpen.measurableSet).mono_ac
      (w.measure_absolutelyContinuous μ)) (hQ _ (card_finset_fin_le sᶜ))

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The pointwise Leibniz bound holds `w μ`-a.e. -/
private theorem ae_norm_leibniz_le (hM : ∀ i ≤ j, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M)
    (Q : (i : ℕ) → E → E [×i]→L[ℝ] F) :
    ∀ᵐ x ∂w.measure μ, ‖leibniz j (fun i ↦ iteratedFDeriv ℝ i ψ x) (fun i ↦ Q i x)‖ ≤
      ‖M * ∑ s : Finset (Fin j), ‖Q #sᶜ x‖‖ := by
  refine (w.ae_measure_iff μ).2 ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) x hx)
  rw [Real.norm_of_nonneg (mul_nonneg hM0 (sum_nonneg fun _ _ ↦ norm_nonneg _))]
  exact norm_leibniz_le_of_le j _ fun i hi ↦ hM i hi x hx

/-- **Smooth multipliers on `W^{k,p}(Ω, w)`**: if `ψ ∈ C^k(Ω)` has `‖D^i ψ‖ ≤ M` on `Ω` for
`i ≤ k`, then `ψ • f ∈ W^{k,p}(Ω, w; F)` for `f ∈ W^{k,p}(Ω, w; F)`. -/
theorem MemWeightedWkp.contDiffOn_smul (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (hf : MemWeightedWkp μ w p k f) :
    MemWeightedWkp μ w p k (fun x ↦ ψ x • f x) := by
  obtain ⟨D, hD, hp⟩ := hf
  refine ⟨_, hD.contDiffOn_smul hψ, fun j hj ↦ ?_⟩
  exact MemLp.mono ((memLp_finsetSum Finset.univ fun s _ ↦
      (hp _ ((card_finset_fin_le sᶜ).trans hj)).norm).const_mul M)
    (aestronglyMeasurable_leibniz_weighted hψ hj fun i hi ↦
      (hp i (hi.trans hj)).aestronglyMeasurable)
    (ae_norm_leibniz_le (fun i hi ↦ hM i (hi.trans hj)) D)

/-- **The weighted Leibniz estimate**: for `f ∈ W^{k,p}(Ω, w; F)`, `1 ≤ p`, `ψ ∈ C^k(Ω)` with
`‖D^i ψ‖ ≤ M` on `Ω` (`i ≤ k`) and `j ≤ k`,
`‖D^j (ψ • f)‖_{Lᵖ(w μ)} ≤ M Σ_{s ⊆ Fin j} ‖D^{|sᶜ|} f‖_{Lᵖ(w μ)}`. -/
theorem MemWeightedWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le (hp1 : 1 ≤ p)
    (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M)
    (hf : MemWeightedWkp μ w p k f) (hj : j ≤ k) :
    eLpNorm (weakIteratedFDeriv μ Ω j (fun x ↦ ψ x • f x)) p (w.measure μ) ≤
      ENNReal.ofReal M * ∑ s : Finset (Fin j),
        eLpNorm (weakIteratedFDeriv μ Ω #sᶜ f) p (w.measure μ) := by
  have he := (w.ae_measure_iff μ).2
    (hf.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_contDiffOn_smul hψ hj)
  have hm := ((hf.contDiffOn_smul hψ hM).memLp_weakIteratedFDeriv hj).aestronglyMeasurable.congr he
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_le_ofReal_mul_sum_of_ae_norm_le hp1 hm (fun s _ ↦ (hf.memLp_weakIteratedFDeriv
    ((card_finset_fin_le sᶜ).trans hj)).aestronglyMeasurable)
    ((w.ae_measure_iff μ).2 (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
      norm_leibniz_le_of_le j _ fun i hi ↦ hM i (hi.trans hj) x hx))

end Predicate

/-! ### Cutting off at infinity -/

section Cutoff

open Set Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}
  {w : ContinuousWeight Ω} {k : ℕ} {f : E → F}

/-- If `g` vanishes `ν`-a.e. outside `K` and `ν|_K ≤ c • μ|_K`, then
`‖g‖_{Lᵖ(ν)} ≤ c^{1/p} ‖g‖_{Lᵖ(K, μ)}`. -/
theorem eLpNorm_le_mul_eLpNorm_restrict_of_ae_eq_zero {α G : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [NormedAddCommGroup G] {p : ℝ≥0∞} {K : Set α} (hK : MeasurableSet K)
    {c : ℝ≥0∞} (hc : ν.restrict K ≤ c • μ.restrict K) {g : α → G}
    (hg : ∀ᵐ x ∂ν, x ∉ K → g x = 0) :
    eLpNorm g p ν ≤ c ^ (1 / p).toReal * eLpNorm g p (μ.restrict K) := by
  have h : g =ᵐ[ν] K.indicator g := hg.mono fun x hx ↦ by by_cases h : x ∈ K <;> simp [h, hx]
  rw [eLpNorm_congr_ae h, eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  exact eLpNorm_le_of_measure_le_smul hc

/-- **Weak differentials vanish where the function vanishes**: if `f` has weak differentials up to
order `k` on `Ω` and vanishes a.e. on `Ω \ K`, `K` closed, then so do `D^j f`, `j ≤ k`. -/
theorem HasWeakFTaylorSeriesUpTo.ae_weakIteratedFDeriv_eq_zero_of_isClosed
    {D : (i : ℕ) → E → E [×i]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) {K : Set E}
    (hK : IsClosed K) (hf : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → f x = 0) {j : ℕ} (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, x ∉ K → PDEResLib.weakIteratedFDeriv μ Ω j f x = 0 := by
  let U : Opens E := ⟨(Ω : Set E) \ K, Ω.isOpen.sdiff hK⟩
  have hUΩ : U ≤ Ω := fun x hx ↦ hx.1
  have hf0 : f =ᵐ[μ.restrict U] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ) hf,
      ae_restrict_mem U.isOpen.measurableSet] with x hx hxU using hx hxU.2
  have hU : ∀ᵐ x ∂μ.restrict U, PDEResLib.weakIteratedFDeriv μ Ω j f x = 0 := by
    filter_upwards [h.weakIteratedFDeriv_mono_set_ae_eq hUΩ hj,
      (h.mono_set hUΩ).weakIteratedFDeriv_ae_eq hj,
      (h.mono_set hUΩ).ae_eq_of_ae_eq HasWeakFTaylorSeriesUpTo.zero hf0 hj] with x h1 h2 h3
    rw [← h1, h2, h3]
    rfl
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hU
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hU] with x hx hxΩ hxK using hx ⟨hxΩ, hxK⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Derivatives of compactly supported functions are bounded**: for `ψ ∈ C^k(E)` with compact
support there is `M` with `‖D^i ψ(x)‖ ≤ M` for all `i ≤ k` and all `x`. -/
theorem exists_bound_iteratedFDeriv_of_hasCompactSupport {ψ : E → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψc : HasCompactSupport ψ) : ∃ M : ℝ, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv (ψ := ψ) (k := k) (S := univ) fun i hi ↦
    ((hψ.continuous_iteratedFDeriv (by exact_mod_cast hi)).bounded_above_of_compact_support
      (hψc.iteratedFDeriv i)).imp fun C hC x _ ↦ hC x
  exact ⟨M, fun i hi x ↦ hM i hi x (mem_univ x)⟩

/-- **Compactly supported multipliers on `W^{k,p}(Ω, w)`**: for `ψ ∈ C^k(E)` with compact support
and `f ∈ W^{k,p}(Ω, w; F)`, `ψ • f ∈ W^{k,p}(Ω, w; F)`. -/
theorem MemWeightedWkp.contDiff_smul_of_hasCompactSupport {ψ : E → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψc : HasCompactSupport ψ) (hf : MemWeightedWkp μ w p k f) :
    MemWeightedWkp μ w p k (fun x ↦ ψ x • f x) := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_of_hasCompactSupport hψ hψc
  exact hf.contDiffOn_smul hψ.contDiffOn fun i hi x _ ↦ hM i hi x

/-- **Cutting off at infinity in `W^{k,p}(Ω, w)`**, for every continuous weight `w` and every
open `Ω`: let `χ` be smooth, compactly supported, `= 1` on the closed unit ball,
`f ∈ W^{k,p}(Ω, w; F)` and `p < ∞`. Then for `j ≤ k`, `D^j (χ(·/R) f) → D^j f` in `Lᵖ(w μ)` as
`R = m + 1 → ∞`. -/
theorem MemWeightedWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub
    (hf : MemWeightedWkp μ w p k f) (hp' : p ≠ ⊤) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1) {j : ℕ} (hj : j ≤ k) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ weakIteratedFDeriv μ Ω j
      (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • f y) x - weakIteratedFDeriv μ Ω j f x) p
        (w.measure μ)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_of_hasCompactSupport (k := k)
    (hχ.of_le (by exact_mod_cast le_top)) hχc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  set H : E → ℝ := fun x ↦ ∑ i ∈ Finset.range (k + 1), ‖weakIteratedFDeriv μ Ω i f x‖
  have hHle : ∀ i ≤ k, ∀ x, ‖weakIteratedFDeriv μ Ω i f x‖ ≤ H x := fun i hi x ↦
    Finset.single_le_sum (f := fun i ↦ ‖weakIteratedFDeriv μ Ω i f x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set C : ℝ := M * 2 ^ j + 1
  have hHp : MemLp (fun x ↦ C * H x) p (w.measure μ) :=
    (memLp_finsetSum _ fun i hi ↦ (hf.memLp_weakIteratedFDeriv
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).norm).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_indicator_le_norm hHp hp') (fun _ ↦ bot_le) fun m ↦ ?_
  set R : ℝ := (m : ℝ) + 1
  have hR : 1 ≤ R := by simp [R]
  have hR0 : 0 < R := by linarith
  set χR : E → ℝ := fun y ↦ χ (R⁻¹ • y)
  have hχR : ContDiff ℝ ∞ χR := hχ.comp (contDiff_const_smul _)
  have hD : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χR x‖ ≤ M := fun i hi x ↦ by
    rw [iteratedFDeriv_comp_const_smul _ (hχ.of_le (by exact_mod_cast le_top)), norm_smul,
      norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ hR))).trans (hM i hi _)
  have hχRk : ContDiffOn ℝ k χR Ω := hχR.contDiffOn.of_le (by exact_mod_cast le_top)
  have hfχ := hf.hasWeakFTaylorSeriesUpTo.contDiffOn_smul hχRk
  -- on `Ω ∩ ball 0 R` the cutoff is `1`, so the weak differentials agree there
  set V : Opens E := Ω ⊓ ⟨ball 0 R, isOpen_ball⟩
  have hVΩ : V ≤ Ω := inf_le_left
  have hloc : ∀ᵐ x ∂μ.restrict V,
      weakIteratedFDeriv μ Ω j (fun y ↦ χR y • f y) x = weakIteratedFDeriv μ Ω j f x := by
    have heq : (fun y ↦ χR y • f y) =ᵐ[μ.restrict V] f :=
      ae_restrict_of_forall_mem V.isOpen.measurableSet fun x hx ↦ by
        have h1 : χR x = 1 := hχ1 _ (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, inv_mul_le_one₀ hR0]
          exact (mem_ball_zero_iff.1 hx.2).le)
        simp only [h1, one_smul]
    filter_upwards [hfχ.weakIteratedFDeriv_mono_set_ae_eq hVΩ hj,
      weakIteratedFDeriv_congr_ae (j := j) heq,
      hf.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq hVΩ hj] with x h1 h2 h3
    rw [← h1, h2, h3]
  have hloc' := (ae_restrict_iff' V.isOpen.measurableSet).1 hloc
  have hmem := hf.contDiffOn_smul hχRk (fun i hi x _ ↦ hD i hi x)
  have hm : AEStronglyMeasurable
      (fun x ↦ weakIteratedFDeriv μ Ω j (fun y ↦ χR y • f y) x - weakIteratedFDeriv μ Ω j f x)
      (w.measure μ) :=
    (hmem.memLp_weakIteratedFDeriv hj).aestronglyMeasurable.sub
      (hf.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
  refine eLpNorm_mono_ae_real hm ?_
  filter_upwards [(w.ae_measure_iff μ).2 (ae_restrict_of_ae hloc'),
    (w.ae_measure_iff μ).2 (hf.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_contDiffOn_smul hχRk hj),
    (w.ae_measure_iff μ).2 (ae_restrict_mem Ω.isOpen.measurableSet)] with x hl hL hxΩ
  by_cases hx : R ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {x : E | R ≤ ‖x‖} from hx)]
    refine (norm_sub_le _ _).trans ?_
    rw [hL]
    have h1 := norm_leibniz_le_of_le j (P := fun i ↦ iteratedFDeriv ℝ i χR x)
      (fun i ↦ weakIteratedFDeriv μ Ω i f x) fun i hi ↦ hD i (hi.trans hj) x
    have h2 : ∑ s : Finset (Fin j), ‖weakIteratedFDeriv μ Ω (sᶜ).card f x‖ ≤ 2 ^ j * H x :=
      (Finset.sum_le_card_nsmul _ _ (H x) fun s _ ↦ hHle _ ((card_finset_fin_le sᶜ).trans hj) x)
        |>.trans_eq (by simp)
    calc _ ≤ M * (2 ^ j * H x) + H x :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) (hHle j hj x)
      _ = C * H x := by ring
  · rw [indicator_of_notMem (show x ∉ {x : E | R ≤ ‖x‖} from hx),
      hl ⟨hxΩ, mem_ball_zero_iff.2 (not_le.1 hx)⟩, sub_self, norm_zero]

end Cutoff

/-! ### The bundled multiplier -/

namespace WeightedWkpSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {w : ContinuousWeight Ω} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ψ : E → ℝ} {M : ℝ}

variable (μ w p k F) in
/-- Multiplication by `ψ ∈ C^k(Ω)` with bounded derivatives on `W^{k,p}(Ω, w; F)`, as a linear
map. See `WeightedWkpSpace.smulCLM` for the continuous linear map. -/
def smulₗ (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    WeightedWkpSpace μ w p k F →ₗ[ℝ] WeightedWkpSpace μ w p k F where
  toFun u := ofMemWeightedWkp (u.memWeightedWkp.contDiffOn_smul hψ hM)
  map_add' u v := by
    refine ext (Lp.ext ?_)
    filter_upwards [coeFn_ofMemWeightedWkp ((u + v).memWeightedWkp.contDiffOn_smul hψ hM),
      coeFn_ofMemWeightedWkp (u.memWeightedWkp.contDiffOn_smul hψ hM),
      coeFn_ofMemWeightedWkp (v.memWeightedWkp.contDiffOn_smul hψ hM),
      Lp.coeFn_add (ofMemWeightedWkp (u.memWeightedWkp.contDiffOn_smul hψ hM)).toLp
        (ofMemWeightedWkp (v.memWeightedWkp.contDiffOn_smul hψ hM)).toLp,
      Lp.coeFn_add u.toLp v.toLp] with x h1 h2 h3 h4 h5
    rw [h1]
    refine Eq.trans ?_ h4.symm
    rw [Pi.add_apply, h2, h3, ← smul_add]
    congr 1
  map_smul' c u := by
    refine ext (Lp.ext ?_)
    filter_upwards [coeFn_ofMemWeightedWkp ((c • u).memWeightedWkp.contDiffOn_smul hψ hM),
      coeFn_ofMemWeightedWkp (u.memWeightedWkp.contDiffOn_smul hψ hM),
      Lp.coeFn_smul c (ofMemWeightedWkp (u.memWeightedWkp.contDiffOn_smul hψ hM)).toLp,
      Lp.coeFn_smul c u.toLp] with x h1 h2 h3 h4
    rw [h1]
    refine Eq.trans ?_ h3.symm
    rw [Pi.smul_apply, h2, smul_comm]
    congr 1

/-- `smulₗ` is multiplication by `ψ`, `w μ`-a.e. -/
theorem coeFn_smulₗ (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WeightedWkpSpace μ w p k F) :
    (smulₗ μ w p k F hψ hM u : E → F) =ᵐ[w.measure μ] fun x ↦ ψ x • u x :=
  coeFn_ofMemWeightedWkp (u.memWeightedWkp.contDiffOn_smul hψ hM)

variable [Fact (1 ≤ p)]

/-- The `Lᵖ(w μ)` norm of a weak differential of `u ∈ W^{k,p}(Ω, w; F)`, for the operator norm, is
at most `‖u‖`. -/
theorem eLpNorm_weakIteratedFDeriv_le (u : WeightedWkpSpace μ w p k F) {j : ℕ} (hj : j ≤ k) :
    eLpNorm (weakIteratedFDeriv μ Ω j u) p (w.measure μ) ≤ ‖u‖ₑ := by
  refine (eLpNorm_mono (u.memWeightedWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
    fun x ↦ FrobeniusMultilinear.norm_le_norm_toFrobenius _).trans ?_
  rw [← eLpNorm_congr_ae (coeFn_derivLp j hj u), ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_derivLp_le j hj u)

/-- The Leibniz estimate for one weak differential, in the norm of the bundled space. -/
private theorem norm_derivLp_smulₗ_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WeightedWkpSpace μ w p k F)
    {j : ℕ} (hj : j ≤ k) :
    ‖derivLp j hj (smulₗ μ w p k F hψ hM u)‖ ≤
      2 ^ j * √((finrank ℝ E : ℝ) ^ j) * max M 0 * ‖u‖ := by
  have hp : 1 ≤ p := Fact.out
  set v := smulₗ μ w p k F hψ hM u
  have hv : weakIteratedFDeriv μ Ω j v =ᵐ[w.measure μ]
      weakIteratedFDeriv μ Ω j (fun x ↦ ψ x • u x) :=
    (w.ae_measure_iff μ).2 (weakIteratedFDeriv_congr_ae
      ((w.ae_measure_iff μ).1 (coeFn_smulₗ hψ hM u)))
  have h1 : ‖derivLp j hj v‖ₑ ≤ ENNReal.ofReal (√((finrank ℝ E : ℝ) ^ j)) *
      (ENNReal.ofReal M * ∑ _s : Finset (Fin j), ‖u‖ₑ) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_derivLp j hj v)]
    have hm := FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
      (v.memWeightedWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x ↦
      FrobeniusMultilinear.norm_toFrobenius_le _) p).trans ?_
    rw [eLpNorm_congr_ae hv]
    gcongr
    refine (u.memWeightedWkp.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le hp hψ hM hj).trans ?_
    gcongr with s
    exact eLpNorm_weakIteratedFDeriv_le u ((card_finset_fin_le sᶜ).trans hj)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul] at h1
  rw [← toReal_eNorm]
  refine (ENNReal.toReal_mono (by finiteness) h1).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    toReal_eNorm, ENNReal.toReal_ofReal', ENNReal.toReal_natCast]
  push_cast
  ring

/-- The norm of a smooth multiplier on `W^{k,p}(Ω, w; F)`. -/
private theorem norm_smulₗ_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WeightedWkpSpace μ w p k F) :
    ‖smulₗ μ w p k F hψ hM u‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 * ‖u‖ := by
  rw [norm_def]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  simp only [toPiLp_apply]
  exact Finset.sum_le_sum fun j _ ↦ norm_derivLp_smulₗ_le hψ hM u (Nat.lt_succ_iff.1 j.isLt)

end WeightedWkpSpace

/-! ### The multiplier as a continuous linear map -/

namespace WeightedWkpSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {ψ : E → ℝ} {M : ℝ}

variable (𝕜 μ w p k F) in
/-- **Multiplication by a smooth function** `ψ ∈ C^k(Ω)` with `‖D^i ψ‖ ≤ M` on `Ω` (`i ≤ k`), as a
continuous linear map `W^{k,p}(Ω, w; F) →L[𝕜] W^{k,p}(Ω, w; F)`, `𝕜`-linear for any nontrivially
normed field `𝕜` acting on `F` (`𝕜 = ℝ`, or `ℂ` for complex-valued functions). -/
def smulCLM (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) :
    WeightedWkpSpace μ w p k F →L[𝕜] WeightedWkpSpace μ w p k F :=
  LinearMap.mkContinuous
    { toFun := smulₗ μ w p k F hψ hM
      map_add' := map_add _
      map_smul' := fun c u ↦ by
        refine ext (Lp.ext ?_)
        filter_upwards [coeFn_smulₗ hψ hM (c • u), coeFn_smulₗ hψ hM u,
          Lp.coeFn_smul c (smulₗ μ w p k F hψ hM u).toLp, Lp.coeFn_smul c u.toLp]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, toLp_smul, h3, Pi.smul_apply]
        rw [coeFn_def] at h1 h2
        rw [h1, h2, coeFn_def, toLp_smul, h4, Pi.smul_apply, smul_comm] } _
    (norm_smulₗ_le hψ hM)

/-- `smulCLM` is multiplication by `ψ`, `w μ`-a.e. -/
theorem coeFn_smulCLM (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WeightedWkpSpace μ w p k F) :
    (smulCLM 𝕜 μ w p k F hψ hM u : E → F) =ᵐ[w.measure μ] fun x ↦ ψ x • u x :=
  coeFn_smulₗ hψ hM u

/-- **The weighted Leibniz estimate**:
`‖ψ • u‖ ≤ (Σ_{j ≤ k} 2^j √(n^j)) max(M, 0) ‖u‖`, `n = dim E`. -/
theorem norm_smulCLM_apply_le (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (u : WeightedWkpSpace μ w p k F) :
    ‖smulCLM 𝕜 μ w p k F hψ hM u‖ ≤
      (∑ j ∈ Finset.range (k + 1), 2 ^ j * √((finrank ℝ E : ℝ) ^ j)) * max M 0 * ‖u‖ :=
  norm_smulₗ_le hψ hM u

end WeightedWkpSpace

end PDEResLib

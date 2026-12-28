import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.Representation
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Weak-* convergence of vector-valued measures

Vector measures on an open set `Ω` are described by linear functionals `L` on `𝓓(Ω; H)` (see
`RadonMeasures/Representation.lean`). Weak-* convergence `Lₙ → L` is convergence `Lₙ Φ → L Φ` for
every test function `Φ`.

## Main results

* `PDEResLib.functionalMass_le_liminf`: **lower semicontinuity**: `|L|(V) ≤ lim inf |Lₙ|(V)` for
  open `V`.
* `PDEResLib.exists_subseq_tendsto_functional`: **weak-* compactness**: a sequence with bounded
  masses has a weak-* convergent subsequence.
* `PDEResLib.exists_testFunction_dist_le`: continuous functions with compact support in `Ω` are
  uniform limits of test functions.
* `PDEResLib.tendsto_integral_inner_functionalDensity`: if the masses are bounded, then
  `∫ ⟪f, dLₙ⟫ → ∫ ⟪f, dL⟫` for continuous `f` with compact support in `Ω`.
* `PDEResLib.tendsto_integral_of_forall_isOpen_le_liminf`: finite measures `νₙ` with
  `ν(G) ≤ lim inf νₙ(G)` for open `G` and `νₙ(univ) → ν(univ)` converge weakly to `ν`.
* `PDEResLib.tendsto_integral_functionalMeasure`: if also `|Lₙ|(Ω) → |L|(Ω)` (**strict
  convergence**), then `|Lₙ| → |L|` weakly, against bounded continuous functions.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] {Ω : Opens E}

section Normed

variable [NormedSpace ℝ H]

/-- **Lower semicontinuity of the mass** under weak-* convergence. -/
theorem functionalMass_le_liminf {ι : Type*} {l : Filter ι} {Λ : ι → 𝓓(Ω, H) →ₗ[ℝ] ℝ}
    {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ} (h : ∀ Φ, Tendsto (fun i ↦ Λ i Φ) l (𝓝 (L Φ))) (V : Set E) :
    functionalMass L V ≤ liminf (fun i ↦ functionalMass (Λ i) V) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp [liminf_bot]
  refine functionalMass_le_iff.2 fun Φ hV hΦ ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp (h Φ)).liminf_eq]
  exact liminf_le_liminf (.of_forall fun i ↦ ofReal_apply_le_functionalMass hV hΦ)

/-- `|L Φ| ≤ C M` if `|Φ| ≤ C` and `L` has mass at most `M`. -/
theorem abs_apply_le_of_functionalMass_le {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL : functionalMass L Ω ≤ ENNReal.ofReal M) {Φ : 𝓓(Ω, H)} {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ x, ‖Φ x‖ ≤ C) : |L Φ| ≤ C * M := by
  have h := (ofReal_abs_apply_le_mul_functionalMass (L := L) Φ.tsupport_subset hC hΦ).trans
    (mul_le_mul_right hL _)
  rw [← ENNReal.ofReal_mul hC] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- Test functions are bounded. -/
theorem exists_forall_norm_testFunction_le (Φ : 𝓓(Ω, H)) : ∃ C, 0 ≤ C ∧ ∀ x, ‖Φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The test functions on `Ω` have a countable subset which is dense in the uniform norm. -/
theorem exists_countable_dense_testFunction [FiniteDimensional ℝ E] [SecondCountableTopology H]
    (Ω : Opens E) : ∃ D : Set (𝓓(Ω, H)), D.Countable ∧
      ∀ (Φ : 𝓓(Ω, H)) (ε : ℝ), 0 < ε → ∃ Ψ ∈ D, ∀ x, ‖Φ x - Ψ x‖ ≤ ε := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let B : ℕ → Set E := fun n ↦ closedBall 0 n
  have hBc (n : ℕ) : CompactSpace (B n) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 _)
  let S : ℕ → Set (𝓓(Ω, H)) := fun n ↦ {Φ | tsupport Φ ⊆ B n}
  let r : ∀ n, 𝓓(Ω, H) → C(B n, H) := fun n Φ ↦
    ⟨fun x ↦ Φ x, Φ.continuous.comp continuous_subtypeVal⟩
  have hD (n : ℕ) : ∃ D : Set (𝓓(Ω, H)), D ⊆ S n ∧ D.Countable ∧
      r n '' S n ⊆ closure (r n '' D) := by
    obtain ⟨t, htS, htc, ht⟩ :=
      (IsSeparable.of_separableSpace (r n '' S n)).exists_countable_dense_subset
    obtain ⟨D, hDS, hDt⟩ := (exists_subset_bijOn (S n ∩ r n ⁻¹' t) (r n))
    refine ⟨D, hDS.trans inter_subset_left, ?_, ?_⟩
    · refine MapsTo.countable_of_injOn (t := t) (fun x hx ↦ (hDS hx).2) hDt.injOn htc
    · rw [hDt.image_eq, image_inter_preimage, inter_eq_right.2 htS]
      exact ht
  choose D hDS hDc hD using hD
  refine ⟨⋃ n, D n, countable_iUnion hDc, fun Φ ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := Φ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hΦ : Φ ∈ S n := hR.trans (closedBall_subset_closedBall hn)
  obtain ⟨_, ⟨Ψ, hΨ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hD n ⟨Φ, hΦ, rfl⟩) ε hε
  refine ⟨Ψ, mem_iUnion.2 ⟨n, hΨ⟩, fun x ↦ ?_⟩
  by_cases hx : x ∈ B n
  · rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f := r n Φ) (g := r n Ψ) ⟨x, hx⟩).trans hd.le
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hDS n hΨ h), sub_self, norm_zero]
    exact hε.le

/-- **Weak-* compactness**: a sequence of linear functionals on `𝓓(Ω; H)` with bounded masses has a
subsequence which converges on every test function. The mass of the limit has the same bound. -/
theorem exists_subseq_tendsto_functional [FiniteDimensional ℝ E] [SecondCountableTopology H]
    {Λ : ℕ → 𝓓(Ω, H) →ₗ[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΛ : ∀ n, functionalMass (Λ n) Ω ≤ ENNReal.ofReal M) :
    ∃ (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ Φ, Tendsto (fun n ↦ Λ (φ n) Φ) atTop (𝓝 (L Φ))) ∧
        functionalMass L Ω ≤ ENNReal.ofReal M := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense_testFunction (H := H) Ω
  have : Countable D := hDc.to_subtype
  choose C hC0 hC using exists_forall_norm_testFunction_le (Ω := Ω) (H := H)
  have hK : IsCompact (Set.pi univ fun Φ : D ↦ Icc (-(C Φ * M)) (C Φ * M)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq (x := fun n (Φ : D) ↦ Λ n Φ) fun n Φ _ ↦
    abs_le.1 (abs_apply_le_of_functionalMass_le hM (hΛ n) (hC0 Φ) (hC Φ))
  rw [tendsto_pi_nhds] at ha
  have hlim (Φ : 𝓓(Ω, H)) : ∃ b, Tendsto (fun n ↦ Λ (φ n) Φ) atTop (𝓝 b) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨Ψ, hΨD, hΨ⟩ := hD Φ (ε / (4 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (ha ⟨Ψ, hΨD⟩).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 (k : ℕ) : |Λ (φ k) Φ - Λ (φ k) Ψ| ≤ ε / 4 := by
      rw [← map_sub]
      refine (abs_apply_le_of_functionalMass_le hM (hΛ _) (C := ε / (4 * (M + 1)))
        (by positivity) hΨ).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 := hN n hn
    have h3 := h1 n
    have h4 := h1 N
    simp only [Function.comp_apply, Real.dist_eq] at h2 ⊢
    rw [abs_lt] at h2 ⊢
    rw [abs_le] at h3 h4
    constructor <;> linarith
  choose b hb using hlim
  refine ⟨linearMapOfTendsto b (fun n ↦ Λ (φ n)) (tendsto_pi_nhds.2 hb), φ, hφ, hb, ?_⟩
  refine (functionalMass_le_liminf (Λ := fun n ↦ Λ (φ n)) (l := atTop) hb Ω).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun n ↦ hΛ _)

/-- A continuous function with compact support in `Ω` is a uniform limit of test functions. -/
theorem exists_testFunction_dist_le [FiniteDimensional ℝ E] [CompleteSpace H] {f : E → H}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfΩ : tsupport f ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : 𝓓(Ω, H), ∀ x, ‖Φ x - f x‖ ≤ ε := by
  borelize E
  obtain ⟨g, hg, hgf⟩ :=
    (hfc.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, hχI⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hfc Ω.isOpen hfΩ
  refine ⟨⟨fun x ↦ χ x • g x, hχ.smul hg, hχc.smul_right,
    (closure_mono (Function.support_smul_subset_left χ g)).trans hχΩ⟩, fun x ↦ ?_⟩
  change ‖χ x • g x - f x‖ ≤ ε
  have h1 : f x = χ x • f x := by
    by_cases hx : x ∈ tsupport f
    · rw [hχ1 hx, Pi.one_apply, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  rw [h1, ← smul_sub, norm_smul, Real.norm_of_nonneg (hχI x).1, ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (hχI x).2).trans (hgf x).le

end Normed

/-! ### Convergence against continuous functions -/

section Density

variable [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The error made by replacing `f` by a test function in `∫ ⟪f, dL⟫`. -/
private theorem abs_integral_inner_sub_apply_le {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL : functionalMass L Ω ≤ ENNReal.ofReal M) {f : E → H} (hf : Continuous f)
    (hfc : HasCompactSupport f) {ε : ℝ} {Φ : 𝓓(Ω, H)}
    (hΦ : ∀ x, ‖Φ x - f x‖ ≤ ε) :
    |∫ x, ⟪functionalDensity L x, f x⟫ ∂functionalMeasure L - L Φ| ≤ ε * M := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hΦ 0)
  rw [← functionalMeasure_univ] at hL
  have : IsFiniteMeasure (functionalMeasure L) := ⟨hL.trans_lt ENNReal.ofReal_lt_top⟩
  have hi {g : E → H} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x ↦ ⟪functionalDensity L x, g x⟫) (functionalMeasure L) := by
    refine (hg.integrable_of_hasCompactSupport hgc).norm.mono'
      ((stronglyMeasurable_functionalDensity L).aestronglyMeasurable.inner
        hg.aestronglyMeasurable) ?_
    filter_upwards [norm_functionalDensity L] with x hx
    simpa [hx] using norm_inner_le_norm (𝕜 := ℝ) (functionalDensity L x) (g x)
  rw [apply_eq_integral_functionalDensity,
    ← integral_sub (hi hf hfc) (hi Φ.continuous Φ.hasCompactSupport), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans ?_
  · filter_upwards [norm_functionalDensity L] with x hx
    rw [← inner_sub_right]
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    rw [hx, one_mul, norm_sub_rev]
    exact hΦ x
  · gcongr
    exact ENNReal.toReal_le_of_le_ofReal hM hL

/-- **Weak-* convergence against continuous functions**: if `Lₙ → L` on test functions and the
masses are bounded, then `∫ ⟪f, dLₙ⟫ → ∫ ⟪f, dL⟫` for continuous `f` with compact support in `Ω`. -/
theorem tendsto_integral_inner_functionalDensity {ι : Type*} {l : Filter ι}
    {Λ : ι → 𝓓(Ω, H) →ₗ[ℝ] ℝ} {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ}
    (h : ∀ Φ, Tendsto (fun i ↦ Λ i Φ) l (𝓝 (L Φ))) {M : ℝ}
    (hΛ : ∀ i, functionalMass (Λ i) Ω ≤ ENNReal.ofReal M) {f : E → H} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfΩ : tsupport f ⊆ Ω) :
    Tendsto (fun i ↦ ∫ x, ⟪functionalDensity (Λ i) x, f x⟫ ∂functionalMeasure (Λ i)) l
      (𝓝 (∫ x, ⟪functionalDensity L x, f x⟫ ∂functionalMeasure L)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  wlog hM : 0 ≤ M generalizing M
  · exact this (M := 0) (fun i ↦ (hΛ i).trans (ENNReal.ofReal_le_ofReal (not_le.1 hM).le)) le_rfl
  have hL : functionalMass L Ω ≤ ENNReal.ofReal M :=
    (functionalMass_le_liminf h Ω).trans (liminf_le_of_frequently_le' (.of_forall hΛ))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨Φ, hΦ⟩ := exists_testFunction_dist_le hf hfc hfΩ (ε := ε / (4 * (M + 1)))
    (by positivity)
  have hεM : ε / (4 * (M + 1)) * M ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [Metric.tendsto_nhds.1 (h Φ) (ε / 4) (by positivity)] with i hi
  have h1 := (abs_integral_inner_sub_apply_le hM (hΛ i) hf hfc hΦ).trans hεM
  have h2 := (abs_integral_inner_sub_apply_le hM hL hf hfc hΦ).trans hεM
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith

end Density

/-! ### Strict convergence -/

/-- Finite measures `νₙ` with `ν(G) ≤ lim inf νₙ(G)` for open sets `G` and `νₙ(univ) → ν(univ)`
converge weakly to `ν`. -/
theorem tendsto_integral_of_forall_isOpen_le_liminf {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {νs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]
    (h : ∀ G, IsOpen G → ν G ≤ liminf (fun n ↦ νs n G) atTop)
    (hu : Tendsto (fun n ↦ νs n univ) atTop (𝓝 (ν univ))) (f : X →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x, f x ∂νs n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  -- lower semicontinuity for nonnegative functions
  have key (g : X →ᵇ ℝ) (hg : 0 ≤ (g : X → ℝ)) (a : ℝ) (ha : a < ∫ x, g x ∂ν) :
      ∀ᶠ n in atTop, a < ∫ x, g x ∂νs n := by
    rcases lt_or_ge a 0 with h0 | h0
    · exact .of_forall fun n ↦ h0.trans_le (integral_nonneg hg)
    have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      g.continuous hg h
    rw [← ofReal_integral_eq_lintegral_ofReal (g.integrable ν) (.of_forall hg)] at h1
    have h2 := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 ha).trans_le h1
    filter_upwards [eventually_lt_of_lt_liminf h2] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (g.integrable (νs n)) (.of_forall hg)] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).1 hn
  have hr : Tendsto (fun n ↦ ‖f‖ * (νs n).real univ) atTop (𝓝 (‖f‖ * ν.real univ)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hu).const_mul _
  have hf (x : X) : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
  let c : X →ᵇ ℝ := .const X ‖f‖
  have e1 (m : Measure X) [IsFiniteMeasure m] :
      ∫ x, (c + f) x ∂m = ‖f‖ * m.real univ + ∫ x, f x ∂m := by
    simp only [c, FunLike.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (integrable_const _) (f.integrable m), integral_const, smul_eq_mul, mul_comm]
  have e2 (m : Measure X) [IsFiniteMeasure m] :
      ∫ x, (c - f) x ∂m = ‖f‖ * m.real univ - ∫ x, f x ∂m := by
    simp only [c, FunLike.coe_sub, Pi.sub_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_sub (integrable_const _) (f.integrable m), integral_const, smul_eq_mul, mul_comm]
  have k1 := key (c + f) fun x ↦ by
    have := (abs_le.1 (hf x)).1
    change 0 ≤ ‖f‖ + f x
    linarith
  have k2 := key (c - f) fun x ↦ by
    have := (abs_le.1 (hf x)).2
    change 0 ≤ ‖f‖ - f x
    linarith
  simp only [e1] at k1
  simp only [e2] at k2
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [k1 (‖f‖ * ν.real univ + ∫ x, f x ∂ν - ε / 2) (by linarith),
    k2 (‖f‖ * ν.real univ - ∫ x, f x ∂ν - ε / 2) (by linarith),
    Metric.tendsto_nhds.1 hr (ε / 2) (by positivity)] with n h1 h2 h3
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith

/-- **Strict convergence implies weak convergence of the total variations**: if `Lₙ → L` weakly-*
and `|Lₙ|(Ω) → |L|(Ω) < ∞`, then `∫ f d|Lₙ| → ∫ f d|L|` for every bounded continuous `f`. -/
theorem tendsto_integral_functionalMeasure [NormedSpace ℝ H] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Λ : ℕ → 𝓓(Ω, H) →ₗ[ℝ] ℝ} {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ}
    [∀ n, IsFiniteMeasure (functionalMeasure (Λ n))] [IsFiniteMeasure (functionalMeasure L)]
    (h : ∀ Φ, Tendsto (fun n ↦ Λ n Φ) atTop (𝓝 (L Φ)))
    (hu : Tendsto (fun n ↦ functionalMass (Λ n) Ω) atTop (𝓝 (functionalMass L Ω)))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x, f x ∂functionalMeasure (Λ n)) atTop
      (𝓝 (∫ x, f x ∂functionalMeasure L)) := by
  refine tendsto_integral_of_forall_isOpen_le_liminf (fun G hG ↦ ?_) ?_ f
  · simp only [functionalMeasure_apply_of_isOpen hG]
    exact functionalMass_le_liminf h G
  · simpa only [functionalMeasure_univ] using hu

end PDEResLib

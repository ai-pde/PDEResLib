import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing

/-!
# Totally bounded families in `Lᵖ`

This file proves the compactness criterion behind the Rellich–Kondrachov theorems of
`Sobolev/Compactness/`: on a bounded set `Ω` of a finite-dimensional real normed space `E`
with an additive Haar measure `μ`, a family of functions which are `C¹` near `Ω` with uniformly
bounded `Lᵖ` norms of the function and of its differential is totally bounded in `Lᵖ(Ω; F)`,
for `1 ≤ p < ∞` and `F` finite-dimensional.

## Main results

* `PDEResLib.totallyBounded_of_forall_exists_dist_lt`: a subset of a pseudometric space which is
  approximated to every precision by totally bounded sets is totally bounded.
* `PDEResLib.totallyBounded_pi_of_forall`: a subset of a product of complete uniform spaces is
  totally bounded if its coordinate projections are.
* `PDEResLib.totallyBounded_setOf_ae_eq_of_lipschitzOn`: **discrete Arzelà–Ascoli**. On a totally
  bounded set `Ω` of finite measure, the `Lᵖ(Ω)`-classes of a family of functions which are
  uniformly bounded and uniformly Lipschitz on `Ω`, with values in a proper space, form a totally
  bounded set.
* `PDEResLib.totallyBounded_setOf_contDiffOn`: **the compactness criterion**. For `Ω` bounded and
  measurable, `U ⊇ cthickening r₀ Ω` open and `F` finite-dimensional, the `Lᵖ(Ω)`-classes of the
  functions `ψ ∈ C¹(U; F)` with `‖ψ‖_{Lᵖ(K)} ≤ M` and `‖Dψ‖_{Lᵖ(K)} ≤ M`, `K = cthickening r₀ Ω`,
  form a totally bounded subset of `Lᵖ(Ω; F)`, `1 ≤ p < ∞`.

## Implementation notes

* The criterion is proved by mollification: by the local smoothing estimate
  (`PDEResLib.eLpNorm_normed_convolution_indicator_sub_le`) every member is within `r M` of its
  mollification at scale `r`, and the mollifications at a fixed scale are uniformly bounded and
  uniformly Lipschitz (`PDEResLib.norm_normed_convolution_le`,
  `PDEResLib.dist_normed_convolution_le_of_lipschitzWith`), hence totally bounded by the discrete
  Arzelà–Ascoli lemma. No basis of `E` and no extension operator is used.
* The Arzelà–Ascoli step is proved directly with `Metric.totallyBounded_of_finite_discretization`
  (finite nets of `Ω` and of a closed ball of `F`) rather than through spaces of continuous
  functions on a compact set, so it applies to the a.e. classes in `Lᵖ(Ω)` without restricting
  functions to `closure Ω`.
* Finite-dimensionality of `F` is necessary: for infinite-dimensional `F`, the constant functions
  with values in the unit sphere of `F` are bounded in `C¹` and not totally bounded in `Lᵖ(Ω; F)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### Approximation by totally bounded sets -/

/-- A subset of a pseudometric space which is approximated to every precision `ε > 0` by a
totally bounded set (every point of `s` is `ε`-close to a point of `t`) is totally bounded. -/
theorem totallyBounded_of_forall_exists_dist_lt {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (h : ∀ ε > 0, ∃ t : Set X, TotallyBounded t ∧ ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, ht, hst⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨u, hu, hut⟩ := Metric.totallyBounded_iff.1 ht (ε / 2) (half_pos hε)
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hst x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hut hy)
  refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
  rw [mem_ball] at hyz ⊢
  linarith [dist_triangle x y z]

/-- **Total boundedness in a product**: a subset of a product of complete uniform spaces whose
coordinate projections are totally bounded is totally bounded (Tychonoff). -/
theorem totallyBounded_pi_of_forall {ι : Type*} {X : ι → Type*} [∀ i, UniformSpace (X i)]
    [∀ i, CompleteSpace (X i)] {S : Set (∀ i, X i)}
    (h : ∀ i, TotallyBounded ((fun x ↦ x i) '' S)) : TotallyBounded S :=
  (isCompact_univ_pi fun i ↦ (h i).closure.isCompact_of_isClosed isClosed_closure
    ).totallyBounded.subset fun _ hx ↦
      mem_univ_pi.2 fun i ↦ subset_closure (mem_image_of_mem (fun x ↦ x i) hx)

/-! ### A discrete Arzelà–Ascoli lemma in `Lᵖ` -/

section Discretization

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  {F : Type*} [NormedAddCommGroup F] [ProperSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Discrete Arzelà–Ascoli in `Lᵖ`**: on a totally bounded set `Ω` of finite measure, the
`Lᵖ(Ω)`-classes of a family `S` of functions with values in a proper space which are uniformly
bounded (`‖h x‖ ≤ B`) and uniformly Lipschitz (`dist (h x) (h y) ≤ L dist x y`) on `Ω` form a
totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_ae_eq_of_lipschitzOn {Ω : Set α} (hΩ : TotallyBounded Ω)
    (hΩm : MeasurableSet Ω) (hμ : μ Ω ≠ ∞) {B L : ℝ} (S : Set (α → F))
    (hB : ∀ h ∈ S, ∀ x ∈ Ω, ‖h x‖ ≤ B)
    (hL : ∀ h ∈ S, ∀ x ∈ Ω, ∀ y ∈ Ω, dist (h x) (h y) ≤ L * dist x y) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ h ∈ S, u =ᵐ[μ.restrict Ω] h} := by
  refine Metric.totallyBounded_of_finite_discretization fun ε hε ↦ ?_
  set A : Set (Lp F p (μ.restrict Ω)) := {u | ∃ h ∈ S, u =ᵐ[μ.restrict Ω] h}
  set C : ℝ := (μ Ω ^ p.toReal⁻¹).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  set c : ℝ := 2 * |L| + 2
  have hc : 0 < c := by positivity
  set η : ℝ := ε / (2 * (c * C + 1))
  have hη : 0 < η := by positivity
  have hcη : c * η * C < ε := by
    have h1 : c * η * C = ε * (c * C) / (2 * (c * C + 1)) := by
      simp only [η]
      field_simp
    rw [h1, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc.le hC]
  obtain ⟨tΩ, htΩ, htΩf, hΩcov⟩ := finite_approx_of_totallyBounded hΩ η hη
  obtain ⟨tF, -, htFf, hFcov⟩ :=
    finite_approx_of_totallyBounded (isCompact_closedBall (0 : F) B).totallyBounded η hη
  -- the chosen representative of an element of `A`
  have hA : ∀ u : A, ∃ h ∈ S, (u : Lp F p (μ.restrict Ω)) =ᵐ[μ.restrict Ω] h := fun u ↦ u.property
  choose rep hrepS hrep using hA
  -- the code: a point of the net of `closedBall 0 B` near each value on the net of `Ω`
  have hcode : ∀ (u : A) (a : tΩ), ∃ b : tF, dist (rep u a) b < η := by
    intro u a
    have hm : rep u a ∈ closedBall (0 : F) B :=
      mem_closedBall_zero_iff.2 (hB _ (hrepS u) a (htΩ a.property))
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hFcov hm)
    exact ⟨⟨b, hb⟩, hab⟩
  choose code hcode using hcode
  have := htΩf.to_subtype
  have := htFf.to_subtype
  refine ⟨tΩ → tF, Fintype.ofFinite _, code, fun u v huv ↦ ?_⟩
  -- two elements with the same code are uniformly `c η`-close on `Ω`
  have hclose : ∀ x ∈ Ω, ‖rep u x - rep v x‖ ≤ c * η := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hΩcov hx)
    rw [mem_ball] at hxa
    have h1 := hcode u ⟨a, ha⟩
    have h2 := hcode v ⟨a, ha⟩
    rw [huv] at h1
    have h3 := hL _ (hrepS u) x hx a (htΩ ha)
    have h4 := hL _ (hrepS v) a (htΩ ha) x hx
    have hLa : L * dist x a ≤ |L| * η :=
      (le_abs_self L |> fun h ↦ mul_le_mul_of_nonneg_right h dist_nonneg).trans
        (mul_le_mul_of_nonneg_left hxa.le (abs_nonneg L))
    have hLa' : L * dist a x ≤ |L| * η := by rwa [dist_comm]
    rw [← dist_eq_norm]
    calc dist (rep u x) (rep v x)
        ≤ dist (rep u x) (rep u a) + dist (rep u a) (code v ⟨a, ha⟩) +
            dist ((code v ⟨a, ha⟩ : F)) (rep v a) + dist (rep v a) (rep v x) := by
          linarith [dist_triangle (rep u x) (rep u a) (code v ⟨a, ha⟩),
            dist_triangle (rep u x) (code v ⟨a, ha⟩ : F) (rep v a),
            dist_triangle (rep u x) (rep v a) (rep v x)]
      _ ≤ |L| * η + η + η + |L| * η := by
          rw [dist_comm (code v ⟨a, ha⟩ : F)]
          linarith
      _ = c * η := by ring
  have hae : ⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω)) =ᵐ[μ.restrict Ω]
      rep u - rep v := by
    filter_upwards [hrep u, hrep v] with x h2 h3
    rw [Pi.sub_apply, h2, h3, Pi.sub_apply]
  have hbound : eLpNorm (rep u - rep v) p (μ.restrict Ω) ≤
      μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (c * η) := by
    have hm := ((Lp.aestronglyMeasurable (u : Lp F p (μ.restrict Ω))).sub
      (Lp.aestronglyMeasurable (v : Lp F p (μ.restrict Ω)))).congr hae
    have := eLpNorm_le_of_ae_bound (p := p) (μ := μ.restrict Ω) (f := rep u - rep v)
      (C := c * η) hm (ae_restrict_of_forall_mem hΩm fun x hx ↦ hclose x hx)
    simpa [Measure.restrict_apply MeasurableSet.univ] using this
  rw [Lp.dist_def, eLpNorm_congr_ae hae]
  calc (eLpNorm (rep u - rep v) p (μ.restrict Ω)).toReal
      ≤ (μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (c * η)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (inv_nonneg.2 ENNReal.toReal_nonneg) hμ) ENNReal.ofReal_ne_top) hbound
    _ = C * (c * η) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ < ε := by nlinarith

end Discretization

/-! ### The compactness criterion -/

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Compactness criterion in `Lᵖ`**: let `Ω ⊆ E` be bounded and measurable, `r₀ > 0`, and `U` an
open set containing `K = cthickening r₀ Ω`. For `1 ≤ p < ∞`, `F` finite-dimensional and `M : ℝ`,
the `Lᵖ(Ω)`-classes of the functions `ψ ∈ C¹(U; F)` with `‖ψ‖_{Lᵖ(K)} ≤ M` and
`‖Dψ‖_{Lᵖ(K)} ≤ M` (operator norm) form a totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_contDiffOn (hp : p ≠ ∞) {Ω U : Set E}
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hU : IsOpen U) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΩU : cthickening r₀ Ω ⊆ U) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ ψ : E → F, ContDiffOn ℝ 1 ψ U ∧
      eLpNorm ψ p (μ.restrict (cthickening r₀ Ω)) ≤ ENNReal.ofReal M ∧
      eLpNorm (fderiv ℝ ψ) p (μ.restrict (cthickening r₀ Ω)) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] ψ} := by
  set K := cthickening r₀ Ω
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_cthickening hΩ.cthickening
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hμK : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hμΩ : μ Ω ≠ ∞ := (measure_mono (self_subset_cthickening Ω)).trans_lt hK.measure_lt_top |>.ne
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hμΩ
  have hp1 : 1 ≤ p := Fact.out
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε ↦ ?_
  -- the mollification scale
  set r : ℝ := min r₀ (ε / (2 * (|M| + 1)))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrM : r * |M| < ε := by
    have h1 : r * |M| ≤ r * (|M| + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h2 : r * (|M| + 1) ≤ ε / (2 * (|M| + 1)) * (|M| + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 : ε / (2 * (|M| + 1)) * (|M| + 1) = ε / 2 := by field_simp
    linarith
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφr : φ.rOut = r := rfl
  obtain ⟨Cρ, hCρ⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous
    (φ.continuous_normed (μ := μ))
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport_normed (μ := μ))
    (φ.contDiff_normed (n := 1)) one_ne_zero
  -- the `L¹` bound of `1_K ψ`
  set C₁ : ℝ := (ENNReal.ofReal M * μ K ^ (1 - 1 / p.toReal)).toReal
  have hL1 : ∀ ψ : E → F, ContDiffOn ℝ 1 ψ U →
      eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M →
      Integrable (K.indicator ψ) μ ∧ ∫ y, ‖K.indicator ψ y‖ ∂μ ≤ C₁ := by
    intro ψ hψ hψM
    have hψc : ContinuousOn ψ K := (hψ.mono hΩU).continuousOn
    have hint : Integrable (K.indicator ψ) μ :=
      (integrable_indicator_iff hKm).2 (hψc.integrableOn_compact hK)
    refine ⟨hint, ?_⟩
    rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by
        have := ENNReal.toReal_mono hp hp1
        simp only [ENNReal.toReal_one] at this
        rw [sub_nonneg, div_le_one (by linarith)]
        exact this) hμK)) ?_
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict K) hp1
      (hψc.aestronglyMeasurable hKm)
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.toReal_one, div_one] at h
    exact h.trans (by gcongr)
  -- the totally bounded family of mollifications
  set S : Set (E → F) := {h | ∃ ψ : E → F, ContDiffOn ℝ 1 ψ U ∧
    eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M ∧
    h = φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ}
  have hCρ0 : 0 ≤ Cρ := (norm_nonneg _).trans (hCρ 0)
  have hC₁ : 0 ≤ C₁ := ENNReal.toReal_nonneg
  have hT := totallyBounded_setOf_ae_eq_of_lipschitzOn (p := p) (μ := μ)
    (hΩ.isCompact_closure.totallyBounded.subset subset_closure) hΩm hμΩ S (B := Cρ * C₁)
    (L := Lρ * C₁)
    (fun h ⟨ψ, hψ, hψM, hh⟩ x _ ↦ by
      obtain ⟨hint, hle⟩ := hL1 ψ hψ hψM
      rw [hh]
      exact (norm_normed_convolution_le φ hint (fun y ↦ (le_abs_self _).trans (hCρ y)) x).trans
        (mul_le_mul_of_nonneg_left hle hCρ0))
    (fun h ⟨ψ, hψ, hψM, hh⟩ x _ y _ ↦ by
      obtain ⟨hint, hle⟩ := hL1 ψ hψ hψM
      rw [hh]
      refine (dist_normed_convolution_le_of_lipschitzWith φ hint hLρ x y).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle Lρ.val_nonneg) dist_nonneg)
  refine ⟨_, hT, fun u ⟨ψ, hψ, hψM, hDψM, hu⟩ ↦ ?_⟩
  obtain ⟨hint, -⟩ := hL1 ψ hψ hψM
  set h := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ
  have hhc : Continuous h :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
      hint.locallyIntegrable
  have hhm : MemLp h p (μ.restrict Ω) :=
    MemLp.of_bound hhc.aestronglyMeasurable (Cρ * C₁) (Eventually.of_forall fun x ↦
      (norm_normed_convolution_le φ hint (fun y ↦ (le_abs_self _).trans (hCρ y)) x).trans
        (mul_le_mul_of_nonneg_left (hL1 ψ hψ hψM).2 hCρ0))
  refine ⟨hhm.toLp h, ⟨h, ⟨ψ, hψ, hψM, rfl⟩, hhm.coeFn_toLp⟩, ?_⟩
  have hae : ⇑u - ⇑(hhm.toLp h) =ᵐ[μ.restrict Ω] ψ - h := by
    filter_upwards [hu, hhm.coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2, Pi.sub_apply]
  have hsmooth := eLpNorm_normed_convolution_indicator_sub_le (μ := μ) φ hp1 hp hΩm hK
    (cthickening_mono (min_le_left _ _) Ω) hU hΩU hψ
  rw [hφr] at hsmooth
  rw [Lp.dist_def, eLpNorm_congr_ae hae, eLpNorm_sub_comm]
  calc (eLpNorm (h - ψ) p (μ.restrict Ω)).toReal
      ≤ (ENNReal.ofReal r * ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (hsmooth.trans (by gcongr))
    _ ≤ r * |M| := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal']
        exact mul_le_mul_of_nonneg_left (max_le (le_abs_self M) (abs_nonneg M)) hr.le
    _ < ε := hrM

end Criterion

end PDEResLib

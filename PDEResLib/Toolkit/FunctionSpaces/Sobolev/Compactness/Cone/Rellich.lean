import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.Discretization
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Consequences

/-!
# The Rellich–Kondrachov theorem on bounded domains with the cone condition

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set with the cone condition (`PDEResLib.HasConeCondition`,
`Sobolev/Domains/Cone.lean`), `F` a finite-dimensional real normed space and `1 ≤ p < ∞`.
Bounded subsets of `W^{1,p}(Ω; F)` (no boundary condition) are relatively compact in
`Lᵖ(Ω; F)`. No convexity, extension operator or regularity of `∂Ω` beyond the cone condition is
used. Bounded convex open sets, balls and slit domains have the cone condition; so do bounded
Lipschitz domains (`HasLipschitzBoundary.hasConeCondition`); the Lipschitz versions, including
`p = ∞`, are in `Sobolev/Compactness/Lipschitz/`.

## Main results

* `PDEResLib.totallyBounded_setOf_memWkp_of_hasConeCondition`: the `Lᵖ(Ω)`-classes of the
  `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded
  subset of `Lᵖ(Ω; F)`.
* **Sequence form**: `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition`.
* **Operator form** (inner-product space `E`, bundled spaces):
  `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_hasConeCondition` and the bundled sequence form
  `PDEResLib.WkpSpace.exists_subseq_tendsto_toLp_of_hasConeCondition`.
* **Weak implies strong**: `PDEResLib.WkpSpace.tendsto_toLp_of_hasConeCondition_of_weak` (weak
  convergence in `W^{1,p}(Ω; F)` implies strong convergence in `Lᵖ(Ω; F)`),
  `PDEResLib.WkpSpace.tendsto_toLp_of_hasConeCondition_of_forall_dual` (bounded in `W^{1,p}`,
  weakly convergent in `Lᵖ`) and its Hilbert form
  `PDEResLib.WkpSpace.tendsto_toLp_of_hasConeCondition_of_inner`.

## Implementation notes

* **Cone averages.** By the cone condition and a finite net of axes
  (`PDEResLib.exists_finset_forall_coneConditionOn`), `Ω` is the union of the finitely many
  measurable sets `A_d = {x ∈ Ω | finiteCone x d h (θ/2) ⊆ Ω}`. On `A_d` the cone averages
  `A_ρ f` with axis `d` satisfy `‖f - A_ρ f‖_{Lᵖ(A_d)} ≤ ρ (1 + θ/2) ‖Df‖_{Lᵖ(Ω)}`
  (`PDEResLib.MemWkp.eLpNorm_sub_coneAverage_le`). For fixed `ρ`, they are uniformly bounded
  (`PDEResLib.enorm_coneAverage_le`) and uniformly equicontinuous on `A_d`
  (`PDEResLib.enorm_coneAverage_sub_le`) over bounded sets of `W^{1,p}(Ω)`; the latter uses a
  bound in `L^q(Ω)` for some `q > p`, from the Sobolev embedding
  `PDEResLib.HasConeCondition.exists_eLpNorm_le`. The piecewise discrete Arzelà–Ascoli lemma
  `PDEResLib.totallyBounded_of_forall_exists_equicontinuousOn` concludes.
* The compactness argument gives no explicit modulus; all statements are qualitative.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- Exponent bookkeeping: for `1 ≤ P` and `1 ≤ n` there is `Q > P` with `1/P - 1/n < 1/Q`. -/
theorem exists_exponent_gt_of_one_le {P n : ℝ} (hP : 1 ≤ P) (hn : 1 ≤ n) :
    ∃ Q : ℝ, P < Q ∧ 1 / P - 1 / n < 1 / Q := by
  have hP0 : 0 < P := by linarith
  have hn0 : 0 < n := by linarith
  have hn2 : 1 / (2 * n) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hn2' : 0 < 1 / (2 * n) := by positivity
  set t : ℝ := 1 / P * (1 - 1 / (2 * n))
  have hP1 : 0 < 1 / P := by positivity
  have ht : 0 < t := mul_pos hP1 (by linarith)
  refine ⟨1 / t, ?_, ?_⟩
  · rw [lt_one_div hP0 ht]
    simp only [t]
    nlinarith
  · rw [one_div_one_div]
    have e : 1 / P - t = 1 / P * (1 / (2 * n)) := by simp only [t]; ring
    have h1 : 1 / P ≤ 1 := by rw [div_le_one hP0]; exact hP
    have h2 : 1 / P * (1 / (2 * n)) < 1 / n := by
      calc 1 / P * (1 / (2 * n)) ≤ 1 * (1 / (2 * n)) :=
            mul_le_mul_of_nonneg_right h1 hn2'.le
        _ < 1 / n := by
            rw [one_mul, div_lt_div_iff₀ (by positivity) hn0]; linarith
    linarith

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded domains with the cone condition, total boundedness**: for
`Ω` bounded and open with the cone condition, `1 ≤ p < ∞`, `F` finite-dimensional and `M : ℝ`,
the `Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M`
form a totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_hasConeCondition (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  have hp1 : 1 ≤ p := Fact.out
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · refine (Set.Subsingleton.finite fun u _ v _ => Lp.ext
      (ae_restrict_of_forall_mem hΩm fun x hx => ?_)).totallyBounded
    rw [hΩe] at hx
    exact hx.elim
  obtain ⟨h, θ, hh, hθ, hc⟩ := id hΩ
  have hnt : Nontrivial E := by
    obtain ⟨d, hd, -⟩ := hc x₀ hx₀
    exact ⟨⟨d, 0, fun h0 => by simp [h0] at hd⟩⟩
  have hμΩ : μ Ω ≠ ∞ := hΩb.measure_lt_top.ne
  -- an exponent `q > p` with `W^{1,p}(Ω) ↪ L^q(Ω)`
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  obtain ⟨Q, hPQ, hQn⟩ := exists_exponent_gt_of_one_le hP
    (Nat.one_le_cast.2 (finrank_pos (R := ℝ) (M := E)))
  have hQ0 : 0 < Q := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal Q
  have hqQ : q.toReal = Q := ENNReal.toReal_ofReal hQ0.le
  have hpq : p ≤ q := by
    rw [← ENNReal.ofReal_toReal hp]; exact ENNReal.ofReal_le_ofReal hPQ.le
  have hq1 : 1 ≤ q := hp1.trans hpq
  obtain ⟨Cq, hCq, hemb⟩ := hΩ.exists_eLpNorm_le μ F hp1 hp hpq (by rwa [hqQ])
  set a : ℝ := 1 - 1 / q.toReal
  have ha : 0 < a := by
    simp only [a, hqQ, sub_pos]; rw [div_lt_one hQ0]; linarith
  -- the pieces
  obtain ⟨D, hD1, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  set r : ℝ := θ / 2
  have hr : 0 < r := half_pos hθ
  set A : E → Set E := fun d => (Ω : Set E) ∩ {x | finiteCone x d h r ⊆ Ω}
  have hAm : ∀ d ∈ D, MeasurableSet (A d) := fun d _ =>
    hΩm.inter (isClosed_setOf_finiteCone_subset (Ω : Set E) d h r).measurableSet
  have hAt : ∀ d ∈ D, TotallyBounded (A d) := fun d _ =>
    (hΩb.isCompact_closure.totallyBounded.subset subset_closure).subset inter_subset_left
  have hAΩ : ∀ d ∈ D, A d ⊆ Ω := fun d _ => inter_subset_left
  have hΩA : (Ω : Set E) ⊆ ⋃ d ∈ D, A d := fun x hx => by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hD Ω Ω h hc hx)
    exact mem_iUnion₂.2 ⟨d, hd, hx, hxd⟩
  refine totallyBounded_of_forall_exists_equicontinuousOn hμΩ D hAm hAt hAΩ hΩA fun ε hε => ?_
  -- the scale `ρ` of the averages
  set M' : ℝ := |M| + 1
  have hM' : 0 < M' := by positivity
  have hMM' : ENNReal.ofReal M ≤ ENNReal.ofReal M' :=
    ENNReal.ofReal_le_ofReal ((le_abs_self M).trans (by linarith))
  set ρ : ℝ := min (h / 2) (ε / ((1 + r) * M'))
  have hρ : 0 < ρ := lt_min (half_pos hh) (by positivity)
  have hρh : ρ < h := (min_le_left _ _).trans_lt (half_lt_self hh)
  have hρε : ρ * (1 + r) * M' ≤ ε := by
    have h1 : ρ ≤ ε / ((1 + r) * M') := min_le_right _ _
    calc ρ * (1 + r) * M' = ρ * ((1 + r) * M') := by ring
      _ ≤ ε / ((1 + r) * M') * ((1 + r) * M') := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε := by field_simp
  -- the measure of the averaging balls does not depend on the axis
  set mB : ℝ≥0∞ := ENNReal.ofReal (μ.real (ball (0 : E) 1) * (ρ * r) ^ finrank ℝ E)
  have hmB : ∀ d : E, μ (coneBall d r ρ) = mB := fun d => measure_coneBall μ d hr hρ
  have hmB0 : mB ≠ 0 := by rw [← hmB 0]; exact measure_coneBall_ne_zero μ 0 hr hρ
  have hmBt : mB ≠ ∞ := ENNReal.ofReal_ne_top
  -- the uniform bound and the modulus of continuity
  set K : ℝ := (mB⁻¹ ^ (1 / p.toReal) * ENNReal.ofReal M').toReal
  have hKt : mB⁻¹ ^ (1 / p.toReal) * ENNReal.ofReal M' ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.2 hmB0)) ENNReal.ofReal_ne_top
  set L : ℝ≥0∞ := mB⁻¹ * (2 * (Cq * (ENNReal.ofReal M' + ENNReal.ofReal M')))
  have hLt : L ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hmB0) (by finiteness)
  have htend : Tendsto (fun t => L * μ (ball (0 : E) (ρ * r) \ ball 0 (ρ * r - t)) ^ a)
      (𝓝[>] 0) (𝓝 (L * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hLt)
    have hc0 := (ENNReal.continuous_rpow_const (y := a)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos ha] at hc0
    exact hc0.comp (tendsto_measure_ball_diff_ball μ (ρ * r))
  rw [mul_zero] at htend
  obtain ⟨δ, hδε, hδ⟩ := ((htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
    self_mem_nhdsWithin).exists
  refine ⟨K, δ, hδ, fun u hu => ?_⟩
  obtain ⟨f, hf, hfM, hDfM, hu⟩ := hu
  -- a strongly measurable representative
  set g : E → F := hf.memLp.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ.restrict Ω] g := hf.memLp.aestronglyMeasurable.ae_eq_mk
  have hgs : StronglyMeasurable g := hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hg : MemWkp μ Ω p 1 g := hf.congr_ae hfg
  have hgM : eLpNorm g p (μ.restrict Ω) ≤ ENNReal.ofReal M' := by
    rw [← eLpNorm_congr_ae hfg]; exact hfM.trans hMM'
  have hDgM : eLpNorm (weakFDeriv μ Ω g) p (μ.restrict Ω) ≤ ENNReal.ofReal M' := by
    rw [← eLpNorm_congr_ae (weakFDeriv_congr_ae hfg),
      ← eLpNormWithoutMeasurability_eq (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
      eLpNorm_weakFDeriv,
      eLpNormWithoutMeasurability_eq (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable]
    exact hDfM.trans hMM'
  have hgq : eLpNorm g q (μ.restrict Ω) ≤ Cq * (ENNReal.ofReal M' + ENNReal.ofReal M') :=
    (hemb g hg).trans (by gcongr)
  have hgqm : MemLp g q (μ.restrict Ω) :=
    hgq.trans_lt (by finiteness)
  refine ⟨fun d => coneAverage μ g d r ρ, fun d hd => ?_⟩
  have hxU : ∀ x ∈ A d, ∀ y ∈ coneBall d r ρ, x + y ∈ Ω := fun x hx y hy =>
    hx.2 (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)
  refine ⟨(stronglyMeasurable_coneAverage hgs d r ρ).aestronglyMeasurable, fun x hx => ?_,
    fun x hx y hy hxy => ?_, ?_⟩
  · -- the uniform bound
    have hb := enorm_coneAverage_le hr hρ (hxU x hx) (integrableOn_comp_add_of_memLp hgs hp1
      hg.memLp (measure_coneBall_ne_top μ d r ρ) (hxU x hx)) hp1 hp
    rw [hmB, eLpNormWithoutMeasurability_eq hg.memLp.aestronglyMeasurable] at hb
    refine (ENNReal.ofReal_le_iff_le_toReal hKt).1 ?_
    rw [ofReal_norm]
    exact hb.trans (by gcongr)
  · -- the modulus of continuity
    have hm := enorm_coneAverage_sub_le hgs hr hρ (hxU x hx) (hxU y hy) hq1 hgqm hxy.le
    rw [hmB] at hm
    have hm' : ‖coneAverage μ g d r ρ x - coneAverage μ g d r ρ y‖ₑ < ENNReal.ofReal ε := by
      refine (hm.trans ?_).trans_lt hδε
      rw [show L * μ (ball (0 : E) (ρ * r) \ ball 0 (ρ * r - δ)) ^ a =
        mB⁻¹ * (2 * (Cq * (ENNReal.ofReal M' + ENNReal.ofReal M')) *
          μ (ball (0 : E) (ρ * r) \ ball 0 (ρ * r - δ)) ^ a) by simp only [L]; ring]
      gcongr
    rw [dist_eq_norm]
    rw [← ofReal_norm] at hm'
    exact ((ENNReal.ofReal_lt_ofReal_iff hε).1 hm').le
  · -- the approximation
    have happ := hg.eLpNorm_sub_coneAverage_le μ F hp1 hp hr hρ hρh (hAm d hd) (hAΩ d hd)
      fun x hx => hx.2
    rw [hD1 d hd] at happ
    have hug : ⇑u =ᵐ[μ.restrict (A d)] g :=
      ae_restrict_of_ae_restrict_of_subset (hAΩ d hd) (hu.trans hfg)
    rw [eLpNorm_congr_ae (hug.sub EventuallyEq.rfl)]
    refine happ.trans ?_
    calc ENNReal.ofReal (ρ * (1 + r)) * eLpNorm (weakFDeriv μ Ω g) p (μ.restrict Ω)
        ≤ ENNReal.ofReal (ρ * (1 + r)) * ENNReal.ofReal M' := by gcongr
      _ = ENNReal.ofReal (ρ * (1 + r) * M') := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hρε

/-- **Rellich–Kondrachov on bounded domains with the cone condition, sequence form**: for `Ω`
bounded and open with the cone condition, `1 ≤ p < ∞` and `F` finite-dimensional, a sequence
`fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence
converging in `Lᵖ(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition (μ := μ) (F := F) hp hΩ hΩb M)
    (fun n => (hf n).memLp) fun n => ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

end Unbundled

/-! ### The bundled spaces -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded domains with the cone condition, operator form**: for `Ω`
bounded and open with the cone condition, `1 ≤ p < ∞` and `F` finite-dimensional, the inclusion
`W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WkpSpace.isCompactOperator_toLpCLM_of_hasConeCondition (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F) :=
  WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition hp hΩ hΩb)

/-- **Rellich–Kondrachov on bounded domains with the cone condition, bundled sequence form**:
for `Ω` bounded and open with the cone condition, `1 ≤ p < ∞` and `F` finite-dimensional, every
bounded sequence of `W^{1,p}(Ω; F)` has a subsequence whose classes converge in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.exists_subseq_tendsto_toLp_of_hasConeCondition (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).toLp) atTop (𝓝 a) :=
  WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition hp hΩ hΩb) u hC

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W^{1,p}` is strong** on bounded domains
with the cone condition: for `1 ≤ p < ∞` and `F` finite-dimensional, a bounded sequence of
`W^{1,p}(Ω; F)` whose classes converge to `a` weakly in `Lᵖ(Ω; F)` converges to `a` in
`Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasConeCondition_of_forall_dual (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n => ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition hp hΩ hΩb) u hC a hweak

/-- **Weak convergence in `W^{1,p}(Ω)` implies strong convergence in `Lᵖ(Ω)`** on bounded domains
with the cone condition: for `1 ≤ p < ∞` and `F` finite-dimensional, if `ℓ (uₙ) → ℓ (v)` for every
continuous linear functional `ℓ` on `W^{1,p}(Ω; F)`, then `uₙ → v` in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasConeCondition_of_weak (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) (v : WkpSpace μ Ω p 1 F)
    (hweak : ∀ ℓ : StrongDual ℝ (WkpSpace μ Ω p 1 F),
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 v.toLp) :=
  WkpSpace.tendsto_toLp_of_weak_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition hp hΩ hΩb) u v hweak

end Bundled

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- **Weak convergence in `L²` of a bounded sequence of `H¹` is strong** on bounded domains with
the cone condition: for a finite-dimensional inner-product space `F`, a bounded sequence `uₙ` of
`H¹(Ω; F)` with `⟪uₙ, g⟫_{L²} → ⟪a, g⟫_{L²}` for every `g ∈ L²(Ω; F)` converges to `a` in
`L²(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasConeCondition_of_inner (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : ℕ → WkpSpace μ Ω 2 1 F) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F 2 (μ.restrict Ω))
    (hweak : ∀ g : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n => inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition ENNReal.ofNat_ne_top hΩ hΩb) u hC a hweak

end Hilbert

end PDEResLib

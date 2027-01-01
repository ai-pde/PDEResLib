import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Criteria.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp

/-!
# The Rellich–Kondrachov theorem on bounded domains with the cone condition

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set with the cone condition (`PDEResLib.HasConeCondition`,
`Sobolev/Domains/Cone/Basic.lean`), `F` a finite-dimensional real normed space and `1 ≤ p < ∞`.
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

* **Higher integrability.** The Sobolev embedding `PDEResLib.HasConeCondition.exists_eLpNorm_le`
  bounds `W^{1,p}(Ω)` in `L^q(Ω)` for some `q > p`. By Hölder's inequality the `Lᵖ` norms over
  `Ω \ K` are uniformly small for a large compact `K ⊆ Ω`, and a cutoff reduces to the theorem on
  `W₀^{1,p}(Ω)` (`PDEResLib.totallyBounded_setOf_memWkp_of_eLpNorm_le`).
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
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · refine (Set.Subsingleton.finite fun u _ v _ ↦ Lp.ext
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)).totallyBounded
    exact (hΩe.subset hx).elim
  have hnt : Nontrivial E := by
    obtain ⟨h, θ, -, -, hc⟩ := id hΩ
    obtain ⟨d, hd, -⟩ := hc x₀ hx₀
    exact ⟨⟨d, 0, norm_ne_zero_iff.1 (hd ▸ one_ne_zero)⟩⟩
  have hp1 : 1 ≤ p := Fact.out
  -- an exponent `q > p` with `W^{1,p}(Ω) ↪ L^q(Ω)`
  obtain ⟨Q, hPQ, hQn⟩ := exists_exponent_gt_of_one_le (by simpa using ENNReal.toReal_mono hp hp1)
    (Nat.one_le_cast.2 (finrank_pos (R := ℝ) (M := E)))
  have hpq : p < ENNReal.ofReal Q := (ENNReal.lt_ofReal_iff_toReal_lt hp).2 hPQ
  obtain ⟨C, hC, hemb⟩ := hΩ.exists_eLpNorm_le μ F hp1 hp hpq.le
    (by rwa [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans hPQ.le)])
  refine (totallyBounded_setOf_memWkp_of_eLpNorm_le hp hΩb M hpq
    (C := C * (ENNReal.ofReal M + ENNReal.ofReal M)) (by finiteness)).subset
      fun u hu ↦ ?_
  obtain ⟨f, hf, h1, h2, hu⟩ := hu
  refine ⟨f, hf, h1, h2, (hemb f hf).trans ?_, hu⟩
  rw [eLpNorm_weakFDeriv]
  gcongr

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
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition (μ := μ) (F := F) hp hΩ hΩb M)
    (fun n ↦ (hf n).memLp) fun n ↦ ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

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
      Tendsto (fun n ↦ (u (φ n)).toLp) atTop (𝓝 a) :=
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
      Tendsto (fun n ↦ ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition hp hΩ hΩb) u hC a hweak

/-- **Weak convergence in `W^{1,p}(Ω)` implies strong convergence in `Lᵖ(Ω)`** on bounded domains
with the cone condition: for `1 ≤ p < ∞` and `F` finite-dimensional, if `ℓ (uₙ) → ℓ (v)` for every
continuous linear functional `ℓ` on `W^{1,p}(Ω; F)`, then `uₙ → v` in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasConeCondition_of_weak (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) (v : WkpSpace μ Ω p 1 F)
    (hweak : ∀ ℓ : StrongDual ℝ (WkpSpace μ Ω p 1 F),
      Tendsto (fun n ↦ ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 v.toLp) :=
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
      Tendsto (fun n ↦ inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasConeCondition ENNReal.ofNat_ne_top hΩ hΩb) u hC a hweak

end Hilbert

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.ConvexLq

/-!
# Compactness criteria: extensions, bounded supports and Lipschitz representatives

Three domain-independent forms of the Rellich–Kondrachov theorem, reduced to the theorem on balls
(`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`) and to the discrete Arzelà–Ascoli
lemma (`PDEResLib.totallyBounded_setOf_ae_eq_of_lipschitzOn`). Throughout, `E` is a
finite-dimensional real normed space with an additive Haar measure `μ`, `F` a finite-dimensional
real normed space and `1 ≤ p < ∞`.

## Main results

* `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_extension`,
  `PDEResLib.totallyBounded_setOf_memWkp_of_extension`: **compactness from an extension
  property**. If `Ω` is bounded and every `f ∈ W^{1,p}(Ω; F)` has an extension `g ∈ W^{1,p}(E; F)`
  with `‖g‖_{W^{1,p}(E)} ≤ C ‖f‖_{W^{1,p}(Ω)}`, then bounded sets of `W^{1,p}(Ω; F)` are relatively
  compact in `Lᵖ(Ω; F)`. No extension operator is constructed here: the extension property is a
  hypothesis.
* `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_ae_eq_zero`: a sequence bounded in
  `W^{1,p}(E; F)` whose members vanish outside a fixed bounded set has a subsequence converging
  in `Lᵖ(E; F)`.
* `PDEResLib.totallyBounded_setOf_ae_eq_of_lipschitzOn_of_dist_lt`: the discrete Arzelà–Ascoli
  lemma for functions which are only **locally** uniformly Lipschitz (`dist x y < r`), for every
  exponent `p`, including `p = ∞`: the compactness of `W^{1,∞}(Ω) → L^∞(Ω)` for domains whose
  `W^{1,∞}` functions have uniformly bounded and locally uniformly Lipschitz representatives.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
/-- Restriction of a function of `W^{1,p}(E; F)` to a ball, with the bounds. -/
private theorem MemWkp.restrict_ball_bounds {g : E → F} (hg : MemWkp μ ⊤ p 1 g) (R : ℝ) :
    MemWkp μ ⟨ball 0 R, isOpen_ball⟩ p 1 g ∧
      eLpNorm g p (μ.restrict (ball 0 R)) ≤ eLpNorm g p μ ∧
      eLpNorm (weakIteratedFDeriv μ ⟨ball 0 R, isOpen_ball⟩ 1 g) p (μ.restrict (ball 0 R)) ≤
        eLpNorm (weakIteratedFDeriv μ ⊤ 1 g) p μ := by
  refine ⟨hg.mono_set le_top, eLpNorm_mono_measure _ Measure.restrict_le_self, ?_⟩
  exact (eLpNorm_congr_ae (hg.weakIteratedFDeriv_mono_set_ae_eq (Ω' := ⟨ball 0 R, isOpen_ball⟩)
    le_top le_rfl)).le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **Rellich–Kondrachov from an extension property, sequence form**: let `Ω` be bounded, open,
`1 ≤ p < ∞`, `F` finite-dimensional, and assume that every `f ∈ W^{1,p}(Ω; F)` has an extension
`g ∈ W^{1,p}(E; F)`, `g = f` a.e. on `Ω`, with
`‖g‖_{Lᵖ} + ‖Dg‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, `C < ∞`. Then every sequence bounded in
`W^{1,p}(Ω; F)` has a subsequence converging in `Lᵖ(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_extension (hp : p ≠ ∞)
    (hΩb : Bornology.IsBounded (Ω : Set E)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hext : ∀ f : E → F, MemWkp μ Ω p 1 f → ∃ g : E → F, MemWkp μ ⊤ p 1 g ∧
      g =ᵐ[μ.restrict Ω] f ∧ eLpNorm g p μ + eLpNorm (weakIteratedFDeriv μ ⊤ 1 g) p μ ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)))
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) := by
  choose g hg hgf hgC using fun n => hext (f n) (hf n)
  obtain ⟨R, hR⟩ := hΩb.subset_ball 0
  set B : Opens E := ⟨ball 0 R, isOpen_ball⟩
  set M' : ℝ := (C * (ENNReal.ofReal M + ENNReal.ofReal M)).toReal
  have hM' : ENNReal.ofReal M' = C * (ENNReal.ofReal M + ENNReal.ofReal M) :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC (by simp))
  have hbound : ∀ n, eLpNorm (g n) p μ + eLpNorm (weakIteratedFDeriv μ ⊤ 1 (g n)) p μ ≤
      ENNReal.ofReal M' := fun n => (hgC n).trans (by rw [hM']; gcongr; exacts [hfM n, hDfM n])
  have hB := fun n => (hg n).restrict_ball_bounds (μ := μ) R
  obtain ⟨h, φ, hφ, hh, hlim⟩ := MemWkp.exists_subseq_tendsto_eLpNorm_of_convex (Ω := B) hp
    (convex_ball 0 R) isBounded_ball (fun n => (hB n).1)
    (fun n => (hB n).2.1.trans (le_self_add.trans (hbound n)))
    (fun n => (hB n).2.2.trans (le_add_self.trans (hbound n)))
  refine ⟨h, φ, hφ, hh.mono_measure (Measure.restrict_mono hR le_rfl), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  rw [← eLpNorm_congr_ae ((hgf (φ n)).sub (EventuallyEq.refl _ h))]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hR le_rfl)

/-- **Rellich–Kondrachov from an extension property, total boundedness**: under the hypotheses of
`MemWkp.exists_subseq_tendsto_eLpNorm_of_extension`, the `Lᵖ(Ω)`-classes of the
`f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset of
`Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_extension (hp : p ≠ ∞)
    (hΩb : Bornology.IsBounded (Ω : Set E)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hext : ∀ f : E → F, MemWkp μ Ω p 1 f → ∃ g : E → F, MemWkp μ ⊤ p 1 g ∧
      g =ᵐ[μ.restrict Ω] f ∧ eLpNorm g p μ + eLpNorm (weakIteratedFDeriv μ ⊤ 1 g) p μ ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)))
    (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  refine totallyBounded_of_forall_exists_cauchySeq fun u hu => ?_
  choose f hf hfM hDfM hu using hu
  obtain ⟨g, φ, hφ, hg, hlim⟩ :=
    MemWkp.exists_subseq_tendsto_eLpNorm_of_extension hp hΩb hC hext hf hfM hDfM
  refine ⟨φ, hφ, (?_ : Tendsto (u ∘ φ) atTop (𝓝 (hg.toLp g))).cauchySeq⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hu (φ n), hg.coeFn_toLp] with x h1 h2
  simp [h1, h2]

/-- **Rellich–Kondrachov for functions with bounded supports**: for `1 ≤ p < ∞` and `F`
finite-dimensional, a sequence bounded in `W^{1,p}(E; F)` whose members vanish a.e. outside a
fixed bounded set `K` has a subsequence converging in `Lᵖ(E; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_ae_eq_zero (hp : p ≠ ∞) {K : Set E}
    (hK : Bornology.IsBounded K) {f : ℕ → E → F} (hf : ∀ n, MemWkp μ ⊤ p 1 (f n))
    (hfK : ∀ n, ∀ᵐ x ∂μ, x ∉ K → f n x = 0) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ ⊤ 1 (f n)) p μ ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p μ ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p μ) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.subset_ball 0
  set B : Opens E := ⟨ball 0 R, isOpen_ball⟩
  have hB := fun n => (hf n).restrict_ball_bounds (μ := μ) R
  obtain ⟨h, φ, hφ, hh, hlim⟩ := MemWkp.exists_subseq_tendsto_eLpNorm_of_convex (Ω := B) hp
    (convex_ball 0 R) isBounded_ball (fun n => (hB n).1) (fun n => (hB n).2.1.trans (hfM n))
    (fun n => (hB n).2.2.trans (hDfM n))
  have hBm : MeasurableSet (ball (0 : E) R) := measurableSet_ball
  refine ⟨(ball (0 : E) R).indicator h, φ, hφ, (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 hh, ?_⟩
  refine hlim.congr fun n => (eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet).symm.trans
    (eLpNorm_congr_ae ?_)
  filter_upwards [hfK (φ n)] with x hx
  by_cases hxB : x ∈ ball (0 : E) R
  · simp [hxB]
  · simp [hxB, hx (fun h => hxB (hR h))]

end Sobolev

/-! ### Locally Lipschitz representatives -/

section Lipschitz

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  {F : Type*} [NormedAddCommGroup F] [ProperSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Discrete Arzelà–Ascoli for locally Lipschitz families**: on a totally bounded set `Ω` of
finite measure, the `Lᵖ(Ω)`-classes (any `1 ≤ p ≤ ∞`) of a family `S` of functions with values in
a proper space which are uniformly bounded (`‖h x‖ ≤ B`) and locally uniformly Lipschitz
(`dist (h x) (h y) ≤ L dist x y` for `dist x y < r`, `r > 0`) on `Ω` form a totally bounded
subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_ae_eq_of_lipschitzOn_of_dist_lt {Ω : Set α} (hΩ : TotallyBounded Ω)
    (hΩm : MeasurableSet Ω) (hμ : μ Ω ≠ ∞) {B L r : ℝ} (hr : 0 < r) (S : Set (α → F))
    (hB : ∀ h ∈ S, ∀ x ∈ Ω, ‖h x‖ ≤ B)
    (hL : ∀ h ∈ S, ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < r → dist (h x) (h y) ≤ L * dist x y) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ h ∈ S, u =ᵐ[μ.restrict Ω] h} := by
  refine totallyBounded_setOf_ae_eq_of_lipschitzOn hΩ hΩm hμ (L := max L (2 * B / r)) S hB
    fun h hh x hx y hy => ?_
  rcases lt_or_ge (dist x y) r with hxy | hxy
  · exact (hL h hh x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB h hh x hx)
    calc dist (h x) (h y) ≤ ‖h x‖ + ‖h y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hB h hh x hx, hB h hh y hy]
      _ = 2 * B / r * r := by field_simp
      _ ≤ 2 * B / r * dist x y := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ ≤ max L (2 * B / r) * dist x y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end Lipschitz

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Potential
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.StarShaped
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# `L^q` bounds and the Rellich–Kondrachov theorem into `L^q` on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, `Ω ⊆ E`
a bounded convex open set and `1 ≤ p < ∞`. For every `q` with `1/p - 1/n < 1/q` (that is
`q < p* = np/(n - p)` if `p < n`, and every `q < ∞` if `p ≥ n`):

* `W^{1,p}(Ω; F) ⊆ L^q(Ω; F)` with `‖f‖_{L^q(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, `F` any real
  Banach space, the constant depending on `Ω` only through bounds on its diameter and from below
  on its measure;
* bounded sets of `W^{1,p}(Ω; F)` are relatively compact in `L^q(Ω; F)` (`F` finite-dimensional).

## Main results

* `PDEResLib.MemWkp.eLpNorm_le_of_forall_contDiff_of_convex`: bounds
  `‖φ‖_{L^q(Ω)} ≤ a ‖φ‖_{Lᵖ(Ω)} + b ‖Dφ‖_{Lᵖ(Ω)}` for smooth `φ` extend to `W^{1,p}(Ω)`.
* `PDEResLib.exists_eLpNorm_le_of_convex`: the `L^q` bound, uniformly over convex sets of
  diameter `≤ D` and measure `≥ m`; `PDEResLib.exists_eLpNorm_le_of_convex_of_isBounded` (one set),
  `PDEResLib.MemWkp.memLp_of_convex` (membership), `PDEResLib.exists_eLpNorm_le_ball` (balls of a
  fixed radius, uniformly in the centre).
* `PDEResLib.tendsto_eLpNorm_zero_of_interpolate`: convergence by interpolation between `Lᵖ` and
  a bound in `L^q`.
* `PDEResLib.totallyBounded_of_forall_exists_cauchySeq`: a set in which every sequence has a
  Cauchy subsequence is totally bounded.
* **Domain-independent reductions**:
  `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_compact_of_lt` (the `Lᵖ` Rellich theorem
  and `Lˢ` bounds, `q < s`, give the `L^q` one),
  `PDEResLib.totallyBounded_setOf_memWkp_of_exists_subseq_tendsto` (sequence form to total
  boundedness), and in the bundled spaces `PDEResLib.WkpSpace.exists_eLpNorm_le_enorm_of_le`
  (`‖u‖_{L^q} ≤ C ‖u‖_{W^{k,p}}` for `q ≤ p`, `μ Ω < ∞`) and
  `PDEResLib.WkpSpace.exists_isCompactOperator_of_totallyBounded` (a compact operator
  `W^{1,p}(Ω) → L^q(Ω)`). The cone-condition and Lipschitz instances are in
  `Cone/RellichLq.lean` and `Lipschitz/RellichLq.lean`.
* `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex_of_lt`,
  `PDEResLib.totallyBounded_setOf_memWkp_of_convex_of_lt`,
  `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_ball_of_lt`: **Rellich–Kondrachov into `L^q`**.

## Implementation notes

* The `L^q` bound comes from the potential estimate (`Sobolev/Compactness/Potential.lean`)
  for smooth functions, which are dense in `W^{1,p}(Ω)` up to the boundary on convex sets
  (`MemWkp.exists_testFunction_tendsto_of_convex`), and Fatou's lemma. No extension operator is
  used. The critical exponent `q = p*` is in `Sobolev/Compactness/ConvexSobolev.lean`.
* Compactness into `L^q` interpolates the `Lᵖ` convergence of a subsequence
  (`MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`) with a uniform bound in `Lˢ`, `q < s < p*`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p q : ℝ≥0∞}

/-! ### Passing to the limit along smooth approximations -/

/-- **Bounds for smooth functions extend to `W^{1,p}(Ω; F)` on bounded convex sets**
(`1 ≤ p < ∞`): if every `C¹` function `φ` with compact support satisfies
`‖φ‖_{L^q(Ω)} ≤ a ‖φ‖_{Lᵖ(Ω)} + b ‖Dφ‖_{Lᵖ(Ω)}` (`a, b < ∞`), then so does every
`f ∈ W^{1,p}(Ω; F)`, with its weak differential. -/
theorem MemWkp.eLpNorm_le_of_forall_contDiff_of_convex {f : E → F} (hf : MemWkp μ Ω p 1 f)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : ∀ φ : E → F, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ q (μ.restrict Ω) ≤ a * eLpNorm φ p (μ.restrict Ω) +
        b * eLpNorm (fderiv ℝ φ) p (μ.restrict Ω)) :
    eLpNorm f q (μ.restrict Ω) ≤ a * eLpNorm f p (μ.restrict Ω) +
      b * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto_of_convex hp hp' hΩb hΩc
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set ν := μ.restrict Ω
  have hfL : MemLp f p ν := memWkp_zero_iff.1 (hf.of_le zero_le_one)
  have hDf : MemLp (weakIteratedFDeriv μ Ω 1 f) p ν := hf.memLp_weakIteratedFDeriv le_rfl
  have hφc : ∀ n, Continuous (φ n : E → F) := fun n =>
    (φ n).contDiff.continuous
  -- the zeroth and first derivatives converge
  have h0 : Tendsto (fun n => eLpNorm ((φ n : E → F) - f) p ν) atTop (𝓝 0) := by
    refine (hφ 0 zero_le_one).congr fun n => eLpNorm_congr_norm_ae
      ((aestronglyMeasurable_iteratedFDeriv_testFunction (φ n) 0 ν).sub
        (hf.memLp_weakIteratedFDeriv zero_le_one).aestronglyMeasurable)
      ((hφc n).aestronglyMeasurable.sub hfL.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Pi.sub_apply, weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map, Pi.sub_apply]
  have h1 := hφ 1 le_rfl
  -- the right-hand side converges
  set B : ℕ → ℝ≥0∞ := fun n => a * (eLpNorm ((φ n : E → F) - f) p ν + eLpNorm f p ν) +
    b * (eLpNorm (fun x => iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ Ω 1 f x) p ν +
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν) with hBdef
  have hB : Tendsto B atTop
      (𝓝 (a * eLpNorm f p ν + b * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν)) := by
    have e0 := h0.add (tendsto_const_nhds (x := eLpNorm f p ν))
    have e1 := h1.add (tendsto_const_nhds (x := eLpNorm (weakIteratedFDeriv μ Ω 1 f) p ν))
    rw [zero_add] at e0 e1
    exact (ENNReal.Tendsto.const_mul e0 (Or.inr ha)).add
      (ENNReal.Tendsto.const_mul e1 (Or.inr hb))
  have hbound : ∀ n, eLpNorm (φ n) q ν ≤ B n := by
    intro n
    refine (h (φ n) ((φ n).contDiff.of_le (by exact_mod_cast le_top))
      (φ n).hasCompactSupport).trans (add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_))
    · exact eLpNorm_le_eLpNorm_sub_add (hφc n).aestronglyMeasurable hfL.aestronglyMeasurable hp
    · rw [show eLpNorm (fderiv ℝ (φ n)) p ν = eLpNorm (iteratedFDeriv ℝ 1 (φ n)) p ν from
        eLpNorm_congr_norm_ae (((φ n).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
          (aestronglyMeasurable_iteratedFDeriv_testFunction (φ n) 1 ν)
          (Eventually.of_forall fun x => (norm_iteratedFDeriv_one _).symm)]
      exact eLpNorm_le_eLpNorm_sub_add
        (aestronglyMeasurable_iteratedFDeriv_testFunction (φ n) 1 ν) hDf.aestronglyMeasurable hp
  -- the left-hand side: Fatou along an a.e. convergent subsequence
  have hTIM : TendstoInMeasure ν (fun n => (φ n : E → F)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 h0
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  calc eLpNorm f q ν ≤ atTop.liminf fun n => eLpNorm (φ (ns n)) q ν :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hφc (ns n)).aestronglyMeasurable) _
          hfL.aestronglyMeasurable hae
    _ ≤ atTop.liminf fun n => B (ns n) :=
        liminf_le_liminf (Eventually.of_forall fun n => hbound _)
    _ = _ := (hB.comp hns.tendsto_atTop).liminf_eq

/-! ### `L^q` bounds on convex sets -/

/-- Exponent bookkeeping: for `1 ≤ P ≤ Q` with `1/P - 1/n < 1/Q`, the exponent `R` with
`1/P + 1/R = 1 + 1/Q` satisfies `1 ≤ R` and `(n - 1) R < n`. -/
private theorem exists_inv_add_inv_eq_one_add_inv {P Q : ℝ} {n : ℕ} (hP : 1 ≤ P) (hPQ : P ≤ Q)
    (hPQn : P⁻¹ - (n : ℝ)⁻¹ < Q⁻¹) :
    0 < n ∧ ∃ R : ℝ, 1 ≤ R ∧ 1 / P + 1 / R = 1 + 1 / Q ∧ ((n : ℝ) - 1) * R < n := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQP : Q⁻¹ ≤ P⁻¹ := inv_anti₀ hP0 hPQ
  have hP1 : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  have hQpos : 0 < Q⁻¹ := inv_pos.2 hQ0
  set t := 1 + Q⁻¹ - P⁻¹ with ht
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hn : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [this, inv_zero, sub_zero] at hPQn
    linarith
  refine ⟨by exact_mod_cast hn, t⁻¹, (one_le_inv₀ ht0).2 ht1, ?_, ?_⟩
  · rw [one_div (t⁻¹), inv_inv, ht]; ring
  · rw [← div_eq_mul_inv, div_lt_iff₀ ht0, ht]
    have : n * (P⁻¹ - Q⁻¹) < 1 := by
      have h' : P⁻¹ - Q⁻¹ < (n : ℝ)⁻¹ := by linarith
      calc (n : ℝ) * (P⁻¹ - Q⁻¹) < n * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left h' hn
        _ = 1 := mul_inv_cancel₀ hn.ne'
    nlinarith

/-- **`L^q` bound on convex sets, uniform form**: let `1 ≤ p ≤ q < ∞` with
`1/p - 1/n < 1/q`, `n = dim E` (that is, `q < p* = np/(n - p)` if `p < n`, any `q` if `p ≥ n`).
For every `D` and `m > 0` there is `C < ∞` such that
`‖f‖_{L^q(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every convex open set `Ω` of diameter at most
`D` and measure at least `m`, and every `f ∈ W^{1,p}(Ω; F)`, for any Banach space `F`. -/
theorem exists_eLpNorm_le_of_convex (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Ω : Opens E, Convex ℝ (Ω : Set E) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) → m ≤ μ Ω → ∀ f : E → F, MemWkp μ Ω p 1 f →
        eLpNorm f q (μ.restrict Ω) ≤ C * (eLpNorm f p (μ.restrict Ω) +
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  set P := p.toReal with hPdef
  set Q := q.toReal with hQdef
  have hP : 1 ≤ P := by simpa using ENNReal.toReal_mono hp' hp
  have hPQ : P ≤ Q := ENNReal.toReal_mono hq hpq
  obtain ⟨hn, R, hR1, hrel, hRn⟩ := exists_inv_add_inv_eq_one_add_inv hP hPQ hpqn
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set D' := max D 1 with hD'
  have hD'0 : 0 < D' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K := eLpNorm ((closedBall (0 : E) D').indicator fun w => ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)))
    (ENNReal.ofReal R) μ with hK
  have hKt : K ≠ ∞ := (eLpNorm_indicator_closedBall_enorm_rpow_lt_top μ D' (by linarith) hRn).ne
  set c := ENNReal.ofReal (D' ^ finrank ℝ E / finrank ℝ E) with hc
  have hs : 0 ≤ 1 / P - 1 / Q := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) hPQ
  have hneg : 1 / Q - 1 / P = -(1 / P - 1 / Q) := by ring
  -- monotonicity of the constants in the measure of `Ω`
  have hpow : ∀ {a : ℝ≥0∞}, m ≤ a → a ^ (1 / Q - 1 / P) ≤ m ^ (1 / Q - 1 / P) := by
    intro a ha
    rw [hneg, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow ha hs)
  have hmt : m ^ (1 / Q - 1 / P) ≠ ∞ := by
    rw [hneg, ENNReal.rpow_neg]
    have hs' : Q⁻¹ ≤ P⁻¹ := by rw [← one_div, ← one_div]; linarith
    exact ENNReal.inv_ne_top.2 (by simp [ENNReal.rpow_eq_zero_iff, hm, hs'])
  refine ⟨max (m ^ (1 / Q - 1 / P)) (m⁻¹ * c * K), max_ne_top hmt
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm) ENNReal.ofReal_ne_top) hKt),
    fun Ω hΩc hΩD hmΩ f hf => ?_⟩
  have hΩ0 : μ Ω ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hm) hmΩ).ne'
  have hΩb : Bornology.IsBounded (Ω : Set E) := isBounded_iff.2 ⟨D, fun x hx y hy => hΩD x hx y hy⟩
  have hΩD' : ∀ x ∈ (Ω : Set E), (Ω : Set E) ⊆ closedBall x D' := fun x hx y hy => by
    rw [mem_closedBall]; exact (hΩD y hy x hx).trans (le_max_left _ _)
  have ha : μ Ω ^ (1 / Q - 1 / P) ≠ ∞ := ne_top_of_le_ne_top hmt (hpow hmΩ)
  have hb : (μ Ω)⁻¹ * c * K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hΩ0) ENNReal.ofReal_ne_top) hKt
  refine (hf.eLpNorm_le_of_forall_contDiff_of_convex hp hp' hΩc hΩb ha hb fun φ hφ _ => ?_).trans ?_
  · have := eLpNorm_le_of_contDiffOn_of_convex (μ := μ) Ω.isOpen hΩc hD'0 hΩD' hΩ0 hφ.contDiffOn
      hP hR1 hPQ hrel
    simpa only [hPdef, hQdef, ENNReal.ofReal_toReal hp', ENNReal.ofReal_toReal hq] using this
  · rw [mul_add]
    gcongr
    · exact (hpow hmΩ).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      gcongr

/-- **`L^q` bound on a bounded convex set**: for `Ω` bounded, convex and open, `1 ≤ p ≤ q < ∞`
and `1/p - 1/n < 1/q` (`n = dim E`), there is `C < ∞` with
`‖f‖_{L^q(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every `f ∈ W^{1,p}(Ω; F)`. -/
theorem exists_eLpNorm_le_of_convex_of_isBounded (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f q (μ.restrict Ω) ≤ C * (eLpNorm f p (μ.restrict Ω) +
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  rcases eq_or_ne (μ Ω) 0 with hΩ0 | hΩ0
  · refine ⟨0, ENNReal.zero_ne_top, fun f _ => ?_⟩
    rw [Measure.restrict_eq_zero.2 hΩ0]
    simp
  obtain ⟨D, hD⟩ := isBounded_iff.1 hΩb
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_of_convex (μ := μ) (F := F) hp hpq hq hpqn D hΩ0
  exact ⟨C, hC, h Ω hΩc (fun x hx y hy => hD hx hy) le_rfl⟩

/-- **`W^{1,p}(Ω) ⊆ L^q(Ω)` on bounded convex sets**: for `Ω` bounded, convex and open,
`1 ≤ p ≤ q < ∞` and `1/p - 1/n < 1/q` (`n = dim E`), every `f ∈ W^{1,p}(Ω; F)` lies in
`L^q(Ω; F)`. -/
theorem MemWkp.memLp_of_convex {f : E → F} (hf : MemWkp μ Ω p 1 f) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≠ ∞) (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    MemLp f q (μ.restrict Ω) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_of_convex_of_isBounded (μ := μ) (F := F) hp hpq hq
    hpqn hΩc hΩb
  have hfL : MemLp f p (μ.restrict Ω) := memWkp_zero_iff.1 (hf.of_le zero_le_one)
  refine ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (hp.trans hpq)).ne').2 ((h f hf).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_)))
  exact ENNReal.add_lt_top.2 ⟨hfL.eLpNorm_lt_top, (hf.memLp_weakIteratedFDeriv le_rfl).eLpNorm_lt_top⟩

/-- **Uniform `L^q` bound on balls of a fixed radius**: for `1 ≤ p ≤ q < ∞` with
`1/p - 1/n < 1/q` (`n = dim E`) and `r > 0`, there is `C < ∞` such that
`‖f‖_{L^q(B(y, r))} ≤ C (‖f‖_{Lᵖ(B(y, r))} + ‖Df‖_{Lᵖ(B(y, r))})` for every centre `y` and every
`f ∈ W^{1,p}(B(y, r); F)`. The balls are those of the norm of `E` (cubes for the sup norm). -/
theorem exists_eLpNorm_le_ball (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (y : E) (f : E → F), MemWkp μ ⟨ball y r, isOpen_ball⟩ p 1 f →
      eLpNorm f q (μ.restrict (ball y r)) ≤ C * (eLpNorm f p (μ.restrict (ball y r)) +
        eLpNorm (weakIteratedFDeriv μ ⟨ball y r, isOpen_ball⟩ 1 f) p
          (μ.restrict (ball y r))) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_of_convex (μ := μ) (F := F) hp hpq hq hpqn (2 * r)
    (measure_ball_pos μ (0 : E) hr).ne'
  refine ⟨C, hC, fun y f hf => h ⟨ball y r, isOpen_ball⟩ (convex_ball y r) (fun x hx z hz => ?_)
    (Measure.addHaar_ball_center μ y r).ge f hf⟩
  have hx' : dist x y < r := hx
  have hz' : dist z y < r := hz
  linarith [dist_triangle_right x z y]

/-! ### Interpolation and total boundedness -/

/-- **Convergence by interpolation**: if `1/r = a/p + (1 - a)/q` with `0 < a ≤ 1`, `fᵢ → 0` in
`Lᵖ` along a filter and `(fᵢ)` is bounded in `L^q`, then `fᵢ → 0` in `L^r`. -/
theorem tendsto_eLpNorm_zero_of_interpolate {α G ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] {l : Filter ι} {f : ι → α → G} (hf : ∀ i, AEStronglyMeasurable (f i) ν)
    {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ i, eLpNorm (f i) q ν ≤ B) (hlim : Tendsto (fun i => eLpNorm (f i) p ν) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) r ν) l (𝓝 0) := by
  have hbnd : ∀ i, eLpNorm (f i) r ν ≤ eLpNorm (f i) p ν ^ a * B ^ (1 - a) := fun i =>
    (Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (hf i) hp hq ha0.le ha1 hr).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbound i) (by linarith)))
  have h1 : Tendsto (fun i => eLpNorm (f i) p ν ^ a) l (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := a)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos ha0] at hc
    exact hc.comp hlim
  have h2 : Tendsto (fun i => eLpNorm (f i) p ν ^ a * B ^ (1 - a)) l (𝓝 (0 * B ^ (1 - a))) :=
    ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB))
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hbnd

/-- A subset of a uniform space in which every sequence has a Cauchy subsequence is totally
bounded. -/
theorem totallyBounded_of_forall_exists_cauchySeq {X : Type*} [UniformSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) :
    TotallyBounded s := by
  intro V V_in
  by_contra! H
  simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at H
  obtain ⟨u, hu⟩ := seq_of_forall_finite_exists H
  obtain ⟨φ, hφ, hc⟩ := h u fun n => (hu n).1
  obtain ⟨N, hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p), u (φ q)) ∈ V :=
    hc.mem_entourage V_in
  exact (hu (φ (N + 1))).2 (u (φ N)) ⟨mem_image_of_mem _ (hφ (Nat.lt_add_one N)),
    hN (N + 1) N N.le_succ le_rfl⟩

/-! ### Compactness in `L^q` -/

/-- Exponent bookkeeping: for `1 ≤ P ≤ Q` with `1/P - 1/n < 1/Q` there is `S > Q` with
`1/P - 1/n < 1/S`. -/
private theorem exists_exponent_gt {P Q : ℝ} {n : ℕ} (hP : 1 ≤ P) (hPQ : P ≤ Q)
    (hPQn : P⁻¹ - (n : ℝ)⁻¹ < Q⁻¹) : ∃ S : ℝ, Q < S ∧ P⁻¹ - (n : ℝ)⁻¹ < S⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  set t := (Q⁻¹ + max (P⁻¹ - (n : ℝ)⁻¹) 0) / 2 with ht
  have hQpos : 0 < Q⁻¹ := inv_pos.2 hQ0
  have hmax : max (P⁻¹ - (n : ℝ)⁻¹) 0 < Q⁻¹ := max_lt hPQn hQpos
  have ht0 : 0 < t := by have := le_max_right (P⁻¹ - (n : ℝ)⁻¹) 0; rw [ht]; linarith
  refine ⟨t⁻¹, ?_, ?_⟩
  · rw [lt_inv_comm₀ hQ0 ht0, ht]; linarith
  · rw [inv_inv, ht]; have := le_max_left (P⁻¹ - (n : ℝ)⁻¹) 0; linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Rellich–Kondrachov into `L^q` from the `Lᵖ` theorem and the `L^s` bounds**: let `Ω` have
finite measure, `1 ≤ p < ∞` and `q < ∞` with `1/p - 1/n < 1/q`, `n = dim E`. Assume that bounded
sequences of `W^{1,p}(Ω; F)` have subsequences converging in `Lᵖ(Ω)` (`hcpt`), and that
`‖f‖_{Lˢ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` on `W^{1,p}(Ω; F)` for every `p ≤ s < ∞` with
`1/p - 1/n < 1/s` (`hemb`). Then a sequence `fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and
`‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `L^q(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_compact_of_lt [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hμΩ : μ Ω ≠ ∞)
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0))
    (hemb : ∀ s : ℝ≥0∞, p ≤ s → s ≠ ∞ → p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < s.toReal⁻¹ →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
        eLpNorm f s (μ.restrict Ω) ≤ C * (eLpNorm f p (μ.restrict Ω) +
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)))
    (hq : q ≠ ∞) (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g q (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) q (μ.restrict Ω)) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set ν := μ.restrict Ω with hν
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hμΩ
  obtain ⟨g, φ, hφ, hg, hlim⟩ := hcpt f hf M hfM hDfM
  have hfL : ∀ n, MemLp (f n) p ν := fun n => memWkp_zero_iff.1 ((hf n).of_le zero_le_one)
  rcases le_total q p with hqp | hpq
  · -- `q ≤ p`: Hölder on the finite measure space
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨g, φ, hφ, hg.mono_exponent zero_le, by
        simp [eLpNorm_exponent_zero ((hfL _).aestronglyMeasurable.sub hg.aestronglyMeasurable)]⟩
    refine ⟨g, φ, hφ, hg.mono_exponent hqp, ?_⟩
    have hc : ν univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (ENNReal.toReal_pos hq0 hq) (ENNReal.toReal_mono hp hqp))
        (measure_ne_top _ _)
    have h := ENNReal.Tendsto.mul_const hlim (Or.inr hc)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp ((hfL _).aestronglyMeasurable.sub hg.aestronglyMeasurable)
  -- `p ≤ q`: interpolation with a bound in `L^s`, `q < s`
  set P := p.toReal with hPdef
  set Q := q.toReal with hQdef
  have hP : 1 ≤ P := by simpa using ENNReal.toReal_mono hp hp1
  have hPQ : P ≤ Q := ENNReal.toReal_mono hq hpq
  obtain ⟨S, hQS, hSn⟩ := exists_exponent_gt hP hPQ hpqn
  have hS0 : 0 < S := by linarith
  set s := ENNReal.ofReal S with hs
  have hqs : q ≤ s := by rw [hs, ← ENNReal.ofReal_toReal hq]; exact ENNReal.ofReal_le_ofReal hQS.le
  have hps : p ≤ s := hpq.trans hqs
  have hsP : s.toReal = S := ENNReal.toReal_ofReal hS0.le
  obtain ⟨C, hC, hCb⟩ := hemb s hps ENNReal.ofReal_ne_top (by rwa [hsP])
  set B := C * (ENNReal.ofReal M + ENNReal.ofReal M) with hB
  have hBt : B ≠ ∞ := ENNReal.mul_ne_top hC (by simp)
  have hfs : ∀ n, eLpNorm (f n) s ν ≤ B := fun n =>
    (hCb _ (hf n)).trans (by rw [hB]; gcongr; exacts [hfM n, hDfM n])
  -- the limit is bounded in `L^s` (Fatou along an a.e. convergent subsequence)
  have hTIM : TendstoInMeasure ν (fun n => f (φ n)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hlim
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  have hgs : eLpNorm g s ν ≤ B := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hfL _).aestronglyMeasurable) _
      hg.aestronglyMeasurable hae).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hfs _)
  have hgs' : MemLp g s ν := 
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (hp1.trans hps)).ne').2
      (hgs.trans_lt hBt.lt_top)
  refine ⟨g, φ, hφ, hgs'.mono_exponent hqs, ?_⟩
  -- interpolation between `Lᵖ` and `L^s`
  have hPS : P < S := hPQ.trans_lt hQS
  have hden : 0 < 1 / P - 1 / S := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by linarith) hPS
  set a := (1 / Q - 1 / S) / (1 / P - 1 / S) with ha
  have ha0 : 0 < a := div_pos (by rw [sub_pos]; exact one_div_lt_one_div_of_lt (by linarith) hQS)
    hden
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hden]
    have : 1 / Q ≤ 1 / P := one_div_le_one_div_of_le (by linarith) hPQ
    linarith
  have hrel : q⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * s⁻¹ := by
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_toReal hp, hs,
      ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos hS0, ← ENNReal.ofReal_mul ha0.le,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by linarith) (inv_nonneg.2 hS0.le))]
    congr 1
    have hm : a * (1 / P - 1 / S) = 1 / Q - 1 / S := div_mul_cancel₀ _ hden.ne'
    rw [← hPdef, ← hQdef]
    simp only [one_div] at hm ⊢
    linarith
  refine tendsto_eLpNorm_zero_of_interpolate (fun n => (hfL _).aestronglyMeasurable.sub hg.aestronglyMeasurable) hp0
    (by simp [hs, hS0]) ha0 ha1 hrel (B := B + B) (by simp [hBt]) (fun n => ?_) hlim
  exact (eLpNorm_sub_le (le_trans (by simpa using hp1) hps)).trans
    (add_le_add (hfs _) hgs)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Total boundedness in `L^q` from the sequence form**: let `M : ℝ`. If every sequence
`fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)}, ‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in
`L^q(Ω; F)`, then the `L^q(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with
`‖f‖_{Lᵖ(Ω)}, ‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset of `L^q(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_exists_subseq_tendsto [Fact (1 ≤ q)] {M : ℝ}
    (hseq : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) →
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g q (μ.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (f (φ n) - g) q (μ.restrict Ω)) atTop (𝓝 0)) :
    TotallyBounded {u : Lp F q (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  refine totallyBounded_of_forall_exists_cauchySeq fun u hu => ?_
  choose f hf hfM hDfM hu using hu
  obtain ⟨g, φ, hφ, hg, hlim⟩ := hseq f hf hfM hDfM
  refine ⟨φ, hφ, (?_ : Tendsto (u ∘ φ) atTop (𝓝 (hg.toLp g))).cauchySeq⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hu (φ n), hg.coeFn_toLp] with x h1 h2
  simp [h1, h2]

variable [FiniteDimensional ℝ F]

/-- **Rellich–Kondrachov in `L^q` on bounded convex sets, sequence form**: let `Ω` be bounded,
convex and open, `1 ≤ p < ∞`, `F` finite-dimensional, and `q < ∞` with `1/p - 1/n < 1/q`,
`n = dim E` (every `q < p* = np/(n - p)` if `p < n`, every `q < ∞` if `p ≥ n`). A sequence
bounded in `W^{1,p}(Ω; F)` has a subsequence converging in `L^q(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_convex_of_lt [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g q (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) q (μ.restrict Ω)) atTop (𝓝 0) :=
  MemWkp.exists_subseq_tendsto_eLpNorm_of_compact_of_lt hp hΩb.measure_lt_top.ne
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_convex hp hΩc hΩb hf hfM hDfM)
    (fun _ hps hs hsn => exists_eLpNorm_le_of_convex_of_isBounded Fact.out hps hs hsn hΩc hΩb)
    hq hpqn hf hfM hDfM

/-- **Rellich–Kondrachov in `L^q` on bounded convex sets, total boundedness**: for `Ω` bounded,
convex and open, `1 ≤ p < ∞`, `F` finite-dimensional, `1 ≤ q < ∞` with `1/p - 1/n < 1/q`
(`n = dim E`) and `M : ℝ`, the `L^q(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with
`‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset of `L^q(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_convex_of_lt [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) (M : ℝ) :
    TotallyBounded {u : Lp F q (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} :=
  totallyBounded_setOf_memWkp_of_exists_subseq_tendsto fun _ hf hfM hDfM =>
    MemWkp.exists_subseq_tendsto_eLpNorm_of_convex_of_lt hp hΩc hΩb hq hpqn hf hfM hDfM

/-- **Rellich–Kondrachov in `L^q` on balls**: for `1 ≤ p < ∞`, `F` finite-dimensional and
`q < ∞` with `1/p - 1/n < 1/q` (`n = dim E`), a sequence bounded in `W^{1,p}(B(x₀, R); F)` has a
subsequence converging in `L^q(B(x₀, R); F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_ball_of_lt [Fact (1 ≤ p)] (hp : p ≠ ∞) (x₀ : E)
    (R : ℝ) (hq : q ≠ ∞) (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹)
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ ⟨ball x₀ R, isOpen_ball⟩ p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict (ball x₀ R)) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ ⟨ball x₀ R, isOpen_ball⟩ 1 (f n)) p
      (μ.restrict (ball x₀ R)) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g q (μ.restrict (ball x₀ R)) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) q (μ.restrict (ball x₀ R))) atTop (𝓝 0) :=
  MemWkp.exists_subseq_tendsto_eLpNorm_of_convex_of_lt (Ω := ⟨ball x₀ R, isOpen_ball⟩) hp
    (convex_ball x₀ R) isBounded_ball hq hpqn hf hfM hDfM

end PDEResLib

/-! ### Bundled forms -/

namespace PDEResLib

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **`W^{k,p}(Ω) ↪ L^q(Ω)` for `q ≤ p` on sets of finite measure, bundled** (Hölder's
inequality): there is `C < ∞` with `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`. -/
theorem WkpSpace.exists_eLpNorm_le_enorm_of_le {k : ℕ} (hμΩ : μ Ω ≠ ∞) (hqp : q ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, ENNReal.zero_lt_top, fun u => by
      simp [eLpNorm_exponent_zero u.memWkp.memLp.aestronglyMeasurable]⟩
  set c : ℝ≥0∞ := μ.restrict Ω univ ^ (1 / q.toReal - 1 / p.toReal)
  have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp only [ENNReal.toReal_top, div_zero, sub_zero]
      positivity
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top hp hqp))
      (ENNReal.toReal_mono hp hqp)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp (by rwa [Measure.restrict_apply_univ])
  refine ⟨c, hc.lt_top, fun u => ?_⟩
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable u.toLp)).trans ?_
  rw [mul_comm]
  gcongr
  rw [WkpSpace.coeFn_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (WkpSpace.norm_toLp_le u)

/-- **A compact embedding `W^{1,p}(Ω) → L^q(Ω)` from total boundedness**: assume
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` (`hC`) and that, for every `R`, the `L^q(Ω)`-classes of the
`f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)}, ‖Df‖_{Lᵖ(Ω)} ≤ R` form a totally bounded set (`hT`). Then
there is a compact operator `T : W^{1,p}(Ω; F) → L^q(Ω; F)` with `T u = u` a.e. on `Ω`. -/
theorem WkpSpace.exists_isCompactOperator_of_totallyBounded [FiniteDimensional ℝ F]
    [Fact (1 ≤ q)]
    (hC : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p 1 F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ)
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F q (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f}) :
    ∃ T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F q (μ.restrict Ω),
      (∀ u, T u =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T := by
  obtain ⟨C, hC, hCb⟩ := hC
  have hmem : ∀ u : WkpSpace μ Ω p 1 F, MemLp (u : E → F) q (μ.restrict Ω) := fun u =>
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2 ((hCb u).trans_lt (ENNReal.mul_lt_top hC enorm_lt_top)))
  let L : WkpSpace μ Ω p 1 F →ₗ[ℝ] Lp F q (μ.restrict Ω) :=
    { toFun := fun u => (hmem u).toLp u
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by
          rw [WkpSpace.coeFn_def, WkpSpace.coeFn_def, WkpSpace.coeFn_def, WkpSpace.toLp_add]
          exact Lp.coeFn_add _ _)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by
          rw [WkpSpace.coeFn_def, WkpSpace.coeFn_def, WkpSpace.toLp_smul]
          exact Lp.coeFn_smul _ _) }
  set T := L.mkContinuous C.toReal fun u => by
    change ‖(hmem u).toLp u‖ ≤ C.toReal * ‖u‖
    rw [Lp.norm_toLp, ← toReal_enorm u, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne enorm_ne_top) (hCb u)
  have hT' : ∀ u, T u =ᵐ[μ.restrict Ω] u := fun u => (hmem u).coeFn_toLp
  refine ⟨T, hT', ?_⟩
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).2 ?_
  refine ((hT 1).subset ?_).closure.isCompact_of_isClosed isClosed_closure
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨f, hf, h1, h2, hv⟩ := WkpSpace.toLp_mem_setOf_memWkp (mem_closedBall_zero_iff.1 hu)
  exact ⟨f, hf, h1, h2, (hT' u).trans hv⟩

end Bundled

end PDEResLib

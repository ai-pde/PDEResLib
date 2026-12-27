import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# The translation estimate for `W^{1,∞}`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `Ω : Opens E`. `Sobolev/Calculus/TranslationEstimate.lean` proves
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}` for `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, when the
segments `[x, x + h]`, `x ∈ A`, lie in `Ω`. This file proves the case `p = ∞`.

## Main results

* `PDEResLib.eLpNorm_top_le_of_forall_eLpNorm_natCast_le`: if `‖g‖_{L^q(ν)} ≤ C M^{1/q}` for all
  integers `q ≥ 1`, with `M < ∞`, then `‖g‖_{L^∞(ν)} ≤ C` (Chebyshev's inequality).
* `MemWkp.eLpNorm_sub_comp_add_le_top`: **the translation estimate for `W^{1,∞}`**,
  `‖f (· + h) - f‖_{L^∞(A)} ≤ ‖h‖ ‖Df‖_{L^∞(Ω)}`, for any open `Ω` and any set `A`.
* `MemWkp.eLpNorm_sub_comp_add_le_of_one_le`: the estimate for all `1 ≤ p ≤ ∞`, and its bundled
  form `WkpSpace.eLpNorm_sub_comp_add_le_of_one_le`
  (`‖u (· + h) - u‖_{Lᵖ(A)} ≤ ‖h‖ ‖u‖_{W^{k,p}(Ω)}`, `k ≥ 1`, inner-product space `E`).

## Implementation notes

* **Finite-measure pieces.** On the bounded open sets `Ω_R = Ω ∩ B(0, R)`, `f ∈ W^{1,q}(Ω_R)` for
  every `q < ∞` (`MemWkp.mono_set`, `MemWkp.mono_exponent`), and the `q < ∞` estimate on the points
  `A_R` of `A` whose segment lies in `B(0, R)` gives
  `‖f (· + h) - f‖_{L^q(A_R)} ≤ ‖h‖ ‖Df‖_{L^∞(Ω)} μ(Ω_R)^{1/q}` (Hölder). Letting `q → ∞` gives the
  `L^∞(A_R)` bound, and `A = ⋃_R A_R` since segments are bounded.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### `L^∞` bounds from uniform `L^q` bounds -/

section Limit

variable {α G : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G]

/-- **`L^∞` bounds from uniform `L^q` bounds**: if `g` is a.e. strongly measurable and
`‖g‖_{L^q(ν)} ≤ C M^{1/q}` for all integers `q ≥ 1`, with `M < ∞`, then `‖g‖_{L^∞(ν)} ≤ C`. -/
theorem eLpNorm_top_le_of_forall_eLpNorm_natCast_le {g : α → G} (hg : AEStronglyMeasurable g ν)
    {C M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ q : ℕ, 1 ≤ q → eLpNorm g q ν ≤ C * M ^ (1 / (q : ℝ))) : eLpNorm g ⊤ ν ≤ C := by
  rcases eq_or_ne C ⊤ with rfl | hC
  · exact le_top
  rw [eLpNorm_exponent_top (by fun_prop)]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  by_contra hne
  rw [ae_iff] at hne
  -- the set `{C < ‖g‖}` is the union of the sets `{C + 1/n ≤ ‖g‖}`
  set S : ℕ → Set α := fun n => {x | C + (n : ℝ≥0∞)⁻¹ ≤ ‖g x‖ₑ}
  have hU : {x | ¬‖g x‖ₑ ≤ C} = ⋃ n, S n := by
    ext x
    simp only [mem_setOf_eq, not_le, mem_iUnion, S]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hx).ne'
      exact ⟨n, (add_le_of_le_tsub_left_of_le hx.le hn.le)⟩
    · rintro ⟨n, hn⟩
      exact (ENNReal.lt_add_right hC (by simp)).trans_le hn
  rw [hU, measure_iUnion_null_iff, not_forall] at hne
  obtain ⟨n, hn⟩ := hne
  set c := C + (n : ℝ≥0∞)⁻¹
  have hc : c ≠ ⊤ := by
    intro hc
    apply hn
    have : S n = ∅ := by
      ext x
      simp only [S, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      rw [show C + (n : ℝ≥0∞)⁻¹ = ⊤ from hc]
      exact enorm_lt_top
    rw [this, measure_empty]
  have hCc : C < c := ENNReal.lt_add_right hC (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  have hc0 : c ≠ 0 := (pos_of_gt hCc).ne'
  -- Chebyshev: `cᵠ μ(S n) ≤ ‖g‖_qᵠ ≤ Cᵠ M`, so `μ(S n) ≤ (C / c)ᵠ M → 0`
  have hbound : ∀ q : ℕ, 1 ≤ q → ν (S n) ≤ (C / c) ^ q * M := by
    intro q hq
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 := mul_meas_ge_le_pow_eLpNorm' ν hq0 (ENNReal.natCast_ne_top q) (f := g) c
    rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at h1
    have h2 : eLpNorm g q ν ^ (q : ℝ) ≤ C ^ q * M := by
      refine (ENNReal.rpow_le_rpow (h q hq) hqr.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        one_div_mul_cancel hqr.ne', ENNReal.rpow_one]
    have h3 : c ^ q * ν (S n) ≤ C ^ q * M := h1.trans h2
    have hcq0 : c ^ q ≠ 0 := pow_ne_zero _ hc0
    have hcqt : c ^ q ≠ ⊤ := ENNReal.pow_ne_top hc
    calc ν (S n) = (c ^ q)⁻¹ * (c ^ q * ν (S n)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcq0 hcqt, one_mul]
      _ ≤ (c ^ q)⁻¹ * (C ^ q * M) := by gcongr
      _ = (C / c) ^ q * M := by
          rw [ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow, mul_assoc]
  have hlt : C / c < 1 := (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)).2 (by rwa [one_mul])
  have hlim : Tendsto (fun q : ℕ => (C / c) ^ q * M) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hlt)
      (Or.inr hM)
  exact hn (le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hbound⟩)) bot_le)

end Limit

/-! ### The translation estimate for `W^{1,∞}` -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

/-- **The translation estimate for `W^{1,∞}`**: let `f ∈ W^{1,∞}(Ω; F)`, and let `A ⊆ E` and
`h ∈ E` be such that the segment `[x, x + h]` lies in `Ω` for every `x ∈ A`. Then
`‖f (· + h) - f‖_{L^∞(A)} ≤ ‖h‖ ‖Df‖_{L^∞(Ω)}` (operator norm). Neither `Ω` bounded nor `A`
measurable is needed. -/
theorem MemWkp.eLpNorm_sub_comp_add_le_top (hf : MemWkp μ Ω ⊤ 1 f) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x => f (x + h) - f x) ⊤ (μ.restrict A) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) := by
  set D := eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω)
  set g : E → F := fun x => f (x + h) - f x
  -- the bounded pieces `Ω_R = Ω ∩ B(0, R)` and the points `A_R` with segments in `B(0, R)`
  let ΩR : ℕ → Opens E := fun R => Ω ⊓ ⟨ball 0 R, isOpen_ball⟩
  set AR : ℕ → Set E := fun R => {x | x ∈ A ∧ ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ ball (0 : E) R}
  have hAR : ∀ R, ∀ x ∈ AR R, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ ΩR R := fun R x hx t ht =>
    ⟨hA x hx.1 t ht, hx.2 t ht⟩
  have hfin : ∀ R, μ (ΩR R) ≠ ⊤ := fun R =>
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hcover : A ⊆ ⋃ R, AR R := by
    intro x hx
    obtain ⟨R, hR⟩ := exists_nat_gt (‖x‖ + ‖h‖)
    refine mem_iUnion.2 ⟨R, hx, fun t ht => ?_⟩
    rw [mem_ball_zero_iff]
    calc ‖x + t • h‖ ≤ ‖x‖ + ‖t • h‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖h‖ := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ < R := hR
  have hf0 : AEStronglyMeasurable f (μ.restrict Ω) := hf.memLp.aestronglyMeasurable
  have hgA : AEStronglyMeasurable g (μ.restrict A) :=
    (AEStronglyMeasurable.comp_add_right_restrict Ω.isOpen.measurableSet hf0 fun x hx => by
      simpa using hA x hx 1 ⟨zero_le_one, le_rfl⟩).sub
      (hf0.mono_measure (Measure.restrict_mono (fun x hx => by
        simpa using hA x hx 0 ⟨le_rfl, zero_le_one⟩) le_rfl))
  have hgR : ∀ R, AEStronglyMeasurable g (μ.restrict (AR R)) := fun R =>
    hgA.mono_measure (Measure.restrict_mono (show AR R ⊆ A from fun x hx => hx.1) le_rfl)
  have hpiece : ∀ R, eLpNorm g ⊤ (μ.restrict (AR R)) ≤ ‖h‖ₑ * D := by
    intro R
    have hgm := hgR R
    refine eLpNorm_top_le_of_forall_eLpNorm_natCast_le hgm (hfin R) fun q hq => ?_
    have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
    have hfR' : MemWkp μ (ΩR R) ⊤ 1 f := hf.mono_set inf_le_left
    have hfR : MemWkp μ (ΩR R) q 1 f := hfR'.mono_exponent le_top (hfin R)
    refine (hfR.eLpNorm_sub_comp_add_le hq1 (ENNReal.natCast_ne_top q) (hAR R)).trans ?_
    rw [mul_assoc]
    gcongr ‖h‖ₑ * ?_
    rw [eLpNorm_weakFDeriv, eLpNorm_congr_ae (hf.weakIteratedFDeriv_mono_set_ae_eq inf_le_left
      le_rfl)]
    have hm : AEStronglyMeasurable (weakIteratedFDeriv μ Ω 1 f) (μ.restrict (ΩR R)) :=
      (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.mono_measure (Measure.restrict_mono inf_le_left le_rfl)
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hm).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_top, div_zero, sub_zero,
      ENNReal.toReal_natCast]
    gcongr ?_ * _
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono inf_le_left le_rfl)).trans_eq
      (eLpNorm_weakFDeriv f ⊤ _).symm
  -- the pieces cover `A`
  rw [eLpNorm_exponent_top hgA]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  have hU : ∀ᵐ x ∂μ.restrict (⋃ R, AR R), ‖g x‖ₑ ≤ ‖h‖ₑ * D := by
    rw [ae_restrict_iUnion_iff]
    intro R
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ.restrict (AR R))] with x hx
    exact hx.trans (by rw [← eLpNorm_exponent_top (hgR R)]; exact hpiece R)
  exact ae_restrict_of_ae_restrict_of_subset hcover hU

/-- **The translation estimate for `W^{1,p}`, `1 ≤ p ≤ ∞`**: under the assumptions of
`MemWkp.eLpNorm_sub_comp_add_le` (segments `[x, x + h]`, `x ∈ A`, in `Ω`),
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_sub_comp_add_le_of_one_le (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x => f (x + h) - f x) p (μ.restrict A) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact hf.eLpNorm_sub_comp_add_le_top hA
  · exact hf.eLpNorm_sub_comp_add_le hp1 hp hA

end Sobolev

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **The translation estimate in `W^{k,p}(Ω; F)`**, `k ≥ 1`, `1 ≤ p ≤ ∞`: if the segment
`[x, x + h]` lies in `Ω` for every `x ∈ A`, then
`‖u (· + h) - u‖_{Lᵖ(A)} ≤ ‖h‖ ‖u‖_{W^{k,p}(Ω)}`. -/
theorem WkpSpace.eLpNorm_sub_comp_add_le_of_one_le (hk : 1 ≤ k) (u : WkpSpace μ Ω p k F)
    {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x => u (x + h) - u x) p (μ.restrict A) ≤ ‖h‖ₑ * ‖u‖ₑ := by
  refine ((u.memWkp.of_le hk).eLpNorm_sub_comp_add_le_of_one_le Fact.out hA).trans ?_
  gcongr
  refine le_trans ?_ (WkpSpace.homogeneousWkpENorm_le_enorm u hk)
  rw [eLpNorm_weakFDeriv,
    homogeneousWkpENorm_of_exists ⟨_, u.memWkp.hasWeakFTaylorSeriesUpTo.of_le hk⟩]
  exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hk).aestronglyMeasurable fun x =>
    FrobeniusMultilinear.norm_le_norm_toFrobenius _

end Bundled

end PDEResLib

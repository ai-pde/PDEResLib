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

* **Finite-measure pieces.** On the bounded open sets `Ω_R = Ω ∩ B(0, R + ‖h‖)`,
  `f ∈ W^{1,q}(Ω_R)` for every `q < ∞` (`MemWkp.mono_set`, `MemWkp.mono_exponent`), and the
  `q < ∞` estimate on `A_R = A ∩ B(0, R)` gives
  `‖f (· + h) - f‖_{L^q(A_R)} ≤ ‖h‖ ‖Df‖_{L^∞(Ω)} μ(Ω_R)^{1/q}` (Hölder). Letting `q → ∞` gives the
  `L^∞(A_R)` bound, and `A = ⋃_R A_R`.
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
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨c, hCc, hc⟩ := exists_between hlt
  have hct : c ≠ ⊤ := hc.ne_top
  have hc0 : c ≠ 0 := (pos_of_gt hCc).ne'
  -- Chebyshev: `cᵠ ν{c ≤ ‖g‖} ≤ ‖g‖_qᵠ ≤ Cᵠ M`, so `ν{c ≤ ‖g‖} ≤ (C / c)ᵠ M → 0`
  have hlim : Tendsto (fun q : ℕ ↦ (c⁻¹ * C) ^ q * M) atTop (𝓝 0) := by
    have hCc1 : c⁻¹ * C < 1 := by
      rw [← ENNReal.div_eq_inv_mul]
      exact (ENNReal.div_lt_iff (.inl hc0) (.inl hct)).2 (by rwa [one_mul])
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hCc1) (.inr hM)
  have hS : ν {x | c ≤ ‖g x‖ₑ} ≤ 0 := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun q hq ↦ ?_⟩)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    refine (meas_ge_le_mul_pow_eLpNorm_eNorm ν (by exact_mod_cast hqr.ne')
      (ENNReal.natCast_ne_top q) hc0 (absurd · hct)).trans ?_
    rw [ENNReal.toReal_natCast, ← ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
    refine (ENNReal.rpow_le_rpow (mul_le_mul_right (h q hq) c⁻¹) hqr.le).trans_eq ?_
    rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne', ENNReal.rpow_one]
  refine hc.not_ge ?_
  rw [eLpNorm_exponent_top hg]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (measure_mono_null (fun x (hx : ¬‖g x‖ₑ ≤ c) ↦ (not_le.1 hx).le) (le_bot_iff.1 hS))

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
    eLpNorm (fun x ↦ f (x + h) - f x) ⊤ (μ.restrict A) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) := by
  set g : E → F := fun x ↦ f (x + h) - f x
  have hf0 : AEStronglyMeasurable f (μ.restrict Ω) := hf.aestronglyMeasurable
  have hgA : AEStronglyMeasurable g (μ.restrict A) :=
    (AEStronglyMeasurable.comp_add_right_restrict Ω.isOpen.measurableSet hf0 fun x hx ↦ by
      simpa using hA x hx 1 ⟨zero_le_one, le_rfl⟩).sub
      (hf0.mono_set fun x hx ↦ by simpa using hA x hx 0 ⟨le_rfl, zero_le_one⟩)
  -- the bound on the pieces `A_R = A ∩ B(0, R)`, by the estimate for `q < ∞` on `Ω_R`
  have hpiece (R : ℕ) : eLpNorm g ⊤ (μ.restrict (A ∩ ball 0 R)) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) := by
    let ΩR : Opens E := Ω ⊓ ⟨ball 0 (R + ‖h‖), isOpen_ball⟩
    have hfin : μ ΩR ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hAR : ∀ x ∈ A ∩ ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ ΩR := fun x hx t ht ↦ by
      refine ⟨hA x hx.1 t ht, mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt
        (add_lt_add_of_lt_of_le (mem_ball_zero_iff.1 hx.2) ?_))⟩
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    refine eLpNorm_top_le_of_forall_eLpNorm_natCast_le (hgA.mono_set inter_subset_left) hfin
      fun q hq ↦ ?_
    refine (((hf.mono_set inf_le_left).mono_exponent le_top hfin).eLpNorm_sub_comp_add_le
      (by exact_mod_cast hq) (ENNReal.natCast_ne_top q) hAR).trans ?_
    have hm := (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.mono_set
      (inf_le_left : ΩR ≤ Ω)
    rw [mul_assoc, eLpNorm_weakFDeriv, eLpNorm_weakFDeriv,
      eLpNorm_congr_ae (hf.weakIteratedFDeriv_mono_set_ae_eq inf_le_left le_rfl)]
    gcongr ‖h‖ₑ * ?_
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hm).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_top, div_zero, sub_zero,
      ENNReal.toReal_natCast]
    gcongr ?_ * _
    exact eLpNorm_mono_measure _ (Measure.restrict_mono inf_le_left le_rfl)
  -- the pieces cover `A`
  have hU : ∀ᵐ x ∂μ.restrict (⋃ R : ℕ, A ∩ ball 0 R), ‖g x‖ₑ ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) := by
    refine (ae_restrict_iUnion_iff _ _).2 fun R ↦ ?_
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ.restrict (A ∩ ball 0 R))] with x hx
    exact (hx.trans_eq (eLpNorm_exponent_top (hgA.mono_set inter_subset_left)).symm).trans
      (hpiece R)
  rw [← inter_iUnion, iUnion_ball_nat, inter_univ] at hU
  rw [eLpNorm_exponent_top hgA]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hU

/-- **The translation estimate for `W^{1,p}`, `1 ≤ p ≤ ∞`**: under the assumptions of
`MemWkp.eLpNorm_sub_comp_add_le` (segments `[x, x + h]`, `x ∈ A`, in `Ω`),
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_sub_comp_add_le_of_one_le (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x ↦ f (x + h) - f x) p (μ.restrict A) ≤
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
    eLpNorm (fun x ↦ u (x + h) - u x) p (μ.restrict A) ≤ ‖h‖ₑ * ‖u‖ₑ := by
  refine ((u.memWkp.of_le hk).eLpNorm_sub_comp_add_le_of_one_le Fact.out hA).trans ?_
  gcongr
  exact u.eLpNorm_weakFDeriv_le_enorm hk

end Bundled

end PDEResLib

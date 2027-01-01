import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.Critical
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialWeak
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality

/-!
# The critical Sobolev embedding `W^{1,1} ↪ L^{n/(n-1)}` under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 2` with an additive Haar
measure `μ`. This file proves the endpoint `p = 1` of the critical Sobolev embedding on open sets
with the cone condition: `‖f‖_{L^{n/(n-1)}(Ω)} ≤ C (‖f‖_{L¹(Ω)} + ‖Df‖_{L¹(Ω)})` for real-valued
`f ∈ W^{1,1}(Ω)`. The Riesz potential `I₁` is not bounded from `L¹` to `L^{n/(n-1)}`, so the
Hardy–Littlewood–Sobolev route of `Critical.lean` gives only a weak-type estimate; the
strong estimate follows by Maz'ya's truncation argument.

## Main results

* `PDEResLib.rpow_mul_measure_lt_enorm_le_of_forall_finiteCone_subset`: the **weak-type
  estimate** `λ^{1*} μ{x ∈ A : M ‖f‖_{L¹(U)} + λ < ‖f x‖} ≤ C_w ‖Df‖_{L¹(U)}^{1*}`, `1* = n/(n-1)`,
  `M = μ(coneBall c r (h/2))⁻¹`, for `f ∈ W^{1,1}(U; F)`, `F` any Banach space, with the explicit
  constant `C_w = Λ^{1*} n μ(B₁) 2^{1*}`.
* `PDEResLib.exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset`: the
  **strong estimate** for cones with a fixed axis (real-valued `f`).
* `PDEResLib.exists_eLpNorm_sobolevConjugate_one_restrict_le_of_coneConditionOn`,
  `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_one_le`: under the cone condition;
  `PDEResLib.MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition` (membership).

## Implementation notes

The weak-type estimate combines the pointwise bound
`‖f - A_{h/2} f‖ ≤ Λ I₁(1_U ‖Df‖)` (`PotentialBound.lean`), the bound `‖A_{h/2} f‖ ≤ M ‖f‖_{L¹}`
and the weak type `(1, n/(n-1))` of `I₁` (`PDEResLib.rpow_mul_measure_lt_rieszPotential_le`). The
truncation step follows `Sobolev/Compactness/Convex/Sobolev.lean`: the weak estimate is
applied to the dyadic slices `min ((|f| - a)⁺) a`, `a = τ 2ᵏ`, whose differentials live on the
disjoint sets `{a < |f| < 2a}`, at the base level `τ = 2 M ‖f‖_{L¹(U)}`, which makes the mean
terms negligible. No bound on the measure of `U` or `A` is needed.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Weak-type estimate for `W^{1,1}` on cones with a fixed axis**: for `n = dim E ≥ 2`,
`r, h > 0`, `A ⊆ U` measurable with `finiteCone x c h r ⊆ U` for `x ∈ A`, `f ∈ W^{1,1}(U; F)` and
every `λ`, `λ^{1*} μ{x ∈ A : M ‖f‖_{L¹(U)} + λ < ‖f x‖} ≤ C_w ‖Df‖_{L¹(U)}^{1*}` with
`1* = n/(n-1)`, `M = μ(coneBall c r (h/2))⁻¹`, `C_w = Λ^{1*} n μ(B₁) 2^{1*}` and
`Λ = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})`. -/
theorem rpow_mul_measure_lt_enorm_le_of_forall_finiteCone_subset {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (c : E) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hn : 2 ≤ finrank ℝ E) {U : Opens E} {A : Set E} {f : E → F}
    (hA : MeasurableSet A) (hAU : A ⊆ U) (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U)
    (hf : MemWkp μ U 1 1 f) (lam : ℝ≥0∞) :
    lam ^ (sobolevConjugate (finrank ℝ E) 1 : ℝ) * μ {x | x ∈ A ∧
      (μ (coneBall c r (h / 2)))⁻¹ * eLpNorm f 1 (μ.restrict U) + lam < ‖f x‖ₑ} ≤
      ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
          (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) ^
            (sobolevConjugate (finrank ℝ E) 1 : ℝ) *
        (ENNReal.ofReal (finrank ℝ E / 1) * μ (ball (0 : E) 1) *
          2 ^ (sobolevConjugate (finrank ℝ E) 1 : ℝ)) *
        eLpNorm (weakFDeriv μ U f) 1 (μ.restrict U) ^ (sobolevConjugate (finrank ℝ E) 1 : ℝ) := by
  have hn1 : (1 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hQ : (finrank ℝ E : ℝ) / (finrank ℝ E - 1) = (sobolevConjugate (finrank ℝ E) 1 : ℝ) := by
    rw [coe_sobolevConjugate (by exact_mod_cast hn1.le)]; simp
  set Q : ℝ := (sobolevConjugate (finrank ℝ E) 1 : ℝ)
  have hQ0 : 0 ≤ Q := NNReal.coe_nonneg _
  set Λ := ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
    (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E)))
  have hΛ0 : Λ ≠ 0 := by
    have := measureReal_ball_one_pos μ
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hD := (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  set G : E → ℝ≥0∞ := (U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ
  have hG : AEMeasurable G μ := (aemeasurable_indicator_iff hUm).2 hD.eNorm
  have hweak := rpow_mul_measure_lt_rieszPotential_le (μ := μ) one_pos hn1 hG (lam / Λ)
  rw [hQ, lintegral_indicator hUm, ← eLpNorm_one_eq_lintegral_eNorm hD] at hweak
  -- the level set lies in a level set of the potential, up to a null set
  have hsub : {x | x ∈ A ∧ (μ (coneBall c r (h / 2)))⁻¹ * eLpNorm f 1 (μ.restrict U) + lam < ‖f x‖ₑ}
      ≤ᵐ[μ] {x | lam / Λ < rieszPotential μ 1 G x} := by
    filter_upwards [(ae_restrict_iff' hA).1 (hf.ae_enorm_le_add_rieszPotential le_rfl
      ENNReal.one_ne_top hn hr hh hA hAU hcone)] with x hx ⟨hxA, hlt⟩
    have h1 := hlt.trans_le (hx hxA)
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one] at h1
    exact ENNReal.div_lt_of_lt_mul' (lt_of_add_lt_add_left h1)
  calc _ ≤ (Λ * (lam / Λ)) ^ Q * μ {x | lam / Λ < rieszPotential μ 1 G x} := by
        rw [ENNReal.mul_div_cancel hΛ0 ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (measure_mono_ae hsub)
    _ ≤ Λ ^ Q * (ENNReal.ofReal (finrank ℝ E / 1) * μ (ball (0 : E) 1) *
          (2 * eLpNorm (weakFDeriv μ U f) 1 (μ.restrict U)) ^ Q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0, mul_assoc]
        exact mul_le_mul' le_rfl hweak
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0]; ring

/-- The weak-type estimate applied to the dyadic slice `v = min (|g| - a)⁺ a` at a level `a > 0`
with `2 M ‖g‖_{L¹(U)} ≤ a`, where `M = μ(coneBall c r (h/2))⁻¹`:
`a^{1*} μ{x ∈ A : 2a < |g x|} ≤ 4^{1*} C_w ‖Dv‖_{L¹(U)}^{1*}`. -/
private theorem rpow_mul_measure_lt_abs_le_slice (c : E) {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hn : 2 ≤ finrank ℝ E) {U : Opens E} {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U) {g : E → ℝ} (hg : MemWkp μ U 1 1 g) {a : ℝ}
    (ha : 0 < a) (hga : 2 * ((μ (coneBall c r (h / 2)))⁻¹ * eLpNorm g 1 (μ.restrict U)) ≤
      ENNReal.ofReal a) :
    ENNReal.ofReal a ^ (sobolevConjugate (finrank ℝ E) 1 : ℝ) *
        μ.restrict A {x | 2 * a < |g x|} ≤
      4 ^ (sobolevConjugate (finrank ℝ E) 1 : ℝ) *
        (ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
          (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) ^
            (sobolevConjugate (finrank ℝ E) 1 : ℝ) *
        (ENNReal.ofReal (finrank ℝ E / 1) * μ (ball (0 : E) 1) *
          2 ^ (sobolevConjugate (finrank ℝ E) 1 : ℝ))) *
        eLpNorm (weakFDeriv μ U fun x ↦ min (max (|g x| - a) 0) (2 * a - a)) 1 (μ.restrict U) ^
          (sobolevConjugate (finrank ℝ E) 1 : ℝ) := by
  set v : E → ℝ := fun x ↦ min (max (|g x| - a) 0) (2 * a - a)
  have hv : MemWkp μ U 1 1 v := hg.abs.min_max_sub_const ha.le (by linarith)
  have hga' : (μ (coneBall c r (h / 2)))⁻¹ * eLpNorm g 1 (μ.restrict U) ≤
      ENNReal.ofReal (a / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact (ENNReal.le_div_iff_mul_le (by simp) (by simp)).2 (by rwa [mul_comm])
  have hvg (x : E) : ‖v x‖ ≤ ‖g x‖ := by
    rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (by linarith))]
    exact (min_le_left _ _).trans (max_le (by simp [ha.le]) (norm_nonneg _))
  have hlevel : μ.restrict A {x | 2 * a < |g x|} ≤ μ {x | x ∈ A ∧
      (μ (coneBall c r (h / 2)))⁻¹ * eLpNorm v 1 (μ.restrict U) + ENNReal.ofReal (a / 4) <
        ‖v x‖ₑ} := by
    rw [Measure.restrict_apply' hA]
    refine measure_mono fun x ⟨(hx : 2 * a < |g x|), hxA⟩ ↦ ⟨hxA, ?_⟩
    have hvx : v x = a := by
      simp only [v]
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
    rw [hvx, Real.eNorm_of_nonneg ha.le]
    refine (add_le_add ((mul_le_mul' le_rfl
      (eLpNorm_mono hv.memLp.aestronglyMeasurable hvg)).trans hga') le_rfl).trans_lt ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff ha).2 (by linarith)
  rw [show ENNReal.ofReal a = 4 * ENNReal.ofReal (a / 4) by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring,
    ENNReal.mul_rpow_of_nonneg _ _ (NNReal.coe_nonneg _), mul_assoc, mul_assoc (4 ^ _)]
  exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl hlevel).trans
    (rpow_mul_measure_lt_enorm_le_of_forall_finiteCone_subset μ c hr hh hn hA hAU hcone hv _))

/-- **Truncation argument**: let `g ∈ W^{1,1}(U)` be real-valued and measurable, `A ⊆ U`, `Q ≥ 1`
and `τ > 0`. If `aₖ^Q μ{x ∈ A : 2aₖ < |g x|} ≤ B ‖D vₖ‖_{L¹(U)}^Q` for the slices
`vₖ = min (|g| - aₖ)⁺ aₖ`, `aₖ = τ 2ᵏ`, then
`∫_A |g|^Q ≤ (1 + 2^Q) τ^{Q-1} ‖g‖_{L¹(U)} + 4^Q B ‖Dg‖_{L¹(U)}^Q`. -/
theorem setLIntegral_enorm_rpow_le_of_dyadic_slices {U : Opens E} {A : Set E}
    {g : E → ℝ} (hg : MemWkp μ U 1 1 g) (hgm : Measurable g) (hAU : A ⊆ U) {Q : ℝ}
    (hQ : 1 ≤ Q) {τ : ℝ} (hτ : 0 < τ) {B : ℝ≥0∞}
    (h : ∀ k : ℕ, ENNReal.ofReal (τ * 2 ^ k) ^ Q * μ.restrict A {x | 2 * (τ * 2 ^ k) < |g x|} ≤
      B * eLpNorm (weakFDeriv μ U fun x ↦ min (max (|g x| - τ * 2 ^ k) 0)
        (2 * (τ * 2 ^ k) - τ * 2 ^ k)) 1 (μ.restrict U) ^ Q) :
    ∫⁻ x in A, ‖g x‖ₑ ^ Q ∂μ ≤
      (1 + 2 ^ Q) * (ENNReal.ofReal τ ^ (Q - 1) * eLpNorm g 1 (μ.restrict U)) +
        4 ^ Q * B * eLpNorm (weakFDeriv μ U g) 1 (μ.restrict U) ^ Q := by
  refine (lintegral_enorm_rpow_le_of_dyadic_weak_type hgm hQ hτ fun k ↦ ?_).trans (add_le_add
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)) (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (hg.tsum_eLpNorm_weakFDeriv_dyadic_truncation_le hτ) (by linarith))))
  · rw [show τ * 2 ^ (k + 1) = 2 * (τ * 2 ^ k) by ring]
    exact h k
  · rw [eLpNorm_one_eq_lintegral_eNorm hg.memLp.aestronglyMeasurable]
    exact lintegral_mono' (Measure.restrict_mono hAU le_rfl) le_rfl

/-- **`W^{1,1}(U) ↪ L^{n/(n-1)}(A)` for cones with a fixed axis**: for `n = dim E ≥ 2`, `c ∈ E` and
`r, h > 0` there is `C < ∞` such that for every open `U`, every measurable `A ⊆ U` with
`finiteCone x c h r ⊆ U` for `x ∈ A`, and every real-valued `f ∈ W^{1,1}(U)`,
`‖f‖_{L^{n/(n-1)}(A)} ≤ C (‖f‖_{L¹(U)} + ‖Df‖_{L¹(U)})`. -/
theorem exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset (c : E)
    {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U : Opens E) (A : Set E) (f : E → ℝ), MeasurableSet A → A ⊆ U →
      (∀ x ∈ A, finiteCone x c h r ⊆ U) → MemWkp μ U 1 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) 1) (μ.restrict A) ≤
        C * (eLpNorm f 1 (μ.restrict U) + eLpNorm (weakFDeriv μ U f) 1 (μ.restrict U)) := by
  have hQ1 : (1 : ℝ) < sobolevConjugate (finrank ℝ E) 1 := by
    exact_mod_cast lt_sobolevConjugate (n := finrank ℝ E) (p := 1) one_pos (by exact_mod_cast hn)
  set Q : ℝ := (sobolevConjugate (finrank ℝ E) 1 : ℝ) with hQdef
  have hQ0 : 0 < Q := by linarith
  set M := (μ (coneBall c r (h / 2)))⁻¹
  have hMt : M ≠ ⊤ := ENNReal.inv_ne_top.2 (measure_coneBall_ne_zero μ c hr (half_pos hh))
  have hM0 : M ≠ 0 := ENNReal.inv_ne_zero.2 (measure_coneBall_ne_top μ c r _)
  set Cw := ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
      (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) ^ Q *
    (ENNReal.ofReal (finrank ℝ E / 1) * μ (ball (0 : E) 1) * 2 ^ Q)
  have hQ2 : 0 ≤ Q - 1 := by linarith
  set A₁ : ℝ≥0∞ := (1 + 2 ^ Q) * (2 * M) ^ (Q - 1)
  set A₂ : ℝ≥0∞ := 4 ^ Q * (4 ^ Q * Cw)
  have hA₁t : A₁ ≠ ⊤ := by finiteness
  have hA₂t : A₂ ≠ ⊤ := by finiteness
  refine ⟨(A₁ + A₂) ^ (1 / Q), ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.add_ne_top.2 ⟨hA₁t, hA₂t⟩), fun U A f hA hAU hcone hf ↦ ?_⟩
  -- a measurable representative
  have hfg := hf.memLp.aestronglyMeasurable.ae_eq_mk
  have hgm := hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set g := hf.memLp.aestronglyMeasurable.mk f
  have hg : MemWkp μ U 1 1 g := hf.congr_ae hfg
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU hfg), eLpNorm_congr_ae hfg,
    eLpNorm_congr_ae (weakFDeriv_congr_ae hfg)]
  set X := eLpNorm g 1 (μ.restrict U)
  set Y := eLpNorm (weakFDeriv μ U g) 1 (μ.restrict U)
  have hXt : X ≠ ⊤ := hg.memLp.eLpNorm_ne_top
  rcases eq_or_ne X 0 with hX0 | hX0
  · rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU
      ((eLpNorm_eq_zero_iff one_ne_zero).1 hX0))]
    simp
  -- the base level `τ = 2 M ‖g‖_{L¹(U)}`
  have hβt : 2 * (M * X) ≠ ⊤ := by finiteness
  set τ : ℝ := (2 * (M * X)).toReal
  have hτ0 : 0 < τ := ENNReal.toReal_pos (by simp [hM0, hX0]) hβt
  have hτe : ENNReal.ofReal τ = 2 * (M * X) := ENNReal.ofReal_toReal hβt
  have hint := setLIntegral_enorm_rpow_le_of_dyadic_slices μ hg hgm hAU hQ1.le hτ0 fun k ↦
    rpow_mul_measure_lt_abs_le_slice μ c hr hh hn hA hAU hcone hg (by positivity) (by
      rw [← hτe]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hτ0.le (one_le_pow₀ one_le_two)))
  have hτX : ENNReal.ofReal τ ^ (Q - 1) * X = (2 * M) ^ (Q - 1) * X ^ Q := by
    have e : X ^ Q = X ^ (Q - 1) * X ^ (1 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ hX0 hXt, sub_add_cancel]
    rw [hτe, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hQ2, mul_assoc, e, ENNReal.rpow_one]
  rw [hτX, ← mul_assoc] at hint
  -- taking `Q`-th roots
  refine le_rpow_one_div_mul_of_rpow_le hQ0 ?_
  rw [hQdef, ← ENNReal.coe_toReal, eLpNorm_rpow_toReal_eq_lintegral (ENNReal.coe_ne_zero.2
    (sobolevConjugate_pos one_pos (by exact_mod_cast hn)).ne') ENNReal.coe_ne_top (by fun_prop)]
  calc _ ≤ A₁ * X ^ Q + A₂ * Y ^ Q := hint
    _ ≤ (A₁ + A₂) * (X ^ Q + Y ^ Q) := by
        rw [mul_add]; gcongr; exacts [le_self_add, le_add_self]
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.add_rpow_le_rpow_add _ _ hQ1.le)

/-- **`W^{1,1}(U) ↪ L^{n/(n-1)}(A)` under the cone condition**: for `n = dim E ≥ 2` and
`h, θ > 0` there is `C < ∞`, depending only on `μ, h, θ`, such that for every open `U`, every
measurable `A ⊆ U` with `ConeConditionOn U A h θ` and every real-valued `f ∈ W^{1,1}(U)`,
`‖f‖_{L^{n/(n-1)}(A)} ≤ C (‖f‖_{L¹(U)} + ‖Df‖_{L¹(U)})`. -/
theorem exists_eLpNorm_sobolevConjugate_one_restrict_le_of_coneConditionOn {h θ : ℝ}
    (hh : 0 < h) (hθ : 0 < θ) (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U : Opens E) (A : Set E) (f : E → ℝ), MeasurableSet A →
      A ⊆ U → ConeConditionOn (U : Set E) A h θ → MemWkp μ U 1 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) 1) (μ.restrict A) ≤
        C * (eLpNorm f 1 (μ.restrict U) + eLpNorm (weakFDeriv μ U f) 1 (μ.restrict U)) := by
  have hq1 : (1 : ℝ≥0∞) ≤ sobolevConjugate (finrank ℝ E) 1 := by
    exact_mod_cast (lt_sobolevConjugate (n := finrank ℝ E) (p := 1) one_pos
      (by exact_mod_cast hn)).le
  exact exists_eLpNorm_restrict_le_of_forall_axis hθ hq1 (fun U : Opens E ↦ (U : Set E)) fun d ↦
    exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset μ d (half_pos hθ) hh
      hn

/-- **The critical Sobolev embedding `W^{1,1}(Ω) ↪ L^{n/(n-1)}(Ω)` on open sets with the cone
condition**, `n = dim E ≥ 2`: there is `C < ∞` with
`‖f‖_{L^{n/(n-1)}(Ω)} ≤ C (‖f‖_{L¹(Ω)} + ‖Df‖_{L¹(Ω)})` for every real-valued `f ∈ W^{1,1}(Ω)`.
`Ω` need not be bounded. -/
theorem HasConeCondition.exists_eLpNorm_sobolevConjugate_one_le {Ω : Opens E}
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → ℝ, MemWkp μ Ω 1 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) ≤
        C * (eLpNorm f 1 (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) 1 (μ.restrict Ω)) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hΩ
  obtain ⟨C, hC, hmain⟩ :=
    exists_eLpNorm_sobolevConjugate_one_restrict_le_of_coneConditionOn μ hh hθ hn
  exact ⟨C, hC, fun f hf ↦ hmain Ω Ω f Ω.isOpen.measurableSet subset_rfl hc hf⟩

/-- **`W^{1,1}(Ω) ⊆ L^{n/(n-1)}(Ω)`** for open `Ω` with the cone condition, `n = dim E ≥ 2`
(real-valued functions). -/
theorem MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition {Ω : Opens E}
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) {f : E → ℝ}
    (hf : MemWkp μ Ω 1 1 f) : MemLp f (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_one_le μ hn
  refine (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2
    (sobolevConjugate_pos one_pos (by exact_mod_cast Nat.lt_of_succ_le hn)).ne')).2
    ((hmain f hf).trans_lt (ENNReal.mul_lt_top hC ?_))
  exact ENNReal.add_lt_top.2 ⟨hf.memLp.eLpNorm_lt_top,
    (hf.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩

end PDEResLib

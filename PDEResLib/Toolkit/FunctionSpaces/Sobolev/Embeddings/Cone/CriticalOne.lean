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
  set n := finrank ℝ E
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set Q : ℝ := (sobolevConjugate n 1 : ℝ)
  have hQ : Q = n / (n - 1) := by
    simp only [Q]; rw [coe_sobolevConjugate (by exact_mod_cast hn1.le)]; simp
  have hQ0 : 0 < Q := by rw [hQ]; exact div_pos (by linarith) (by linarith)
  set M := (μ (coneBall c r (h / 2)))⁻¹
  set Λ := ENNReal.ofReal (2 ^ (3 * n + 1) * (‖c‖ + r) ^ (2 * n) /
    (μ.real (ball (0 : E) 1) * r ^ (2 * n)))
  have hΛ0 : Λ ≠ 0 := by
    have := measureReal_ball_one_pos μ
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hΛt : Λ ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases eq_or_ne lam 0 with rfl | hl0
  · simp [ENNReal.zero_rpow_of_pos hQ0]
  -- the representative
  set g := hf.memLp.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ.restrict U] g := hf.memLp.aestronglyMeasurable.ae_eq_mk
  have hgW : MemWkp μ U 1 1 g := hf.congr_ae hfg
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  rw [eLpNorm_congr_ae hfg, eLpNorm_congr_ae (weakFDeriv_congr_ae hfg)]
  set X := eLpNorm g 1 (μ.restrict U)
  set G : E → ℝ≥0∞ := (U : Set E).indicator fun z ↦ ‖weakFDeriv μ U g z‖ₑ
  have hG : AEMeasurable G μ :=
    (aemeasurable_indicator_iff hUm).2
      (hgW.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm
  have hGint : ∫⁻ z, G z ∂μ = eLpNorm (weakFDeriv μ U g) 1 (μ.restrict U) := by
    rw [lintegral_indicator hUm,
      eLpNorm_one_eq_lintegral_eNorm (hgW.memLp_weakFDeriv le_rfl).aestronglyMeasurable]
  have hpot := hgW.ae_enorm_sub_coneAverage_le_rieszPotential le_rfl ENNReal.one_ne_top hn hr hh
    hA hAU hcone
  -- the level set lies in a level set of the potential, up to a null set
  set t := lam / Λ
  have hsub : {x | x ∈ A ∧ M * X + lam < ‖f x‖ₑ} ≤ᵐ[μ] {x | t < rieszPotential μ 1 G x} := by
    filter_upwards [(ae_restrict_iff' hA).1 hpot,
      (ae_restrict_iff' hUm).1 hfg] with x hx hfx
    intro hx'
    obtain ⟨hxA, hlt⟩ := hx'
    show t < rieszPotential μ 1 G x
    have hgx : f x = g x := hfx (hAU hxA)
    rw [hgx] at hlt
    have hBU : ∀ y ∈ coneBall c r (h / 2), x + y ∈ (U : Set E) := fun y hy ↦
      hcone x hxA (add_mem_finiteCone_of_mem_coneBall (half_pos hh) (half_lt_self hh) hy)
    have ha := enorm_coneAverage_le hg.aestronglyMeasurable hr (half_pos hh) hBU
      (integrableOn_comp_add_of_memLp le_rfl
      hgW.memLp (measure_coneBall_ne_top μ c r _) hBU) le_rfl ENNReal.one_ne_top
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one] at ha
    have htri : ‖g x‖ₑ ≤ ‖coneAverage μ g c r (h / 2) x‖ₑ +
        ‖g x - coneAverage μ g c r (h / 2) x‖ₑ := by
      simpa using eNorm_add_le (coneAverage μ g c r (h / 2) x)
        (g x - coneAverage μ g c r (h / 2) x)
    have hle : ‖g x‖ₑ ≤ M * X + Λ * rieszPotential μ 1 G x :=
      htri.trans (add_le_add ha (hx hxA))
    have hMX : M * X ≠ ⊤ := (lt_of_le_of_lt le_self_add (hlt.trans_le le_top)).ne
    have h1 : lam < Λ * rieszPotential μ 1 G x :=
      (ENNReal.add_lt_add_iff_left hMX).1 (hlt.trans_le hle)
    rwa [← ENNReal.mul_div_cancel hΛ0 hΛt (b := lam), ENNReal.mul_lt_mul_iff_right hΛ0 hΛt] at h1
  have hweak := rpow_mul_measure_lt_rieszPotential_le (μ := μ) one_pos
    (show (1 : ℝ) < n from hn1) hG t
  have hexp : (n : ℝ) / (n - 1) = Q := hQ.symm
  rw [hexp, hGint] at hweak
  calc lam ^ Q * μ {x | x ∈ A ∧ M * X + lam < ‖f x‖ₑ}
      ≤ (Λ * t) ^ Q * μ {x | t < rieszPotential μ 1 G x} := by
        rw [ENNReal.mul_div_cancel hΛ0 hΛt]
        exact mul_le_mul' le_rfl (measure_mono_ae hsub)
    _ = Λ ^ Q * (t ^ Q * μ {x | t < rieszPotential μ 1 G x}) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, mul_assoc]
    _ ≤ Λ ^ Q * (ENNReal.ofReal (n / 1) * μ (ball (0 : E) 1) *
          (2 * eLpNorm (weakFDeriv μ U g) 1 (μ.restrict U)) ^ Q) := mul_le_mul' le_rfl hweak
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le]; ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The level sets of `g` are contained, in measure, in level sets of the truncations `v k` (step in
the proof of `exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset`). -/
private theorem exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset_hlevel
    (c : E) (r h : ℝ) {M : ℝ≥0∞} (hM_def : M = (μ (coneBall c r (h / 2)))⁻¹) {U : Opens E}
    {A : Set E} {f : E → ℝ} (hA : MeasurableSet A) (hf : MemWkp μ U 1 1 f) {ν : Measure E}
    (hν_def : ν = μ.restrict A) {νU : Measure E} (hνU_def : νU = μ.restrict (U : Set E)) {g : E → ℝ}
    (hg_def : g = hf.memLp.aestronglyMeasurable.mk f) {X : ℝ≥0∞} (hX_def : X = eLpNorm g 1 νU)
    {β : ℝ≥0∞} (hβ_def : β = M * X) {τ : ℝ} (hτ_def : τ = 2 * β.toReal) {a : ℕ → ℝ}
    (ha_def : a = fun k ↦ τ * 2 ^ k) (ha0 : ∀ k, 0 < a k) {v : ℕ → E → ℝ}
    (hv_def : v = fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k))
    (hmean : ∀ k, M * eLpNorm (v k) 1 νU ≤ ENNReal.ofReal (a k / 2)) :
    ∀ k, ν {x | τ * 2 ^ (k + 1) < |g x|} ≤ μ {x | x ∈ A ∧ M * eLpNorm (v k) 1 νU + ENNReal.ofReal (a
    k / 4) < ‖v k x‖ₑ} := by
  subst hv_def ha_def hτ_def hβ_def hX_def hg_def hνU_def hν_def hM_def
  set M : ℝ≥0∞ := (μ (coneBall c r (h / 2)))⁻¹ with hM_def
  set ν : Measure E := μ.restrict A with hν_def
  set νU : Measure E := μ.restrict (U : Set E) with hνU_def
  set g : E → ℝ := hf.memLp.aestronglyMeasurable.mk f with hg_def
  set X : ℝ≥0∞ := eLpNorm g 1 νU with hX_def
  set β : ℝ≥0∞ := M * X with hβ_def
  set τ : ℝ := 2 * β.toReal with hτ_def
  set a : ℕ → ℝ := fun k ↦ τ * 2 ^ k with ha_def
  set v : ℕ → E → ℝ := fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k) with hv_def
  intro k
  rw [Measure.restrict_apply' hA]
  refine measure_mono fun x hx ↦ ⟨hx.2, ?_⟩
  have hx' : 2 * a k < |g x| := by
    have h : τ * 2 ^ (k + 1) < |g x| := hx.1
    change 2 * (τ * 2 ^ k) < |g x|
    calc 2 * (τ * 2 ^ k) = τ * 2 ^ (k + 1) := by ring
      _ < |g x| := h
  have hvx : v k x = a k := by
    simp only [v]
    rw [max_eq_left (by linarith [ha0 k]), min_eq_right (by linarith [ha0 k])]
    ring
  rw [hvx, Real.eNorm_of_nonneg (ha0 k).le]
  calc _ ≤ ENNReal.ofReal (a k / 2) + ENNReal.ofReal (a k / 4) := add_le_add (hmean k) le_rfl
    _ = ENNReal.ofReal (3 * a k / 4) := by
        rw [← ENNReal.ofReal_add (by linarith [ha0 k]) (by linarith [ha0 k])]; congr 1; ring
    _ < ENNReal.ofReal (a k) := (ENNReal.ofReal_lt_ofReal_iff (ha0 k)).2 (by linarith [ha0 k])

omit [μ.IsAddHaarMeasure] in
/-- The `L¹` norms of the weak derivatives of the truncations `v k` sum to at most `Y` (step in the
proof of `exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset`). -/
private theorem exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset_hsum
    (c : E) (r h : ℝ) {M : ℝ≥0∞} (hM_def : M = (μ (coneBall c r (h / 2)))⁻¹) {U : Opens E}
    {f : E → ℝ} (hf : MemWkp μ U 1 1 f) {νU : Measure E} (hνU_def : νU = μ.restrict (U : Set E))
    {g : E → ℝ} (hg_def : g = hf.memLp.aestronglyMeasurable.mk f) (hg : MemWkp μ U 1 1 g) {X : ℝ≥0∞}
    (hX_def : X = eLpNorm g 1 νU) {Y : ℝ≥0∞} (hY_def : Y = eLpNorm (weakFDeriv μ U g) 1 νU)
    {β : ℝ≥0∞} (hβ_def : β = M * X) {τ : ℝ} (hτ_def : τ = 2 * β.toReal) (hτ0 : 0 < τ) {a : ℕ → ℝ}
    (ha_def : a = fun k ↦ τ * 2 ^ k) {v : ℕ → E → ℝ}
    (hv_def : v = fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k))
    (hvW : ∀ k, MemWkp μ U 1 1 (v k))
    (hDv : ∀ k, ∀ᵐ x ∂νU, ‖weakFDeriv μ U (v k) x‖ₑ ≤ {x | a k < |g x| ∧ |g x| < 2 * a k}.indicator
    (fun x ↦ ‖weakFDeriv μ U g x‖ₑ) x) : ∑' k, eLpNorm (weakFDeriv μ U (v k)) 1 νU ≤ Y := by
  subst hv_def ha_def hτ_def hβ_def hY_def hX_def hg_def hνU_def hM_def
  set M : ℝ≥0∞ := (μ (coneBall c r (h / 2)))⁻¹ with hM_def
  set νU : Measure E := μ.restrict (U : Set E) with hνU_def
  set g : E → ℝ := hf.memLp.aestronglyMeasurable.mk f with hg_def
  set X : ℝ≥0∞ := eLpNorm g 1 νU with hX_def
  set Y : ℝ≥0∞ := eLpNorm (weakFDeriv μ U g) 1 νU with hY_def
  set β : ℝ≥0∞ := M * X with hβ_def
  set τ : ℝ := 2 * β.toReal with hτ_def
  set a : ℕ → ℝ := fun k ↦ τ * 2 ^ k with ha_def
  set v : ℕ → E → ℝ := fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k) with hv_def
  have hDvm : ∀ k, AEStronglyMeasurable (weakFDeriv μ U (v k)) νU := fun k ↦
    ((hvW k).memLp_weakFDeriv le_rfl).aestronglyMeasurable
  rw [tsum_congr fun k ↦ eLpNorm_one_eq_lintegral_eNorm (hDvm k), show Y = _ from
    eLpNorm_one_eq_lintegral_eNorm (hg.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
    ← lintegral_tsum fun k ↦ (hDvm k).eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.2 hDv] with x hx
  refine (tsum_le_tsum fun k ↦ ?_).trans (tsum_indicator_dyadic_le hτ0.le |g x|
    ‖weakFDeriv μ U g x‖ₑ)
  by_cases hk : a k < |g x| ∧ |g x| < 2 * a k
  · have h := hx k
    rw [indicator_of_mem (show x ∈ {x | a k < |g x| ∧ |g x| < 2 * a k} from hk)] at h
    rw [indicator_of_mem (show |g x| ∈ {s : ℝ | τ * 2 ^ k < s ∧ s < 2 * (τ * 2 ^ k)}
      from hk)]
    exact h
  · have h := hx k
    rw [indicator_of_notMem (show x ∉ {x | a k < |g x| ∧ |g x| < 2 * a k} from hk),
      nonpos_iff_eq_zero] at h
    rw [h]
    exact bot_le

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
  set n := finrank ℝ E
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set Q : ℝ := (sobolevConjugate n 1 : ℝ) with hQdef
  have hQ1 : 1 < Q := by
    have := lt_sobolevConjugate (n := n) (p := 1) one_pos (by exact_mod_cast hn1)
    exact_mod_cast this
  have hQ0 : 0 < Q := by linarith
  set M := (μ (coneBall c r (h / 2)))⁻¹
  have hMt : M ≠ ⊤ := ENNReal.inv_ne_top.2 (measure_coneBall_ne_zero μ c hr (half_pos hh))
  have hM0 : M ≠ 0 := ENNReal.inv_ne_zero.2 (measure_coneBall_ne_top μ c r _)
  set Cw := ENNReal.ofReal (2 ^ (3 * n + 1) * (‖c‖ + r) ^ (2 * n) /
      (μ.real (ball (0 : E) 1) * r ^ (2 * n))) ^ Q *
    (ENNReal.ofReal (n / 1) * μ (ball (0 : E) 1) * 2 ^ Q)
  have hCw : Cw ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hQ0.le ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (ENNReal.rpow_ne_top_of_nonneg hQ0.le (by simp)))
  set A₁ : ℝ≥0∞ := (1 + 2 ^ Q) * (2 * M) ^ (Q - 1)
  set A₂ : ℝ≥0∞ := 16 ^ Q * Cw
  have hA₁t : A₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hQ0.le (by simp)⟩)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top (by simp) hMt))
  have hA₂t : A₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hQ0.le (by simp)) hCw
  refine ⟨max (A₁ ^ (1 / Q)) (A₂ ^ (1 / Q)), max_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA₁t)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA₂t), fun U A f hA hAU hcone hf ↦ ?_⟩
  set ν := μ.restrict A
  set νU := μ.restrict (U : Set E)
  -- a measurable representative
  set g := hf.memLp.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[νU] g := hf.memLp.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg : MemWkp μ U 1 1 g := hf.congr_ae hfg
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU hfg), eLpNorm_congr_ae hfg,
    eLpNorm_congr_ae (weakFDeriv_congr_ae hfg)]
  set X := eLpNorm g 1 νU
  set Y := eLpNorm (weakFDeriv μ U g) 1 νU
  have hXt : X ≠ ⊤ := hg.memLp.eLpNorm_ne_top
  rcases eq_or_ne X 0 with hX0 | hX0
  · have : g =ᵐ[νU] 0 := (eLpNorm_eq_zero_iff one_ne_zero).1 hX0
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU this)]
    simp
  -- the base level `τ = 2 M ‖g‖_{L¹(U)}`
  set β := M * X
  have hβ0 : β ≠ 0 := mul_ne_zero hM0 hX0
  have hβt : β ≠ ⊤ := ENNReal.mul_ne_top hMt hXt
  set τ : ℝ := 2 * β.toReal
  have hτ0 : 0 < τ := by have := ENNReal.toReal_pos hβ0 hβt; linarith
  have hτe : ENNReal.ofReal τ = 2 * β := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hβt]
  set a : ℕ → ℝ := fun k ↦ τ * 2 ^ k
  have ha0 : ∀ k, 0 < a k := fun k ↦ by positivity
  -- the dyadic slices
  set v : ℕ → E → ℝ := fun k x ↦ min (max (|g x| - a k) 0) (2 * a k - a k)
  have hvW : ∀ k, MemWkp μ U 1 1 (v k) := fun k ↦
    hg.abs.min_max_sub_const (ha0 k).le (by linarith [ha0 k])
  have hvg : ∀ k x, ‖v k x‖ ≤ ‖g x‖ := fun k x ↦ by
    simp only [v, Real.norm_eq_abs]
    have h1 : 0 ≤ min (max (|g x| - a k) 0) (2 * a k - a k) :=
      le_min (le_max_right _ _) (by linarith [ha0 k])
    rw [abs_of_nonneg h1]
    exact (min_le_left _ _).trans (max_le (by linarith [ha0 k]) (abs_nonneg _))
  have hmean : ∀ k, M * eLpNorm (v k) 1 νU ≤ ENNReal.ofReal (a k / 2) := by
    intro k
    calc M * eLpNorm (v k) 1 νU ≤ M * X :=
      mul_le_mul' le_rfl (eLpNorm_mono (by fun_prop) fun x ↦ hvg k x)
      _ = ENNReal.ofReal (τ / 2) := by
          rw [mul_div_cancel_left₀ _ two_ne_zero, ENNReal.ofReal_toReal hβt]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          change τ / 2 ≤ τ * 2 ^ k / 2
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
          nlinarith)
  have hlevel : ∀ k, ν {x | τ * 2 ^ (k + 1) < |g x|} ≤ μ {x | x ∈ A ∧ M * eLpNorm (v k) 1 νU +
      ENNReal.ofReal (a k / 4) < ‖v k x‖ₑ} :=
      exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset_hlevel μ c r h rfl
      hA hf rfl rfl rfl rfl rfl rfl rfl ha0 rfl hmean
  have hterm : ∀ k, ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|} ≤
      A₂ * eLpNorm (weakFDeriv μ U (v k)) 1 νU ^ Q := by
    intro k
    have h16 : ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q =
        16 ^ Q * ENNReal.ofReal (a k / 4) ^ Q := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.ofReal_ofNat 16,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      simp only [a]; ring
    have := rpow_mul_measure_lt_enorm_le_of_forall_finiteCone_subset μ c hr hh hn hA hAU hcone
      (hvW k) (ENNReal.ofReal (a k / 4))
    calc ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|}
        = 16 ^ Q * (ENNReal.ofReal (a k / 4) ^ Q * ν {x | τ * 2 ^ (k + 1) < |g x|}) := by
          rw [h16, mul_assoc (16 ^ Q)]
      _ ≤ 16 ^ Q * (Cw * eLpNorm (weakFDeriv μ U (v k)) 1 νU ^ Q) :=
          mul_le_mul' le_rfl ((mul_le_mul' le_rfl (hlevel k)).trans this)
      _ = _ := by rw [mul_assoc (16 ^ Q)]
  -- the weak differentials of the slices
  have hDv : ∀ k, ∀ᵐ x ∂νU, ‖weakFDeriv μ U (v k) x‖ₑ ≤
      {x | a k < |g x| ∧ |g x| < 2 * a k}.indicator (fun x ↦ ‖weakFDeriv μ U g x‖ₑ) x := by
    intro k
    filter_upwards [hg.abs.weakFDeriv_min_max_sub_const (a k) (2 * a k), hg.weakFDeriv_abs]
      with x h1 h2
    have h1' : weakFDeriv μ U (v k) x = {x | a k < |g x| ∧ |g x| < 2 * a k}.indicator
        (weakFDeriv μ U fun x ↦ |g x|) x := h1
    rw [h1']
    by_cases hx : x ∈ {x | a k < |g x| ∧ |g x| < 2 * a k}
    · rw [indicator_of_mem hx, indicator_of_mem hx, h2, eNorm_smul]
      refine mul_le_of_le_one_left bot_le ?_
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_one.2 ?_
      rcases lt_trichotomy (g x) 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      exact le_of_eq (eNorm_zero (E := E →L[ℝ] ℝ))
  have hsum : ∑' k, eLpNorm (weakFDeriv μ U (v k)) 1 νU ≤ Y :=
      exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset_hsum μ c r h rfl
      hf rfl rfl hg rfl rfl rfl rfl hτ0 rfl rfl hvW hDv
  have hsumQ : ∑' k, eLpNorm (weakFDeriv μ U (v k)) 1 νU ^ Q ≤ Y ^ Q :=
    (ENNRealSequence.tsum_rpow_le_rpow_tsum _ hQ1.le).trans
      (ENNReal.rpow_le_rpow hsum hQ0.le)
  -- the dyadic layer-cake estimate on `A`
  have hdy := lintegral_rpow_le_dyadic (ν := ν) zero_le_one hQ1.le hgm hτ0
  rw [tsum_eq_zero_add' CompleteLattice.summable] at hdy
  have hXA : ∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) ∂ν ≤ X := by
    rw [show X = _ from eLpNorm_one_eq_lintegral_eNorm hg.memLp.aestronglyMeasurable]
    simp only [ENNReal.rpow_one]
    exact lintegral_mono' (Measure.restrict_mono hAU le_rfl) le_rfl
  have hterm0 : ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q * ν {x | τ * 2 ^ 0 < |g x|} ≤
      2 ^ Q * (ENNReal.ofReal τ ^ (Q - 1) * X) := by
    have hcheb : ENNReal.ofReal τ * ν {x | ENNReal.ofReal τ ≤ ‖g x‖ₑ} ≤ X :=
      (mul_meas_ge_le_lintegral₀ hgm.eNorm.aemeasurable _).trans
        (by simpa using hXA)
    have hsub : {x | τ * 2 ^ 0 < |g x|} ⊆ {x | ENNReal.ofReal τ ≤ ‖g x‖ₑ} := fun x hx ↦ by
      simp only [mem_ofPred_eq, pow_zero, mul_one] at hx ⊢
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx.le
    have hτQ : ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q =
        2 ^ Q * (ENNReal.ofReal τ ^ (Q - 1) * ENNReal.ofReal τ) := by
      have e : ENNReal.ofReal τ ^ Q = ENNReal.ofReal τ ^ (Q - 1) * ENNReal.ofReal τ := by
        conv_lhs => rw [show Q = (Q - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ (by simpa using hτ0) ENNReal.ofReal_ne_top, ENNReal.rpow_one]
      rw [zero_add, pow_one, mul_comm τ 2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, e]
    rw [hτQ, mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ((mul_le_mul' le_rfl (measure_mono hsub)).trans
      hcheb))
  have hrest : ∑' k, ENNReal.ofReal (τ * 2 ^ (k + 1 + 1)) ^ Q *
      ν {x | τ * 2 ^ (k + 1) < |g x|} ≤ A₂ * Y ^ Q :=
    (tsum_le_tsum hterm).trans (by rw [ENNReal.tsum_mul_left]; gcongr)
  have hτX : ENNReal.ofReal τ ^ (Q - 1) * X = (2 * M) ^ (Q - 1) * X ^ Q := by
    rw [hτe, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
    congr 1
    conv_rhs => rw [show Q = (Q - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ hX0 hXt, ENNReal.rpow_one]
  have hint : ∫⁻ x, ‖g x‖ₑ ^ Q ∂ν ≤ A₁ * X ^ Q + A₂ * Y ^ Q := by
    refine hdy.trans ?_
    rw [← add_assoc]
    refine add_le_add ?_ hrest
    calc ENNReal.ofReal τ ^ (Q - 1) * ∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) ∂ν +
          ENNReal.ofReal (τ * 2 ^ (0 + 1)) ^ Q * ν {x | τ * 2 ^ 0 < |g x|}
        ≤ ENNReal.ofReal τ ^ (Q - 1) * X + 2 ^ Q * (ENNReal.ofReal τ ^ (Q - 1) * X) :=
          add_le_add (mul_le_mul' le_rfl hXA) hterm0
      _ = A₁ * X ^ Q := by rw [hτX]; ring
  -- taking `Q`-th roots
  have hs0 : (sobolevConjugate n 1 : ℝ≥0∞) ≠ 0 := by
    simpa using (sobolevConjugate_pos one_pos (by exact_mod_cast hn1 : (1 : ℝ≥0) < n)).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.coe_ne_top (by fun_prop),
    ENNReal.coe_toReal, ← hQdef]
  have hQi : 0 < 1 / Q := by positivity
  calc (∫⁻ x, ‖g x‖ₑ ^ Q ∂ν) ^ (1 / Q) ≤ (A₁ * X ^ Q + A₂ * Y ^ Q) ^ (1 / Q) :=
        ENNReal.rpow_le_rpow hint hQi.le
    _ ≤ (A₁ * X ^ Q) ^ (1 / Q) + (A₂ * Y ^ Q) ^ (1 / Q) :=
        ENNReal.rpow_add_le_add_rpow _ _ hQi.le (by rw [div_le_one hQ0]; linarith)
    _ = A₁ ^ (1 / Q) * X + A₂ ^ (1 / Q) * Y := by
        rw [ENNReal.mul_rpow_of_nonneg A₁ _ hQi.le, ENNReal.mul_rpow_of_nonneg A₂ _ hQi.le,
          one_div, ENNReal.rpow_rpow_inv hQ0.ne', ENNReal.rpow_rpow_inv hQ0.ne']
    _ ≤ max (A₁ ^ (1 / Q)) (A₂ ^ (1 / Q)) * X + max (A₁ ^ (1 / Q)) (A₂ ^ (1 / Q)) * Y := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := (mul_add _ _ _).symm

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
  obtain ⟨D, -, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  have hfix := fun d : E ↦
    exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset μ d
      (half_pos hθ) hh hn
  choose Cd hCd hmain using hfix
  refine ⟨∑ d ∈ D, Cd d, ENNReal.sum_lt_top.2 fun d _ ↦ hCd d,
    fun U A f hA hAU hcone hf ↦ ?_⟩
  set B : E → Set E := fun d ↦ A ∩ {x | finiteCone x d h (θ / 2) ⊆ U}
  have hB : A ⊆ ⋃ d ∈ D, B d := fun x hx ↦ by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hD U A h hcone hx)
    exact mem_iUnion₂.2 ⟨d, hd, hx, hxd⟩
  have hq1 : (1 : ℝ≥0∞) ≤ (sobolevConjugate (finrank ℝ E) 1 : ℝ≥0∞) := by
    have := lt_sobolevConjugate (n := finrank ℝ E) (p := 1) one_pos
      (by exact_mod_cast (show 1 < finrank ℝ E by omega))
    exact_mod_cast this.le
  refine (eLpNorm_restrict_le_sum D B hB f hq1).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  exact hmain d U (B d) f
    (hA.inter (isClosed_setOf_finiteCone_subset (U : Set E) d h (θ / 2)).measurableSet)
    (inter_subset_left.trans hAU) (fun x hx ↦ hx.2) hf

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

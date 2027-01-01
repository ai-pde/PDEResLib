import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.Averaging
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate

/-!
# Sobolev embeddings under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space, `1 ≤ p < ∞` and `p ≤ q ≤ ∞` with `1/p - 1/n < 1/q` (for `q = ∞`:
`n < p`). This file proves the Sobolev embedding `W^{1,p}(U) ↪ L^q(A)` for sets `A` with the
cone condition inside `U` (`Sobolev/Domains/Cone/Basic.lean`), from the dyadic cone-averaging
estimate of `Averaging.lean`. The constants depend only on `μ`, the cone constants `h, θ` and
the exponents, not on the size of `U` or `A`; in particular `U` need not be bounded.

## Main results

* `exists_eLpNorm_restrict_le_of_forall_finiteCone_subset`: cones with a **fixed axis** `c`:
  `finiteCone x c h r ⊆ U` for all `x ∈ A ⊆ U` gives
  `‖f‖_{L^q(A)} ≤ C (‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})` for `f ∈ W^{1,p}(U; F)`.
* `exists_eLpNorm_restrict_le_of_coneConditionOn`: the same under `ConeConditionOn U A h θ`
  (the axis depends on the vertex).
* `HasConeCondition.exists_eLpNorm_le`: `W^{1,p}(Ω) ↪ L^q(Ω)` for open `Ω` with the cone
  condition; `HasConeCondition.exists_eLpNorm_top_le`: `W^{1,p}(Ω) ↪ L^∞(Ω)` for `n < p`;
  `HasConeCondition.exists_eLpNorm_le_enorm`: the bundled form `‖u‖_{L^q} ≤ C ‖u‖_{W^{k,p}}`,
  `k ≥ 1` (inner-product `E`).
* `MemWkp.eLpNorm_sub_coneAverage_le`: cone averages approximate `f ∈ W^{1,p}(U)` in `Lᵖ(A)`,
  `‖f - A_ρ f‖_{Lᵖ(A)} ≤ ρ (‖c‖ + r) ‖Df‖_{Lᵖ(U)}`.
* `measure_finiteCone_mul_enorm_le`: **Sobolev's integral representation on a cone** for `C¹`
  functions, `μ(K) ‖ψ x‖ ≤ ∫_K ‖ψ‖ + ((h (‖d‖ + θ))ⁿ / n) ∫_K ‖Dψ z‖ ‖z - x‖^{1-n} dz`.
* `HasConeCondition.nontrivial`: the space is nontrivial if a nonempty set has the cone condition.

## Implementation notes

* **No density argument is needed.** The only input from Sobolev theory is the translation
  estimate `MemWkp.eLpNorm_sub_comp_add_le` (`‖f(· + k) - f‖_{Lᵖ(S)} ≤ ‖k‖ ‖Df‖_{Lᵖ(U)}` when
  all segments `[z, z + k]`, `z ∈ S`, lie in `U`), which holds for every open `U`. The segments
  used by the cone averages lie in the closed cones `{x} ∪ finiteCone x c (2ρ) r`, which are
  convex (`convex_insert_finiteCone`).
* **Measurable choice of axes.** Under `ConeConditionOn U A h θ` the axis depends on the vertex,
  and an arbitrary choice would make the averages non-measurable. Instead, a finite set `D` of
  unit axes serves every vertex at aperture `θ / 2` (`exists_finset_forall_coneConditionOn`). The
  sets `{x ∈ A | finiteCone x d h (θ/2) ⊆ U}`, `d ∈ D`, are measurable
  (`isClosed_setOf_finiteCone_subset`) and cover `A`. The fixed-axis estimate is applied on each
  of them, and the results are summed (`eLpNorm_restrict_le_sum`).
* The endpoint `q = p* = np/(n - p)` is not covered: the dyadic series diverges there. It needs
  the Hardy–Littlewood–Sobolev inequality, which Core does not have yet.
* Hölder continuity is not a consequence of the cone condition alone (a slit disc has the cone
  condition, but `W^{1,p}` functions, `p > n`, may jump across the slit). Only the `L^∞` bound is
  stated here; local Hölder estimates on balls are in `Sobolev/Embeddings/Holder/Basic.lean`.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### `W^{1,p} ↪ L^q` under the cone condition -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `z` and `z + k` lie in a closed cone `{x} ∪ finiteCone x c h r ⊆ U`, then the segment
`[z, z + k]` lies in `U`. -/
theorem add_smul_mem_of_mem_insert_finiteCone {U : Set E} {x c z k : E} {h r : ℝ} (hx : x ∈ U)
    (hcone : finiteCone x c h r ⊆ U) (h₁ : z ∈ insert x (finiteCone x c h r))
    (h₂ : z + k ∈ insert x (finiteCone x c h r)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z + t • k ∈ U :=
  insert_subset hx hcone
    (by simpa using (convex_insert_finiteCone x c h r).add_smul_sub_mem h₁ h₂ ht)

/-- **Cone averages approximate Sobolev functions**: if `A ⊆ U` is measurable,
`finiteCone x c h r ⊆ U` for all `x ∈ A` and `0 < ρ < h`, then every `f ∈ W^{1,p}(U; F)`,
`1 ≤ p < ∞`, satisfies `‖f - A_ρ f‖_{Lᵖ(A)} ≤ ρ (‖c‖ + r) ‖Df‖_{Lᵖ(U)}`. -/
theorem MemWkp.eLpNorm_sub_coneAverage_le {U : Opens E} {A : Set E} {f : E → F} {p : ℝ≥0∞}
    (hf : MemWkp μ U p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {c : E} {r h ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (hρh : ρ < h) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U) :
    eLpNorm (f - coneAverage μ f c r ρ) p (μ.restrict A) ≤
      ENNReal.ofReal (ρ * (‖c‖ + r)) * eLpNorm (weakFDeriv μ U f) p (μ.restrict U) := by
  set g := hf.memLp.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ.restrict U] g := hf.memLp.aestronglyMeasurable.ae_eq_mk
  have hg : MemWkp μ U p 1 g := hf.congr_ae hfg
  have hBU (x) (hx : x ∈ A) : ∀ y ∈ coneBall c r ρ, x + y ∈ U := fun y hy ↦
    hcone x hx (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)
  have h₁ : f - coneAverage μ f c r ρ =ᵐ[μ.restrict A] g - coneAverage μ g c r ρ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAU hfg, ae_restrict_mem hA] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, coneAverage_congr_ae hfg (hBU x h₂)]
  rw [eLpNorm_congr_ae h₁, eLpNorm_congr_ae (weakFDeriv_congr_ae hfg)]
  refine PDEResLib.eLpNorm_sub_coneAverage_le
    hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk hr hρ hA (fun x hx ↦
      integrableOn_comp_add_of_memLp hp1 hg.memLp (measure_coneBall_ne_top μ c r ρ) (hBU x hx))
    hp1 hp fun y hy ↦ ?_
  refine (hg.eLpNorm_sub_comp_add_le hp1 hp fun x hx t ht ↦
    add_smul_mem_of_mem_insert_finiteCone (hAU hx) (hcone x hx) (mem_insert x _)
      (mem_insert_of_mem _ (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)) ht).trans ?_
  gcongr
  simpa using ENNReal.ofReal_le_ofReal (norm_lt_of_mem_coneBall hρ.le hy).le

/-- **Cone averages of Sobolev functions in `L^q`**, `p ≤ q ≤ ∞`: under the hypotheses of
`MemWkp.eLpNorm_sub_coneAverage_le`,
`‖A_ρ f‖_{L^q(A)} ≤ μ(B)^{-1/p} ‖f‖_{Lᵖ(U)} + (‖f‖_{Lᵖ(U)} + ρ (‖c‖ + r) ‖Df‖_{Lᵖ(U)})` with
`B = coneBall c r ρ`. -/
theorem MemWkp.eLpNorm_coneAverage_le {U : Opens E} {A : Set E} {f : E → F} {p q : ℝ≥0∞}
    (hf : MemWkp μ U p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q) {c : E} {r h ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hρh : ρ < h) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U) :
    eLpNorm (coneAverage μ f c r ρ) q (μ.restrict A) ≤
      (μ (coneBall c r ρ))⁻¹ ^ (1 / p.toReal) * eLpNorm f p (μ.restrict U) +
        (eLpNorm f p (μ.restrict U) +
          ENNReal.ofReal (ρ * (‖c‖ + r)) * eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) := by
  have hBU (x) (hx : x ∈ A) : ∀ y ∈ coneBall c r ρ, x + y ∈ (U : Set E) := fun y hy ↦
    hcone x hx (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)
  refine (eLpNorm_restrict_le_add_of_forall_enorm_le hA
    (aestronglyMeasurable_coneAverage hf.memLp.aestronglyMeasurable hA hBU)
    (zero_lt_one.trans_le hp1).ne' hp hpq fun x hx ↦
      enorm_coneAverage_le hf.memLp.aestronglyMeasurable hr hρ (hBU x hx)
        (integrableOn_comp_add_of_memLp hp1 hf.memLp (measure_coneBall_ne_top μ c r ρ) (hBU x hx))
        hp1 hp).trans ?_
  gcongr
  rw [← sub_sub_cancel f (coneAverage μ f c r ρ)]
  exact (eLpNorm_sub_le hp1).trans (add_le_add (eLpNorm_mono_measure _
    (Measure.restrict_mono hAU le_rfl)) (hf.eLpNorm_sub_coneAverage_le μ F hp1 hp hr hρ hρh hA hAU
      hcone))

/-- **`W^{1,p}(U) ↪ L^q(A)` for cones with a fixed axis.** Let `c ∈ E`, `r, h > 0`,
`1 ≤ p < ∞`, `p ≤ q ≤ ∞`, `1/p - 1/n < 1/q` (`n = dim E`; for `q = ∞` this is `n < p`). There
is `C < ∞`, depending only on `μ, c, r, h, p, q`, such that for every open `U`, every measurable
`A ⊆ U` with `finiteCone x c h r ⊆ U` for all `x ∈ A`, and every `f ∈ W^{1,p}(U; F)`,
`‖f‖_{L^q(A)} ≤ C (‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`. -/
theorem exists_eLpNorm_restrict_le_of_forall_finiteCone_subset (c : E) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqn : 1 / p.toReal - 1 / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U : Opens E) (A : Set E) (f : E → F), MeasurableSet A →
      A ⊆ U → (∀ x ∈ A, finiteCone x c h r ⊆ U) → MemWkp μ U p 1 f →
      eLpNorm f q (μ.restrict A) ≤
        C * (eLpNorm f p (μ.restrict U) + eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) := by
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_of_translation μ (F := F) c hr hh hp1 hp
    hpq (s := 1) hpqn
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * (‖c‖ + r)) with hK_def
  refine ⟨C * (1 + K), ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    ENNReal.ofReal_lt_top⟩), fun U A f hA hAU hcone hf ↦ ?_⟩
  refine (hmain U A f (K * eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) hA hAU hcone hf.memLp
    fun ρ hρ S k hS hSk ↦ ?_).trans ?_
  · rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    refine (hf.eLpNorm_sub_comp_add_le hp1 hp fun z hz t ht ↦ ?_).trans ?_
    · obtain ⟨x, hx, h₁, h₂⟩ := hSk z hz
      exact add_smul_mem_of_mem_insert_finiteCone (hAU hx)
        ((finiteCone_mono (by linarith [hρ.2]) le_rfl).trans (hcone x hx)) h₁ h₂ ht
    rw [Real.rpow_one, ← mul_assoc]
    gcongr
    rw [hK_def, ← ENNReal.ofReal_mul hρ.1.le, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨x, -, h₁, h₂⟩ := hSk z hz
    have h₃ : ‖k‖ ≤ ‖z + k - x‖ + ‖z - x‖ := by simpa using norm_sub_le (z + k - x) (z - x)
    linarith [norm_sub_le_of_mem_insert_finiteCone (by linarith [hρ.1]) hr.le h₁,
      norm_sub_le_of_mem_insert_finiteCone (by linarith [hρ.1]) hr.le h₂]
  · rw [mul_assoc, one_add_mul K, mul_add K]
    gcongr
    exacts [le_self_add, le_add_self]

/-- **`W^{1,p}(U) ↪ L^q(A)` under the cone condition.** Let `h, θ > 0`, `1 ≤ p < ∞`,
`p ≤ q ≤ ∞` and `1/p - 1/n < 1/q` (`n = dim E`; for `q = ∞` this is `n < p`). There is
`C < ∞`, depending only on `μ, h, θ, p, q`, such that for every open `U`, every measurable
`A ⊆ U` with `ConeConditionOn U A h θ`, and every `f ∈ W^{1,p}(U; F)`,
`‖f‖_{L^q(A)} ≤ C (‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`. The constant does not depend on the size of
`U` or `A`. -/
theorem exists_eLpNorm_restrict_le_of_coneConditionOn {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqn : 1 / p.toReal - 1 / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U : Opens E) (A : Set E) (f : E → F), MeasurableSet A →
      A ⊆ U → ConeConditionOn (U : Set E) A h θ → MemWkp μ U p 1 f →
      eLpNorm f q (μ.restrict A) ≤
        C * (eLpNorm f p (μ.restrict U) + eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) :=
  exists_eLpNorm_restrict_le_of_forall_axis hθ (hp1.trans hpq) (fun U : Opens E ↦ (U : Set E))
    fun d ↦ exists_eLpNorm_restrict_le_of_forall_finiteCone_subset μ F d (half_pos hθ) hh hp1 hp
      hpq hpqn

/-- **`W^{1,p}(Ω) ↪ L^q(Ω)` on open sets with the cone condition**, `1 ≤ p < ∞`, `p ≤ q ≤ ∞`,
`1/p - 1/n < 1/q`: there is `C < ∞` with `‖f‖_{L^q(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for
all `f ∈ W^{1,p}(Ω; F)`. -/
theorem HasConeCondition.exists_eLpNorm_le {Ω : Opens E} (hΩ : HasConeCondition (Ω : Set E))
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqn : 1 / p.toReal - 1 / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f q (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hΩ
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_of_coneConditionOn μ F hh hθ hp1 hp hpq hpqn
  exact ⟨C, hC, fun f hf ↦ hmain Ω Ω f Ω.isOpen.measurableSet subset_rfl hc hf⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If a nonempty set has the cone condition, then `E` is nontrivial. -/
theorem HasConeCondition.nontrivial {Ω : Set E} (hΩ : HasConeCondition Ω) (hne : Ω.Nonempty) :
    Nontrivial E := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨h, θ, -, -, hc⟩ := hΩ
  obtain ⟨d, hd, -⟩ := hc x hx
  exact ⟨⟨d, 0, fun h0 ↦ by simp [h0] at hd⟩⟩

/-- **`W^{1,p}(Ω) ↪ L^∞(Ω)` for `p > n` on open sets with the cone condition**: there is
`C < ∞` with `‖f‖_{L^∞(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for all `f ∈ W^{1,p}(Ω; F)`,
`n < p < ∞`. -/
theorem HasConeCondition.exists_eLpNorm_top_le {Ω : Opens E} (hΩ : HasConeCondition (Ω : Set E))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hnp : (finrank ℝ E : ℝ≥0∞) < p) (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f ⊤ (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | hne
  · exact ⟨1, ENNReal.one_lt_top, fun f _ ↦ by simp [hΩe]⟩
  have := hΩ.nontrivial hne
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have hnP : (finrank ℝ E : ℝ) < p.toReal := ENNReal.toReal_strict_mono hp hnp
  refine hΩ.exists_eLpNorm_le μ F hp1 hp le_top ?_
  simpa using one_div_lt_one_div_of_lt hn hnP

/-! ### The integral representation on a cone -/

/-- **Sobolev's integral representation on a cone**: for `ψ` of class `C¹` on an open set `U`
containing the vertex `x` and the cone `K = finiteCone x d h θ` (`h, θ ≥ 0`, `n = dim E`),
`μ(K) ‖ψ x‖ ≤ ∫_K ‖ψ‖ + ((h (‖d‖ + θ))ⁿ / n) ∫_K ‖Dψ z‖ ‖z - x‖^{1-n} dz`. -/
theorem measure_finiteCone_mul_enorm_le [Nontrivial E] {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {x d : E} {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hxU : x ∈ U)
    (hK : finiteCone x d h θ ⊆ U) :
    μ (finiteCone x d h θ) * ‖ψ x‖ₑ ≤ ∫⁻ y in finiteCone x d h θ, ‖ψ y‖ₑ ∂μ +
      ENNReal.ofReal ((h * (‖d‖ + θ)) ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ z in finiteCone x d h θ, ‖fderiv ℝ ψ z‖ₑ / ‖z - x‖ₑ ^ (finrank ℝ E - 1) ∂μ := by
  set K := finiteCone x d h θ
  have hKm : MeasurableSet K := (isOpen_finiteCone x d h θ).measurableSet
  have hstar : ∀ y ∈ insert x K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ insert x K :=
    fun y hy t ht ↦ (convex_insert_finiteCone x d h θ).add_smul_sub_mem (mem_insert x K) hy ht
  have hriesz := setLIntegral_enorm_sub_le_riesz_of_starShaped (μ := μ) hU hψ (hKm.insert x)
    (insert_subset hxU hK) hstar
    (fun y hy ↦ norm_sub_le_of_mem_insert_finiteCone hh hθ hy)
  rw [Measure.restrict_congr_set (insert_ae_eq_self x K)] at hriesz
  have hm : AEMeasurable (fun y ↦ ‖ψ y‖ₑ) (μ.restrict K) :=
    ((hψ.continuousOn.mono hK).aestronglyMeasurable hKm).eNorm
  calc μ K * ‖ψ x‖ₑ = ∫⁻ _ in K, ‖ψ x‖ₑ ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in K, (‖ψ y‖ₑ + ‖ψ y - ψ x‖ₑ) ∂μ := lintegral_mono fun y ↦ by
          simpa using eNorm_sub_le (a := ψ y) (b := ψ y - ψ x)
    _ = ∫⁻ y in K, ‖ψ y‖ₑ ∂μ + ∫⁻ y in K, ‖ψ y - ψ x‖ₑ ∂μ := lintegral_add_left' hm _
    _ ≤ _ := add_le_add le_rfl hriesz

end Sobolev

/-! ### The bundled space -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **`W^{k,p}(Ω) ↪ L^q(Ω)` in the bundled space**, `k ≥ 1`, on an open set with the cone
condition, `1 ≤ p < ∞`, `p ≤ q ≤ ∞`, `1/p - 1/n < 1/q`: there is `C < ∞` with
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`. -/
theorem HasConeCondition.exists_eLpNorm_le_enorm {Ω : Opens E}
    (hΩ : HasConeCondition (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqn : 1 / p.toReal - 1 / finrank ℝ E < 1 / q.toReal) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p k F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_le μ F Fact.out hp hpq hpqn
  exact ⟨C * 2, ENNReal.mul_lt_top hC ENNReal.ofNat_lt_top, fun u ↦ mul_assoc C 2 _ ▸
    (hmain u (u.memWkp.of_le hk)).trans
      (mul_le_mul' le_rfl (u.eLpNorm_add_eLpNorm_weakFDeriv_le_enorm hk))⟩

end Bundled

end PDEResLib

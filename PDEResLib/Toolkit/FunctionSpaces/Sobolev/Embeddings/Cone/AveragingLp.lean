import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.Averaging
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate

/-!
# Sobolev embeddings under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space, `1 ≤ p < ∞` and `p ≤ q ≤ ∞` with `1/p - 1/n < 1/q` (for `q = ∞`:
`n < p`). This file proves the Sobolev embedding `W^{1,p}(U) ↪ L^q(A)` for sets `A` with the
cone condition inside `U` (`Sobolev/Domains/Cone.lean`), from the dyadic cone-averaging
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

Auxiliary: `eLpNorm_restrict_union_le`, `eLpNorm_restrict_le_sum` (`L^q` norms over finite
unions).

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

/-! ### `L^q` norms over finite unions -/

section Union

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : Type*} [NormedAddCommGroup F]

/-- `‖f‖_{L^q(S ∪ T)} ≤ ‖f‖_{L^q(S)} + ‖f‖_{L^q(T)}` for `1 ≤ q`. -/
theorem eLpNorm_restrict_union_le (S T : Set α) (f : α → F) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f q (ν.restrict (S ∪ T)) ≤
      eLpNorm f q (ν.restrict S) +
        eLpNorm f q (ν.restrict T) := by
  by_cases hS : AEStronglyMeasurable f (ν.restrict S)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hS, top_add]
    exact le_top
  by_cases hT : AEStronglyMeasurable f (ν.restrict T)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hT, add_top]
    exact le_top
  have hST := aestronglyMeasurable_union_iff.2 ⟨hS, hT⟩
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [eLpNorm_exponent_top hST, eLpNorm_exponent_top hS, eLpNorm_exponent_top hT]
    refine eLpNormEssSup_le_of_ae_enorm_bound ((ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩)
    · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν.restrict S)] with x hx
      exact hx.trans le_self_add
    · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν.restrict T)] with x hx
      exact hx.trans le_add_self
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hQ : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hST,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hS,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hT]
  calc (∫⁻ x in S ∪ T, ‖f x‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal)
      ≤ (∫⁻ x in S, ‖f x‖ₑ ^ q.toReal ∂ν + ∫⁻ x in T, ‖f x‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_union_le _ _ _) (by positivity)
    _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
        ((div_le_one (by linarith)).2 hQ)

/-- `‖f‖_{L^q(A)} ≤ ∑ᵢ ‖f‖_{L^q(Bᵢ)}` if `A ⊆ ⋃ᵢ Bᵢ` (a finite union), `1 ≤ q`. -/
theorem eLpNorm_restrict_le_sum {ι : Type*} (s : Finset ι) {A : Set α} (B : ι → Set α)
    (hAB : A ⊆ ⋃ i ∈ s, B i) (f : α → F) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f q (ν.restrict A) ≤
      ∑ i ∈ s, eLpNorm f q (ν.restrict (B i)) := by
  classical
  suffices H : ∀ s : Finset ι,
      eLpNorm f q (ν.restrict (⋃ i ∈ s, B i)) ≤
        ∑ i ∈ s, eLpNorm f q (ν.restrict (B i)) from
    (eLpNorm_mono_measure _ (Measure.restrict_mono hAB le_rfl)).trans (H s)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty,
      Finset.sum_empty, nonpos_iff_eq_zero]
    rw [eLpNorm_measure_zero]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (eLpNorm_restrict_union_le _ _ f hq).trans (add_le_add le_rfl ih)

end Union

/-! ### `W^{1,p} ↪ L^q` under the cone condition -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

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
  have hBU : ∀ x ∈ A, ∀ y ∈ coneBall c r ρ, x + y ∈ U := fun x hx y hy =>
    hcone x hx (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)
  -- the averages of `f` and `g` agree on `A`
  have havg : ∀ x ∈ A, coneAverage μ f c r ρ x = coneAverage μ g c r ρ x := by
    intro x hx
    have := ae_eq_comp_add_right_restrict (A := coneBall c r ρ) (h := x) hfg
      (fun y hy => by rw [add_comm]; exact hBU x hx y hy)
    simp only [coneAverage, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [this] with y hy
    rw [add_comm x y]; exact hy
  have h₁ : eLpNorm (f - coneAverage μ f c r ρ) p (μ.restrict A) =
      eLpNorm (g - coneAverage μ g c r ρ) p (μ.restrict A) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAU hfg, ae_restrict_mem hA] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, havg x h₂]
  rw [h₁, eLpNorm_congr_ae (weakFDeriv_congr_ae hfg)]
  refine PDEResLib.eLpNorm_sub_coneAverage_le hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk hr hρ hA
    (fun x hx => integrableOn_comp_add_of_memLp hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk hp1 hg.memLp
      (measure_coneBall_ne_top μ c r ρ) (hBU x hx)) hp1 hp fun y hy => ?_
  have hseg : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • y ∈ U := by
    intro x hx t ht
    have hmem := (convex_insert_finiteCone x c h r).add_smul_sub_mem (mem_insert x _)
      (mem_insert_of_mem _ (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)) ht
    rw [add_sub_cancel_left] at hmem
    rcases hmem with hmem | hmem
    · rw [hmem]; exact hAU hx
    · exact hcone x hx hmem
  refine (hg.eLpNorm_sub_comp_add_le hp1 hp hseg).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_lt_of_mem_coneBall hρ.le hy).le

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
    ENNReal.ofReal_lt_top⟩), fun U A f hA hAU hcone hf => ?_⟩
  set D := eLpNorm (weakFDeriv μ U f) p (μ.restrict U)
  refine (hmain U A f (K * D) hA hAU hcone hf.memLp ?_).trans ?_
  · intro ρ hρ S k hS hSk
    -- the segments `[z, z + k]` lie in a closed cone, hence in `U`
    have hseg : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, z + t • k ∈ U := by
      intro z hz t ht
      obtain ⟨x, hx, h₁, h₂⟩ := hSk z hz
      have hmem := (convex_insert_finiteCone x c (2 * ρ) r).add_smul_sub_mem h₁ h₂ ht
      rw [add_sub_cancel_left] at hmem
      rcases hmem with hmem | hmem
      · rw [hmem]; exact hAU hx
      · exact hcone x hx (finiteCone_mono (by linarith [hρ.2]) le_rfl hmem)
    have hk : ∀ z ∈ S, ‖k‖ ≤ ρ * (4 * (‖c‖ + r)) := by
      intro z hz
      obtain ⟨x, hx, h₁, h₂⟩ := hSk z hz
      have e₁ := norm_sub_le_of_mem_insert_finiteCone (by linarith [hρ.1]) hr.le h₁
      have e₂ := norm_sub_le_of_mem_insert_finiteCone (by linarith [hρ.1]) hr.le h₂
      calc ‖k‖ = ‖(z + k - x) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z + k - x‖ + ‖z - x‖ := norm_sub_le _ _
        _ ≤ ρ * (4 * (‖c‖ + r)) := by linarith
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    refine (hf.eLpNorm_sub_comp_add_le hp1 hp hseg).trans ?_
    rw [Real.rpow_one, ← mul_assoc]
    gcongr
    rw [hK_def, ← ENNReal.ofReal_mul hρ.1.le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hk z hz)
  · calc C * (eLpNorm f p (μ.restrict U) + K * D)
        ≤ C * ((1 + K) * (eLpNorm f p (μ.restrict U) + D)) := by
          gcongr
          calc eLpNorm f p (μ.restrict U) + K * D
              ≤ (1 + K) * eLpNorm f p (μ.restrict U) + (1 + K) * D := by
                gcongr
                · exact le_mul_of_one_le_left (by positivity) le_self_add
                · exact le_add_self
            _ = _ := by ring
      _ = _ := by ring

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
        C * (eLpNorm f p (μ.restrict U) + eLpNorm (weakFDeriv μ U f) p (μ.restrict U)) := by
  obtain ⟨D, -, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  have hfix := fun d : E => exists_eLpNorm_restrict_le_of_forall_finiteCone_subset μ F d
    (half_pos hθ) hh hp1 hp hpq hpqn
  choose Cd hCd hmain using hfix
  refine ⟨∑ d ∈ D, Cd d, ENNReal.sum_lt_top.2 fun d _ => hCd d,
    fun U A f hA hAU hcone hf => ?_⟩
  set B : E → Set E := fun d => A ∩ {x | finiteCone x d h (θ / 2) ⊆ U}
  have hB : A ⊆ ⋃ d ∈ D, B d := fun x hx => by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hD U A h hcone hx)
    exact mem_iUnion₂.2 ⟨d, hd, hx, hxd⟩
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hm : AEStronglyMeasurable f (μ.restrict A) :=
    hf.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hAU le_rfl)
  refine (eLpNorm_restrict_le_sum D B hB f hq1).trans ?_
  refine (Finset.sum_le_sum fun i _ => le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  exact hmain d U (B d) f
    (hA.inter (isClosed_setOf_finiteCone_subset (U : Set E) d h (θ / 2)).measurableSet)
    (inter_subset_left.trans hAU) (fun x hx => hx.2) hf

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
  exact ⟨C, hC, fun f hf => hmain Ω Ω f Ω.isOpen.measurableSet subset_rfl hc hf⟩

/-- **`W^{1,p}(Ω) ↪ L^∞(Ω)` for `p > n` on open sets with the cone condition**: there is
`C < ∞` with `‖f‖_{L^∞(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for all `f ∈ W^{1,p}(Ω; F)`,
`n < p < ∞`. -/
theorem HasConeCondition.exists_eLpNorm_top_le {Ω : Opens E} (hΩ : HasConeCondition (Ω : Set E))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hnp : (finrank ℝ E : ℝ≥0∞) < p) (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f ⊤ (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x, hx⟩
  · exact ⟨1, ENNReal.one_lt_top, fun f _ => by simp [hΩe]⟩
  -- `Ω` is nonempty, so `E` is nontrivial
  obtain ⟨h, θ, -, -, hc⟩ := id hΩ
  obtain ⟨d, hd, -⟩ := hc x hx
  have hnt : Nontrivial E := ⟨⟨d, 0, fun h0 => by simp [h0] at hd⟩⟩
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have hnP : (finrank ℝ E : ℝ) < p.toReal := by
    rw [← ENNReal.toReal_natCast]; exact ENNReal.toReal_strict_mono hp hnp
  refine hΩ.exists_eLpNorm_le μ F hp1 hp le_top ?_
  rw [ENNReal.toReal_top, div_zero, sub_neg]
  exact one_div_lt_one_div_of_lt hn hnP

/-! ### The integral representation on a cone -/

/-- **Sobolev's integral representation on a cone**: for `ψ` of class `C¹` on an open set `U`
containing the vertex `x` and the cone `K = finiteCone x d h θ` (`h, θ > 0`, `n = dim E`),
`μ(K) ‖ψ x‖ ≤ ∫_K ‖ψ‖ + ((h (‖d‖ + θ))ⁿ / n) ∫_K ‖Dψ z‖ ‖z - x‖^{1-n} dz`. -/
theorem measure_finiteCone_mul_enorm_le [Nontrivial E] {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {x d : E} {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) (hxU : x ∈ U)
    (hK : finiteCone x d h θ ⊆ U) :
    μ (finiteCone x d h θ) * ‖ψ x‖ₑ ≤ ∫⁻ y in finiteCone x d h θ, ‖ψ y‖ₑ ∂μ +
      ENNReal.ofReal ((h * (‖d‖ + θ)) ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ z in finiteCone x d h θ, ‖fderiv ℝ ψ z‖ₑ / ‖z - x‖ₑ ^ (finrank ℝ E - 1) ∂μ := by
  set K := finiteCone x d h θ
  have hKm : MeasurableSet K := (isOpen_finiteCone x d h θ).measurableSet
  have hstar : ∀ y ∈ insert x K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ insert x K :=
    fun y hy t ht => (convex_insert_finiteCone x d h θ).add_smul_sub_mem (mem_insert x K) hy ht
  have hriesz := setLIntegral_enorm_sub_le_riesz_of_starShaped (μ := μ) hU hψ (hKm.insert x)
    (insert_subset hxU hK) hstar
    (fun y hy => norm_sub_le_of_mem_insert_finiteCone hh.le hθ.le hy)
  rw [Measure.restrict_congr_set (insert_ae_eq_self x K)] at hriesz
  have hm : AEMeasurable (fun y => ‖ψ y‖ₑ) (μ.restrict K) :=
    ((hψ.continuousOn.mono hK).aestronglyMeasurable hKm).enorm
  calc μ K * ‖ψ x‖ₑ = ∫⁻ _ in K, ‖ψ x‖ₑ ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in K, (‖ψ y‖ₑ + ‖ψ y - ψ x‖ₑ) ∂μ := lintegral_mono fun y => by
          calc ‖ψ x‖ₑ = ‖ψ y - (ψ y - ψ x)‖ₑ := by rw [sub_sub_cancel]
            _ ≤ ‖ψ y‖ₑ + ‖ψ y - ψ x‖ₑ := enorm_sub_le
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
  refine ⟨2 * C, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hC, fun u => ?_⟩
  have h₀ : eLpNorm u p (μ.restrict Ω) ≤ ‖u‖ₑ := by
    have := WkpSpace.homogeneousWkpENorm_le_enorm u (Nat.zero_le k)
    rwa [homogeneousWkpENorm_zero_order] at this
  have h₁ : eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤ ‖u‖ₑ := by
    refine le_trans ?_ (WkpSpace.homogeneousWkpENorm_le_enorm u hk)
    rw [eLpNorm_weakFDeriv,
      homogeneousWkpENorm_of_exists ⟨_, u.memWkp.hasWeakFTaylorSeriesUpTo.of_le hk⟩]
    exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hk).aestronglyMeasurable fun x =>
      FrobeniusMultilinear.norm_le_norm_toFrobenius _
  calc eLpNorm u q (μ.restrict Ω)
      ≤ C * (eLpNorm u p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω)) :=
        hmain u (u.memWkp.of_le hk)
    _ ≤ C * (‖u‖ₑ + ‖u‖ₑ) := by gcongr
    _ = 2 * C * ‖u‖ₑ := by ring

end Bundled

end PDEResLib

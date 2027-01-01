import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Constancy

/-!
# Poincaré inequalities from an abstract compact embedding

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
**connected** open set, `F` a real Banach space and `1 ≤ p ≤ ∞`. Suppose that the embedding
`W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is compact, in the sequential form

`(Rellich)`: every sequence bounded in `W^{1,p}(Ω; F)` has a subsequence converging in `Lᵖ(Ω; F)`.

This holds on bounded convex sets (`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`),
on bounded cone-condition sets for `p < ∞`
(`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition`) and on bounded Lipschitz
domains for all `1 ≤ p ≤ ∞`
(`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary`). Under
`(Rellich)` this file proves the Poincaré inequalities of Evans §5.8.1 by the compactness
argument, for all `1 ≤ p ≤ ∞`; the statements take `(Rellich)` as a hypothesis, with the shape of
the conclusions of the theorems above, so that these can be plugged in directly.

## Main results

* `PDEResLib.exists_eLpNorm_le_of_forall_tendsto_const_of_compact`: **Poincaré inequality for a
  class**: if `S ⊆ W^{1,p}(Ω; F)` is invariant under positive scalars and no `W^{1,p}`-limit of
  elements of `S` is a nonzero constant, then `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` on `S`.
* `PDEResLib.exists_eLpNorm_le_of_isClosed_of_compact`: **Poincaré inequality on a closed
  subspace**: the same for a class `S` closed under scalars and under limits in `W^{1,p}(Ω; F)`
  which contains no nonzero constant; `PDEResLib.WkpSpace.exists_eLpNorm_le_of_isClosed_of_compact`:
  the bundled form, for a closed subspace `V` of `W^{1,p}(Ω; F)` (inner-product space `E`), and
  `PDEResLib.WkpSpace.exists_eLpNorm_le_of_isClosed_of_isCompactOperator`: the same with the
  compactness hypothesis in operator form, `IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F)`.
* `PDEResLib.exists_eLpNorm_sub_setAverage_le_of_compact`: **the Poincaré–Wirtinger inequality**
  `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for `μ Ω < ∞`, and
  `PDEResLib.exists_eLpNorm_le_of_setIntegral_eq_zero_of_compact`: its mean-zero form.
* `PDEResLib.exists_eLpNorm_le_of_measure_le_of_compact`: for functions vanishing a.e. on a
  subset of `Ω` of measure at least `m > 0`.

## Implementation notes

The class version is the usual contradiction argument: normalize a sequence violating the bound,
extract an `Lᵖ`-convergent subsequence by `(Rellich)`, and identify the limit as a constant by
the constancy of functions with zero weak differential on connected open sets
(`PDEResLib.exists_ae_eq_const_of_hasWeakFDeriv_zero`). The other statements are instances of
it. No finite dimension of `F` and no finiteness of `p` is used.

**Internal tool** (decision of 24 Nov 2026). This file is proof infrastructure: it lets the
compactness argument be written once. The public Poincaré results are the concrete ones, stated
for geometric classes of domains: bounded cone-condition domains, `p < ∞`
(`Sobolev/Compactness/Cone/Poincare.lean`), bounded Lipschitz domains, all `1 ≤ p ≤ ∞`
(`Sobolev/Compactness/Lipschitz/Poincare.lean`), and bounded convex sets
(`Sobolev/Compactness/Convex/Poincare.lean`, `Sobolev/Compactness/Convex/Consequences.lean`).
New consumers should use those.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Constants are Sobolev functions**: if the constant function `c` lies in `Lᵖ(Ω)`, then it
lies in `W^{1,p}(Ω; F)`. -/
theorem memWkp_one_const {p : ℝ≥0∞} {c : F} (hc : MemLp (fun _ ↦ c) p (μ.restrict Ω)) :
    MemWkp μ Ω p 1 (fun _ ↦ c) :=
  memWkp_one_iff.2 ⟨hc, 0, hasWeakFDeriv_const c, MemLp.zero (ε := E →L[ℝ] F)⟩

/-- The first weak derivative of a constant function vanishes a.e. -/
theorem weakIteratedFDeriv_one_const (c : F) :
    weakIteratedFDeriv μ Ω 1 (fun _ : E ↦ c) =ᵐ[μ.restrict Ω] 0 :=
  (weakIteratedFDeriv_ae_eq_iteratedFDeriv contDiffOn_const le_rfl).trans
    (by rw [iteratedFDeriv_const_of_ne one_ne_zero])

/-- **Poincaré inequality for a class, from a compact embedding**: let `Ω` be a connected open set
on which bounded sequences of `W^{1,p}(Ω; F)` have subsequences converging in `Lᵖ(Ω)`, and let
`S ⊆ W^{1,p}(Ω; F)` be invariant under multiplication by positive scalars and such that no
`W^{1,p}(Ω)`-limit of elements of `S` is a nonzero constant: if `fₙ ∈ S`, `fₙ → c` in `Lᵖ(Ω)` and
`Dfₙ → 0` in `Lᵖ(Ω)`, then `c = 0`. Then there is `C ≥ 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for
every `f ∈ S`. -/
theorem exists_eLpNorm_le_of_forall_tendsto_const_of_compact (hΩ : IsPreconnected (Ω : Set E))
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0))
    {S : Set (E → F)} (hS : ∀ f ∈ S, MemWkp μ Ω p 1 f)
    (hscale : ∀ f ∈ S, ∀ c : ℝ, 0 < c → c • f ∈ S)
    (hlim : ∀ f : ℕ → E → F, (∀ n, f n ∈ S) → ∀ c : F,
      Tendsto (fun n ↦ eLpNorm (f n - fun _ ↦ c) p (μ.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω)) atTop
        (𝓝 0) → c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ S, eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  by_contra hcon
  push Not at hcon
  choose f hfS hlt using fun n : ℕ ↦ hcon ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
  have hf : ∀ n, MemWkp μ Ω p 1 (f n) := fun n ↦ hS _ (hfS n)
  set A : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (f n) p (μ.restrict Ω)
  have hA0 : ∀ n, A n ≠ 0 := fun n ↦ (bot_le.trans_lt (hlt n)).ne'
  have hAtop : ∀ n, A n ≠ ∞ := fun n ↦ (hf n).memLp.eLpNorm_ne_top
  have hα : ∀ n, 0 < (A n).toReal := fun n ↦ ENNReal.toReal_pos (hA0 n) (hAtop n)
  have hαe : ∀ n, ‖((A n).toReal)⁻¹‖ₑ = (A n)⁻¹ := fun n ↦ by
    rw [Real.eNorm_of_nonneg (inv_nonneg.2 (hα n).le), ENNReal.ofReal_inv_of_pos (hα n),
      ENNReal.ofReal_toReal (hAtop n)]
  -- normalize: `g n = f n / ‖f n‖_p`
  set g : ℕ → E → F := fun n ↦ ((A n).toReal)⁻¹ • f n
  have hg : ∀ n, MemWkp μ Ω p 1 (g n) := fun n ↦ (hf n).const_smul _
  have hgA : ∀ n, eLpNorm (g n) p (μ.restrict Ω) = 1 := fun n ↦ by
    rw [eLpNorm_const_smul, hαe, ENNReal.inv_mul_cancel (hA0 n) (hAtop n)]
  have hDg : ∀ n : ℕ, eLpNorm (weakIteratedFDeriv μ Ω 1 (g n)) p (μ.restrict Ω) ≤
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    have hs : eLpNorm (weakIteratedFDeriv μ Ω 1 (g n)) p (μ.restrict Ω) = ‖((A n).toReal)⁻¹‖ₑ *
        eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) :=
      (eLpNorm_congr_ae ((hf n).weakIteratedFDeriv_const_smul _ le_rfl)).trans
        (eLpNorm_const_smul _ _ _ _)
    rw [hs, hαe, ENNReal.le_inv_iff_mul_le, mul_assoc, mul_comm (eLpNorm _ _ _),
      ← ENNReal.ofReal_natCast]
    exact (mul_le_mul' le_rfl (hlt n).le).trans (ENNReal.inv_mul_le_one _)
  -- a subsequence converges in `Lᵖ`
  obtain ⟨h, φ, hφ, hh, hlimh⟩ := hcpt g hg 1 (fun n ↦ by rw [hgA n, ENNReal.ofReal_one])
    fun n ↦ (hDg n).trans (by
      rw [ENNReal.ofReal_one, ENNReal.inv_le_one]; exact_mod_cast n.succ_pos)
  have hDlim : Tendsto (fun k ↦ eLpNorm (weakIteratedFDeriv μ Ω 1 (g (φ k))) p (μ.restrict Ω))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop)
      (fun _ ↦ bot_le) fun k ↦ hDg (φ k)
  -- the limit has zero differential, hence is constant
  have hLp : Tendsto (fun k ↦ (hg (φ k)).memLp.toLp (g (φ k))) atTop (𝓝 (hh.toLp h)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlimh.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hg (φ k)).memLp.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    simp [h1, h2]
  have hDa := hasWeakFDeriv_zero_of_tendsto (fun k ↦ hg (φ k)) hLp hDlim
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_hasWeakFDeriv_zero hΩ hDa
  have hconv : Tendsto (fun k ↦ eLpNorm (g (φ k) - fun _ ↦ c) p (μ.restrict Ω)) atTop (𝓝 0) :=
    hlimh.congr fun k ↦ eLpNorm_congr_ae (by
      filter_upwards [hc, hh.coeFn_toLp] with x h1 h2
      simp only [Pi.sub_apply]
      rw [← h2, h1])
  rw [hlim (fun k ↦ g (φ k)) (fun k ↦ hscale _ (hfS _) _ (inv_pos.2 (hα _))) c hconv hDlim] at hconv
  simp [show (fun _ : E ↦ (0 : F)) = 0 from rfl, hgA] at hconv

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [CompleteSpace F] [Fact (1 ≤ p)] in
/-- On a null set every `Lᵖ` bound holds. -/
private theorem eLpNorm_restrict_eq_zero_of_measure_eq_zero (hΩ0 : μ (Ω : Set E) = 0)
    {G : Type*} [NormedAddCommGroup G] (f : E → G) : eLpNorm f p (μ.restrict Ω) = 0 := by
  rw [Measure.restrict_eq_zero.2 hΩ0, eLpNorm_measure_zero]

/-- **Poincaré inequality on a closed class, from a compact embedding**: let `Ω` be a connected
open set on which bounded sequences of `W^{1,p}(Ω; F)` have subsequences converging in `Lᵖ(Ω)`,
and let `S ⊆ W^{1,p}(Ω; F)` be closed under multiplication by scalars and under limits in
`W^{1,p}(Ω; F)`, and contain no nonzero constant function. Then there is `C ≥ 0` with
`‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ S`. -/
theorem exists_eLpNorm_le_of_isClosed_of_compact (hΩ : IsPreconnected (Ω : Set E))
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0))
    {S : Set (E → F)} (hS : ∀ f ∈ S, MemWkp μ Ω p 1 f) (hsmul : ∀ f ∈ S, ∀ c : ℝ, c • f ∈ S)
    (hclosed : ∀ (f : ℕ → E → F) (g : E → F), (∀ n, f n ∈ S) → MemWkp μ Ω p 1 g →
      Tendsto (fun n ↦ eLpNorm (f n - g) p (μ.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω 1 (f n) - weakIteratedFDeriv μ Ω 1 g) p
        (μ.restrict Ω)) atTop (𝓝 0) → g ∈ S)
    (hconst : ∀ c : F, (fun _ ↦ c) ∈ S → c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ S, eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  refine exists_eLpNorm_le_of_forall_tendsto_const_of_compact hΩ hcpt hS
    (fun f hf c _ ↦ hsmul f hf c) fun f hfS c hfc hDf ↦ ?_
  have hf : ∀ n, MemWkp μ Ω p 1 (f n) := fun n ↦ hS _ (hfS n)
  -- the constant is in `Lᵖ(Ω)`, hence a Sobolev function with zero differential
  obtain ⟨n, hn⟩ := (hfc.eventually (gt_mem_nhds zero_lt_one)).exists
  have hcLp : MemLp (fun _ : E ↦ c) p (μ.restrict Ω) := by
    simpa using (hf n).memLp.sub ((memLp_iff_eLpNorm_of_ne_zero
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 (hn.trans ENNReal.one_lt_top))
  exact hconst c (hclosed f _ hfS (memWkp_one_const hcLp) hfc (hDf.congr fun n ↦
    eLpNorm_congr_ae ((weakIteratedFDeriv_one_const c).mono fun x hx ↦ by simp [hx])))

/-- **The Poincaré–Wirtinger inequality, from a compact embedding**: let `Ω` be a connected open
set of finite measure on which bounded sequences of `W^{1,p}(Ω; F)` have subsequences converging
in `Lᵖ(Ω)`. Then there is `C ≥ 0` with `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every
`f ∈ W^{1,p}(Ω; F)`. -/
theorem exists_eLpNorm_sub_setAverage_le_of_compact (hΩ : IsPreconnected (Ω : Set E))
    (hμΩ : μ Ω ≠ ∞)
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm (fun x ↦ f x - ⨍ y in Ω, f y ∂μ) p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have hp1 : 1 ≤ p := Fact.out
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hμΩ
  rcases eq_or_ne (μ (Ω : Set E)) 0 with hΩ0 | hΩ0
  · exact ⟨0, le_rfl, fun f _ ↦ by simp [eLpNorm_restrict_eq_zero_of_measure_eq_zero hΩ0]⟩
  have hreal : μ.real Ω ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hΩ0, hμΩ⟩
  have hconst : ∀ c : F, MemWkp μ Ω p 1 (fun _ ↦ c) := fun c ↦ memWkp_one_const (memLp_const c)
  -- the class of functions with mean zero
  set S : Set (E → F) := {f | MemWkp μ Ω p 1 f ∧ ∫ x in Ω, f x ∂μ = 0}
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_le_of_forall_tendsto_const_of_compact hΩ hcpt
    (S := S) (fun f hf ↦ hf.1)
    (fun f hf c _ ↦ ⟨hf.1.const_smul c, by simp [integral_smul, hf.2]⟩)
    (fun f hfS c hfc _ ↦ by
      -- `‖c‖ = ‖⨍ fₙ - c‖ ≤ μ(Ω)⁻¹ ‖fₙ - c‖_{L¹} ≤ μ(Ω)^{-1/p} ‖fₙ - c‖_{Lᵖ}`
      set r : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
      have hb : ∀ n, ‖c‖ₑ ≤ (μ Ω)⁻¹ * (eLpNorm (f n - fun _ ↦ c) p (μ.restrict Ω) *
          μ Ω ^ r) := fun n ↦ by
        have hm := ((hfS n).1.memLp.sub (memLp_const c)).aestronglyMeasurable
        have h := enorm_setAverage_sub_rpow_le hΩ0 hμΩ ((hfS n).1.memLp.integrable hp1) c le_rfl
        rw [setAverage_eq, (hfS n).2, smul_zero, zero_sub, eNorm_neg, ENNReal.rpow_one] at h
        simp only [ENNReal.rpow_one] at h
        refine h.trans (mul_le_mul' le_rfl ?_)
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hm
        rwa [eLpNorm_one_eq_lintegral_eNorm hm, Measure.restrict_apply_univ] at h1
      have hlim := ENNReal.Tendsto.const_mul (a := (μ Ω)⁻¹) (ENNReal.Tendsto.mul_const hfc
        (b := μ Ω ^ r) (Or.inr (ENNReal.rpow_ne_top_of_ne_zero hΩ0 hμΩ)))
        (Or.inr (ENNReal.inv_ne_top.2 hΩ0))
      simpa using ge_of_tendsto' hlim hb)
  refine ⟨C, hC0, fun f hf ↦ ?_⟩
  set m : F := ⨍ y in Ω, f y ∂μ
  have hg : MemWkp μ Ω p 1 (fun x ↦ f x - m) := hf.sub (hconst m)
  have hgS : (fun x ↦ f x - m) ∈ S := by
    refine ⟨hg, ?_⟩
    rw [integral_sub (hf.memLp.integrable hp1) (integrable_const m), setIntegral_const,
      show m = (μ.real Ω)⁻¹ • ∫ y in Ω, f y ∂μ from setAverage_eq μ f Ω, smul_smul,
      mul_inv_cancel₀ hreal, one_smul, sub_self]
  refine (hC _ hgS).trans_eq ?_
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf.weakIteratedFDeriv_sub (hconst m) le_rfl,
    weakIteratedFDeriv_one_const m] with x h1 h2
  rw [show (fun x ↦ f x - m) = f - fun _ ↦ m from rfl, h1, Pi.sub_apply, h2, Pi.zero_apply,
    sub_zero]

/-- **The mean-zero Poincaré inequality, from a compact embedding**: under the hypotheses of
`PDEResLib.exists_eLpNorm_sub_setAverage_le_of_compact`, there is `C ≥ 0` with
`‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)` with `∫_Ω f = 0`. -/
theorem exists_eLpNorm_le_of_setIntegral_eq_zero_of_compact (hΩ : IsPreconnected (Ω : Set E))
    (hμΩ : μ Ω ≠ ∞)
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f → ∫ x in Ω, f x ∂μ = 0 →
      eLpNorm f p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_sub_setAverage_le_of_compact hΩ hμΩ hcpt
  refine ⟨C, hC0, fun f hf h0 ↦ (le_of_eq ?_).trans (hC f hf)⟩
  rw [setAverage_eq, h0, smul_zero]
  simp

/-- **Poincaré inequality for functions vanishing on a set of positive measure, from a compact
embedding**: let `Ω` be a connected open set on which bounded sequences of `W^{1,p}(Ω; F)` have
subsequences converging in `Lᵖ(Ω)`, and `m > 0`. Then there is `C ≥ 0` with
`‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)` which vanishes a.e. on some set
`Z ⊆ Ω` of measure `μ Z ≥ m`. -/
theorem exists_eLpNorm_le_of_measure_le_of_compact (hΩ : IsPreconnected (Ω : Set E))
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0))
    {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f → ∀ Z ⊆ (Ω : Set E), m ≤ μ Z →
      f =ᵐ[μ.restrict Z] 0 →
        eLpNorm f p (μ.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set S : Set (E → F) := {f | MemWkp μ Ω p 1 f ∧ ∃ Z ⊆ (Ω : Set E), m ≤ μ Z ∧
    f =ᵐ[μ.restrict Z] 0}
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_le_of_forall_tendsto_const_of_compact hΩ hcpt (S := S)
    (fun f hf ↦ hf.1)
    (fun f hf c _ ↦ ⟨hf.1.const_smul c, hf.2.elim fun Z hZ ↦
      ⟨Z, hZ.1, hZ.2.1, hZ.2.2.mono fun x hx ↦ by simp [hx]⟩⟩)
    (fun f hfS c hfc _ ↦ by
      -- `‖c‖ m^{1/p} ≤ ‖fₙ - c‖_{Lᵖ(Zₙ)} ≤ ‖fₙ - c‖_{Lᵖ(Ω)} → 0`
      by_contra hc
      have hbound : ∀ n, ‖c‖ₑ * m ^ (1 / p.toReal) ≤
          eLpNorm (f n - fun _ ↦ c) p (μ.restrict Ω) := fun n ↦ by
        obtain ⟨Z, hZΩ, hmZ, hZ0⟩ := (hfS n).2
        have hZ0' : μ.restrict Z ≠ 0 := by
          rw [Ne, Measure.restrict_eq_zero]
          exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hm) hmZ).ne'
        calc ‖c‖ₑ * m ^ (1 / p.toReal) ≤ ‖-c‖ₑ * μ Z ^ (1 / p.toReal) := by
              rw [eNorm_neg]; gcongr
          _ = eLpNorm (fun _ : E ↦ -c) p (μ.restrict Z) := by
              rw [eLpNorm_const _ hp0 hZ0', Measure.restrict_apply_univ]
          _ = eLpNorm (f n - fun _ ↦ c) p (μ.restrict Z) := by
              refine eLpNorm_congr_ae (hZ0.mono fun x hx ↦ ?_)
              simp [hx]
          _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hZΩ le_rfl)
      have hpos : 0 < ‖c‖ₑ * m ^ (1 / p.toReal) :=
        ENNReal.mul_pos (eNorm_ne_zero.2 hc)
          (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hm) (by positivity)).ne'
      exact absurd (ge_of_tendsto' hfc hbound) (not_le.2 hpos))
  exact ⟨C, hC0, fun f hf Z hZΩ hmZ hZ0 ↦ hC f ⟨hf, Z, hZΩ, hmZ, hZ0⟩⟩

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré inequality on a closed subspace of `W^{1,p}(Ω; F)`, from a compact embedding**: let
`Ω` be a connected open set on which bounded sequences of `W^{1,p}(Ω; F)` have subsequences
converging in `Lᵖ(Ω)`, and let `V` be a closed subspace of `W^{1,p}(Ω; F)` containing no nonzero
constant function. Then there is `C ≥ 0` with `‖u‖_{Lᵖ(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` for every
`u ∈ V`. -/
theorem WkpSpace.exists_eLpNorm_le_of_isClosed_of_compact (hΩ : IsPreconnected (Ω : Set E))
    (hcpt : ∀ f : ℕ → E → F, (∀ n, MemWkp μ Ω p 1 (f n)) → ∀ M : ℝ,
      (∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      (∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) →
      ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
        Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0))
    (V : Submodule ℝ (WkpSpace μ Ω p 1 F)) (hV : IsClosed (V : Set (WkpSpace μ Ω p 1 F)))
    (hconst : ∀ u ∈ V, ∀ c : F, (u : E → F) =ᵐ[μ.restrict Ω] (fun _ ↦ c) → u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ V, eLpNorm u p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) := by
  rcases eq_or_ne (μ (Ω : Set E)) 0 with hΩ0 | hΩ0
  · exact ⟨0, le_rfl, fun u _ ↦ by simp [eLpNorm_restrict_eq_zero_of_measure_eq_zero hΩ0]⟩
  have hof : ∀ u : WkpSpace μ Ω p 1 F, WkpSpace.ofMemWkp u.memWkp = u := fun u ↦
    WkpSpace.ext (Lp.ext (WkpSpace.coeFn_ofMemWkp u.memWkp))
  set S : Set (E → F) := {f | ∃ h : MemWkp μ Ω p 1 f, WkpSpace.ofMemWkp h ∈ V}
  obtain ⟨C, hC0, hC⟩ := PDEResLib.exists_eLpNorm_le_of_isClosed_of_compact hΩ hcpt (S := S)
    (fun f hf ↦ hf.1) (fun f ⟨h, hV'⟩ c ↦ ⟨h.const_smul c, by
      have : WkpSpace.ofMemWkp (h.const_smul c) = c • WkpSpace.ofMemWkp h :=
        WkpSpace.ext (Lp.ext ((WkpSpace.coeFn_ofMemWkp _).trans (by
          filter_upwards [WkpSpace.coeFn_ofMemWkp h, Lp.coeFn_smul c (WkpSpace.ofMemWkp h).toLp]
            with x h1 h2
          rw [WkpSpace.toLp_smul, h2, Pi.smul_apply, Pi.smul_apply, ← WkpSpace.coeFn_def, h1])))
      rw [this]
      exact V.smul_mem c hV'⟩)
    (fun f g hfS hg h0 h1 ↦ ⟨hg, by
      choose hf hfV using hfS
      refine hV.mem_of_tendsto ((WkpSpace.tendsto_iff_eLpNorm (l := atTop)
        (u := fun n ↦ WkpSpace.ofMemWkp (hf n))).2 fun j hj ↦ ?_) (Eventually.of_forall hfV)
      have e : ∀ n, weakIteratedFDeriv μ Ω j (WkpSpace.ofMemWkp (hf n)) -
          weakIteratedFDeriv μ Ω j (WkpSpace.ofMemWkp hg) =ᵐ[μ.restrict Ω]
          weakIteratedFDeriv μ Ω j (f n) - weakIteratedFDeriv μ Ω j g := fun n ↦
        (weakIteratedFDeriv_congr_ae (WkpSpace.coeFn_ofMemWkp (hf n))).sub
          (weakIteratedFDeriv_congr_ae (WkpSpace.coeFn_ofMemWkp hg))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · refine h0.congr fun n ↦ ?_
        have hm := (hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable
        have hDm := ((hf n).memLp_weakIteratedFDeriv zero_le_one).aestronglyMeasurable.sub
          (hg.memLp_weakIteratedFDeriv zero_le_one).aestronglyMeasurable
        refine (eLpNorm_congr_norm_ae hm hDm ?_).trans (eLpNorm_congr_ae (e n)).symm
        refine ae_of_all _ fun x ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, weakIteratedFDeriv_zero_apply,
          weakIteratedFDeriv_zero_apply, ← map_sub, LinearIsometryEquiv.norm_map]
      · exact h1.congr fun n ↦ (eLpNorm_congr_ae (e n)).symm⟩)
    (fun c ⟨h, hcV⟩ ↦ by
      have h0 := hconst _ hcV c (WkpSpace.coeFn_ofMemWkp h)
      have hc : (fun _ : E ↦ c) =ᵐ[μ.restrict Ω] 0 := by
        refine (WkpSpace.coeFn_ofMemWkp h).symm.trans ?_
        rw [h0]
        exact Lp.coeFn_zero _ _ _
      by_contra hc0
      have hnull : μ.restrict Ω univ = 0 := by
        simpa [hc0] using ae_iff.1 hc
      exact hΩ0 (by rwa [Measure.restrict_apply_univ] at hnull))
  exact ⟨C, hC0, fun u hu ↦ hC u ⟨u.memWkp, by rw [hof]; exact hu⟩⟩

/-- **Poincaré inequality on a closed subspace of `W^{1,p}(Ω; F)`, operator form**: the statement
of `PDEResLib.WkpSpace.exists_eLpNorm_le_of_isClosed_of_compact` with the compactness of the
embedding given as `IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F)` (bounded sets of
`W^{1,p}(Ω; F)` have relatively compact images in `Lᵖ(Ω; F)`). -/
theorem WkpSpace.exists_eLpNorm_le_of_isClosed_of_isCompactOperator
    (hΩ : IsPreconnected (Ω : Set E)) (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F))
    (V : Submodule ℝ (WkpSpace μ Ω p 1 F)) (hV : IsClosed (V : Set (WkpSpace μ Ω p 1 F)))
    (hconst : ∀ u ∈ V, ∀ c : F, (u : E → F) =ᵐ[μ.restrict Ω] (fun _ ↦ c) → u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ V, eLpNorm u p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) := by
  refine WkpSpace.exists_eLpNorm_le_of_isClosed_of_compact hΩ (fun f hf M h0 h1 ↦ ?_) V hV hconst
  set u : ℕ → WkpSpace μ Ω p 1 F := fun n ↦ WkpSpace.ofMemWkp (hf n) with hu
  set B : ℝ := ∑ j : Fin 2, √((Module.finrank ℝ E : ℝ) ^ (j : ℕ)) * max M 0 with hB
  -- the sequence is bounded in `W^{1,p}(Ω; F)`
  have hbd : ∀ n, ‖u n‖ ≤ B := by
    intro n
    refine (WkpSpace.norm_le_sum_eLpNorm (u n)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hle : eLpNorm (weakIteratedFDeriv μ Ω j (u n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M := by
      rw [eLpNorm_congr_ae (weakIteratedFDeriv_congr_ae (WkpSpace.coeFn_ofMemWkp (hf n)))]
      fin_cases j
      · have hm := ((hf n).memLp_weakIteratedFDeriv zero_le_one).aestronglyMeasurable
        refine (eLpNorm_congr_norm_ae hm (hf n).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)).trans_le
          (h0 n)
        simp only [weakIteratedFDeriv_zero_apply, LinearIsometryEquiv.norm_map]
      · exact h1 n
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq ENNReal.toReal_ofReal'
  -- a subsequence of the classes converges in `Lᵖ(Ω; F)`
  obtain ⟨G, -, φ, hφ, hlim⟩ := (hcpt.isCompact_closure_image_closedBall B).tendsto_subseq
    fun n ↦ subset_closure ⟨u n, mem_closedBall_zero_iff.2 (hbd n), rfl⟩
  refine ⟨G, φ, hφ, Lp.memLp G, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ G).1 hlim).congr
    fun n ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [WkpSpace.coeFn_ofMemWkp (hf (φ n))] with x hx
  simp only [Function.comp_apply, Pi.sub_apply]
  rw [← hx]
  rfl

end Bundled

end PDEResLib

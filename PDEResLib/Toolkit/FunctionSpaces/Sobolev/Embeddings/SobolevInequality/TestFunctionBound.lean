import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-!
# Extending inequalities from test functions to `W₀^{k,p}(Ω; F)`

Many inequalities of Sobolev theory (Gagliardo–Nirenberg–Sobolev, Poincaré, Hardy, ...) are first
proved for smooth compactly supported functions and then extended by density. This file provides
the density step once, for the core spaces: `E` is a finite-dimensional real normed space with
its Borel σ-algebra, `μ` a measure on `E` (an additive Haar measure where test functions have to be
Sobolev functions), `Ω : Opens E`, `F` a real Banach space and `1 ≤ p`.

## Main results

* `PDEResLib.MemWkpZero.eLpNorm_le_of_forall_testFunction`: if a bound
  `‖L₀ (D^{j₀} φ)‖_{L^q(ν)} ≤ Σ_{i ∈ s} cᵢ ‖Lᵢ (D^{jᵢ} φ)‖_{Lᵖ(Ω)}` holds for every test function
  `φ ∈ 𝓓(Ω, F)` (`Lᵢ` continuous linear maps on the spaces of multilinear maps, `jᵢ ≤ k`), then it
  holds for every `f ∈ W₀^{k,p}(Ω; F)` with the weak differentials of `f`. The left-hand side may
  be measured in any measure `ν ≪ μ|_Ω` and any exponent `q` (weighted norms, `q = ∞`).
* `PDEResLib.MemWkpZero.eLpNorm_le_of_forall_testFunction_fderiv`: the first-order form
  `‖φ‖_{L^q(ν)} ≤ C ‖Dφ‖_{Lᵖ(Ω)}` for all test functions implies the same bound on
  `W₀^{1,p}(Ω; F)`.
* `PDEResLib.MemWkpZero.eLpNorm_le_of_forall_contDiff`: a bound `‖φ‖_{L^q} ≤ C ‖Dφ‖_{Lᵖ}` for all
  `φ ∈ C¹_c(E; F)` holds on `W₀^{1,p}(Ω; F)` for every open `Ω`, with the same constant.
* `PDEResLib.MemWkp.eLpNorm_le_of_forall_contDiff`: the corresponding bound on `W^{1,p}(E; F)`,
  via `W^{k,p}(E) = W₀^{k,p}(E)` (`PDEResLib.MemWkp.memWkpZero_top`, in
  `Sobolev/Calculus/Approximation/Density.lean`).
* `PDEResLib.eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp`: conversely, a bound on `W^{1,r}(E; F)`
  restricts to `C¹_c(E; F)` with the same constant.

## Implementation notes

The weak differentials enter through `weakIteratedFDeriv`, measured pointwise in the operator norm
as in the definition of `MemWkpZero`. The proof passes to the limit along the approximating test
functions: the right-hand side converges (the `Lᵖ` norms of `Lᵢ (D^{jᵢ} φₙ)` converge), and the
left-hand side is lower semicontinuous along an a.e. convergent subsequence
(`Lp.eLpNorm_lim_le_liminf_eLpNorm`).
-/

open MeasureTheory TopologicalSpace Filter Topology Distributions
open scoped ENNReal NNReal ContDiff

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p q : ℝ≥0∞} {k : ℕ} {f : E → F}

/-! ### Passing to the limit along the approximating test functions -/

section General

omit [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] in
/-- Postcomposition with a continuous linear map preserves convergence in `eLpNorm`. -/
private theorem tendsto_eLpNorm_clm_comp_sub {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T : (E [×m]→L[ℝ] F) →L[ℝ] G) {a : ℕ → E → E [×m]→L[ℝ] F}
    {a₀ : E → E [×m]→L[ℝ] F} {ν : Measure E}
    (h : Tendsto (fun n => eLpNorm (fun x => a n x - a₀ x) p ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => T (a n x) - T (a₀ x)) p ν) atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := ‖T‖)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hmeas : AEStronglyMeasurable (fun x => a n x - a₀ x) ν :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hn.trans ENNReal.one_lt_top).ne
  have hT : AEStronglyMeasurable (fun x => T (a n x) - T (a₀ x)) ν := by
    simp only [← map_sub]
    exact T.continuous.comp_aestronglyMeasurable hmeas
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hT
    (Eventually.of_forall fun x => by rw [← map_sub]; exact T.le_opNorm _) p

/-- **Bounds for test functions extend to `W₀^{k,p}(Ω; F)`** (`1 ≤ p`). Let `L₀` and `Lᵢ`
(`i ∈ s`) be continuous linear maps on the spaces of `j₀`-, resp. `jᵢ`-multilinear maps, with
`j₀, jᵢ ≤ k`, and let `ν ≪ μ|_Ω`. If every test function `φ ∈ 𝓓(Ω, F)` satisfies
`‖L₀ (D^{j₀} φ)‖_{L^q(ν)} ≤ Σ_{i ∈ s} cᵢ ‖Lᵢ (D^{jᵢ} φ)‖_{Lᵖ(Ω)}`, then so does every
`f ∈ W₀^{k,p}(Ω; F)`, with its weak differentials. -/
theorem MemWkpZero.eLpNorm_le_of_forall_testFunction (hf : MemWkpZero μ Ω p k f) (hp : 1 ≤ p)
    {ν : Measure E} (hν : ν ≪ μ.restrict Ω) {j₀ : ℕ} (hj₀ : j₀ ≤ k) {G₀ : Type*}
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] (L₀ : (E [×j₀]→L[ℝ] F) →L[ℝ] G₀)
    {ι : Type*} (s : Finset ι) {j : ι → ℕ} (hj : ∀ i ∈ s, j i ≤ k) {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (L : ∀ i, (E [×j i]→L[ℝ] F) →L[ℝ] G i) (c : ι → ℝ≥0)
    (h : ∀ φ : 𝓓(Ω, F), eLpNorm (fun x => L₀ (iteratedFDeriv ℝ j₀ φ x)) q ν ≤
      ∑ i ∈ s, (c i : ℝ≥0∞) * eLpNorm (fun x => L i (iteratedFDeriv ℝ (j i) φ x)) p
        (μ.restrict Ω)) :
    eLpNorm (fun x => L₀ (weakIteratedFDeriv μ Ω j₀ f x)) q ν ≤
      ∑ i ∈ s, (c i : ℝ≥0∞) * eLpNorm (fun x => L i (weakIteratedFDeriv μ Ω (j i) f x)) p
        (μ.restrict Ω) := by
  obtain ⟨hW, φ, hφ⟩ := hf
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- the right-hand side: `Lᵢ (D^{jᵢ} φₙ) → Lᵢ (D^{jᵢ} f)` in `Lᵖ(Ω)`
  set b : ∀ i, ℕ → E → G i := fun i n x => L i (iteratedFDeriv ℝ (j i) (φ n) x)
  set b₀ : ∀ i, E → G i := fun i x => L i (weakIteratedFDeriv μ Ω (j i) f x)
  set B : ℕ → ℝ≥0∞ := fun n => ∑ i ∈ s, (c i : ℝ≥0∞) *
    (eLpNorm (fun x => b i n x - b₀ i x) p (μ.restrict Ω) + eLpNorm (b₀ i) p (μ.restrict Ω))
  have hB : Tendsto B atTop
      (𝓝 (∑ i ∈ s, (c i : ℝ≥0∞) * eLpNorm (b₀ i) p (μ.restrict Ω))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have h0 := (tendsto_eLpNorm_clm_comp_sub (L i) (hφ (j i) (hj i hi))).add
      (tendsto_const_nhds (x := eLpNorm (b₀ i) p (μ.restrict Ω)))
    rw [zero_add] at h0
    exact ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top)
  have hbB : ∀ n, ∑ i ∈ s, (c i : ℝ≥0∞) * eLpNorm (b i n) p (μ.restrict Ω) ≤ B n := by
    intro n
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ zero_le
    have hb₀ : AEStronglyMeasurable (b₀ i) (μ.restrict Ω) :=
      (L i).continuous.comp_aestronglyMeasurable
        (hW.memLp_weakIteratedFDeriv (hj i hi)).aestronglyMeasurable
    have hbn : AEStronglyMeasurable (b i n) (μ.restrict Ω) :=
      ((L i).continuous.comp
        (continuous_iteratedFDeriv_testFunction (φ n) (j i))).aestronglyMeasurable
    calc eLpNorm (b i n) p (μ.restrict Ω)
        = eLpNorm ((fun x => b i n x - b₀ i x) + b₀ i) p (μ.restrict Ω) := by
          congr 1; funext x; simp
      _ ≤ _ := eLpNorm_add_le hp
  -- the left-hand side: an a.e. convergent subsequence
  set a : ℕ → E → G₀ := fun n x => L₀ (iteratedFDeriv ℝ j₀ (φ n) x)
  have ha : ∀ n, Continuous (a n) := fun n =>
    L₀.continuous.comp (continuous_iteratedFDeriv_testFunction (φ n) j₀)
  have hTIM : TendstoInMeasure (μ.restrict Ω) a atTop
      (fun x => L₀ (weakIteratedFDeriv μ Ω j₀ f x)) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (tendsto_eLpNorm_clm_comp_sub L₀ (hφ j₀ hj₀))
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  have hlimm : AEStronglyMeasurable (fun x => L₀ (weakIteratedFDeriv μ Ω j₀ f x)) ν :=
    L₀.continuous.comp_aestronglyMeasurable ((hW.memLp_weakIteratedFDeriv hj₀).aestronglyMeasurable.mono_ac hν)
  calc eLpNorm (fun x => L₀ (weakIteratedFDeriv μ Ω j₀ f x)) q ν
      ≤ atTop.liminf fun n => eLpNorm (a (ns n)) q ν :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (ha (ns n)).aestronglyMeasurable) _
          hlimm (hν.ae_le hae)
    _ ≤ atTop.liminf fun n => B (ns n) :=
        liminf_le_liminf (Eventually.of_forall fun n => (h (φ (ns n))).trans (hbB (ns n)))
    _ = _ := (hB.comp hns.tendsto_atTop).liminf_eq

end General

/-! ### First-order bounds -/

section FirstOrder

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The order-`0` derivative of a function, read through `continuousMultilinearCurryFin0`, is the
function itself. -/
private theorem continuousMultilinearCurryFin0_iteratedFDeriv_zero (φ : E → F) (x : E) :
    continuousMultilinearCurryFin0 ℝ E F (iteratedFDeriv ℝ 0 φ x) = φ x := by
  simp

/-- **First-order bounds for test functions extend to `W₀^{1,p}(Ω; F)`** (`1 ≤ p`): if every
test function `φ ∈ 𝓓(Ω, F)` satisfies `‖φ‖_{L^q(ν)} ≤ C ‖Dφ‖_{Lᵖ(Ω)}` for a measure `ν ≪ μ|_Ω`,
then `‖f‖_{L^q(ν)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W₀^{1,p}(Ω; F)` (operator norm). -/
theorem MemWkpZero.eLpNorm_le_of_forall_testFunction_fderiv (hf : MemWkpZero μ Ω p 1 f)
    (hp : 1 ≤ p) {ν : Measure E} (hν : ν ≪ μ.restrict Ω) (C : ℝ≥0)
    (h : ∀ φ : 𝓓(Ω, F), eLpNorm φ q ν ≤ C * eLpNorm (fderiv ℝ φ) p (μ.restrict Ω)) :
    eLpNorm f q ν ≤ C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have key := hf.eLpNorm_le_of_forall_testFunction (q := q) hp hν (Nat.zero_le 1)
    (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F) (Finset.univ : Finset Unit)
    (j := fun _ => 1) (fun _ _ => le_rfl) (fun _ => ContinuousLinearMap.id ℝ (E [×1]→L[ℝ] F))
    (fun _ => C) fun φ => ?_
  · simpa using key
  · simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryFin0_iteratedFDeriv_zero, ContinuousLinearMap.id_apply,
      Finset.univ_unique, Finset.sum_singleton]
    refine (h φ).trans (le_of_eq ?_)
    congr 1
    exact eLpNorm_congr_norm_ae
      (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
      (continuous_iteratedFDeriv_testFunction φ 1).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_iteratedFDeriv_one _).symm)

/-- **Whole-space bounds hold on every `W₀^{1,p}(Ω; F)`** (`1 ≤ p`): if
`‖φ‖_{L^q} ≤ C ‖Dφ‖_{Lᵖ}` for every `φ ∈ C¹_c(E; F)`, then `‖f‖_{L^q(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for
every open `Ω` and every `f ∈ W₀^{1,p}(Ω; F)`, with the same constant. -/
theorem MemWkpZero.eLpNorm_le_of_forall_contDiff (hf : MemWkpZero μ Ω p 1 f) (hp : 1 ≤ p)
    (C : ℝ≥0) (h : ∀ φ : E → F, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ q μ ≤ C * eLpNorm (fderiv ℝ φ) p μ) :
    eLpNorm f q (μ.restrict Ω) ≤ C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  hf.eLpNorm_le_of_forall_testFunction_fderiv hp Measure.AbsolutelyContinuous.rfl C fun φ => by
    rw [eLpNorm_restrict_eq_of_support_subset φ.contDiff.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans φ.tsupport_subset)]
    have hd := φ.contDiff.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [← eLpNormWithoutMeasurability_eq (hd.aestronglyMeasurable (μ := μ.restrict Ω)),
      eLpNorm_fderiv_restrict_eq_of_tsupport_subset φ.tsupport_subset,
      eLpNormWithoutMeasurability_eq (hd.aestronglyMeasurable (μ := μ))]
    exact h φ (φ.contDiff.of_le (by exact_mod_cast le_top)) φ.hasCompactSupport

end FirstOrder

/-! ### The whole space -/

section WholeSpace

variable [μ.IsAddHaarMeasure]

/-- **Whole-space bounds on `W^{1,p}(E; F)`** (`1 ≤ p < ∞`): if `‖φ‖_{L^q} ≤ C ‖Dφ‖_{Lᵖ}` for
every `φ ∈ C¹_c(E; F)`, then `‖f‖_{L^q} ≤ C ‖Df‖_{Lᵖ}` for every `f ∈ W^{1,p}(E; F)`. -/
theorem MemWkp.eLpNorm_le_of_forall_contDiff (hf : MemWkp μ ⊤ p 1 f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (C : ℝ≥0) (h : ∀ φ : E → F, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ q μ ≤ C * eLpNorm (fderiv ℝ φ) p μ) :
    eLpNorm f q μ ≤ C * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ := by
  simpa only [restrict_top_eq] using (hf.memWkpZero_top hp hp').eLpNorm_le_of_forall_contDiff hp C h

/-- **Restricting a bound on `W^{1,r}(E; F)` to `C¹_c(E; F)`**: if `‖f‖_{L^q} ≤ C ‖Df‖_{L^r}` for
every `f ∈ W^{1,r}(E; F)` (weak differential, operator norm), then `‖φ‖_{L^q} ≤ C ‖Dφ‖_{L^r}` for
every `φ ∈ C¹_c(E; F)`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_forall_memWkp {r : ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ f : E → F, MemWkp μ ⊤ r 1 f →
      eLpNorm f q μ ≤ C * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) r μ)
    {φ : E → F} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    eLpNorm φ q μ ≤ C * eLpNorm (fderiv ℝ φ) r μ := by
  have hW : MemWkp μ ⊤ r 1 φ := memWkp_of_contDiffOn hφ.contDiffOn fun j hj =>
    ((hφ.continuous_iteratedFDeriv (by exact_mod_cast hj)).memLp_of_hasCompactSupport
      (hφc.iteratedFDeriv j))
  refine (h φ hW).trans (le_of_eq ?_)
  congr 1
  have hae := weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := ⊤) hφ.contDiffOn le_rfl
  rw [restrict_top_eq] at hae
  have hm := (hW.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  rw [restrict_top_eq] at hm
  exact eLpNorm_congr_norm_ae hm (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (hae.mono fun x hx => by rw [hx, norm_iteratedFDeriv_one])

end WholeSpace

end PDEResLib

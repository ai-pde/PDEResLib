import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# Global approximation by smooth functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` an
arbitrary open set, `F` a real Banach space and `1 ≤ p < ∞`. This file proves the theorem of
Meyers and Serrin (Evans §5.3.2, Theorem 2): `C^∞(Ω) ∩ W^{k,p}(Ω; F)` is dense in
`W^{k,p}(Ω; F)`. No regularity of `Ω` and no boundedness is assumed.

## Main results

* `PDEResLib.exists_isCompact_exhaustion_of_isOpen`: an open set is exhausted by compact sets
  `K m ⊆ interior (K (m + 1))` (the cutoffs `χ = 1` on `K m` are
  `PDEResLib.exists_contDiff_eqOn_one_tsupport_subset`,
  `Sobolev/Calculus/Mollification/Basic.lean`).
* `PDEResLib.norm_iteratedFDeriv_smul_le_indicator`: the product of a smooth `ψ` with a function
  smooth on an open set containing `tsupport ψ` (smooth by
  `PDEResLib.contDiff_smul_of_tsupport_subset`) satisfies the Leibniz bound
  `‖D^j (ψ • h)‖ ≤ 1_{tsupport ψ} 2^k B Σ_{l ≤ k} ‖D^l h‖` for `j ≤ k`, `‖D^l ψ‖ ≤ B`.
* `MemWkp.exists_contDiffOn_eLpNorm_sub_le`: **Meyers–Serrin, quantitative form**: for
  `f ∈ W^{k,p}(Ω)` and `ε > 0` there is `g ∈ C^∞(Ω) ∩ W^{k,p}(Ω)` with `‖D^j g - D^j f‖_{Lᵖ(Ω)} ≤ ε`
  for all `j ≤ k` (`D^j g` classical, `D^j f` weak).
* `MemWkp.exists_contDiffOn_tendsto`: **Meyers–Serrin**, sequential form.
* `WkpSpace.dense_setOf_contDiffOn`: **Meyers–Serrin**, bundled form: the elements of
  `W^{k,p}(Ω; F)` with a representative smooth on `Ω` are dense.

## Implementation notes

* The approximant is `g = Σ_i ψ_i • (ρ_{ε_i} ⋆ f)` for the partition of unity
  `ψ_0 = χ_0`, `ψ_{i+1} = χ_{i+1} - χ_i` built from smooth cutoffs `χ_m = 1` on a compact
  exhaustion `K m` of `Ω`. On `K m` only `ψ_0, …, ψ_{m+1}` are nonzero and they sum to `1`.
* On a neighbourhood of `K m`, `g - f = Σ_i ψ_i • (ρ_{ε_i} ⋆ f - f)`, since `Σ_i ψ_i = 1` there.
  The weak Leibniz rule (`HasWeakFTaylorSeriesUpTo.contDiffOn_smul`,
  `Sobolev/Calculus/Leibniz/Leibniz.lean`) gives
  `‖D^j g - D^j f‖_{Lᵖ(K m)} ≤ Σ_i 2^k B_i Σ_{l ≤ k} ‖D^l (ρ_{ε_i} ⋆ f) - D^l f‖_{Lᵖ(T_i)}`
  (`T_i = tsupport ψ_i`),
  which the choice of the radii `ε_i` makes smaller than a summable sequence of weights. The
  bound on `Ω = ⋃ K m` follows by monotone convergence (`eLpNorm_restrict_iUnion_le`).
* The approximants are smooth on `Ω` only; smoothness up to the boundary needs a regular `Ω`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal Manifold

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Cutoffs and exhaustions -/

section Cutoff

/-- **Compact exhaustion of an open set**: an open set `U` is the union of compact sets `K m`
with `K m ⊆ interior (K (m + 1))`. -/
theorem exists_isCompact_exhaustion_of_isOpen {U : Set E} (hU : IsOpen U) :
    ∃ K : ℕ → Set E, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ interior (K (m + 1))) ∧
      ⋃ m, K m = U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  refine ⟨fun m ↦ (↑) '' K m, fun m ↦ (K.isCompact m).image continuous_subtypeVal, fun m ↦ ?_, ?_⟩
  · exact (image_mono (K.subset_interior_succ m)).trans
      (hU.isOpenMap_subtypeVal.image_interior_subset _)
  · rw [← image_iUnion, K.iUnion_eq, image_univ, Subtype.range_coe]

end Cutoff

/-! ### Products with smooth cutoffs -/

section Leibniz

omit [FiniteDimensional ℝ E] in
/-- **Leibniz bound for a cutoff**: let `ψ` be smooth with `‖D^l ψ‖ ≤ B` for `l ≤ k`, and `h`
smooth on an open set containing `tsupport ψ`. Then for `j ≤ k`,
`‖D^j (ψ • h) x‖ ≤ 1_{tsupport ψ}(x) 2^k B Σ_{l ≤ k} ‖D^l h x‖`. -/
theorem norm_iteratedFDeriv_smul_le_indicator {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {U : Set E}
    (hU : IsOpen U) {h : E → F} (hh : ContDiffOn ℝ ∞ h U) (hψU : tsupport ψ ⊆ U) {k j : ℕ}
    (hj : j ≤ k) {B : ℝ} (hB : ∀ l ≤ k, ∀ x, ‖iteratedFDeriv ℝ l ψ x‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y ↦ ψ y • h y) x‖ ≤ (tsupport ψ).indicator
      (fun y ↦ 2 ^ k * B * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l h y‖) x := by
  by_cases hx : x ∈ tsupport ψ
  · rw [indicator_of_mem hx]
    have hxU := hψU hx
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) x)
    have key := norm_iteratedFDerivWithin_smul_le hψ.contDiffOn hh hU.uniqueDiffOn hxU (n := j)
      (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j hU hxU] at key
    refine key.trans ?_
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i ψ U x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) h U x‖
        ≤ ∑ i ∈ Finset.range (j + 1), 2 ^ k * B * ‖iteratedFDeriv ℝ (j - i) h x‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [iteratedFDerivWithin_of_isOpen i hU hxU,
            iteratedFDerivWithin_of_isOpen (j - i) hU hxU]
          have hc : (j.choose i : ℝ) ≤ 2 ^ k := by
            have : j.choose i ≤ 2 ^ k :=
              (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hc (hB i (hi'.trans hj) x) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = 2 ^ k * B * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i h x‖ := by
          rw [← Finset.mul_sum]
          congr 1
          simpa using Finset.sum_range_reflect (fun i ↦ ‖iteratedFDeriv ℝ i h x‖) (j + 1)
      _ ≤ 2 ^ k * B * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l h x‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun _ _ _ ↦ norm_nonneg _) (by positivity)
  · rw [indicator_of_notMem hx, norm_le_zero_iff]
    have : (fun y ↦ ψ y • h y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    rw [(this.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]

end Leibniz

/-! ### The local estimate -/

/-- The telescoping differences `χ 0, χ 1 - χ 0, χ 2 - χ 1, …` of a sequence of functions. -/
private def telescope (χ : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => χ 0
  | i + 1 => χ (i + 1) - χ i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The sum of the consecutive differences of the cutoffs telescopes to the last cutoff. -/
private theorem sum_range_telescope (χ : ℕ → E → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), telescope χ i = χ m := by
  induction m with
  | zero => simp [telescope]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [telescope]

variable [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}

/-- **Local estimate**: let `f ∈ W^{k,p}(Ω)`, `1 ≤ p < ∞`, let `ψ i` (`i ∈ I`) be smooth cutoffs
supported in `Ω` with `‖D^l ψ i‖ ≤ B i` for `l ≤ k`, and `u i` smooth near `tsupport (ψ i)`. If
on an open neighbourhood `A` of a compact `K ⊆ Ω` we have `g = Σ_{i ∈ I} ψ i • u i` and
`Σ_{i ∈ I} ψ i = 1`, then for `j ≤ k`,
`‖D^j g - D^j f‖_{Lᵖ(K)} ≤ Σ_{i ∈ I} 2^k B i Σ_{l ≤ k} ‖D^l (u i) - D^l f‖_{Lᵖ(tsupport (ψ i))}`. -/
private theorem eLpNorm_restrict_iteratedFDeriv_sub_le_sum (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    {ι : Type*} (I : Finset ι) {ψ : ι → E → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψc : ∀ i, HasCompactSupport (ψ i)) (hψΩ : ∀ i, tsupport (ψ i) ⊆ Ω) {B : ι → ℝ}
    (hB : ∀ i, ∀ l ≤ k, ∀ x, ‖iteratedFDeriv ℝ l (ψ i) x‖ ≤ B i) {u : ι → E → F}
    {V : ι → Set E} (hV : ∀ i, IsOpen (V i)) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (V i))
    (hψV : ∀ i, tsupport (ψ i) ⊆ V i) {K A : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hA : IsOpen A) (hKA : K ⊆ A) {g : E → F} (hg : ∀ y ∈ A, g y = ∑ i ∈ I, ψ i y • u i y)
    (hψ1 : ∀ y ∈ A, ∑ i ∈ I, ψ i y = 1) {j : ℕ} (hj : j ≤ k) :
    eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict K) ≤
      ∑ i ∈ I, ENNReal.ofReal (2 ^ k * B i) * ∑ l ∈ Finset.range (k + 1),
        eLpNorm (fun x ↦ iteratedFDeriv ℝ l (u i) x - weakIteratedFDeriv μ Ω l f x) p
          (μ.restrict (tsupport (ψ i))) := by
  classical
  -- smooth functions `v i` on `E` which are `u i` near `tsupport (ψ i)`
  have hv (i : ι) : ∃ v : E → F, ContDiff ℝ ∞ v ∧ ∀ x ∈ tsupport (ψ i), v =ᶠ[𝓝 x] u i := by
    obtain ⟨L, hL, hTL, hLV⟩ := exists_compact_between (hψc i) (hV i) (hψV i)
    obtain ⟨χ, h1, -, h3, h4⟩ := exists_contDiff_eqOn_one_tsupport_subset hL (hV i) hLV
    refine ⟨fun y ↦ χ y • u i y, contDiff_smul_of_tsupport_subset h1 (hV i) h3 (hu i),
      fun x hx ↦ ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 (hTL hx)] with y hy
    simp [h4 hy]
  choose v hv hvu using hv
  have hgs : ContDiffOn ℝ ∞ g A := (ContDiff.sum fun i (_ : i ∈ I) ↦
    contDiff_smul_of_tsupport_subset (hψ i) (hV i) (hψV i) (hu i)).contDiffOn.congr hg
  -- the Leibniz rule for `ψ i • (v i - f)`, and the sum over `i`
  let D (i : ι) (l : ℕ) (x : E) : E [×l]→L[ℝ] F :=
    iteratedFDeriv ℝ l (v i) x - weakIteratedFDeriv μ Ω l f x
  have hsum (J : Finset ι) : HasWeakFTaylorSeriesUpTo μ Ω k
      (∑ i ∈ J, fun x ↦ ψ i x • (v i - f) x)
      (∑ i ∈ J, fun l x ↦ leibniz l (fun m ↦ iteratedFDeriv ℝ m (ψ i) x) (fun m ↦ D i m x)) := by
    induction J using Finset.induction_on with
    | empty => exact .zero
    | insert i J hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (((hasWeakFTaylorSeriesUpTo_iteratedFDeriv
        ((hv i).of_le (by exact_mod_cast le_top)).contDiffOn).sub
        hf.hasWeakFTaylorSeriesUpTo).contDiffOn_smul
          ((hψ i).of_le (by exact_mod_cast le_top)).contDiffOn).add ih
  let W : Opens E := ⟨A, hA⟩ ⊓ Ω
  have hae := ((hsum I).mono_set (Ω' := W) inf_le_right).ae_eq_of_ae_eq
    ((hasWeakFTaylorSeriesUpTo_iteratedFDeriv
      ((hgs.mono inter_subset_left).of_le (by exact_mod_cast le_top))).sub
        (hf.hasWeakFTaylorSeriesUpTo.mono_set (Ω' := W) inf_le_right))
    (ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx ↦ ?_) hj
  swap
  · have h1 (i : ι) : ψ i x • v i x = ψ i x • u i x := by
      by_cases h : x ∈ tsupport (ψ i)
      · rw [(hvu i x h).eq_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul]
    simp only [Finset.sum_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, h1,
      ← Finset.sum_smul, hψ1 x hx.1, one_smul, hg x hx.1]
  -- the pointwise bound
  let Φ (i : ι) (x : E) : ℝ := 2 ^ k * B i * ∑ l ∈ Finset.range (k + 1),
    ‖iteratedFDeriv ℝ l (u i) x - weakIteratedFDeriv μ Ω l f x‖
  have hB0 (i : ι) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0 (Nat.zero_le _) 0)
  have hΦ (i : ι) (x : E) : ‖leibniz j (fun m ↦ iteratedFDeriv ℝ m (ψ i) x) (fun m ↦ D i m x)‖ ≤
      (tsupport (ψ i)).indicator (Φ i) x := by
    by_cases hx : x ∈ tsupport (ψ i)
    · rw [indicator_of_mem hx]
      refine (norm_leibniz_le_of_le j _ fun m hm ↦ hB i m (hm.trans hj) x).trans ?_
      have h1 (s : Finset (Fin j)) : ‖D i (sᶜ).card x‖ ≤ ∑ l ∈ Finset.range (k + 1),
          ‖iteratedFDeriv ℝ l (u i) x - weakIteratedFDeriv μ Ω l f x‖ := by
        simp only [D, ((hvu i x hx).iteratedFDeriv ℝ _).eq_of_nhds]
        exact Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ l (u i) x -
          weakIteratedFDeriv μ Ω l f x‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2
            (Nat.lt_succ_of_le ((card_finset_fin_le sᶜ).trans hj)))
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ h1 s) (hB0 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_comm (B i)]
      push_cast
      simp only [Φ]
      have := hB0 i
      gcongr
      exact one_le_two
    · rw [indicator_of_notMem hx]
      refine (norm_leibniz_le_of_le j _ (M := 0) fun m _ ↦ ?_).trans (zero_mul _).le
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset m h),
        norm_zero]
  -- integration
  have hm {h : E → F} {O S : Set E} (hO : IsOpen O) (hh : ContDiffOn ℝ ∞ h O) (hS : IsClosed S)
      (hSO : S ⊆ O) (hSΩ : S ⊆ Ω) {l : ℕ} (hl : l ≤ k) : AEStronglyMeasurable (fun x ↦
        iteratedFDeriv ℝ l h x - weakIteratedFDeriv μ Ω l f x) (μ.restrict S) :=
    (((ContinuousOn.continuousOn_iteratedFDeriv hh hO (by exact_mod_cast le_top)).mono
      hSO).aestronglyMeasurable hS.measurableSet).sub
        ((hf.memLp_weakIteratedFDeriv hl).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hSΩ le_rfl))
  calc _ ≤ eLpNorm (∑ i ∈ I, (tsupport (ψ i)).indicator (Φ i)) p (μ.restrict K) := by
        refine eLpNorm_mono_ae_real (hm hA hgs hK.isClosed hKA hKΩ hj) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_inter hKA hKΩ) hae] with x hx
        simp only [Pi.sub_apply, Finset.sum_apply] at hx ⊢
        rw [← hx]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hΦ i x)
    _ ≤ ∑ i ∈ I, eLpNorm ((tsupport (ψ i)).indicator (Φ i)) p (μ.restrict K) := eLpNorm_sum_le hp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [eLpNorm_indicator_eq_eLpNorm_restrict
          (isClosed_tsupport _).measurableSet.nullMeasurableSet]
        refine (eLpNorm_mono_measure _ (Measure.restrict_mono subset_rfl
          Measure.restrict_le_self)).trans ?_
        have e : Φ i = (2 ^ k * B i) • ∑ l ∈ Finset.range (k + 1), fun x ↦
            ‖iteratedFDeriv ℝ l (u i) x - weakIteratedFDeriv μ Ω l f x‖ := by
          funext x
          simp [Φ]
        rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hB0 i))]
        gcongr
        refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun l hl ↦ ?_)
        exact (eLpNorm_norm _ (hm (hV i) (hu i) (isClosed_tsupport _) (hψV i) (hψΩ i)
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))).le

/-! ### The Meyers–Serrin theorem -/

/-- **Meyers–Serrin theorem**, quantitative form (Evans §5.3.2, Theorem 2; no assumption on the
open set `Ω`): for `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, and `ε > 0` there is a function `g` smooth on
`Ω` with `g ∈ W^{k,p}(Ω)` and `‖D^j g - D^j f‖_{Lᵖ(Ω)} ≤ ε` for all `j ≤ k` (`D^j g` the classical,
`D^j f` the weak differential). -/
theorem MemWkp.exists_contDiffOn_eLpNorm_sub_le (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ MemWkp μ Ω p k g ∧ ∀ j ≤ k,
      eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) ≤ ε := by
  classical
  wlog hεt : ε ≠ ⊤ generalizing ε
  · obtain ⟨g, h1, h2, h3⟩ := this one_pos ENNReal.one_ne_top
    exact ⟨g, h1, h2, fun j hj ↦ (h3 j hj).trans (by rw [not_not.1 hεt]; exact le_top)⟩
  -- a compact exhaustion and a partition of unity subordinate to it
  obtain ⟨K, hKc, hKi, hKU⟩ := exists_isCompact_exhaustion_of_isOpen Ω.isOpen
  have hKΩ : ∀ m, K m ⊆ Ω := fun m ↦ hKU ▸ subset_iUnion K m
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  choose χ hχs hχc hχΩ hχ1 using fun m ↦
    exists_contDiff_eqOn_one_tsupport_subset (hKc m) Ω.isOpen (hKΩ m)
  set ψ := telescope χ
  have hψs : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦ by
    cases i with
    | zero => exact hχs 0
    | succ i => exact (hχs _).sub (hχs _)
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i ↦ by
    cases i with
    | zero => exact hχc 0
    | succ i => exact (hχc _).sub (hχc _)
  have hψΩ : ∀ i, tsupport (ψ i) ⊆ Ω := by
    intro i
    cases i with
    | zero => exact hχΩ 0
    | succ i =>
      exact (tsupport_binop_subset (fun a b : ℝ ↦ a - b) (sub_zero 0) (χ (i + 1)) (χ i)).trans
        (union_subset (hχΩ _) (hχΩ _))
  have hψsum : ∀ m, ∀ x ∈ K m, ∑ i ∈ Finset.range (m + 1), ψ i x = 1 := fun m x hx ↦ by
    rw [← Finset.sum_apply, sum_range_telescope]
    exact hχ1 m hx
  have hψ0 : ∀ m i, m < i → ∀ x ∈ K m, ψ i x = 0 := by
    intro m i hi x hx
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    change χ (i + 1) x - χ i x = 0
    rw [hχ1 (i + 1) (hKmono (by omega) hx), hχ1 i (hKmono (by omega) hx), sub_self]
  -- bounds for the derivatives of the cutoffs
  have hB : ∀ i, ∃ B : ℝ, ∀ l ≤ k, ∀ x, ‖iteratedFDeriv ℝ l (ψ i) x‖ ≤ B := fun i ↦ by
    have : ∀ l, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ l (ψ i) x‖ ≤ C := fun l ↦
      ((hψs i).continuous_iteratedFDeriv (by exact_mod_cast le_top))
        |>.bounded_above_of_compact_support ((hψc i).iteratedFDeriv l)
    choose C hC using this
    refine ⟨∑ l ∈ Finset.range (k + 1), C l, fun l hl x ↦ (hC l x).trans ?_⟩
    exact Finset.single_le_sum (f := C) (fun l _ ↦ (norm_nonneg _).trans (hC l x))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  choose B hB using hB
  -- summable weights
  obtain ⟨η, hη0, hηε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  -- the radii of the mollifiers
  set b : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
    tendsto_bumpOfRadius_one_div_rOut E
  have hrad : ∀ i, ∃ n : ℕ, tsupport (ψ i) ⊆ shrinkOpens Ω (b n).rOut ∧
      ENNReal.ofReal (2 ^ k * B i) * ∑ l ∈ Finset.range (k + 1), eLpNorm (fun x ↦
        iteratedFDeriv ℝ l ((b n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x -
          weakIteratedFDeriv μ Ω l f x) p (μ.restrict (tsupport (ψ i))) ≤ η i := by
    intro i
    have hT := ENNReal.Tendsto.const_mul (tendsto_finsetSum (Finset.range (k + 1)) fun l hl ↦
      hf.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp hp'
        (hψc i).isCompact (hψΩ i) hb
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (2 ^ k * B i))
    simp only [Finset.sum_const_zero, mul_zero] at hT
    obtain ⟨n, hn1, hn2⟩ := ((hb.eventually
      ((hψc i).isCompact.eventually_subset_shrinkOpens (hψΩ i))).and
        (hT.eventually (gt_mem_nhds (hη0 i)))).exists
    exact ⟨n, hn1, hn2.le⟩
  choose n hnT hne using hrad
  set u : ℕ → E → F := fun i ↦ (b (n i)).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  set V : ℕ → Opens E := fun i ↦ shrinkOpens Ω (b (n i)).rOut
  have hu : ∀ i, ContDiffOn ℝ ∞ (u i) (V i) := fun i ↦ contDiffOn_normed_convolution _
    (locallyIntegrableOn_of_memLp_restrict hf.memLp hp)
  -- the approximant
  set g : E → F := fun x ↦ ∑' i, ψ i x • u i x
  have hgK : ∀ m, ∀ x ∈ K m, g x = ∑ i ∈ Finset.range (m + 1), ψ i x • u i x :=
    fun m x hx ↦ tsum_eq_sum fun i hi ↦ by
      rw [hψ0 m i (by simpa using hi) x hx, zero_smul]
  have hgsm : ContDiffOn ℝ ∞ g Ω := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hKU.symm ▸ hx : x ∈ ⋃ m, K m)
    refine ContDiffAt.contDiffWithinAt ?_
    refine (ContDiff.sum fun i (_ : i ∈ Finset.range (m + 2)) ↦
      contDiff_smul_of_tsupport_subset (hψs i) (V i).isOpen (hnT i) (hu i)).contDiffAt
        |>.congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKi m hm)] with y hy
    exact hgK (m + 1) y hy
  -- the estimate on each `K m`, then on `Ω`
  have hest : ∀ j ≤ k, ∀ m, eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict (K m)) ≤ ε := fun j hj m ↦ by
    refine (eLpNorm_restrict_iteratedFDeriv_sub_le_sum hf hp (Finset.range (m + 2)) hψs hψc
      hψΩ hB (fun i ↦ (V i).isOpen) hu hnT (hKc m) (hKΩ m) isOpen_interior (hKi m)
      (fun y hy ↦ hgK (m + 1) y (interior_subset hy))
      (fun y hy ↦ hψsum (m + 1) y (interior_subset hy)) hj).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (m + 2), η i := Finset.sum_le_sum fun i _ ↦ hne i
      _ ≤ ∑' i, η i := sum_le_tsum _
      _ ≤ ε := hηε.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hΩest : ∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε := fun j hj ↦ by
    have := eLpNorm_restrict_iUnion_le hp0 hp' (fun m ↦ (hKc m).measurableSet) hKmono
      (hest j hj)
    rwa [hKU] at this
  have hgk : ContDiffOn ℝ k g Ω := hgsm.of_le (by exact_mod_cast le_top)
  have hmem : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j g) p (μ.restrict Ω) := by
    intro j hj
    have hDf := hf.memLp_weakIteratedFDeriv hj
    have hcont : ContinuousOn (iteratedFDeriv ℝ j g) Ω :=
      ContinuousOn.continuousOn_iteratedFDeriv hgsm Ω.isOpen (by exact_mod_cast le_top)
    have hdiff : MemLp (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) :=
      ((memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hΩest j hj).trans_lt hεt.lt_top))
    have heq : (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) +
        weakIteratedFDeriv μ Ω j f = iteratedFDeriv ℝ j g := by
      funext x
      exact sub_add_cancel _ _
    exact heq ▸ MemLp.add (ε := E [×j]→L[ℝ] F) hdiff hDf
  exact ⟨g, hgsm, memWkp_of_contDiffOn hgk hmem, hΩest⟩

/-- **Meyers–Serrin theorem** (Evans §5.3.2, Theorem 2, for an arbitrary open set `Ω`): for
`f ∈ W^{k,p}(Ω; F)` and `1 ≤ p < ∞` there are functions `g n ∈ C^∞(Ω) ∩ W^{k,p}(Ω)` whose
derivatives of every order `j ≤ k` converge in `Lᵖ(Ω)` to the weak derivatives of `f`. -/
theorem MemWkp.exists_contDiffOn_tendsto (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ g : ℕ → E → F, (∀ n, ContDiffOn ℝ ∞ (g n) Ω ∧ MemWkp μ Ω p k (g n)) ∧ ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (g n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  choose g hg hgm hgε using fun n : ℕ ↦ hf.exists_contDiffOn_eLpNorm_sub_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ)))
  refine ⟨g, fun n ↦ ⟨hg n, hgm n⟩, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ ↦ bot_le) fun n ↦ hgε n j hj⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **Meyers–Serrin theorem**, bundled form: for `1 ≤ p < ∞` and an arbitrary open set `Ω`, the
elements of `W^{k,p}(Ω; F)` with a representative smooth on `Ω` are dense in `W^{k,p}(Ω; F)`. -/
theorem WkpSpace.dense_setOf_contDiffOn (hp : p ≠ ⊤) :
    Dense {u : WkpSpace μ Ω p k F | ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧
      (u : E → F) =ᵐ[μ.restrict Ω] g} := by
  intro u
  obtain ⟨g, hg, hlim⟩ := u.memWkp.exists_contDiffOn_tendsto Fact.out hp
  exact mem_closure_of_tendsto_iteratedFDeriv
    (fun n ↦ (hg n).1.of_le (by exact_mod_cast le_top)) (fun n ↦ (hg n).2)
    (fun n ↦ ⟨g n, (hg n).1, coeFn_ofMemWkp _⟩) hlim

end Bundled

end PDEResLib

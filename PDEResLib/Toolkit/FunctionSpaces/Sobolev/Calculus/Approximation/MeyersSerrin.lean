import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import Mathlib.Analysis.Calculus.ContDiff.Bounds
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
* The proof needs no Leibniz rule for weak derivatives. On a neighbourhood of `K m`,
  `g - w = Σ_i ψ_i • (ρ_{ε_i} ⋆ f - w)` for every smooth `w`, since `Σ_i ψ_i = 1` there. Taking
  for `w` the mollifications `ρ_δ ⋆ f`, which converge to `f` in `W^{k,p}` near `K m`, the
  classical Leibniz bound for the smooth products and the limit `δ → 0` give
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
  refine ⟨fun m => closedBall 0 m ∩ (thickening (1 / ((m : ℝ) + 1)) Uᶜ)ᶜ,
    fun m => (isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl,
    fun m => ?_, ?_⟩
  · have hO : IsOpen (ball (0 : E) ((m : ℝ) + 1) ∩ (cthickening (1 / ((m : ℝ) + 1 + 1)) Uᶜ)ᶜ) :=
      isOpen_ball.inter isClosed_cthickening.isOpen_compl
    refine Subset.trans ?_ (hO.subset_interior_iff.2 ?_)
    · rintro x ⟨hx1, hx2⟩
      refine ⟨?_, fun h => hx2 (cthickening_subset_thickening' (by positivity) ?_ _ h)⟩
      · rw [mem_closedBall, dist_zero_right] at hx1
        rw [mem_ball, dist_zero_right]
        linarith
      · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · rintro x ⟨hx1, hx2⟩
      refine ⟨?_, fun h => hx2 (thickening_subset_cthickening _ _ ?_)⟩
      · rw [mem_ball] at hx1
        rw [mem_closedBall]
        push_cast
        exact hx1.le
      · push_cast at h
        exact h
  · ext x
    simp only [mem_iUnion, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨m, -, hx⟩
      by_contra h
      exact hx (self_subset_thickening (by positivity) _ h)
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
      obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (1 / r))
      refine ⟨m, ?_, fun h => ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        exact (le_max_left _ _).trans hm.le
      · obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 h
        have hr' : 1 / ((m : ℝ) + 1) < r := by
          rw [div_lt_iff₀ (by positivity)]
          have := (le_max_right ‖x‖ (1 / r)).trans_lt hm
          rw [div_lt_iff₀ hr] at this
          nlinarith
        exact hz (hball (by rw [mem_ball, dist_comm]; linarith))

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
    ‖iteratedFDeriv ℝ j (fun y => ψ y • h y) x‖ ≤ (tsupport ψ).indicator
      (fun y => 2 ^ k * B * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l h y‖) x := by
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
          refine Finset.sum_le_sum fun i hi => ?_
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
          simpa using Finset.sum_range_reflect (fun i => ‖iteratedFDeriv ℝ i h x‖) (j + 1)
      _ ≤ 2 ^ k * B * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l h x‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun _ _ _ => norm_nonneg _) (by positivity)
  · rw [indicator_of_notMem hx, norm_le_zero_iff]
    have : (fun y => ψ y • h y) =ᶠ[𝓝 x] fun _ => 0 := by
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
    (hp' : p ≠ ⊤) {ι : Type*} (I : Finset ι) {ψ : ι → E → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψc : ∀ i, HasCompactSupport (ψ i)) (hψΩ : ∀ i, tsupport (ψ i) ⊆ Ω) {B : ι → ℝ}
    (hB : ∀ i, ∀ l ≤ k, ∀ x, ‖iteratedFDeriv ℝ l (ψ i) x‖ ≤ B i) {u : ι → E → F}
    {V : ι → Set E} (hV : ∀ i, IsOpen (V i)) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (V i))
    (hψV : ∀ i, tsupport (ψ i) ⊆ V i) {K A : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hA : IsOpen A) (hKA : K ⊆ A) {g : E → F} (hg : ∀ y ∈ A, g y = ∑ i ∈ I, ψ i y • u i y)
    (hψ1 : ∀ y ∈ A, ∑ i ∈ I, ψ i y = 1) {j : ℕ} (hj : j ≤ k) :
    eLpNorm (fun x => iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict K) ≤
      ∑ i ∈ I, ENNReal.ofReal (2 ^ k * B i) * ∑ l ∈ Finset.range (k + 1),
        eLpNorm (fun x => iteratedFDeriv ℝ l (u i) x - weakIteratedFDeriv μ Ω l f x) p
          (μ.restrict (tsupport (ψ i))) := by
  classical
  set T : ι → Set E := fun i => tsupport (ψ i)
  have hTm : ∀ i, MeasurableSet (T i) := fun i => (isClosed_tsupport _).measurableSet
  set W := K ∪ ⋃ i ∈ I, T i
  have hWc : IsCompact W := hK.union (I.isCompact_biUnion fun i _ => (hψc i).isCompact)
  have hWΩ : W ⊆ Ω := union_subset hKΩ (iUnion₂_subset fun i _ => hψΩ i)
  have hTW : ∀ i ∈ I, T i ⊆ W := fun i hi => (subset_biUnion_of_mem (u := T) hi).trans
    subset_union_right
  set b : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set w : ℕ → E → F := fun n => (b n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  set S : ℕ → Opens E := fun n => shrinkOpens Ω (b n).rOut
  have hwsm : ∀ n, ContDiffOn ℝ ∞ (w n) (S n) := fun n => contDiffOn_normed_convolution _
    (locallyIntegrableOn_of_memLp_restrict hf.memLp hp)
  -- the weak derivatives of `f` and their measurability on subsets of `Ω`
  have hDm : ∀ l ≤ k, ∀ {s : Set E}, s ⊆ Ω →
      AEStronglyMeasurable (weakIteratedFDeriv μ Ω l f) (μ.restrict s) := fun l hl s hs =>
    (hf.memLp_weakIteratedFDeriv hl).aestronglyMeasurable.mono_measure (Measure.restrict_mono hs le_rfl)
  have hCm : ∀ {h : E → F} {O : Set E}, IsOpen O → ContDiffOn ℝ ∞ h O → ∀ l : ℕ,
      ∀ {s : Set E}, IsClosed s → s ⊆ O →
        AEStronglyMeasurable (iteratedFDeriv ℝ l h) (μ.restrict s) := fun hO hh l s hs hsO =>
    ((ContinuousOn.continuousOn_iteratedFDeriv hh hO (by exact_mod_cast le_top)).mono
      hsO).aestronglyMeasurable hs.measurableSet
  -- errors of the mollifications `w n`
  set a : ℕ → ℕ → ℝ≥0∞ := fun l n => eLpNorm (fun x => iteratedFDeriv ℝ l (w n) x -
    weakIteratedFDeriv μ Ω l f x) p (μ.restrict W)
  have ha : ∀ l ≤ k, Tendsto (a l) atTop (𝓝 0) := fun l hl =>
    hf.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp hp' hWc hWΩ
      hb hl
  set e : ι → ℕ → ℝ≥0∞ := fun i l => eLpNorm (fun x => iteratedFDeriv ℝ l (u i) x -
    weakIteratedFDeriv μ Ω l f x) p (μ.restrict (T i))
  set c : ι → ℝ := fun i => 2 ^ k * B i
  have hc : ∀ i, 0 ≤ c i := fun i =>
    mul_nonneg (by positivity) ((norm_nonneg _).trans (hB i 0 (Nat.zero_le _) 0))
  -- the bound for each `n`, and its limit
  set R : ℕ → ℝ≥0∞ := fun n => a j n + ∑ i ∈ I, ENNReal.ofReal (c i) *
    ∑ l ∈ Finset.range (k + 1), (e i l + a l n)
  have hR : Tendsto R atTop (𝓝 (0 + ∑ i ∈ I, ENNReal.ofReal (c i) *
      ∑ l ∈ Finset.range (k + 1), (e i l + 0))) :=
    (ha j hj).add (tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.const_mul
      (tendsto_finsetSum _ fun l hl => tendsto_const_nhds.add
        (ha l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))) (Or.inr ENNReal.ofReal_ne_top))
  simp only [zero_add, add_zero] at hR
  refine ge_of_tendsto hR ?_
  filter_upwards [hb.eventually (hWc.eventually_subset_shrinkOpens hWΩ)] with n hn
  -- smoothness of the pieces
  have hVS : ∀ i ∈ I, T i ⊆ V i ∩ S n := fun i hi => subset_inter (hψV i) ((hTW i hi).trans hn)
  have hVSo : ∀ i, IsOpen (V i ∩ S n) := fun i => (hV i).inter (S n).isOpen
  have hdsm : ∀ i, ContDiffOn ℝ ∞ (fun y => u i y - w n y) (V i ∩ S n) := fun i =>
    ((hu i).mono inter_subset_left).sub ((hwsm n).mono inter_subset_right)
  have hprod : ∀ i ∈ I, ContDiff ℝ ∞ (fun y => ψ i y • (u i y - w n y)) := fun i hi =>
    contDiff_smul_of_tsupport_subset (hψ i) (hVSo i) (hVS i hi) (hdsm i)
  -- the pointwise bound on `K`
  set Φ : ι → E → ℝ := fun i y => c i * ∑ l ∈ Finset.range (k + 1),
    (‖iteratedFDeriv ℝ l (u i) y - weakIteratedFDeriv μ Ω l f y‖ +
      ‖iteratedFDeriv ℝ l (w n) y - weakIteratedFDeriv μ Ω l f y‖)
  have hpt : ∀ x ∈ K, ‖iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x‖ ≤
      ‖iteratedFDeriv ℝ j (w n) x - weakIteratedFDeriv μ Ω j f x‖ +
        ∑ i ∈ I, (T i).indicator (Φ i) x := by
    intro x hx
    have hxA : A ∈ 𝓝 x := hA.mem_nhds (hKA hx)
    have hgx : ContDiffAt ℝ ∞ g x := by
      refine (ContDiff.sum fun i (_ : i ∈ I) => contDiff_smul_of_tsupport_subset (hψ i) (hV i)
        (hψV i) (hu i)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hxA] with y hy
      exact hg y hy
    have hwx : ContDiffAt ℝ ∞ (w n) x :=
      (hwsm n).contDiffAt ((S n).isOpen.mem_nhds (hn (subset_union_left hx)))
    have heq : (fun y => g y - w n y) =ᶠ[𝓝 x]
        fun y => ∑ i ∈ I, ψ i y • (u i y - w n y) := by
      filter_upwards [hxA] with y hy
      rw [hg y hy]
      conv_lhs => rw [← one_smul ℝ (w n y), ← hψ1 y hy, Finset.sum_smul,
        ← Finset.sum_sub_distrib]
      simp_rw [smul_sub]
    have hdiff : iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j (w n) x =
        ∑ i ∈ I, iteratedFDeriv ℝ j (fun y => ψ i y • (u i y - w n y)) x := by
      rw [← fun_iteratedFDeriv_sub_apply (hgx.of_le (by exact_mod_cast le_top))
        (hwx.of_le (by exact_mod_cast le_top)), (heq.iteratedFDeriv ℝ j).eq_of_nhds,
        iteratedFDeriv_fun_sum_apply fun i hi => (hprod i hi).contDiffAt.of_le
          (by exact_mod_cast le_top)]
    have hterm : ∀ i ∈ I, ‖iteratedFDeriv ℝ j (fun y => ψ i y • (u i y - w n y)) x‖ ≤
        (T i).indicator (Φ i) x := by
      intro i hi
      refine (norm_iteratedFDeriv_smul_le_indicator (hψ i) (hVSo i) (hdsm i) (hVS i hi) hj
        (hB i) x).trans ?_
      by_cases hxT : x ∈ T i
      · rw [indicator_of_mem hxT, indicator_of_mem hxT]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (hc i)
        have hO : V i ∩ S n ∈ 𝓝 x := (hVSo i).mem_nhds (hVS i hi hxT)
        rw [fun_iteratedFDeriv_sub_apply (((hu i).mono inter_subset_left).contDiffAt hO |>.of_le
          (by exact_mod_cast le_top)) (((hwsm n).mono inter_subset_right).contDiffAt hO |>.of_le
          (by exact_mod_cast le_top)), norm_sub_rev (iteratedFDeriv ℝ l (w n) x)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      · rw [indicator_of_notMem hxT, indicator_of_notMem hxT]
    calc ‖iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x‖
        ≤ ‖iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j (w n) x‖ +
          ‖iteratedFDeriv ℝ j (w n) x - weakIteratedFDeriv μ Ω j f x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ∑ i ∈ I, (T i).indicator (Φ i) x +
          ‖iteratedFDeriv ℝ j (w n) x - weakIteratedFDeriv μ Ω j f x‖ := by
          rw [hdiff]
          exact add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) le_rfl
      _ = _ := add_comm _ _
  -- measurability
  have hmT : ∀ i ∈ I, ∀ l ≤ k, AEStronglyMeasurable (fun y =>
      ‖iteratedFDeriv ℝ l (u i) y - weakIteratedFDeriv μ Ω l f y‖) (μ.restrict (T i)) ∧
      AEStronglyMeasurable (fun y =>
        ‖iteratedFDeriv ℝ l (w n) y - weakIteratedFDeriv μ Ω l f y‖) (μ.restrict (T i)) :=
    fun i hi l hl =>
      ⟨((hCm (hV i) (hu i) l (isClosed_tsupport _) (hψV i)).sub (hDm l hl (hψΩ i))).norm,
        ((hCm (S n).isOpen (hwsm n) l (isClosed_tsupport _) ((hTW i hi).trans hn)).sub
          (hDm l hl (hψΩ i))).norm⟩
  have hΦm : ∀ i ∈ I, AEStronglyMeasurable (Φ i) (μ.restrict (T i)) := fun i hi =>
    (Finset.aestronglyMeasurable_fun_sum _ fun l hl =>
      (hmT i hi l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).1.add
        (hmT i hi l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).2).const_mul _
  have hindm : ∀ i ∈ I, AEStronglyMeasurable ((T i).indicator (Φ i)) (μ.restrict K) :=
    fun i hi => (aestronglyMeasurable_indicator_iff (hTm i)).2
      ((hΦm i hi).mono_measure (Measure.restrict_mono subset_rfl Measure.restrict_le_self))
  have hm0' : AEStronglyMeasurable (fun y =>
      iteratedFDeriv ℝ j (w n) y - weakIteratedFDeriv μ Ω j f y) (μ.restrict K) :=
    (hCm (S n).isOpen (hwsm n) j hK.isClosed ((subset_union_left).trans hn)).sub
      (hDm j hj hKΩ)
  have hm0 := hm0'.norm
  have hgs : ContDiffOn ℝ ∞ g A := (ContDiff.sum fun i (_ : i ∈ I) =>
    contDiff_smul_of_tsupport_subset (hψ i) (hV i) (hψV i) (hu i)).contDiffOn.congr hg
  have hmg : AEStronglyMeasurable (fun y =>
      iteratedFDeriv ℝ j g y - weakIteratedFDeriv μ Ω j f y) (μ.restrict K) :=
    (hCm hA hgs j hK.isClosed hKA).sub (hDm j hj hKΩ)
  -- integration
  have hΦ : ∀ i ∈ I, eLpNorm ((T i).indicator (Φ i)) p (μ.restrict K) ≤
      ENNReal.ofReal (c i) * ∑ l ∈ Finset.range (k + 1), (e i l + a l n) := by
    intro i hi
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hTm i).nullMeasurableSet]
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono subset_rfl
      Measure.restrict_le_self)).trans ?_
    have hΦe : Φ i = c i • fun y => ∑ l ∈ Finset.range (k + 1),
        (‖iteratedFDeriv ℝ l (u i) y - weakIteratedFDeriv μ Ω l f y‖ +
          ‖iteratedFDeriv ℝ l (w n) y - weakIteratedFDeriv μ Ω l f y‖) := rfl
    rw [hΦe, eLpNorm_const_smul, Real.enorm_eq_ofReal (hc i)]
    gcongr
    refine (eLpNorm_sum_le (f := fun l y =>
      ‖iteratedFDeriv ℝ l (u i) y - weakIteratedFDeriv μ Ω l f y‖ +
        ‖iteratedFDeriv ℝ l (w n) y - weakIteratedFDeriv μ Ω l f y‖) hp |>.trans_eq'
      (by congr 1; funext y; simp)).trans (Finset.sum_le_sum fun l hl => ?_)
    have hl' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_norm _ ((hCm (hV i) (hu i) l (isClosed_tsupport _) (hψV i)).sub
        (hDm l hl' (hψΩ i)))).le
    · refine (eLpNorm_norm _ ((hCm (S n).isOpen (hwsm n) l (isClosed_tsupport _)
        ((hTW i hi).trans hn)).sub (hDm l hl' (hψΩ i)))).trans_le ?_
      exact eLpNorm_mono_measure _ (Measure.restrict_mono (hTW i hi) le_rfl)
  calc eLpNorm (fun x => iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict K)
      ≤ eLpNorm (fun x => ‖iteratedFDeriv ℝ j (w n) x - weakIteratedFDeriv μ Ω j f x‖ +
          ∑ i ∈ I, (T i).indicator (Φ i) x) p (μ.restrict K) :=
        eLpNorm_mono_ae_real hmg (ae_restrict_of_forall_mem hK.measurableSet hpt)
    _ ≤ eLpNorm (fun x => ‖iteratedFDeriv ℝ j (w n) x - weakIteratedFDeriv μ Ω j f x‖) p
          (μ.restrict K) + eLpNorm (fun x => ∑ i ∈ I, (T i).indicator (Φ i) x) p
          (μ.restrict K) :=
        eLpNorm_add_le hp
    _ ≤ R n := by
        refine add_le_add ?_ ?_
        · rw [eLpNorm_norm _ hm0']
          exact eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_left le_rfl)
        · have es : (fun x => ∑ i ∈ I, (T i).indicator (Φ i) x) =
              ∑ i ∈ I, (T i).indicator (Φ i) := by funext y; simp
          rw [es]
          refine (eLpNorm_sum_le (f := fun i => (T i).indicator (Φ i)) hp).trans ?_
          exact Finset.sum_le_sum hΦ

/-! ### The Meyers–Serrin theorem -/

/-- **Meyers–Serrin theorem**, quantitative form (Evans §5.3.2, Theorem 2; no assumption on the
open set `Ω`): for `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, and `ε > 0` there is a function `g` smooth on
`Ω` with `g ∈ W^{k,p}(Ω)` and `‖D^j g - D^j f‖_{Lᵖ(Ω)} ≤ ε` for all `j ≤ k` (`D^j g` the classical,
`D^j f` the weak differential). -/
theorem MemWkp.exists_contDiffOn_eLpNorm_sub_le (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ MemWkp μ Ω p k g ∧ ∀ j ≤ k,
      eLpNorm (fun x => iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) ≤ ε := by
  classical
  wlog hεt : ε ≠ ⊤ generalizing ε
  · obtain ⟨g, h1, h2, h3⟩ := this one_pos ENNReal.one_ne_top
    exact ⟨g, h1, h2, fun j hj => (h3 j hj).trans (by rw [not_not.1 hεt]; exact le_top)⟩
  -- a compact exhaustion and a partition of unity subordinate to it
  obtain ⟨K, hKc, hKi, hKU⟩ := exists_isCompact_exhaustion_of_isOpen Ω.isOpen
  have hKΩ : ∀ m, K m ⊆ Ω := fun m => hKU ▸ subset_iUnion K m
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m => (hKi m).trans interior_subset
  choose χ hχs hχc hχΩ hχ1 using fun m =>
    exists_contDiff_eqOn_one_tsupport_subset (hKc m) Ω.isOpen (hKΩ m)
  set ψ := telescope χ
  have hψs : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => by
    cases i with
    | zero => exact hχs 0
    | succ i => exact (hχs _).sub (hχs _)
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i => by
    cases i with
    | zero => exact hχc 0
    | succ i => exact (hχc _).sub (hχc _)
  have hψΩ : ∀ i, tsupport (ψ i) ⊆ Ω := by
    intro i
    cases i with
    | zero => exact hχΩ 0
    | succ i =>
      exact (tsupport_binop_subset (fun a b : ℝ => a - b) (sub_zero 0) (χ (i + 1)) (χ i)).trans
        (union_subset (hχΩ _) (hχΩ _))
  have hψsum : ∀ m, ∀ x ∈ K m, ∑ i ∈ Finset.range (m + 1), ψ i x = 1 := fun m x hx => by
    rw [← Finset.sum_apply, sum_range_telescope]
    exact hχ1 m hx
  have hψ0 : ∀ m i, m < i → ∀ x ∈ K m, ψ i x = 0 := by
    intro m i hi x hx
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    change χ (i + 1) x - χ i x = 0
    rw [hχ1 (i + 1) (hKmono (by omega) hx), hχ1 i (hKmono (by omega) hx), sub_self]
  -- bounds for the derivatives of the cutoffs
  have hB : ∀ i, ∃ B : ℝ, ∀ l ≤ k, ∀ x, ‖iteratedFDeriv ℝ l (ψ i) x‖ ≤ B := fun i => by
    have : ∀ l, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ l (ψ i) x‖ ≤ C := fun l =>
      ((hψs i).continuous_iteratedFDeriv (by exact_mod_cast le_top))
        |>.bounded_above_of_compact_support ((hψc i).iteratedFDeriv l)
    choose C hC using this
    refine ⟨∑ l ∈ Finset.range (k + 1), C l, fun l hl x => (hC l x).trans ?_⟩
    exact Finset.single_le_sum (f := C) (fun l _ => (norm_nonneg _).trans (hC l x))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  choose B hB using hB
  -- summable weights
  obtain ⟨η, hη0, hηε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  -- the radii of the mollifiers
  set b : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  have hrad : ∀ i, ∃ n : ℕ, tsupport (ψ i) ⊆ shrinkOpens Ω (b n).rOut ∧
      ENNReal.ofReal (2 ^ k * B i) * ∑ l ∈ Finset.range (k + 1), eLpNorm (fun x =>
        iteratedFDeriv ℝ l ((b n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x -
          weakIteratedFDeriv μ Ω l f x) p (μ.restrict (tsupport (ψ i))) ≤ η i := by
    intro i
    have hT := ENNReal.Tendsto.const_mul (tendsto_finsetSum (Finset.range (k + 1)) fun l hl =>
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
  set u : ℕ → E → F := fun i => (b (n i)).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  set V : ℕ → Opens E := fun i => shrinkOpens Ω (b (n i)).rOut
  have hu : ∀ i, ContDiffOn ℝ ∞ (u i) (V i) := fun i => contDiffOn_normed_convolution _
    (locallyIntegrableOn_of_memLp_restrict hf.memLp hp)
  -- the approximant
  set g : E → F := fun x => ∑' i, ψ i x • u i x
  have hgK : ∀ m, ∀ x ∈ K m, g x = ∑ i ∈ Finset.range (m + 1), ψ i x • u i x :=
    fun m x hx => tsum_eq_sum fun i hi => by
      rw [hψ0 m i (by simpa using hi) x hx, zero_smul]
  have hgsm : ContDiffOn ℝ ∞ g Ω := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hKU.symm ▸ hx : x ∈ ⋃ m, K m)
    refine ContDiffAt.contDiffWithinAt ?_
    refine (ContDiff.sum fun i (_ : i ∈ Finset.range (m + 2)) =>
      contDiff_smul_of_tsupport_subset (hψs i) (V i).isOpen (hnT i) (hu i)).contDiffAt
        |>.congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKi m hm)] with y hy
    exact hgK (m + 1) y hy
  -- the estimate on each `K m`, then on `Ω`
  have hest : ∀ j ≤ k, ∀ m, eLpNorm (fun x => iteratedFDeriv ℝ j g x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict (K m)) ≤ ε := fun j hj m => by
    refine (eLpNorm_restrict_iteratedFDeriv_sub_le_sum hf hp hp' (Finset.range (m + 2)) hψs hψc
      hψΩ hB (fun i => (V i).isOpen) hu hnT (hKc m) (hKΩ m) isOpen_interior (hKi m)
      (fun y hy => hgK (m + 1) y (interior_subset hy))
      (fun y hy => hψsum (m + 1) y (interior_subset hy)) hj).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (m + 2), η i := Finset.sum_le_sum fun i _ => hne i
      _ ≤ ∑' i, η i := ENNReal.sum_le_tsum _
      _ ≤ ε := hηε.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hΩest : ∀ j ≤ k, eLpNorm (fun x => iteratedFDeriv ℝ j g x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε := fun j hj => by
    have := eLpNorm_restrict_iUnion_le hp0 hp' (fun m => (hKc m).measurableSet) hKmono
      (hest j hj)
    rwa [hKU] at this
  have hgk : ContDiffOn ℝ k g Ω := hgsm.of_le (by exact_mod_cast le_top)
  have hmem : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j g) p (μ.restrict Ω) := by
    intro j hj
    have hDf := hf.memLp_weakIteratedFDeriv hj
    have hcont : ContinuousOn (iteratedFDeriv ℝ j g) Ω :=
      ContinuousOn.continuousOn_iteratedFDeriv hgsm Ω.isOpen (by exact_mod_cast le_top)
    have hdiff : MemLp (fun x => iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) :=
      ((memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hΩest j hj).trans_lt hεt.lt_top))
    have heq : (fun x => iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) +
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
      Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (g n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  choose g hg hgm hgε using fun n : ℕ => hf.exists_contDiffOn_eLpNorm_sub_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ)))
  refine ⟨g, fun n => ⟨hg n, hgm n⟩, fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ => bot_le) fun n => hgε n j hj⟩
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
  refine mem_closure_of_tendsto (f := fun n => WkpSpace.ofMemWkp (hg n).2) (b := atTop) ?_
    (Eventually.of_forall fun n => ⟨g n, (hg n).1, coeFn_ofMemWkp _⟩)
  rw [WkpSpace.tendsto_iff_eLpNorm]
  intro j hj
  refine (hlim j hj).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_ofMemWkp (hg n).2),
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ)
      ((hg n).1.of_le (by exact_mod_cast le_top) : ContDiffOn ℝ k (g n) Ω) hj] with x h1 h2
  rw [h1, h2]

end Bundled

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Limits
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# Convergence in `W^{s,q}(Ω)` on sets of finite measure

Generic statements turning convergence in an integer-order space `W^{k,p}(Ω; F)` together with
control of a top-order Gagliardo seminorm into convergence in a fractional space `W^{s,q}(Ω; F)`,
on an open set `Ω` of finite measure in a finite-dimensional real inner-product space `E`
(no geometry of `Ω` is used). Here `k = ⌊s⌋₊`, `σ = Int.fract s`, and `D^k u` is measured pointwise
in the Frobenius norm (`WkpSpace.derivLp`), as in the norm of `WspSpace`.

Convergence is stated in the bundled spaces `WspSpace` (or through the seminorms); there is no
separate convergence predicate.

## Main results

* `WkpSpace.tendsto_iff_forall_derivLp`: convergence in `W^{k,p}` is convergence of every `D^j u`,
  `j ≤ k`, in `Lᵖ(Ω)`.
* `WkpSpace.tendsto_fracDiffENorm_derivLp_sub` (**interpolation of convergence**): if `uᵢ → v` in
  `W^{k,p}(Ω)`, `μ(Ω) < ∞`, `1 ≤ p < ∞`, and eventually `[D^k uᵢ]_{W^{σ',p}(Ω)} ≤ S < ∞`, then
  `[D^k (uᵢ - v)]_{W^{σ,p}(Ω)} → 0` for every `0 ≤ σ < σ'`;
  `WkpSpace.fracDiffENorm_derivLp_le_of_tendsto`: the limit satisfies the same bound.
* `WkpSpace.memWsp_of_fracDiffENorm_derivLp_ne_top`: `v ∈ W^{k,p}(Ω)` with
  `[D^k v]_{W^{σ',p}(Ω)} < ∞` lies in `W^{s,p}(Ω)` for `⌊s⌋₊ = k`, `Int.fract s ≤ σ'`.
* **`WspSpace.tendsto_of_tendsto_toWkpSpace`**: `uᵢ → w` in `W^{s,p}(Ω)` as soon as `uᵢ → w` in
  `W^{k,p}(Ω)` and eventually `[D^k uᵢ]_{W^{σ',p}(Ω)} ≤ S < ∞` for some `σ' > σ`;
  `WkpSpace.exists_tendsto_ofWkpSpace`: the same for a sequence given in `W^{k,p}(Ω)`, including
  the membership of the terms and of the limit in `W^{s,p}(Ω)`.
* `MemWsp.mono_order` (`W^{t,p}(Ω) ⊆ W^{s,p}(Ω)`, `s ≤ t`, `⌊s⌋₊ = ⌊t⌋₊`, `μ(Ω) < ∞`) and
  `MemWsp.mono_order_exponent` (`W^{t,p}(Ω) ⊆ W^{s,q}(Ω)`, `q < p`, `s < t`, `⌊s⌋₊ = ⌊t⌋₊`,
  bounded `Ω`, additive Haar measure).
* `WspSpace.inclusion`: the inclusion `W^{t,p}(Ω) → W^{s,q}(Ω)` (`q ≤ p`, `μ(Ω) < ∞`) as a
  continuous linear map, given the inclusion of the function spaces (closed graph theorem;
  `WspSpace.coeFn_inclusion`: the identity on functions). With
  the two previous lemmas: convergence in `W^{t,p}(Ω)` implies convergence in `W^{s,q}(Ω)`.

## Implementation notes

* The top-order hypotheses are stated with an arbitrary order `σ' > σ` and the Gagliardo seminorm
  of `D^k u` in `Lᵖ(Ω; FrobeniusMultilinear E F k)`; for `σ' = Int.fract t`, `⌊t⌋₊ = k`, it is
  `homogeneousWspENorm μ Ω p t u` (`WkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp`).
* The interpolation step is `tendsto_fracDiffENorm_of_tendsto_eLpNorm'`
  (`Fractional/Interpolation/Basic.lean`), along an arbitrary filter.
-/

open MeasureTheory TopologicalSpace Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-- For `0 ≤ s ≤ t` with `⌊s⌋₊ = ⌊t⌋₊`, `Int.fract s ≤ Int.fract t`. -/
private theorem fract_le_fract {s t : ℝ} (hs : 0 ≤ s) (hfl : ⌊s⌋₊ = ⌊t⌋₊) (hst : s ≤ t) :
    Int.fract s ≤ Int.fract t := by
  have ht : 0 ≤ t := hs.trans hst
  have h : (⌊s⌋ : ℝ) = ⌊t⌋ := by
    rw [← natCast_floor_eq_intCast_floor hs, ← natCast_floor_eq_intCast_floor ht, hfl]
  rw [← Int.self_sub_floor, ← Int.self_sub_floor, h]
  linarith

/-- For `0 ≤ s < t` with `⌊s⌋₊ = ⌊t⌋₊`, `Int.fract s < Int.fract t`. -/
private theorem fract_lt_fract {s t : ℝ} (hs : 0 ≤ s) (hfl : ⌊s⌋₊ = ⌊t⌋₊) (hst : s < t) :
    Int.fract s < Int.fract t := by
  have ht : 0 ≤ t := hs.trans hst.le
  have h : (⌊s⌋ : ℝ) = ⌊t⌋ := by
    rw [← natCast_floor_eq_intCast_floor hs, ← natCast_floor_eq_intCast_floor ht, hfl]
  rw [← Int.self_sub_floor, ← Int.self_sub_floor, h]
  linarith

/-! ### Inclusions between fractional spaces -/

section Mono

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞}
  {s t : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → F}

/-- **`W^{t,p}(Ω) ⊆ W^{s,p}(Ω)`** for `0 ≤ s ≤ t` with `⌊s⌋₊ = ⌊t⌋₊`, on a set of finite measure,
`1 ≤ p < ∞` (interpolation of the Gagliardo seminorms of `D^k f`). -/
theorem MemWsp.mono_order [SFinite μ] (h : MemWsp μ Ω p t f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hΩ : μ Ω ≠ ⊤) (hs : 0 ≤ s) (hfl : ⌊s⌋₊ = ⌊t⌋₊) (hst : s ≤ t) : MemWsp μ Ω p s f := by
  have hσ := fract_le_fract hs hfl hst
  refine ⟨hfl ▸ h.1, fun hσ0 => ?_⟩
  have ht0 : Int.fract t ≠ 0 := ((Int.fract_nonneg s).lt_of_ne' hσ0 |>.trans_le hσ).ne'
  rw [hfl]
  exact fracDiffENorm_lt_top_of_le hp1 hp hΩ (Int.fract_nonneg s) hσ
    (h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable (h.2 ht0).ne
    (h.1.memLp_weakIteratedFDeriv le_rfl).eLpNorm_ne_top

/-- **`W^{t,p}(Ω) ⊆ W^{s,q}(Ω)`** for `q < p`, `0 ≤ s < t` with `⌊s⌋₊ = ⌊t⌋₊`, on a bounded
set `Ω` and for an additive Haar measure (Hölder's inequality for the weak differentials and for
the Gagliardo seminorms). -/
theorem MemWsp.mono_order_exponent [μ.IsAddHaarMeasure] (h : MemWsp μ Ω p t f)
    (hb : Bornology.IsBounded (Ω : Set E)) (hq0 : q ≠ 0) (hqp : q < p) (hs : 0 ≤ s)
    (hfl : ⌊s⌋₊ = ⌊t⌋₊) (hst : s < t) : MemWsp μ Ω q s f := by
  have hσ := fract_lt_fract hs hfl hst
  refine ⟨hfl ▸ h.1.mono_exponent hqp.le hb.measure_lt_top.ne, fun hσ0 => ?_⟩
  have ht0 : Int.fract t ≠ 0 := ((Int.fract_nonneg s).trans_lt hσ).ne'
  obtain ⟨C, hC, hCle⟩ := exists_fracDiffENorm_le_mul (μ := μ)
    (G := E [×⌊t⌋₊]→L[ℝ] F) hb hq0 hqp hσ
  rw [hfl]
  exact (hCle _ (h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hC.lt_top (h.2 ht0))

end Mono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p q : ℝ≥0∞}
  {s t σ σ' : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ι : Type*} {l : Filter ι}

/-! ### Convergence in `W^{k,p}` and interpolation of the top-order seminorm -/

namespace WkpSpace

variable [Fact (1 ≤ p)] {k : ℕ}

/-- **Convergence in `W^{k,p}(Ω)`** is convergence of every weak differential `D^j u`, `j ≤ k`,
in `Lᵖ(Ω)` (measured pointwise in the Frobenius norm). -/
theorem tendsto_iff_forall_derivLp {u : ι → WkpSpace μ Ω p k F} {v : WkpSpace μ Ω p k F} :
    Tendsto u l (𝓝 v) ↔
      ∀ j (hj : j ≤ k), Tendsto (fun i => (u i).derivLp j hj) l (𝓝 (v.derivLp j hj)) := by
  refine ⟨fun h j hj => ((continuous_derivLp j hj).tendsto v).comp h, fun h => ?_⟩
  rw [(toPiLpₗᵢ μ Ω p k F).isometry.isUniformInducing.isInducing.tendsto_nhds_iff]
  exact ((PiLp.continuous_toLp p _).tendsto _).comp
    (tendsto_pi_nhds.2 fun j => h j (Nat.lt_succ_iff.1 j.2))

/-- **Lower semicontinuity of the top-order seminorm**: if `uᵢ → v` in `W^{k,p}(Ω)` and eventually
`[D^k uᵢ]_{W^{σ',p}(Ω)} ≤ S`, then `[D^k v]_{W^{σ',p}(Ω)} ≤ S`. -/
theorem fracDiffENorm_derivLp_le_of_tendsto [l.NeBot] {u : ι → WkpSpace μ Ω p k F}
    {v : WkpSpace μ Ω p k F} (hu : Tendsto u l (𝓝 v)) {S : ℝ≥0∞}
    (hbd : ∀ᶠ i in l, fracDiffENorm μ Ω p σ' ((u i).derivLp k le_rfl) ≤ S) :
    fracDiffENorm μ Ω p σ' (v.derivLp k le_rfl) ≤ S :=
  (lowerSemicontinuous_fracDiffENorm.isClosed_preimage S).mem_of_tendsto
    (((continuous_derivLp k le_rfl).tendsto v).comp hu) hbd

/-- **Interpolation of convergence**: on a set of finite measure, `1 ≤ p < ∞`, if `uᵢ → v` in
`W^{k,p}(Ω)` and eventually `[D^k uᵢ]_{W^{σ',p}(Ω)} ≤ S < ∞`, then
`[D^k (uᵢ - v)]_{W^{σ,p}(Ω)} → 0` for every `0 ≤ σ < σ'`. -/
theorem tendsto_fracDiffENorm_derivLp_sub [SFinite μ] (hp : p ≠ ⊤) (hΩ : μ Ω ≠ ⊤) (hσ : 0 ≤ σ)
    (hσσ' : σ < σ') {u : ι → WkpSpace μ Ω p k F} {v : WkpSpace μ Ω p k F}
    (hu : Tendsto u l (𝓝 v)) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hbd : ∀ᶠ i in l, fracDiffENorm μ Ω p σ' ((u i).derivLp k le_rfl) ≤ S) :
    Tendsto (fun i => fracDiffENorm μ Ω p σ ((u i - v).derivLp k le_rfl)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hp1 : 1 ≤ p := Fact.out
  have hv := fracDiffENorm_derivLp_le_of_tendsto hu hbd
  have hD : Tendsto (fun i => (u i).derivLp k le_rfl) l (𝓝 (v.derivLp k le_rfl)) :=
    ((continuous_derivLp k le_rfl).tendsto v).comp hu
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hD
  have e : ∀ i, fracDiffENorm μ Ω p σ ((u i - v).derivLp k le_rfl) =
      fracDiffENorm μ Ω p σ (⇑((u i).derivLp k le_rfl) - ⇑(v.derivLp k le_rfl)) := fun i => by
    rw [derivLp_sub]
    exact fracDiffENorm_congr_ae (Lp.coeFn_sub _ _)
  simp_rw [e]
  refine tendsto_fracDiffENorm_of_tendsto_eLpNorm' hp1 hp hΩ hσ hσσ'
    (fun i => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    (ENNReal.add_ne_top.2 ⟨hS, hS⟩) (hbd.mono fun i hi => ?_) hD
  exact (fracDiffENorm_sub_le hp1 (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)).trans
    (add_le_add hi hv)

/-- **Membership in `W^{s,p}(Ω)` from a higher-order top seminorm**: on a set of finite measure,
`1 ≤ p < ∞`, an element `v ∈ W^{k,p}(Ω)`, `k = ⌊s⌋₊`, with `[D^k v]_{W^{σ',p}(Ω)} < ∞` for some
`σ' ≥ Int.fract s` lies in `W^{s,p}(Ω)`. -/
theorem memWsp_of_fracDiffENorm_derivLp_ne_top [SFinite μ] (hp : p ≠ ⊤) (hΩ : μ Ω ≠ ⊤)
    (hσ' : Int.fract s ≤ σ') (v : WkpSpace μ Ω p ⌊s⌋₊ F)
    (h : fracDiffENorm μ Ω p σ' (v.derivLp ⌊s⌋₊ le_rfl) ≠ ⊤) : MemWsp μ Ω p s v := by
  by_cases hσ : Int.fract s = 0
  · exact (memWsp_iff_of_fract_eq_zero hσ).2 v.memWkp
  refine memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top.2 ⟨v.memWkp, ?_⟩
  rw [v.homogeneousWspENorm_eq_fracDiffENorm_derivLp hσ]
  exact fracDiffENorm_lt_top_of_le Fact.out hp hΩ (Int.fract_nonneg s) hσ'
    (Lp.aestronglyMeasurable _) h (Lp.eLpNorm_ne_top _)

end WkpSpace

/-! ### Convergence in `W^{s,p}(Ω)` -/

namespace WspSpace

variable [Fact (1 ≤ p)] [SFinite μ]

/-- **Convergence in `W^{s,p}(Ω)` from convergence in `W^{k,p}(Ω)` and a bounded top-order
seminorm of higher order**: on a set of finite measure, `1 ≤ p < ∞`, `k = ⌊s⌋₊`: if `uᵢ → w` in
`W^{k,p}(Ω)` and eventually `[D^k uᵢ]_{W^{σ',p}(Ω)} ≤ S < ∞` for some `σ' > Int.fract s`, then
`uᵢ → w` in `W^{s,p}(Ω)`. No geometry of `Ω` is used. -/
theorem tendsto_of_tendsto_toWkpSpace (hp : p ≠ ⊤) (hΩ : μ Ω ≠ ⊤) (hσ' : Int.fract s < σ')
    {u : ι → WspSpace μ Ω p s F} {w : WspSpace μ Ω p s F}
    (hu : Tendsto (fun i => (u i).toWkpSpace) l (𝓝 w.toWkpSpace)) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hbd : ∀ᶠ i in l, fracDiffENorm μ Ω p σ' ((u i).toWkpSpace.derivLp ⌊s⌋₊ le_rfl) ≤ S) :
    Tendsto u l (𝓝 w) := by
  rw [tendsto_iff]
  refine ⟨hu, ?_⟩
  by_cases hσ : Int.fract s = 0
  · simp only [fracDiffQuotLp_of_fract_eq_zero hσ]
    exact tendsto_const_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := WkpSpace.tendsto_fracDiffENorm_derivLp_sub hp hΩ (Int.fract_nonneg s) hσ' hu hS hbd
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  refine h'.congr fun i => ?_
  rw [Function.comp_apply, ← fracDiffQuotLp_sub, ← toReal_enorm, enorm_fracDiffQuotLp hσ,
    ← toWkpSpace_sub]
  exact congrArg ENNReal.toReal
    ((u i - w).toWkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp hσ).symm

end WspSpace

/-- **Convergence in `W^{s,p}(Ω)` of a sequence given in `W^{k,p}(Ω)`**, `k = ⌊s⌋₊`, on a set of
finite measure, `1 ≤ p < ∞`: if `uᵢ → v` in `W^{k,p}(Ω)` and `[D^k uᵢ]_{W^{σ',p}(Ω)} ≤ S < ∞` for
all `i` and some `σ' > Int.fract s`, then all `uᵢ` and `v` lie in `W^{s,p}(Ω)` and `uᵢ → v` in
`W^{s,p}(Ω)`. -/
theorem WkpSpace.exists_tendsto_ofWkpSpace [Fact (1 ≤ p)] [SFinite μ] [l.NeBot] (hp : p ≠ ⊤)
    (hΩ : μ Ω ≠ ⊤) (hσ' : Int.fract s < σ') {u : ι → WkpSpace μ Ω p ⌊s⌋₊ F}
    {v : WkpSpace μ Ω p ⌊s⌋₊ F}
    (hu : Tendsto u l (𝓝 v)) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hbd : ∀ i, fracDiffENorm μ Ω p σ' ((u i).derivLp ⌊s⌋₊ le_rfl) ≤ S) :
    ∃ (hu' : ∀ i, MemWsp μ Ω p s (u i)) (hv : MemWsp μ Ω p s v),
      Tendsto (fun i => WspSpace.ofWkpSpace (u i) (hu' i)) l (𝓝 (WspSpace.ofWkpSpace v hv)) := by
  have hu' : ∀ i, MemWsp μ Ω p s (u i) := fun i =>
    memWsp_of_fracDiffENorm_derivLp_ne_top hp hΩ hσ'.le (u i) (ne_top_of_le_ne_top hS (hbd i))
  have hv : MemWsp μ Ω p s v := memWsp_of_fracDiffENorm_derivLp_ne_top hp hΩ hσ'.le v
    (ne_top_of_le_ne_top hS (fracDiffENorm_derivLp_le_of_tendsto hu (Eventually.of_forall hbd)))
  refine ⟨hu', hv, WspSpace.tendsto_of_tendsto_toWkpSpace hp hΩ hσ' ?_ hS
    (Eventually.of_forall fun i => ?_)⟩
  · simpa only [WspSpace.toWkpSpace_ofWkpSpace] using hu
  · simpa only [WspSpace.toWkpSpace_ofWkpSpace] using hbd i

/-! ### The inclusion `W^{t,p}(Ω) → W^{s,q}(Ω)` -/

namespace WspSpace

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The inclusion `W^{t,p}(Ω) → W^{s,q}(Ω)` as a linear map, given the inclusion of the function
spaces. -/
private def inclusionₗ (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) :
    WspSpace μ Ω p t F →ₗ[ℝ] WspSpace μ Ω q s F where
  toFun u := ofMemWsp (h u.memWsp)
  map_add' u v := by
    refine ext (Lp.ext ?_)
    have e1 := coeFn_ofMemWsp (h (u + v).memWsp)
    have e2 := coeFn_ofMemWsp (h u.memWsp)
    have e3 := coeFn_ofMemWsp (h v.memWsp)
    have e4 := Lp.coeFn_add (ofMemWsp (h u.memWsp)).toLp (ofMemWsp (h v.memWsp)).toLp
    have e5 := Lp.coeFn_add u.toLp v.toLp
    filter_upwards [e1, e2, e3, e4, e5] with x h1 h2 h3 h4 h5
    refine h1.trans (h5.trans ?_)
    rw [Pi.add_apply, ← h2, ← h3, ← Pi.add_apply]
    exact h4.symm
  map_smul' c u := by
    refine ext (Lp.ext ?_)
    have e1 := coeFn_ofMemWsp (h (c • u).memWsp)
    have e2 := coeFn_ofMemWsp (h u.memWsp)
    have e3 := Lp.coeFn_smul c (ofMemWsp (h u.memWsp)).toLp
    have e4 := Lp.coeFn_smul c u.toLp
    filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
    refine h1.trans (h4.trans ?_)
    rw [Pi.smul_apply, ← h2, ← Pi.smul_apply]
    exact h3.symm

variable [IsLocallyFiniteMeasure μ]

variable (μ Ω F) in
/-- **The inclusion `W^{t,p}(Ω; F) → W^{s,q}(Ω; F)`** for `q ≤ p` on a set of finite measure, as
a continuous linear map, given the inclusion `h` of the function spaces (for instance
`MemWsp.mono_order` or `MemWsp.mono_order_exponent`). Continuity follows from the closed graph
theorem. In particular convergence in `W^{t,p}(Ω)` implies convergence in `W^{s,q}(Ω)`. -/
def inclusion (hΩ : μ Ω ≠ ⊤) (hqp : q ≤ p)
    (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) :
    WspSpace μ Ω p t F →L[ℝ] WspSpace μ Ω q s F where
  toLinearMap := inclusionₗ h
  cont := by
    refine (inclusionₗ h).continuous_of_seq_closed_graph fun u x y hux huy => ?_
    have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
      rcases eq_or_ne p ⊤ with rfl | hp
      · simp only [ENNReal.toReal_top, div_zero, sub_zero]
        positivity
      have hq : q ≠ ⊤ := ne_top_of_le_ne_top hp hqp
      have hq0 : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne' hq
      exact sub_nonneg.2 (one_div_le_one_div_of_le hq0 (ENNReal.toReal_mono hp hqp))
    have hC : μ.restrict Ω Set.univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg hexp hΩ
    refine ext (tendsto_nhds_unique (((toLpCLM ℝ μ Ω q s F).continuous.tendsto y).comp huy) ?_)
    have hp0 : Tendsto (fun n => eLpNorm (⇑(u n).toLp - ⇑x.toLp) p (μ.restrict Ω)) atTop
        (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (((toLpCLM ℝ μ Ω p t F).continuous.tendsto x).comp
        hux)
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hlim := ENNReal.Tendsto.mul_const hp0 (Or.inr hC)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    have he : ⇑(inclusionₗ h (u n)).toLp - ⇑(inclusionₗ h x).toLp =ᵐ[μ.restrict Ω]
        ⇑(u n).toLp - ⇑x.toLp :=
      (coeFn_ofMemWsp (h (u n).memWsp)).sub (coeFn_ofMemWsp (h x.memWsp))
    rw [Function.comp_apply, Function.comp_apply, toLpCLM_apply, eLpNorm_congr_ae he]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))

/-- The inclusion is the identity on the underlying functions. -/
theorem coeFn_inclusion (hΩ : μ Ω ≠ ⊤) (hqp : q ≤ p)
    (h : ∀ ⦃f : E → F⦄, MemWsp μ Ω p t f → MemWsp μ Ω q s f) (u : WspSpace μ Ω p t F) :
    (inclusion μ Ω F hΩ hqp h u : E → F) =ᵐ[μ.restrict Ω] u :=
  coeFn_ofMemWsp (h u.memWsp)

end WspSpace

end PDEResLib

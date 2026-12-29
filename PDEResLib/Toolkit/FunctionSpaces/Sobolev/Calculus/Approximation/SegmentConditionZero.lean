import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.SegmentCondition

/-!
# Zero extensions and `W₀^{k,p}` under the segment condition

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `1 ≤ p < ∞` and `Ω ⊆ E` open with the segment condition
(`PDEResLib.HasSegmentCondition`). If the extension of `u` by zero lies in `W^{k,p}(E; F)`, then
`u ∈ W₀^{k,p}(Ω; F)`. With `MemWkpZero.memWkp_indicator` this characterises `W₀^{k,p}(Ω)` as the
functions whose zero extension is Sobolev on `E`, for every `k` and every open set with the
segment condition (bounded or not). It is step B of `W₀^{1,p}(Ω) = ker trace`.

## Main results

* `PDEResLib.HasSegmentCondition.memWkpZero_of_memWkp_indicator`: zero extension in
  `W^{k,p}(E)` implies `W₀^{k,p}(Ω)`.
* `PDEResLib.HasSegmentCondition.memWkpZero_iff_memWkp_indicator`: the equivalence.
* Corollaries for Lipschitz and `C^m` boundaries.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T0c.
* Proof: cut `f = 1_Ω u` off at infinity
  (`MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub` on `E`), split it with the
  partition of unity adapted to the segment condition (`exists_segment_partition`,
  `Calculus/Approximation/SegmentCondition.lean`) into pieces `g` vanishing outside `Ω ∩ S`, `S`
  compact inside a segment neighbourhood with direction `y`. The translate `g (· - t • y)`,
  `0 < t < 1`, vanishes outside the compact set `(closure Ω ∩ S) + t • y ⊆ Ω`, so it is in
  `W₀^{k,p}(Ω)` (`MemWkp.memWkpZero_of_ae_eq_zero`), and it tends to `g` in `W^{k,p}(E)` as `t → 0`
  (continuity of translations). Since `f` vanishes outside `Ω`, translating *inward* needs no
  separate mollification: it is inside `memWkpZero_of_ae_eq_zero`.
-/

open MeasureTheory TopologicalSpace Filter Set Metric Function
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace PDEResLib

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}

omit [μ.IsAddHaarMeasure] in
/-- `W^{k,p}(E)`-convergence of the weak differentials implies `W^{k,p}(Ω)`-convergence of those
on `Ω`, so a `W^{k,p}(E)`-limit of functions of `W₀^{k,p}(Ω)` is in `W₀^{k,p}(Ω)`. -/
private theorem memWkpZero_of_tendsto_top (hp : 1 ≤ p) {g : ℕ → E → F} {f : E → F}
    (hg : ∀ n, MemWkp μ ⊤ p k (g n)) (hg0 : ∀ n, MemWkpZero μ Ω p k (g n))
    (hf : MemWkp μ ⊤ p k f)
    (h : ∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (fun x ↦ weakIteratedFDeriv μ ⊤ j (g n) x -
      weakIteratedFDeriv μ ⊤ j f x) p μ) atTop (𝓝 0)) :
    MemWkpZero μ Ω p k f := by
  refine memWkpZero_of_forall_tendsto hp hg0 (hf.mono_set le_top) fun j hj ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h j hj)
    (fun _ ↦ bot_le) fun n ↦ ?_
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (eLpNorm_restrict_le _ _ _ _)
  filter_upwards [(hg n).weakIteratedFDeriv_mono_set_ae_eq (le_top : Ω ≤ ⊤) hj,
    hf.weakIteratedFDeriv_mono_set_ae_eq (le_top : Ω ≤ ⊤) hj] with x h1 h2
  rw [h1, h2]

omit [μ.IsAddHaarMeasure] in
/-- Translation by `a` keeps `W^{k,p}(E)`. -/
private theorem memWkp_top_comp_add_right [μ.IsAddLeftInvariant]
    {f : E → F} (hf : MemWkp μ ⊤ p k f) (a : E) :
    MemWkp μ ⊤ p k (fun x ↦ f (x + a)) := by
  have htop : Opens.comap ⟨(· + a), continuous_add_const a⟩ (⊤ : Opens E) = ⊤ := by
    ext x
    simp
  simpa [htop] using hf.comp_add_right (a := a)

/-- **A piece supported near the boundary**: if `g ∈ W^{k,p}(E)` vanishes outside `Ω ∩ S`, with
`S` compact inside an open set `U` on which the segment condition holds with direction `y`, then
`g ∈ W₀^{k,p}(Ω)`. -/
private theorem memWkpZero_of_segment (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → F}
    (hg : MemWkp μ ⊤ p k g) {S U : Set E} {y : E} (hS : IsCompact S) (hSU : S ⊆ U)
    (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω)
    (hgS : ∀ x, g x ≠ 0 → x ∈ (Ω : Set E) ∩ S) : MemWkpZero μ Ω p k g := by
  set t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, inv_lt_one_of_one_lt₀ ?_⟩
    have := n.cast_nonneg (α := ℝ)
    linarith
  set a : ℕ → E := fun n ↦ -(t n • y)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using (h1.smul_const y).neg
  set g' : ℕ → E → F := fun n x ↦ g (x + a n)
  have hg' : ∀ n, MemWkp μ ⊤ p k (g' n) := fun n ↦ memWkp_top_comp_add_right hg (a n)
  refine memWkpZero_of_tendsto_top hp hg' (fun n ↦ ?_) hg fun j hj ↦
    (hg.tendsto_eLpNorm_weakIteratedFDeriv_comp_add_right_sub hp hp' hj).comp ha
  -- the translate vanishes outside the compact set `(closure Ω ∩ S) + t • y ⊆ Ω`
  set K : Set E := (· + t n • y) '' (closure (Ω : Set E) ∩ S)
  have hK : IsCompact K :=
    (hS.inter_left isClosed_closure).image (continuous_add_const _)
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hseg z ⟨hz.1, hSU hz.2⟩ (t n) (ht n)
  refine ((hg' n).mono_set le_top).memWkpZero_of_ae_eq_zero hp hp' hK hKΩ
    (ae_of_all _ fun x hxK ↦ ?_)
  by_contra hx
  have hxS := hgS _ hx
  refine hxK ⟨x + a n, ⟨subset_closure hxS.1, hxS.2⟩, ?_⟩
  simp [a]

omit [μ.IsAddHaarMeasure] in
/-- Finite sums of functions of `W₀^{k,p}(Ω)`. -/
private theorem memWkpZero_finsetSum {ι : Type*} (s : Finset ι) {g : ι → E → F}
    (hg : ∀ i ∈ s, MemWkpZero μ Ω p k (g i)) : MemWkpZero μ Ω p k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memWkpZero_zero : MemWkpZero μ Ω p k (0 : E → F))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- **Bounded support**: under the segment condition, `f ∈ W^{k,p}(E)` vanishing outside `Ω` and
outside a ball is in `W₀^{k,p}(Ω)`. -/
private theorem memWkpZero_of_support_subset (hΩ : HasSegmentCondition (Ω : Set E)) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {f : E → F} (hf : MemWkp μ ⊤ p k f) {R : ℝ}
    (hfΩ : ∀ x, f x ≠ 0 → x ∈ (Ω : Set E) ∩ closedBall 0 R) : MemWkpZero μ Ω p k f := by
  obtain ⟨ι, _, ψ, U, y, hψs, hψc, hψ1, -, hψU, hseg⟩ := exists_segment_partition hΩ R
  set g : ι → E → F := fun i x ↦ ψ i x • f x
  have hg : ∀ i, MemWkp μ ⊤ p k (g i) := fun i ↦
    hf.contDiff_smul_of_hasCompactSupport ((hψs i).of_le (by exact_mod_cast le_top)) (hψc i)
  have hpiece : ∀ i, MemWkpZero μ Ω p k (g i) := fun i ↦
    memWkpZero_of_segment hp hp' (hg i) (hψc i).isCompact (hψU i) (hseg i) fun x hx ↦
      ⟨(hfΩ x (right_ne_zero_of_smul hx)).1, subset_tsupport _ (left_ne_zero_of_smul hx)⟩
  have hsum : f = ∑ i, g i := by
    ext x
    rw [Finset.sum_apply]
    by_cases hx : f x = 0
    · simp [g, hx]
    · have hxΩ := hfΩ x hx
      simp only [g, ← Finset.sum_smul, hψ1 x ⟨subset_closure hxΩ.1, hxΩ.2⟩, one_smul]
  rw [hsum]
  exact memWkpZero_finsetSum _ fun i _ ↦ hpiece i

/-- **Zero extension in `W^{k,p}(E)` implies `W₀^{k,p}(Ω)`** under the segment condition: for an
open `Ω` satisfying the segment condition (bounded or not), `1 ≤ p < ∞` and `u : E → F`, if the
extension of `u` by zero outside `Ω` is in `W^{k,p}(E; F)`, then `u ∈ W₀^{k,p}(Ω; F)`. -/
theorem HasSegmentCondition.memWkpZero_of_memWkp_indicator
    (hΩ : HasSegmentCondition (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {u : E → F}
    (hu : MemWkp μ ⊤ p k ((Ω : Set E).indicator u)) : MemWkpZero μ Ω p k u := by
  set f := (Ω : Set E).indicator u
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ x : E, ‖x‖ ≤ 1 → b x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
  set fR : ℕ → E → F := fun m x ↦ b (((m : ℝ) + 1)⁻¹ • x) • f x
  have hfR : ∀ m, MemWkp μ ⊤ p k (fR m) := fun m ↦
    hu.contDiff_smul_of_hasCompactSupport
      ((b.contDiff.comp (contDiff_const_smul _)).of_le (by exact_mod_cast le_top))
      (b.hasCompactSupport.comp_smul (inv_ne_zero (by positivity)))
  have hfR0 : ∀ m, MemWkpZero μ Ω p k (fR m) := fun m ↦ by
    refine memWkpZero_of_support_subset hΩ hp hp' (hfR m) (R := 2 * ((m : ℝ) + 1))
      fun x hx ↦ ⟨?_, ?_⟩
    · by_contra hxΩ
      exact hx (by simp [fR, f, indicator_of_notMem hxΩ])
    · have hb : b (((m : ℝ) + 1)⁻¹ • x) ≠ 0 := left_ne_zero_of_smul hx
      have hR0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 := b.support_eq ▸ (mem_support.2 hb)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0,
        inv_mul_lt_iff₀ hR0] at h1
      rw [mem_closedBall_zero_iff]
      change ‖x‖ ≤ 2 * ((m : ℝ) + 1)
      change ‖x‖ < ((m : ℝ) + 1) * 2 at h1
      linarith
  have hf0 : MemWkpZero μ Ω p k f :=
    memWkpZero_of_tendsto_top hp hfR hfR0 hu fun j hj ↦ by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        hu.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp' b.contDiff
          b.hasCompactSupport hχ1 hj
  refine hf0.congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact indicator_of_mem hx u

/-- **`W₀^{k,p}(Ω)` is the space of functions whose zero extension is in `W^{k,p}(E)`**, for an
open `Ω` with the segment condition and `1 ≤ p < ∞`. -/
theorem HasSegmentCondition.memWkpZero_iff_memWkp_indicator
    (hΩ : HasSegmentCondition (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {u : E → F} :
    MemWkpZero μ Ω p k u ↔ MemWkp μ ⊤ p k ((Ω : Set E).indicator u) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact ⟨fun h ↦ h.memWkp_indicator le_top, hΩ.memWkpZero_of_memWkp_indicator hp hp'⟩

/-- Zero extension in `W^{k,p}(E)` implies `W₀^{k,p}(Ω)` for Lipschitz domains. -/
theorem HasLipschitzBoundary.memWkpZero_of_memWkp_indicator
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {u : E → F}
    (hu : MemWkp μ ⊤ p k ((Ω : Set E).indicator u)) : MemWkpZero μ Ω p k u :=
  hΩ.hasSegmentCondition.memWkpZero_of_memWkp_indicator hp hp' hu

/-- Zero extension in `W^{k,p}(E)` implies `W₀^{k,p}(Ω)` for `C^m` domains. -/
theorem HasCkBoundary.memWkpZero_of_memWkp_indicator {m : ℕ∞}
    (hΩ : HasCkBoundary m (Ω : Set E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {u : E → F}
    (hu : MemWkp μ ⊤ p k ((Ω : Set E).indicator u)) : MemWkpZero μ Ω p k u :=
  hΩ.hasSegmentCondition.memWkpZero_of_memWkp_indicator hp hp' hu

end PDEResLib

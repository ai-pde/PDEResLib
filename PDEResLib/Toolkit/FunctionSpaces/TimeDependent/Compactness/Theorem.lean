import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Compactness.Criterion

/-!
# The Aubin–Lions–Simon compactness theorem in `Lᵖ(a, b; B)`

Let `X`, `B`, `Y` be real Banach spaces, `i : X → B` a **compact** operator and `j : B → Y` a
continuous **injective** linear map (no injectivity of `i`, no reflexivity, separability or
finite dimension). Let `a < b`, `1 ≤ p < ∞` and `1 ≤ r ≤ ∞`.

**Theorem** (J. Simon, "Compact sets in the space `Lᵖ(0, T; B)`", Ann. Mat. Pura Appl. 1987,
Corollary 4, case `p < ∞`). If `f k` is bounded in `Lᵖ(a, b; X)` and the weak time derivatives
`g k` of `j ∘ i ∘ f k` are bounded in `Lʳ(a, b; Y)`, then `i ∘ f k` is relatively compact in
`Lᵖ(a, b; B)`.

## Main results

* `TimeDependent.totallyBounded_of_bounded_of_bounded_deriv`,
  `TimeDependent.isCompact_closure_of_bounded_of_bounded_deriv`: the set form, for a family
  indexed by any type.
* `TimeDependent.exists_subseq_tendsto_of_bounded_of_bounded_deriv`: the sequential form — a
  sequence with these bounds has a subsequence along which `i ∘ f n` converges in `Lᵖ(a, b; B)`.
* `TimeDependent.exists_eLpNorm_sub_cellAverage_le`: a family whose weak derivatives are bounded
  in `Lʳ(a, b)`, `r ≥ 1`, is approximated by its cell averages in `Lᵖ(a, b)`, uniformly.

## Implementation notes

The proof is Simon's: the derivative bound gives `‖u - cellAverage u‖_{Lᵖ(a, b; Y)} ≤
((b - a)/N)^{1/p} ∫_a^b ‖u'‖` (`TimeDependent.eLpNorm_sub_cellAverage_le`) for `u = j ∘ i ∘ f k`,
uniformly in `k` (only `u' ∈ L¹` is used, so `r = 1` is allowed), and Ehrling's lemma transfers
this to `Lᵖ(a, b; B)` (`TimeDependent.totallyBounded_of_bounded_of_cellAverage`). Time
translations are replaced by averages over uniform partitions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

namespace TimeDependent

variable {a b : ℝ} {p r : ℝ≥0∞} {ι : Type*}

/-- The factor `((b - a) / N)^{1/q} K` is as small as we like for a suitable `N ≠ 0`. -/
private theorem exists_ne_zero_rpow_mul_le {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞}
    (hK : K ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, N ≠ 0 ∧ ENNReal.ofReal ((b - a) / N) ^ q⁻¹ * K ≤ ENNReal.ofReal ε := by
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((b - a) / N) ^ q⁻¹ * K) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ ↦ (b - a) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (b - a)
    have h3 := ((ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto _).comp
      (ENNReal.tendsto_ofReal h2)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] at h3
    simpa using ENNReal.Tendsto.mul_const h3 (Or.inr hK)
  obtain ⟨N, hN1, hN2⟩ :=
    ((h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and (eventually_ne_atTop 0)).exists
  exact ⟨N, hN2, hN1.le⟩

/-- **Uniform approximation by cell averages from a derivative bound**: if the weak derivatives
`g k` of `u k` on `(a, b)` are bounded in `Lʳ(a, b; E)`, `1 ≤ r`, then for `1 ≤ p < ∞` and every
`ε > 0` there is `N ≥ 1` with `‖u k - cellAverage a b N (u k)‖_{Lᵖ(a, b)} ≤ ε` for all `k`. -/
theorem exists_eLpNorm_sub_cellAverage_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hab : a < b) (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hr : 1 ≤ r) {u g : ι → ℝ → E}
    {C : ℝ≥0} (hu : ∀ k, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (u k) 1 (g k))
    (hgC : ∀ k, eLpNorm (g k) r (volume.restrict (Ioo a b)) ≤ C) :
    ∀ ε > 0, ∃ N, N ≠ 0 ∧ ∀ k,
      eLpNorm (u k - cellAverage a b N (u k)) p (volume.restrict (Ioo a b)) ≤
        ENNReal.ofReal ε := by
  intro ε hε
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr' : 0 ≤ 1 - r.toReal⁻¹ := by
    rcases eq_or_ne r ∞ with rfl | hrt
    · simp
    · exact sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hrt hr))
  set K : ℝ≥0∞ := C * ENNReal.ofReal (b - a) ^ (1 - r.toReal⁻¹)
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr' ENNReal.ofReal_ne_top)
  obtain ⟨N, hN, hNε⟩ :=
    exists_ne_zero_rpow_mul_le (a := a) (b := b) (ENNReal.toReal_pos hp0 hp) hK hε
  refine ⟨N, hN, fun k ↦ ?_⟩
  have hgm : AEStronglyMeasurable (g k) (volume.restrict (Ioo a b)) :=
    (hu k).2.1.aestronglyMeasurable
  have hgi : IntegrableOn (g k) (Ioo a b) :=
    (MemLp.integrable hr ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr).ne').2
      ((hgC k).trans_lt ENNReal.coe_lt_top)))
  refine (eLpNorm_sub_cellAverage_le hab hN hp1 hp (hu k) hgi).trans (le_trans ?_ hNε)
  gcongr
  exact (lintegral_enorm_le_eLpNorm hr hgm).trans (mul_le_mul_left (hgC k) _)

variable {X B Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **The Aubin–Lions–Simon theorem in `Lᵖ(a, b; B)`, totally bounded form** (Simon's
Corollary 4, `p < ∞`): let `i : X → B` be a compact operator and `j : B → Y` a continuous injective
linear map between Banach spaces, `1 ≤ p < ∞`, `1 ≤ r`. If `f k` is bounded in `Lᵖ(a, b; X)` and
the weak time derivatives `g k` of `j ∘ i ∘ f k` are bounded in `Lʳ(a, b; Y)`, then the family
`i ∘ f k` is totally bounded in `Lᵖ(a, b; B)`. -/
theorem totallyBounded_of_bounded_of_bounded_deriv [Fact (1 ≤ p)] (hab : a < b) (hp : p ≠ ∞)
    (hr : 1 ≤ r) {i : X →L[ℝ] B} (hi : IsCompactOperator i) (j : B →L[ℝ] Y)
    (hj : Function.Injective j) {f : ι → ℝ → X} {g : ι → ℝ → Y} {C C' : ℝ≥0}
    (hf : ∀ k, MemLp (f k) p (volume.restrict (Ioo a b)))
    (hfC : ∀ k, eLpNorm (f k) p (volume.restrict (Ioo a b)) ≤ C)
    (hg : ∀ k, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f k t))) 1 (g k))
    (hgC : ∀ k, eLpNorm (g k) r (volume.restrict (Ioo a b)) ≤ C') :
    TotallyBounded {v : Lp B p (volume.restrict (Ioo a b)) |
      ∃ k, v =ᵐ[volume.restrict (Ioo a b)] fun t ↦ i (f k t)} :=
  totallyBounded_of_bounded_of_cellAverage hab hp hi j hj hf hfC
    (exists_eLpNorm_sub_cellAverage_le hab Fact.out hp hr hg hgC)

/-- **The Aubin–Lions–Simon theorem in `Lᵖ(a, b; B)`** (Simon's Corollary 4, `p < ∞`): under the
hypotheses of `totallyBounded_of_bounded_of_bounded_deriv`, the family `i ∘ f k` is relatively
compact in `Lᵖ(a, b; B)`. -/
theorem isCompact_closure_of_bounded_of_bounded_deriv [Fact (1 ≤ p)] (hab : a < b) (hp : p ≠ ∞)
    (hr : 1 ≤ r) {i : X →L[ℝ] B} (hi : IsCompactOperator i) (j : B →L[ℝ] Y)
    (hj : Function.Injective j) {f : ι → ℝ → X} {g : ι → ℝ → Y} {C C' : ℝ≥0}
    (hf : ∀ k, MemLp (f k) p (volume.restrict (Ioo a b)))
    (hfC : ∀ k, eLpNorm (f k) p (volume.restrict (Ioo a b)) ≤ C)
    (hg : ∀ k, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f k t))) 1 (g k))
    (hgC : ∀ k, eLpNorm (g k) r (volume.restrict (Ioo a b)) ≤ C') :
    IsCompact (closure {v : Lp B p (volume.restrict (Ioo a b)) |
      ∃ k, v =ᵐ[volume.restrict (Ioo a b)] fun t ↦ i (f k t)}) :=
  isCompact_iff_totallyBounded_isComplete.2
    ⟨(totallyBounded_of_bounded_of_bounded_deriv hab hp hr hi j hj hf hfC hg hgC).closure,
      isClosed_closure.isComplete⟩

/-- **The Aubin–Lions–Simon theorem in `Lᵖ(a, b; B)`, sequential form** (Simon's Corollary 4,
`p < ∞`): let `i : X → B` be a compact operator and `j : B → Y` a continuous injective linear map
between Banach spaces, `1 ≤ p < ∞`, `1 ≤ r`. If `f n` is bounded in `Lᵖ(a, b; X)` and the weak
time derivatives of `j ∘ i ∘ f n` are bounded in `Lʳ(a, b; Y)`, then a subsequence of `i ∘ f n`
converges in `Lᵖ(a, b; B)`. -/
theorem exists_subseq_tendsto_of_bounded_of_bounded_deriv (hab : a < b) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hr : 1 ≤ r) {i : X →L[ℝ] B} (hi : IsCompactOperator i) (j : B →L[ℝ] Y)
    (hj : Function.Injective j) {f : ℕ → ℝ → X} {g : ℕ → ℝ → Y} {C C' : ℝ≥0}
    (hf : ∀ n, MemLp (f n) p (volume.restrict (Ioo a b)))
    (hfC : ∀ n, eLpNorm (f n) p (volume.restrict (Ioo a b)) ≤ C)
    (hg : ∀ n, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (i (f n t))) 1 (g n))
    (hgC : ∀ n, eLpNorm (g n) r (volume.restrict (Ioo a b)) ≤ C') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ → B, MemLp v p (volume.restrict (Ioo a b)) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ i (f (φ n) t) - v t) p (volume.restrict (Ioo a b)))
        atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hK := isCompact_closure_of_bounded_of_bounded_deriv hab hp hr hi j hj hf hfC hg hgC
  set s : ℕ → Lp B p (volume.restrict (Ioo a b)) := fun n ↦ (i.comp_memLp' (hf n)).toLp _
  have hs : ∀ n, s n ∈ closure {v : Lp B p (volume.restrict (Ioo a b)) |
      ∃ k, v =ᵐ[volume.restrict (Ioo a b)] fun t ↦ i (f k t)} := fun n ↦
    subset_closure ⟨n, (i.comp_memLp' (hf n)).coeFn_toLp⟩
  obtain ⟨w, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hs
  refine ⟨φ, hφ, w, Lp.memLp w, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(i.comp_memLp' (hf (φ n))).coeFn_toLp] with t ht
  simp only [Function.comp_apply, s, Pi.sub_apply, ht]

end TimeDependent

end PDEResLib

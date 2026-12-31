import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# `L^p`-Cauchy sequences of functions converge in `L^p`

Facts about `L^p`, stated for functions rather than for elements of `Lp`:

* `LpCauchyLimit.exists_memLp_tendsto_eLpNorm_sub`: a sequence `f n ∈ L^p` which is Cauchy for
  `eLpNorm (f m - f m') p μ` converges in `L^p` to some `h ∈ L^p` (the step "a Cauchy sequence
  converges in `L²`" of completion arguments);
* `LpCauchyLimit.cauchy_eLpNorm_sub_of_tendsto`: an `L^p`-convergent sequence is `L^p`-Cauchy;
* `LpCauchyLimit.cauchy_eLpNorm_sub_of_toReal`: the Cauchy criterion for real numbers `ε`.

That the `L^p` limit agrees a.e. with an a.e. pointwise limit is
`LpCauchyLimit.ae_eq_of_tendsto_eLpNorm_of_tendsto_ae` (`LpLimitUniqueness.lean`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LpCauchyLimit

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- An `L^p`-Cauchy sequence of functions converges in `L^p` to an `L^p` function. -/
theorem exists_memLp_tendsto_eLpNorm_sub [Fact (1 ≤ p)] [CompleteSpace E] {f : ℕ → α → E}
    (hf : ∀ n, MemLp (f n) p μ)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' →
      eLpNorm (f m - f m') p μ < ε) :
    ∃ h : α → E, MemLp h p μ ∧ Tendsto (fun n ↦ eLpNorm (f n - h) p μ) atTop (𝓝 0) := by
  set F : ℕ → Lp E p μ := fun n ↦ (hf n).toLp (f n) with hFdef
  have hdist : ∀ m m', edist (F m) (F m') = eLpNorm (f m - f m') p μ := fun m m' ↦ by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hf m).coeFn_toLp.sub (hf m').coeFn_toLp)
  have hC : CauchySeq F := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm m' hm' ↦ by rw [hdist]; exact hN m m' hm hm'⟩
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨H, Lp.memLp H, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F H).mp hH
  refine this.congr fun n ↦ eLpNorm_congr_ae ?_
  exact (hf n).coeFn_toLp.sub (EventuallyEq.refl _ _)

/-- An `L^p`-convergent sequence is `L^p`-Cauchy (in the form used by
`exists_memLp_tendsto_eLpNorm_sub`). -/
theorem cauchy_eLpNorm_sub_of_tendsto (hp : 1 ≤ p) {f : ℕ → α → E} {h : α → E}
    (hL : Tendsto (fun n ↦ eLpNorm (f n - h) p μ) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' → eLpNorm (f m - f m') p μ < ε := by
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL.eventually (gt_mem_nhds hε2))
  refine ⟨N, fun m m' hm hm' ↦ ?_⟩
  have h1 : eLpNorm (f m - f m') p μ ≤ eLpNorm (f m - h) p μ + eLpNorm (f m' - h) p μ := by
    have := eLpNorm_sub_le (f := f m - h) (g := f m' - h) (μ := μ) hp
    rwa [show (f m - h) - (f m' - h) = f m - f m' by abel] at this
  calc eLpNorm (f m - f m') p μ ≤ eLpNorm (f m - h) p μ + eLpNorm (f m' - h) p μ := h1
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN m hm) (hN m' hm')
    _ = ε := ENNReal.add_halves ε

/-- Real-valued Cauchy criterion converted to the `ℝ≥0∞` form: if the `L^p` distances
`‖f m − f m'‖_{L^p}` are finite and eventually `< ε` for every real `ε > 0`, they are eventually
`< ε` for every `ε : ℝ≥0∞`, `ε > 0`. -/
theorem cauchy_eLpNorm_sub_of_toReal {f : ℕ → α → E}
    (hfin : ∀ m m', eLpNorm (f m - f m') p μ ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' →
      (eLpNorm (f m - f m') p μ).toReal < ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' → eLpNorm (f m - f m') p μ < ε := by
  intro ε hε
  rcases eq_or_ne ε ∞ with hεtop | hεtop
  · exact ⟨0, fun m m' _ _ ↦ hεtop ▸ (hfin m m').lt_top⟩
  obtain ⟨N, hN⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
  refine ⟨N, fun m m' hm hm' ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin m m'), ← ENNReal.ofReal_toReal hεtop]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hεtop)).mpr (hN m m' hm hm')

end LpCauchyLimit

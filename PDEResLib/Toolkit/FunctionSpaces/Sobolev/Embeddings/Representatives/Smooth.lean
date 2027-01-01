import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Local
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.ContDiff

/-!
# Interior smoothness: `⋂ₖ W^{k,p}(Ω) ⊆ C^∞(Ω)`

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`, `Ω ⊆ E` an
arbitrary open set, `F` a finite-dimensional real normed space and `p ≥ 2`. A Sobolev function of
sufficiently high order is smooth in the interior: no regularity or boundedness of `Ω` is needed,
since only interior points are involved (Evans §5.6.3, Theorem 6, local form; the interior
regularity theory of elliptic equations ends with this statement).

## Main results

* `PDEResLib.exists_contDiffOn_ae_eq_of_local`: **gluing local representatives**: if near every
  point of `Ω` the function `u` agrees a.e. with a function of class `Cᵐ` there, then `u` agrees
  a.e. on `Ω` with a function of class `Cᵐ` on `Ω`.
* `PDEResLib.MemWkp.exists_continuousOn_ae_eq_of_lt`: `u ∈ W^{k,p}(Ω; F)` with `n < 2k` has a
  representative continuous on `Ω`.
* `PDEResLib.MemWkp.exists_contDiffOn_ae_eq`: `f ∈ W^{k,p}(Ω; F)` with `n + 2N < 2k` has a
  representative of class `C^N` on `Ω`, whose classical derivatives up to order `N` are the weak
  ones.
* `PDEResLib.exists_contDiffOn_infty_ae_eq`: **`⋂ₖ W^{k,p}(Ω; F) ⊆ C^∞(Ω; F)`**.

## Implementation notes

* On a ball `B ⊆ Ω`, which has the cone condition, `W^{k,p}(B) ⊆ W^{k,2}(B) ⊆ W^{1,q}(B)` for some
  `q > n` (`PDEResLib.MemWkp.exists_memWkp_one_of_hasConeCondition`), and functions of `W^{1,q}(B)`
  have continuous representatives (`PDEResLib.MemWkp.exists_continuousOn_ae_eq`).
* The local representatives are glued by `PDEResLib.exists_ae_eq_forall_eqOn`, and continuous
  representatives of the weak differentials make the representative `C^N`
  (`PDEResLib.HasWeakFTaylorSeriesUpTo.exists_contDiffOn_ae_eq`).
-/

open MeasureTheory TopologicalSpace Filter Set Metric Module
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E}

section Gluing

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [μ.IsAddHaarMeasure] in
/-- **Gluing local representatives**: if every point of `Ω` has a ball in `Ω` on which `u`
agrees a.e. with a function of class `Cᵐ` on that ball, then `u` agrees a.e. on `Ω` with a
function of class `Cᵐ` on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_local [μ.IsOpenPosMeasure] {m : ℕ∞} {u : E → G}
    (h : ∀ x ∈ (Ω : Set E), ∃ r > 0, ball x r ⊆ Ω ∧ ∃ g : E → G, ContDiffOn ℝ m g (ball x r) ∧
      u =ᵐ[μ.restrict (ball x r)] g) :
    ∃ g : E → G, ContDiffOn ℝ m g Ω ∧ u =ᵐ[μ.restrict Ω] g := by
  obtain ⟨v, huv, hv⟩ := exists_ae_eq_forall_eqOn (μ := μ) Ω.isOpen (u := u) fun x hx ↦ by
    obtain ⟨r, hr, hrΩ, g, hg, hgu⟩ := h x hx
    exact ⟨ball x r, hrΩ, isOpen_ball, mem_ball_self hr, g, hg.continuousOn, hgu⟩
  refine ⟨v, fun x hx ↦ ?_, huv⟩
  obtain ⟨r, hr, hrΩ, g, hg, hgu⟩ := h x hx
  have hB := ball_mem_nhds x hr
  exact ((hg.contDiffAt hB).congr_of_eventuallyEq (eventually_of_mem hB
    (hv _ hrΩ isOpen_ball g hg.continuousOn hgu))).contDiffWithinAt

end Gluing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Continuous representatives**: for `n = dim E ≥ 1`, `p ≥ 2` and `n < 2k`, every
`u ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a function continuous on `Ω`. -/
theorem MemWkp.exists_continuousOn_ae_eq_of_lt {p : ℝ≥0∞} {k : ℕ} {u : E → F}
    (hu : MemWkp μ Ω p k u) (hp : 2 ≤ p) (hn : 0 < finrank ℝ E) (hk : finrank ℝ E < 2 * k) :
    ∃ g : E → F, ContinuousOn g Ω ∧ u =ᵐ[μ.restrict Ω] g := by
  have := FiniteDimensional.completeSpace ℝ F
  have := Module.nontrivial_of_finrank_pos hn
  refine (exists_contDiffOn_ae_eq_of_local (μ := μ) (m := 0) fun x hx ↦ ?_).imp
    fun g hg ↦ ⟨hg.1.continuousOn, hg.2⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set B : Opens E := ⟨ball x r, isOpen_ball⟩
  have huB : MemWkp μ B 2 k u :=
    (hu.mono_set (show B ≤ Ω from hrΩ)).mono_exponent hp measure_ball_lt_top.ne
  obtain ⟨q, hq2, hqt, hnq, huq⟩ := huB.exists_memWkp_one_of_hasConeCondition
    (hasConeCondition_ball x hr) isBounded_ball one_le_two ENNReal.ofNat_ne_top (by omega)
    (by rw [ENNReal.toReal_ofNat, mul_comm]; exact_mod_cast hk)
  obtain ⟨g, hg, hgu⟩ := huq.exists_continuousOn_ae_eq (one_le_two.trans hq2)
    ((ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) hqt).1 (by simpa using hnq))
  exact ⟨r, hr, hrΩ, g, contDiffOn_zero.2 hg, hgu.symm⟩

/-- **Interior smoothness of Sobolev functions of high order**: for `n = dim E ≥ 1`, `p ≥ 2` and
`n + 2N < 2k`, every `f ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a function `g` of class `C^N` on
`Ω` whose classical derivatives up to order `N` are a.e. the weak ones. -/
theorem MemWkp.exists_contDiffOn_ae_eq {p : ℝ≥0∞} {k N : ℕ} {f : E → F}
    (hf : MemWkp μ Ω p k f) (hp : 2 ≤ p) (hn : 0 < finrank ℝ E)
    (hk : finrank ℝ E + 2 * N < 2 * k) :
    ∃ g : E → F, ContDiffOn ℝ N g Ω ∧ f =ᵐ[μ.restrict Ω] g ∧
      ∀ j ≤ N, ∀ x ∈ (Ω : Set E), 1 ≤ j →
        ∃ G : E → E [×j]→L[ℝ] F, iteratedFDeriv ℝ j g x = G x ∧
          G =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f := by
  have hrep (j) (hj : j ≤ N) := (hf.weakIteratedFDeriv_memWkp (j := j) (k := k - j) (by omega))
    |>.exists_continuousOn_ae_eq_of_lt hp hn (by omega)
  choose! G hGc hG using hrep
  have hD := (hf.of_le (by omega : N ≤ k)).hasWeakFTaylorSeriesUpTo
  obtain ⟨g, hgf, hcd, hder⟩ := hD.exists_contDiffOn_ae_eq (fun j hj ↦ (hG j hj).symm) hGc
  exact ⟨g, hcd, hgf.symm, fun j hj x hx _ ↦ ⟨G j, hder j hj x hx, (hG j hj).symm⟩⟩

/-- **`⋂ₖ W^{k,p}(Ω; F) ⊆ C^∞(Ω; F)`**: for `n = dim E ≥ 1` and `p ≥ 2`, a function lying in
`W^{k,p}(Ω; F)` for every `k` agrees a.e. on `Ω` with a function smooth on `Ω`. -/
theorem exists_contDiffOn_infty_ae_eq {p : ℝ≥0∞} {f : E → F} (hf : ∀ k, MemWkp μ Ω p k f)
    (hp : 2 ≤ p) (hn : 0 < finrank ℝ E) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ f =ᵐ[μ.restrict Ω] g := by
  obtain ⟨g, hgc, hfg⟩ := (hf (finrank ℝ E)).exists_continuousOn_ae_eq_of_lt hp hn (by omega)
  refine ⟨g, contDiffOn_infty.2 fun N ↦ ?_, hfg⟩
  obtain ⟨gN, hgN, hfgN, -⟩ := (hf (finrank ℝ E + N + 1)).exists_contDiffOn_ae_eq hp hn
    (N := N) (by omega)
  refine hgN.congr fun x hx ↦ ?_
  exact (Measure.eqOn_open_of_ae_eq (μ := μ) (hfg.symm.trans hfgN) Ω.isOpen hgc
    hgN.continuousOn hx)

end PDEResLib

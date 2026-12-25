import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GeneralEmbedding
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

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

* Near a point, `u` is cut off by a smooth `χ` with compact support in `Ω`, and the extension by
  zero of `χ u` lies in `W^{k,p}(E)` (`PDEResLib.MemWkp.memWkp_indicator_contDiffOn_smul`). Its
  exponent is lowered to `q = 4n/(2n + 1) ≤ 2` on a ball (`PDEResLib.MemWkp.mono_exponent`), so that
  `n/q = n/2 + 1/4` is not an integer and the general Sobolev embedding
  `PDEResLib.MemWkp.exists_contDiff_holder` applies with `m = ⌊n/2⌋`.
* Continuous functions agreeing a.e. on an open set agree everywhere on it
  (`MeasureTheory.Measure.eqOn_open_of_ae_eq`), which glues the local representatives, and
  continuous representatives of the weak differentials make the representative `C^N`
  (`PDEResLib.HasWeakFTaylorSeriesUpTo.contDiffOn_of_ae_eq`).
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

/-- **Gluing local representatives**: if every point of `Ω` has a ball in `Ω` on which `u`
agrees a.e. with a function of class `Cᵐ` on that ball, then `u` agrees a.e. on `Ω` with a
function of class `Cᵐ` on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_local {m : ℕ∞} {u : E → G}
    (h : ∀ x ∈ (Ω : Set E), ∃ r > 0, ball x r ⊆ Ω ∧ ∃ g : E → G, ContDiffOn ℝ m g (ball x r) ∧
      u =ᵐ[μ.restrict (ball x r)] g) :
    ∃ g : E → G, ContDiffOn ℝ m g Ω ∧ u =ᵐ[μ.restrict Ω] g := by
  choose! r hr hrΩ g hg hgu using h
  -- two local representatives agree on the intersection of their balls
  have hcomp : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E),
      EqOn (g x) (g y) (ball x (r x) ∩ ball y (r y)) := fun x hx y hy => by
    have hU : IsOpen (ball x (r x) ∩ ball y (r y)) := isOpen_ball.inter isOpen_ball
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hU
      ((hg x hx).continuousOn.mono inter_subset_left)
      ((hg y hy).continuousOn.mono inter_subset_right)
    have h1 : u =ᵐ[μ.restrict (ball x (r x) ∩ ball y (r y))] g x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hgu x hx)
    have h2 : u =ᵐ[μ.restrict (ball x (r x) ∩ ball y (r y))] g y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hgu y hy)
    exact h1.symm.trans h2
  set G' : E → G := fun y => g y y
  have hGeq : ∀ x ∈ (Ω : Set E), EqOn G' (g x) (ball x (r x)) := fun x hx z hz =>
    hcomp z (hrΩ x hx hz) x hx ⟨mem_ball_self (hr z (hrΩ x hx hz)), hz⟩
  refine ⟨G', fun x hx => ?_, ?_⟩
  · -- near `x`, `G'` is the local representative at `x`
    have hev : G' =ᶠ[𝓝 x] g x :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hr x hx))) (hGeq x hx)
    exact (((hg x hx).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self (hr x hx)))).congr_of_eventuallyEq hev).contDiffWithinAt
  · -- a countable subcover of `Ω` (Lindelöf)
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : (Ω : Set E) => ball (x : E) (r x)) fun _ => isOpen_ball
    have hΩU : (Ω : Set E) ⊆ ⋃ x ∈ T, ball (x : E) (r x) := by
      rw [hTU]
      exact fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩
    refine ae_restrict_of_ae_restrict_of_subset hΩU ?_
    rw [ae_restrict_biUnion_iff _ hTc]
    intro x _
    filter_upwards [hgu x x.2, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzB
    rw [hz, hGeq x x.2 hzB]

end Gluing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Continuous representatives**: for `n = dim E ≥ 1`, `p ≥ 2` and `n < 2k`, every
`u ∈ W^{k,p}(Ω; F)` agrees a.e. on `Ω` with a function continuous on `Ω`. -/
theorem MemWkp.exists_continuousOn_ae_eq_of_lt {p : ℝ≥0∞} {k : ℕ} {u : E → F}
    (hu : MemWkp μ Ω p k u) (hp : 2 ≤ p) (hn : 0 < finrank ℝ E) (hk : finrank ℝ E < 2 * k) :
    ∃ g : E → F, ContinuousOn g Ω ∧ u =ᵐ[μ.restrict Ω] g := by
  set n := finrank ℝ E
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the exponent `q = 4n / (2n + 1)` and `m = ⌊n / 2⌋`
  set q : ℝ≥0 := ⟨4 * n / (2 * n + 1), by positivity⟩
  have hqR : (q : ℝ) = 4 * n / (2 * n + 1) := rfl
  set m : ℕ := n / 2
  have hm1 : 2 * m ≤ n := Nat.mul_div_le n 2
  have hm2 : n < 2 * m + 2 := by omega
  have hm1R : (2 * m : ℝ) ≤ n := by exact_mod_cast hm1
  have hm2R : (n : ℝ) < 2 * m + 2 := by exact_mod_cast hm2
  have hq1 : 1 ≤ q := by
    rw [← NNReal.coe_le_coe, hqR, NNReal.coe_one, le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq2 : (q : ℝ≥0∞) ≤ p := by
    refine le_trans ?_ hp
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      hqR, NNReal.coe_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hmq : (m : ℝ) * q < n := by
    rw [hqR, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hm3R : (n : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (by omega : n ≤ 2 * m + 1)
  have hnq : (n : ℝ) < (m + 1) * q := by
    rw [hqR, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hnR (by linarith : (0 : ℝ) < 4 * m + 3 - 2 * n)]
  refine (exists_contDiffOn_ae_eq_of_local (μ := μ) (m := 0) fun x hx => ?_).imp
    fun g hg => ⟨hg.1.continuousOn, hg.2⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set B : Opens E := ⟨ball x ε, isOpen_ball⟩
  have hBΩ : (B : Set E) ⊆ Ω := hεΩ
  -- the cutoff `χ = 1` on `closedBall x (ε / 2)`, supported in `ball x ε`
  obtain ⟨χ, hχ, hχc, hχB, hχ1⟩ := exists_contDiff_eqOn_one_tsupport_subset
    (isCompact_closedBall x (ε / 2)) isOpen_ball (closedBall_subset_ball (half_lt_self hε))
  have hχΩ : tsupport χ ⊆ Ω := hχB.trans hBΩ
  -- `1_Ω (χ u) ∈ W^{k,p}(B)`, hence `∈ W^{k,q}(B)`, and its extension by zero is in `W^{k,q}(E)`
  have h1 := hu.memWkp_indicator_contDiffOn_smul (hχ.of_le (by exact_mod_cast le_top)).contDiffOn
    hχc hχΩ B
  have h2 := h1.mono_exponent hq2 measure_ball_lt_top.ne
  have h3 := h2.memWkp_indicator_of_ae_eq_zero hχc hχB (ae_of_all _ fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]) ⊤
  obtain ⟨g, hg, hgf, -⟩ := MemWkp.exists_contDiff_holder (i := 0) (m := m) (p := q)
    (h3.of_le (by omega)) hq1 hmq hnq
  refine ⟨ε / 2, half_pos hε, (ball_subset_ball (half_le_self hε.le)).trans hεΩ, g,
    contDiffOn_zero.2 hg.continuous.continuousOn, ?_⟩
  have hgf' := ae_restrict_of_ae (s := ball x (ε / 2)) hgf
  filter_upwards [hgf', ae_restrict_mem isOpen_ball.measurableSet] with y hy hyB
  rw [hy]
  have hyB' : y ∈ (B : Set E) := ball_subset_ball (half_le_self hε.le) hyB
  have hyΩ : y ∈ (Ω : Set E) := hBΩ hyB'
  simp [indicator_of_mem hyB', indicator_of_mem hyΩ, hχ1 (ball_subset_closedBall hyB)]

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
  obtain ⟨g, hgc, hfg⟩ := hf.exists_continuousOn_ae_eq_of_lt hp hn (by omega)
  have hrep : ∀ j : ℕ, ∃ G : E → E [×j]→L[ℝ] F, j ≤ N → ContinuousOn G Ω ∧
      G =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨G, hGc, hG⟩ := (hf.weakIteratedFDeriv_memWkp (j := j) (k := k - j) (by omega))
        |>.exists_continuousOn_ae_eq_of_lt hp hn (by omega)
      exact ⟨G, fun _ => ⟨hGc, hG.symm⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose G hG using hrep
  have hD := (hf.of_le (by omega : N ≤ k)).hasWeakFTaylorSeriesUpTo
  obtain ⟨hcd, hder⟩ := hD.contDiffOn_of_ae_eq hfg.symm hgc (fun j _ hj => (hG j hj).2)
    (fun j _ hj => (hG j hj).1)
  exact ⟨g, hcd, hfg, fun j hj x hx h1 => ⟨G j, hder j h1 hj x hx, (hG j hj).2⟩⟩

/-- **`⋂ₖ W^{k,p}(Ω; F) ⊆ C^∞(Ω; F)`**: for `n = dim E ≥ 1` and `p ≥ 2`, a function lying in
`W^{k,p}(Ω; F)` for every `k` agrees a.e. on `Ω` with a function smooth on `Ω`. -/
theorem exists_contDiffOn_infty_ae_eq {p : ℝ≥0∞} {f : E → F} (hf : ∀ k, MemWkp μ Ω p k f)
    (hp : 2 ≤ p) (hn : 0 < finrank ℝ E) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ f =ᵐ[μ.restrict Ω] g := by
  obtain ⟨g, hgc, hfg⟩ := (hf (finrank ℝ E)).exists_continuousOn_ae_eq_of_lt hp hn (by omega)
  refine ⟨g, contDiffOn_infty.2 fun N => ?_, hfg⟩
  obtain ⟨gN, hgN, hfgN, -⟩ := (hf (finrank ℝ E + N + 1)).exists_contDiffOn_ae_eq hp hn
    (N := N) (by omega)
  refine hgN.congr fun x hx => ?_
  exact (Measure.eqOn_open_of_ae_eq (μ := μ) (hfg.symm.trans hfgN) Ω.isOpen hgc
    hgN.continuousOn hx)

end PDEResLib

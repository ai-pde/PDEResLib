import PDE.FunctionSpaces.SobolevSpace.MollificationCore

/-!
# Sobolev mollification

This compatibility entry point exposes the core mollification API together with
`mollify_weakDeriv`, which connects classical derivatives of mollifications to Sobolev weak
derivatives.
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## M4: the mollified weak derivative -/

variable {hU : IsOpen U}

set_option maxHeartbeats 1000000 in
/-- **The mollified weak derivative is the mollifier convolved with the weak derivative**
(Evans §5.3.1, step 2): for `u ∈ W^{k,p}(U)` and every `x` whose closed `φ.rOut`-ball lies in
`U`, `D^s (mollify φ U u) x = mollify φ U (D^s_weak u) x`. -/
theorem mollify_weakDeriv {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : ContDiffBump (0 : Fin d → ℝ)) (u : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (x : Fin d → ℝ) (hx : Metric.closedBall x φ.rOut ⊆ U) :
    iteratedFDeriv ℝ n (mollify φ U u.val.val) x (unitSeq s)
      = mollify φ U (WkpU.weakDeriv u n hn s) x := by
  have hloc : LocallyIntegrable (extZ U u.val.val) volume :=
    extZ_locallyIntegrable hU (WkpU.memLp u)
  have hclass := iteratedFDeriv_convolution_right n hloc
    (φ.contDiff_normed (μ := volume)) (φ.hasCompactSupport_normed (μ := volume)) x
    (unitSeq s)
  -- reduce both sides to integrals over `μU d U`
  have hind : ∀ (g : (Fin d → ℝ) →ₘ[μU d U] ℝ) (K : (Fin d → ℝ) → ℝ),
      (∫ t, ContinuousLinearMap.lsmul ℝ ℝ (extZ U g t) (K (x - t)) ∂volume)
        = ∫ t, (g : (Fin d → ℝ) → ℝ) t • K (x - t) ∂μU d U := by
    intro g K
    have heq : (fun t => ContinuousLinearMap.lsmul ℝ ℝ (extZ U g t) (K (x - t)))
        = U.indicator fun t => (g : (Fin d → ℝ) → ℝ) t • K (x - t) := by
      funext t
      by_cases ht : t ∈ U
      · simp [extZ, Set.indicator_of_mem ht]
      · simp [extZ, Set.indicator_of_notMem ht]
    rw [heq, integral_indicator hU.measurableSet]
    rfl
  simp only [mollify]
  rw [hclass, convolution_def,
    hind u.val.val (fun z => iteratedFDeriv ℝ n (φ.normed volume) z (unitSeq s)),
    convolution_def, hind (WkpU.weakDeriv u n hn s) (φ.normed volume)]
  -- the IBP identity with the reflected bump as test function
  have hspec := WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s)
    (fun y => φ.normed volume (x - y)) (bumpReflect_mem_Cc_inftyU φ x hx)
  -- reflect the iterated derivative of the test function
  have hrefl : (fun t => (u.val : (Fin d → ℝ) → ℝ) t •
        (iteratedFDeriv ℝ n (fun y => φ.normed volume (x - y)) t) (unitSeq s))
      =ᵐ[μU d U] fun t => (-1 : ℝ) ^ (n : ℕ) • ((u.val : (Fin d → ℝ) → ℝ) t •
        iteratedFDeriv ℝ n (φ.normed volume) (x - t) (unitSeq s)) := by
    refine Eventually.of_forall (fun t => ?_)
    dsimp only
    rw [iteratedFDeriv_comp_const_sub (φ.contDiff_normed (μ := volume)) n x t (unitSeq s)]
    simp only [smul_eq_mul]
    ring
  rw [integral_congr_ae hrefl, integral_smul] at hspec
  -- cancel the (−1)ⁿ and finish by commuting the product
  have hmain := smul_right_injective ℝ
    (pow_ne_zero (n : ℕ) (neg_ne_zero.mpr (one_ne_zero (α := ℝ)))) hspec
  rw [hmain]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  simp only [smul_eq_mul, WkpU.weakDeriv]
  ring

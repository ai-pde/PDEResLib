import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq

/-! # Compactness for the removal of viscosity in Lemma 7.1 -/

open MeasureTheory PDEResLib Filter Set Topology WeakConv
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `∀ n, ‖x n‖ ≤ C`, then there exists `(ns : ℕ → ℕ) (x₀ : H)` such that `ns` is strictly
increasing and `WeakTendsto (fun n => x (ns n)) x₀`. -/
theorem exists_weak_subseq_of_bounded_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} {C : ℝ}
    (h : ∀ n, ‖x n‖ ≤ C) :
    ∃ (ns : ℕ → ℕ) (x₀ : H), StrictMono ns ∧ WeakTendsto (fun n => x (ns n)) x₀ := by
  let S := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hS : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace S := hS.isComplete.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace S := by
    apply TopologicalSpace.IsSeparable.separableSpace
    rw [Submodule.topologicalClosure_coe]
    exact (Set.countable_range x).isSeparable.span.closure
  let u (n : ℕ) : S :=
    ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩
  obtain ⟨ns, u₀, hns, hconv⟩ := bounded_seq_weak_subseq (x := u) h
  exact ⟨ns, u₀, hns, (weakTendsto_of_tendsto_inner hconv).map S.subtypeL⟩

/-- Uniform energy and dissipation bounds give a subsequence that
converges weakly in the dissipative space and retains the pointwise-in-time
energy bound in the pivot space. -/
theorem exists_inviscid_jet_limit {T M D : ℝ}
    {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (I : V →L[ℝ] Y) :
    let ν := volume.restrict (Ioo 0 T)
    let I₂ := I.compLpL 2 ν
    ∀ f : ℕ → Lp V 2 ν, (∀ n, ‖f n‖ ≤ D) →
      (∀ n, ∀ᵐ t ∂ν, ‖I₂ (f n) t‖ ≤ M) →
      ∃ (ns : ℕ → ℕ) (u : Lp V 2 ν), StrictMono ns ∧
        WeakTendsto (fun n => f (ns n)) u ∧
        WeakTendsto (fun n => I₂ (f (ns n))) (I₂ u) ∧
        ‖u‖ ≤ D ∧ (∀ᵐ t ∂ν, ‖I₂ u t‖ ≤ M) := by
  intro ν I₂ f hD hM
  obtain ⟨ns, u, hns, hu⟩ := exists_weak_subseq_of_bounded_span hD
  have hu' := hu.map I₂
  have hlim := hu.norm_le_of_frequently (Filter.Frequently.of_forall fun n => hD (ns n))
  exact ⟨ns, u, hns, hu, hu', hlim, ae_norm_le_of_weakTendsto hu' (fun n => hM (ns n))⟩

/-- If `0 < ε` and `WeakTendsto x y`, then eventually along `atTop` in the variable `n`, `max (‖y‖
- ε) 0` is bounded above by the norm of `x n`. -/
private theorem eventually_norm_lower {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {x : ℕ → G} {y : G} (hc : WeakTendsto x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, max (‖y‖ - ε) 0 ≤ ‖x n‖ := by
  by_contra hneg
  have hfreq : ∃ᶠ n in atTop, ‖x n‖ ≤ max (‖y‖ - ε) 0 :=
    (not_eventually.mp hneg).mono fun _ hn => (lt_of_not_ge hn).le
  have hy := hc.norm_le_of_frequently hfreq
  rcases le_or_gt ‖y‖ 0 with hz | hz
  · exact hneg (Eventually.of_forall fun n =>
      max_le ((sub_le_self _ hε.le).trans (hz.trans (norm_nonneg _))) (norm_nonneg _))
  · exact (not_lt_of_ge hy) (max_lt (sub_lt_self _ hε) hz)

/-- A bound on the sum of two weighted squared Hilbert norms survives
weak convergence, with the same constant for the sum. -/
theorem weakTendsto_two_norm_sq_le
    {H E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : ℕ → H} {v : H} (h : WeakTendsto u v)
    (A : H →L[ℝ] E) (B : H →L[ℝ] F) {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : ∀ n, a * ‖A (u n)‖ ^ 2 + b * ‖B (u n)‖ ^ 2 ≤ R) :
    a * ‖A v‖ ^ 2 + b * ‖B v‖ ^ 2 ≤ R := by
  have hA := h.map A
  have hB := h.map B
  by_contra! hlt
  let f (ε : ℝ) := a * max (‖A v‖ - ε) 0 ^ 2 + b * max (‖B v‖ - ε) 0 ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hRf : R < f 0 := by simpa [f, norm_nonneg] using hlt
  have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), R < f ε :=
    hf.continuousWithinAt.eventually (lt_mem_nhds hRf)
  have hPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε, hεR, hε⟩ := (hEv.and hPos).exists
  obtain ⟨n, hnA, hnB⟩ := ((eventually_norm_lower hA hε).and (eventually_norm_lower hB hε)).exists
  have hn : f ε ≤ a * ‖A (u n)‖ ^ 2 + b * ‖B (u n)‖ ^ 2 := by
    unfold f
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hnA 2) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hnB 2) hb)
  exact (not_lt_of_ge (hn.trans (hR n))) hεR

/-- If `WeakTendsto u v`, then the map `fun n => L (u n)` converges to `L v` at infinity. -/
private theorem tendsto_complex_CLM_of_weakTendsto {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {u : ℕ → H} {v : H} (h : WeakTendsto u v) (L : H →L[ℝ] ℂ) :
    Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
  have hr := (Complex.continuous_ofReal.tendsto ((L v).re)).comp (h (Complex.reCLM.comp L))
  have hi := (Complex.continuous_ofReal.tendsto ((L v).im)).comp (h (Complex.imCLM.comp L))
  have ht := hr.add (hi.mul tendsto_const_nhds (b := Complex.I))
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.re_add_im] using ht

/-- Test-by-test passage to zero viscosity. The viscous term tends to zero
by its continuous functional bound on the energy space. -/
theorem inviscid_test_eq_of_weakTendsto {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {u : ℕ → H} {v : H} (h : WeakTendsto u v)
    (L D : H →L[ℝ] ℂ) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    {b : ℂ} (he : ∀ᶠ n in atTop, L (u n) + (κ n : ℂ) * D (u n) = b) :
    L v = b := by
  have hD := tendsto_complex_CLM_of_weakTendsto h D
  have hκ' : Tendsto (fun n => (κ n : ℂ)) atTop (𝓝 0) := by
    have hk := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hκ
    rw [Complex.ofReal_zero] at hk
    exact hk.congr fun n => by rfl
  have hzero := hκ'.mul hD
  have hlim := (tendsto_complex_CLM_of_weakTendsto h L).add hzero
  simp only [zero_mul, add_zero] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm))

end KineticTheory.Boltzmann.AMSY

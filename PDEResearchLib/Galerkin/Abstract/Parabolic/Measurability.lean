import PDEResearchLib.Galerkin.Abstract.ODE
import PDEResearchLib.Galerkin.Abstract.Compactness
import PDEResearchLib.Toolkit.ODE.AbsolutelyContinuous
import PDEResearchLib.Galerkin.Abstract.Tools
import PDEResearchLib.Galerkin.Abstract.Parabolic.Form

/-!
# Auxiliary lemmas for `Galerkin/Abstract/Parabolic.lean`

* `Basis.stronglyMeasurable_of_inner`: a weakly measurable `V`-valued function is strongly
  measurable (Pettis, via the finite-dimensional projections onto `span (wₖ)ₖ<n`);
* `ParabolicForm.stronglyMeasurable_flip`: `t ↦ a(t; ·, v)` is strongly measurable in `V'`;
* `exists_clm_of_integral`: `v ↦ ∫ F(t) v` is a continuous linear functional when `‖F(t)‖` has an
  integrable majorant (the density step, cf. pde_ai's `weaksol_of_basis`);
* `UniquenessAux.aestronglyMeasurable_of_inner`: a Pettis-type lemma for Hilbert spaces exhausted
  by finite-dimensional subspaces;
* `UniquenessAux.aestronglyMeasurable_apply_apply`: Carathéodory measurability of
  `t ↦ a(t)(u t)(v t)`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Basis

variable {G : GelfandTriple V H} (B : Basis G)

include B in
/-- **Pettis for `V`**: a weakly measurable function into `V` is strongly measurable.  It is the
pointwise limit of its projections onto `Kₙ = span (wₖ)ₖ<n`, which are finite sums
`Σᵢ ⟪bᵢ, h t⟫ bᵢ` (`bᵢ` an orthonormal basis of `Kₙ`). -/
theorem stronglyMeasurable_of_inner {α : Type*} [MeasurableSpace α] {h : α → V}
    (hh : ∀ x, Measurable fun t => ⟪h t, x⟫) : StronglyMeasurable h := by
  classical
  let K : ℕ → Submodule ℝ V := fun n => Submodule.span ℝ (Set.range fun i : Fin n => B.w i)
  haveI : ∀ n, FiniteDimensional ℝ (K n) := fun n =>
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hmono : Monotone K := by
    intro n n' hnn'
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hnn' i, rfl⟩
  have hdense : ⊤ ≤ (⨆ n, K n).topologicalClosure := by
    rw [← B.dense]
    apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1)
      (Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
  have hlim : ∀ t, Tendsto (fun n => (K n).starProjection (h t)) atTop (𝓝 (h t)) :=
    fun t => Submodule.starProjection_tendsto_self K hmono (h t) hdense
  refine stronglyMeasurable_of_tendsto atTop (f := fun n t => (K n).starProjection (h t))
    (fun n => ?_) (tendsto_pi_nhds.2 hlim)
  let b := stdOrthonormalBasis ℝ (K n)
  have hfun : (fun t => (K n).starProjection (h t))
      = fun t => ∑ i, ⟪h t, (b i : V)⟫ • (b i : V) := by
    funext t
    rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
    simp [real_inner_comm]
  rw [hfun]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (hh (b i)).stronglyMeasurable.smul_const _

end Basis

/-- `t ↦ a(t; ·, v)` is strongly measurable as a map into `V'` (Riesz + Pettis). -/
theorem ParabolicForm.stronglyMeasurable_flip {G : GelfandTriple V H} (B : Basis G)
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M θ γ : ℝ} (ha : ParabolicForm G a M θ γ) (v : V) :
    StronglyMeasurable fun t => (a t).flip v := by
  let h : ℝ → V := fun t => (InnerProductSpace.toDual ℝ V).symm ((a t).flip v)
  have hh : StronglyMeasurable h := B.stronglyMeasurable_of_inner fun x => by
    have : (fun t => ⟪h t, x⟫) = fun t => a t x v := by
      funext t; simp [h, InnerProductSpace.toDual_symm_apply]
    rw [this]; exact ha.meas x v
  have : (fun t => (a t).flip v) = fun t => InnerProductSpace.toDual ℝ V (h t) := by
    funext t; simp [h]
  rw [this]
  exact (InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable hh

end AbstractGalerkin

namespace AbstractGalerkin.UniquenessAux

/-- **Pettis-type lemma.** In a Hilbert space exhausted by an increasing sequence of
finite-dimensional subspaces, a weakly a.e.-strongly measurable function is a.e.-strongly
measurable (orthogonal projections onto the `K n` converge pointwise to the identity). -/
lemma aestronglyMeasurable_of_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {α : Type*} [MeasurableSpace α] {μ : Measure α} (K : ℕ → Submodule ℝ X)
    [∀ n, FiniteDimensional ℝ (K n)] (hmono : Monotone K)
    (hdense : ⊤ ≤ (⨆ n, K n).topologicalClosure) {g : α → X}
    (hg : ∀ v, AEStronglyMeasurable (fun t => ⟪g t, v⟫) μ) : AEStronglyMeasurable g μ := by
  have hP : ∀ n, AEStronglyMeasurable (fun t => (K n).starProjection (g t)) μ := by
    intro n
    set b := stdOrthonormalBasis ℝ (K n)
    have heq : ∀ t, (K n).starProjection (g t) = ∑ i, ⟪g t, (b i : X)⟫ • (b i : X) := by
      intro t
      have h1 := b.sum_repr' ((K n).orthogonalProjectionOnto (g t))
      rw [Submodule.starProjection_apply]
      conv_lhs => rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Submodule.coe_inner]
      have h2 := Submodule.starProjection_inner_eq_zero (g t) (b i : X) (b i).2
      rw [inner_sub_left, Submodule.starProjection_apply, sub_eq_zero] at h2
      rw [real_inner_comm, ← h2]
    simp_rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hg _).smul_const _
  exact aestronglyMeasurable_of_tendsto_ae atTop hP
    (Eventually.of_forall fun t => Submodule.starProjection_tendsto_self K hmono (g t) hdense)

/-- **Carathéodory measurability**: if `t ↦ a(t)(x)(y)` is measurable for all fixed `x, y`, then
`t ↦ a(t)(u t)(v t)` is a.e.-strongly measurable for a.e.-strongly measurable `u, v`. -/
lemma aestronglyMeasurable_apply_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ x y, Measurable fun t => a t x y)
    {u v : ℝ → V} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t => a t (u t) (v t)) μ := by
  classical
  have hsimple : ∀ (s r : SimpleFunc ℝ V), Measurable fun t => a t (s t) (r t) := by
    intro s r
    set p := s.pair r with hp
    have heq : (fun t => a t (s t) (r t))
        = fun t => ∑ z ∈ p.range, ({x | p x = z}).indicator (fun t => a t z.1 z.2) t := by
      funext t
      rw [Finset.sum_eq_single (p t)]
      · simp [Set.indicator, hp]
      · intro z _ hz
        have : t ∉ {x | p x = z} := fun h => hz (Eq.symm h)
        simp [Set.indicator_of_notMem this]
      · intro h; exact absurd (p.mem_range_self t) h
    rw [heq]
    exact Finset.measurable_fun_sum _ fun z _ => (ha z.1 z.2).indicator (p.measurableSet_fiber z)
  have hu' := hu.stronglyMeasurable_mk
  have hv' := hv.stronglyMeasurable_mk
  have hm : Measurable fun t => a t (hu.mk u t) (hv.mk v t) := by
    refine measurable_of_tendsto_metrizable (fun n => hsimple (hu'.approx n) (hv'.approx n)) ?_
    refine tendsto_pi_nhds.2 fun t => ?_
    exact ((a t).continuous₂.tendsto (hu.mk u t, hv.mk v t)).comp
      ((hu'.tendsto_approx t).prodMk_nhds (hv'.tendsto_approx t))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hu.ae_eq_mk, hv.ae_eq_mk] with t h1 h2
  rw [h1, h2]

end AbstractGalerkin.UniquenessAux

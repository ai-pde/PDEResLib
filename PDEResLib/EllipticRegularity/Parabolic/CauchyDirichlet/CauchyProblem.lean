import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.FiniteInterval
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.InitialCompatibility

/-!
# The Cauchy–Dirichlet problem

Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`, and let the coefficients of the
equation `∂ₜu = tr(A D²u) + b·∇u + c u + f` and the data `f` be bounded in `C^{α,α/2}((0, T) × Ω)`,
where `A` is symmetric and elliptic. For initial and lateral boundary values `g` in
`C^{2+α,1+α/2}((0, T) × Ω)` which satisfy the equation at `{0} × ∂Ω`, there is exactly one classical
solution. It belongs to `C^{2+α,1+α/2}((0, T) × Ω)`.

## Main results

* `IsClassicalSolution.eqOn_Ioo`: uniqueness.
* `exists_isClassicalSolution_cauchyDirichlet`: existence.
* `existsUnique_cauchyDirichlet`: existence and uniqueness.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Theorem IV.5.2.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {α lam M N K T : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **Values at the parabolic boundary.** A Hölder function on `(0, T) × Ω` whose time slices vanish
at the lateral boundary and which vanishes at the initial time tends to zero at all points of the
parabolic boundary. -/
theorem tendsto_parabolicBoundary {E : Type*} [NormedAddCommGroup E] {Ω : Set E}
    (hT : 0 < T) (hα : 0 < α) (hΩ : IsOpen Ω) {h : ℝ × E → ℝ}
    (hh : ParabolicHolderBound α K h (Ioo 0 T ×ˢ Ω))
    (h1 : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ h (t, x)) (𝓝[Ω] x) (𝓝 0))
    (h2 : ∀ x ∈ Ω, Tendsto h (𝓝[Ioo 0 T ×ˢ Ω] (0, x)) (𝓝 0)) {z : ℝ × E}
    (hz : z ∈ Ico 0 T ×ˢ closure Ω) (hzQ : z ∉ Ioo 0 T ×ˢ Ω) :
    Tendsto h (𝓝[Ioo 0 T ×ˢ Ω] z) (𝓝 0) := by
  have hcl : ∀ y ∈ Ico 0 T ×ˢ closure Ω, y ∈ closure (Ioo 0 T ×ˢ Ω) := fun y hy ↦ by
    rw [closure_prod_eq, closure_Ioo hT.ne]
    exact ⟨Ico_subset_Icc_self hy.1, hy.2⟩
  obtain ⟨g, -, hg, hlim⟩ := HolderBound.exists_extension_closure (X := ParabolicSpace E) hh hα
  have hlim' : ∀ y ∈ Ico 0 T ×ˢ closure Ω, Tendsto h (𝓝[Ioo 0 T ×ˢ Ω] y) (𝓝 (g y)) :=
    fun y hy ↦ hlim y (hcl y hy)
  have hne : ∀ y ∈ Ico 0 T ×ˢ closure Ω, (𝓝[Ioo 0 T ×ˢ Ω] y).NeBot := fun y hy ↦
    mem_closure_iff_nhdsWithin_neBot.1 (hcl y hy)
  have hfr : ∀ x ∈ closure Ω, x ∉ Ω → x ∈ frontier Ω := fun x hx hxΩ ↦ by
    rw [hΩ.frontier_eq]
    exact ⟨hx, hxΩ⟩
  rcases hz.1.1.eq_or_lt with h0 | h0
  · by_cases hzΩ : z.2 ∈ Ω
    · rw [show z = (0, z.2) from Prod.ext h0.symm rfl]
      exact h2 z.2 hzΩ
    -- the points of the edge
    have h3 : ∀ y ∈ Ω, g (0, y) = 0 := fun y hy ↦ by
      have hy' : ((0 : ℝ), y) ∈ Ico 0 T ×ˢ closure Ω := ⟨left_mem_Ico.2 hT, subset_closure hy⟩
      have := hne _ hy'
      exact tendsto_nhds_unique (hlim' _ hy') (h2 y hy)
    have h4 : g z = 0 := by
      have hne' : (𝓝[Ω] z.2).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.2
      have h5 : Tendsto (fun y ↦ K * dist z.2 y ^ α) (𝓝[Ω] z.2) (𝓝 0) := by
        have h6 : Continuous fun y ↦ K * dist z.2 y ^ α :=
          continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
            fun _ ↦ Or.inr hα.le)
        have h7 := h6.tendsto z.2
        rw [dist_self, Real.zero_rpow hα.ne', mul_zero] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      refine norm_le_zero_iff.1 (ge_of_tendsto h5 (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_))
      have h6 := hg.norm_sub_le z (hcl z hz) (0, y)
        (hcl (0, y) ⟨left_mem_Ico.2 hT, subset_closure hy⟩)
      rw [h3 y hy, sub_zero] at h6
      have h7 : parabolicDist z (0, y) = dist z.2 y := by
        rw [parabolicDist, ← h0, sub_self, abs_zero, Real.sqrt_zero, max_eq_right dist_nonneg]
      exact h6.trans_eq (congrArg (fun q ↦ K * q ^ α) h7)
    have h5 := hlim' z hz
    rwa [h4] at h5
  · have hzΩ : z.2 ∉ Ω := fun h ↦ hzQ ⟨⟨h0, hz.1.2⟩, h⟩
    exact tendsto_lateral_of_slice hα hh ⟨h0, hz.1.2⟩
      (h1 z.1 ⟨h0, hz.1.2⟩ z.2 (hfr z.2 hz.2 hzΩ))

/-- **Uniqueness for the Cauchy–Dirichlet problem.** Two classical solutions with the same values at
the parabolic boundary are equal if the coefficient `c` is bounded from above. -/
theorem IsClassicalSolution.eqOn_Ioo {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hlam : 0 < lam) {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
    {c f u v : ℝ × (𝔼 d) → ℝ}
    (hlow : ∀ z ∈ Ioo 0 T ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hbM : ∀ z ∈ Ioo 0 T ×ˢ Ω, ‖b z‖ ≤ M) (hc : ∀ z ∈ Ioo 0 T ×ˢ Ω, c z ≤ M)
    (hu : IsClassicalSolution (Ioo 0 T ×ˢ Ω) A b c f u)
    (hv : IsClassicalSolution (Ioo 0 T ×ˢ Ω) A b c f v)
    (hbd : ∀ z ∈ Ico 0 T ×ˢ closure Ω, z ∉ Ioo 0 T ×ˢ Ω →
      Tendsto (fun z ↦ u z - v z) (𝓝[Ioo 0 T ×ˢ Ω] z) (𝓝 0)) : EqOn u v (Ioo 0 T ×ˢ Ω) := by
  have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
  have hopen : IsOpen (Ioo 0 T ×ˢ Ω) := isOpen_Ioo.prod hΩ
  obtain ⟨C, -, hmax⟩ := exists_le_of_timeDeriv_le_operator_Ioo hΩ hb hlam M
  -- the one-sided inequality
  have key : ∀ {w w' : ℝ × (𝔼 d) → ℝ}, IsClassicalSolution (Ioo 0 T ×ˢ Ω) A b c f w →
      IsClassicalSolution (Ioo 0 T ×ˢ Ω) A b c f w' →
      (∀ z ∈ Ico 0 T ×ˢ closure Ω, z ∉ Ioo 0 T ×ˢ Ω →
        Tendsto (fun z ↦ w z - w' z) (𝓝[Ioo 0 T ×ˢ Ω] z) (𝓝 0)) →
      ∀ z ∈ Ioo 0 T ×ˢ Ω, w z ≤ w' z := fun {w w'} hw hw' hww z hz ↦ by
    have h1 := (hw.add_smul hopen hw' (-1)).exp_smul (-M)
    have h2 := hmax 0 T A b (fun z ↦ c z + -M) _ 0 le_rfl hlow hbM
      (fun z hz ↦ by linarith [hc z hz]) h1.isC21On (fun y hy ↦ by
        rw [h1.equation y hy]
        refine le_of_eq ?_
        congr 1
        simp) (fun y hy hyQ ε hε ↦ by
        have h3 : Tendsto (fun z : ℝ × (𝔼 d) ↦ Real.exp (-M * z.1)) (𝓝[Ioo 0 T ×ˢ Ω] y)
            (𝓝 (Real.exp (-M * y.1))) := by
          have h4 : Continuous fun z : ℝ × (𝔼 d) ↦ Real.exp (-M * z.1) := by fun_prop
          exact (h4.tendsto y).mono_left nhdsWithin_le_nhds
        have h4 := h3.smul (hww y hy hyQ)
        rw [smul_zero] at h4
        refine (h4.eventually_lt_const hε).mono fun z hz ↦ ?_
        rwa [neg_one_smul, ← sub_eq_add_neg]) z hz
    rw [mul_zero, neg_one_smul, ← sub_eq_add_neg, smul_eq_mul] at h2
    have h3 : w z - w' z ≤ 0 := by
      by_contra h
      exact absurd h2 (not_le.2 (mul_pos (Real.exp_pos _) (not_le.1 h)))
    linarith
  refine fun z hz ↦ le_antisymm (key hu hv hbd z hz) (key hv hu (fun y hy hyQ ↦ ?_) z hz)
  simpa using (hbd y hy hyQ).neg

variable {Ω : Opens (𝔼 d)} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
  {c f g : ℝ × (𝔼 d) → ℝ}

/-- The parabolic operator at the initial time for functions with a given initial velocity. -/
theorem HasInitialVelocity.tendsto_parabolicOperator {φ : (𝔼 d) → ℝ} {w : ℝ × (𝔼 d) → ℝ}
    (hw : HasInitialVelocity α (Ω : Set (𝔼 d)) φ w)
    (hA : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ‖A z‖ ≤ M)
    (hb : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ‖b z‖ ≤ M)
    (hc : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ‖c z‖ ≤ M) {x : 𝔼 d} (hx : x ∈ Ω) :
    Tendsto (parabolicOperator A b c w) (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] (0, x)) (𝓝 (φ x)) := by
  have hle : 𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] ((0 : ℝ), x) ≤ 𝓝[Ioi 0 ×ˢ (Ω : Set (𝔼 d))] (0, x) :=
    nhdsWithin_mono _ (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  have hmem : ∀ᶠ z in 𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] ((0 : ℝ), x),
      z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) := eventually_mem_nhdsWithin
  have h0 := ((hw.tendsto_zero x hx).mono_left hle).norm
  have h1 := ((hw.tendsto_spaceFDeriv x hx).mono_left hle).norm
  have h2 := ((hw.tendsto_spaceFDeriv_two x hx).mono_left hle).norm
  have h3 := (hw.tendsto_timeDeriv x hx).mono_left hle
  have h4 : Tendsto (fun z ↦ hessianTrace (A z) (spaceFDeriv (spaceFDeriv w) z) +
      spaceFDeriv w z (b z) + c z * w z) (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] (0, x)) (𝓝 0) := by
    have h5 := ((h2.const_mul (d * M)).add (h1.const_mul M)).add (h0.const_mul M)
    have h6 : ‖(0 : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
    rw [h6, norm_zero, norm_zero, mul_zero, mul_zero, add_zero, add_zero] at h5
    refine squeeze_zero_norm' (hmem.mono fun z hz ↦ ?_) h5
    have h7 := abs_hessianTrace_le (A z) (spaceFDeriv (spaceFDeriv w) z)
    rw [finrank_euclideanSpace_fin] at h7
    refine (norm_add₃_le).trans (add_le_add (add_le_add (h7.trans ?_) ?_) ?_)
    · rw [← mul_assoc]
      gcongr
      exact hA z hz
    · refine ((spaceFDeriv w z).le_opNorm (b z)).trans ?_
      rw [mul_comm]
      gcongr
      exact hb z hz
    · rw [norm_mul]
      gcongr
      exact hc z hz
  have h5 := h3.sub h4
  rw [sub_zero] at h5
  exact h5

/-- **Existence for the Cauchy–Dirichlet problem.** -/
theorem exists_isClassicalSolution_cauchyDirichlet (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hT : 0 < T) (hlam : 0 < lam)
    (hlow : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hsym : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η))
    (hA : ParabolicHolderBound α M A (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M b (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M c (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hf : ParabolicHolderBound α N f (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hg : IsC21On g (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hgK : ParabolicHolderTwoBound α K g (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hcomp : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun z ↦ f z - parabolicOperator A b c g z)
      (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] (0, x)) (𝓝 0)) :
    ∃ u, IsClassicalSolution (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))) A b c f u ∧
      (∃ L, ParabolicHolderTwoBound α L u (Ioo 0 T ×ˢ (Ω : Set (𝔼 d)))) ∧
      ∀ z ∈ Ico 0 T ×ˢ closure (Ω : Set (𝔼 d)), z ∉ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) →
        Tendsto (fun z ↦ u z - g z) (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] z) (𝓝 0) := by
  have hopen : IsOpen (Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) : Set (ℝ × 𝔼 d)) := isOpen_Ioo.prod Ω.isOpen
  -- the initial velocity of the difference
  set F : ℝ × (𝔼 d) → ℝ := fun z ↦ f z - parabolicOperator A b c g z with hF
  have hFb : ParabolicHolderBound α _ F (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))) :=
    HolderBound.sub (X := ParabolicSpace (𝔼 d)) hf
      (parabolicHolderBound_parabolicOperator hA hb hc hgK)
  obtain ⟨F₁, -, hF1, -, hF2⟩ := hFb.exists_extension_time hT hα
  have hφ : HolderBound α _ (fun x ↦ F₁ (0, x)) (Ω : Set (𝔼 d)) :=
    (hF1.slice 0).mono (fun x hx ↦ ⟨mem_univ _, hx⟩) le_rfl
  have hφ0 : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun x ↦ F₁ (0, x)) (𝓝[Ω] x) (𝓝 0) := by
    intro x hx
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1
      (Metric.tendsto_nhds.1 (hcomp x hx) (ε / 2) (half_pos hε))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
      with y hy hyx
    have hne : (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] ((0 : ℝ), y)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo hT.ne]
      exact ⟨left_mem_Icc.2 hT.le, subset_closure hy⟩
    have h2 : ∀ᶠ z in 𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] ((0 : ℝ), y), dist (F z) 0 ≤ ε / 2 := by
      have h3 : ball ((0 : ℝ), x) δ ∈ 𝓝 ((0 : ℝ), y) := isOpen_ball.mem_nhds (by
        rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hyx)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with z hz hzb
      exact (h1 ⟨hzb, hz⟩ : dist (F z) 0 < ε / 2).le
    exact (le_of_tendsto ((hF2 0 le_rfl y hy).dist tendsto_const_nhds) h2).trans_lt
      (half_lt_self hε)
  obtain ⟨w, hw⟩ := exists_hasInitialVelocity Ω.isOpen hΩb hα hα1.le hbd hφ hφ0
  have hsub : Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) ⊆ Ioi 0 ×ˢ (Ω : Set (𝔼 d)) :=
    prod_mono Ioo_subset_Ioi_self Subset.rfl
  obtain ⟨L, hL⟩ := hw.exists_bound
  have hwC := hw.isC21On.mono hsub
  have hwB := hL.mono hsub le_rfl
  -- the data which vanish at the initial time
  have hF3 := HolderBound.sub (X := ParabolicSpace (𝔼 d)) hFb
    (parabolicHolderBound_parabolicOperator hA hb hc hwB)
  obtain ⟨v, hv, hvc⟩ := exists_isClassicalSolution_of_tendsto_zero hΩb hα hα1 hbd hT hlam hlow hsym
    hA hb hc hF3 fun x hx ↦ by
      have h1 := (hF2 0 le_rfl x hx).sub (hw.tendsto_parabolicOperator
        (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hA)
        (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hb)
        (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hc) hx)
      rwa [sub_self] at h1
  have hsub' : Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) ⊆ Iio T ×ˢ (Ω : Set (𝔼 d)) :=
    prod_mono Ioo_subset_Iio_self Subset.rfl
  obtain ⟨L', hL'⟩ := hvc.exists_bound
  have hvB := hL'.mono hsub' le_rfl
  -- the solution
  have hs := (hgK.add_smul hopen hg hwC hwB 1).add_smul hopen (hg.add_smul hopen hwC 1).1
    hv.isC21On hvB 1
  have hsC := ((hg.add_smul hopen hwC 1).1.add_smul hopen hv.isC21On 1).1
  refine ⟨_, isClassicalSolution_iff.2 ⟨hsC, fun z hz ↦ ?_⟩, ⟨_, hs⟩, fun z hz hzQ ↦ ?_⟩
  · rw [parabolicOperator_add_smul hopen (hg.add_smul hopen hwC 1).1 hv.isC21On 1 hz,
      parabolicOperator_add_smul hopen hg hwC 1 hz, (isClassicalSolution_iff.1 hv).2 z hz]
    simp only [hF, one_smul]
    ring
  · have h1 := (hwB.add_smul hopen hwC hv.isC21On hvB 1).zero
    have h2 := tendsto_parabolicBoundary hT hα Ω.isOpen h1 (fun t ht x hx ↦ by
      simpa using (hw.tendsto_lateral t ht.1 x hx).add (hvc.tendsto_zero t ht.2 x hx))
      (fun x hx ↦ by
        have h3 : Tendsto v (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] (0, x)) (𝓝 0) := by
          have h4 : ((0 : ℝ), x) ∈ Iio T ×ˢ (Ω : Set (𝔼 d)) := ⟨hT, hx⟩
          have h5 := hvc.isC21On.continuousOn.continuousAt
            ((isOpen_Iio.prod Ω.isOpen).mem_nhds h4)
          rw [ContinuousAt, hvc.eq_zero _ h4 le_rfl] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        simpa using ((hw.tendsto_zero x hx).mono_left (nhdsWithin_mono _ hsub)).add h3) hz hzQ
    refine h2.congr fun y ↦ ?_
    simp only [one_smul]
    ring

/-- **Existence and uniqueness for the Cauchy–Dirichlet problem.** Let `Ω` be a bounded open set
with a boundary of class `C^{2,α}`, `α ∈ (0, 1)`, let the coefficients and `f` be bounded in
`C^{α,α/2}((0, T) × Ω)`, where `A` is symmetric and elliptic, and let `g` be bounded in
`C^{2+α,1+α/2}((0, T) × Ω)` and satisfy the equation at the points of `{0} × ∂Ω`. There is a
solution of `∂ₜu = tr(A D²u) + b·∇u + c u + f` in `(0, T) × Ω`, bounded in `C^{2+α,1+α/2}((0, T) ×
Ω)`, for which `u − g` tends to zero at the parabolic boundary. It is unique among all classical
solutions. -/
theorem existsUnique_cauchyDirichlet (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hT : 0 < T) (hlam : 0 < lam)
    (hlow : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hsym : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η))
    (hA : ParabolicHolderBound α M A (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M b (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M c (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hf : ParabolicHolderBound α N f (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hg : IsC21On g (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hgK : ParabolicHolderTwoBound α K g (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hcomp : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun z ↦ f z - parabolicOperator A b c g z)
      (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] (0, x)) (𝓝 0)) :
    ∃ u, (IsClassicalSolution (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))) A b c f u ∧
      (∃ L, ParabolicHolderTwoBound α L u (Ioo 0 T ×ˢ (Ω : Set (𝔼 d)))) ∧
      ∀ z ∈ Ico 0 T ×ˢ closure (Ω : Set (𝔼 d)), z ∉ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) →
        Tendsto (fun z ↦ u z - g z) (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] z) (𝓝 0)) ∧
      ∀ v, IsClassicalSolution (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))) A b c f v →
        (∀ z ∈ Ico 0 T ×ˢ closure (Ω : Set (𝔼 d)), z ∉ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) →
          Tendsto (fun z ↦ v z - g z) (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] z) (𝓝 0)) →
        EqOn v u (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))) := by
  obtain ⟨u, hu, hL, hu0⟩ := exists_isClassicalSolution_cauchyDirichlet hΩb hα hα1 hbd hT hlam hlow
    hsym hA hb hc hf hg hgK hcomp
  refine ⟨u, ⟨hu, hL, hu0⟩, fun v hv hv0 ↦ hv.eqOn_Ioo Ω.isOpen hΩb hlam hlow
    (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hb) (fun z hz ↦ (le_abs_self _).trans
      (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hc z hz)) hu fun z hz hzQ ↦ ?_⟩
  simpa using (hv0 z hz hzQ).sub (hu0 z hz hzQ)

end EllipticRegularity.Parabolic

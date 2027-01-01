import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.HeatExistence

/-!
# Existence for the Cauchy–Dirichlet problem with variable coefficients
 Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`, and let the coefficients be
bounded in `C^{α,α/2}(ℝ × Ω)`, where `A` is symmetric and elliptic and `c ≤ 0`. For data in
`C^{α,α/2}(ℝ × Ω)` which vanish up to the time zero, the equation `∂ₜu = tr(A D²u) + b·∇u + c u + f`
has a solution in `C^{2+α,1+α/2}(ℝ × Ω)` with zero boundary values which vanishes up to the time
zero. The proof connects the operator with the heat operator by the method of continuity.

## Main definitions

* `parabolicOperator A b c u`: the operator `∂ₜu − tr(A D²u) − b·∇u − c u`.
* `causalSpace α Ω`: the functions in `C^{2+α,1+α/2}(ℝ × Ω)` with zero boundary values which vanish
  up to the time zero.
* `causalData α Ω`: the functions in `C^{α,α/2}(ℝ × Ω)` which vanish up to the time zero.

## Main results

* `exists_cauchyDirichlet_estimate_interpolate`: the estimate along the method of continuity.
* `exists_isClassicalSolution_of_nonpos`: existence for `c ≤ 0`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter V.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### The operator -/

section Operator

variable {d : ℕ+} {α M K : ℝ} {U : Set (ℝ × 𝔼 d)} {A A' : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
  {b b' : ℝ × (𝔼 d) → 𝔼 d} {c c' f u v : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d}

/-- The **parabolic operator** `∂ₜu − tr(A D²u) − b·∇u − c u`. -/
def parabolicOperator (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
    (c u : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) : ℝ :=
  timeDeriv u z -
    (hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) + spaceFDeriv u z (b z) + c z * u z)

/-- Classical solutions in terms of the operator. -/
theorem isClassicalSolution_iff : IsClassicalSolution U A b c f u ↔
    IsC21On u U ∧ ∀ z ∈ U, parabolicOperator A b c u z = f z := by
  refine ⟨fun h ↦ ⟨h.isC21On, fun z hz ↦ ?_⟩, fun h ↦ ⟨h.1, fun z hz ↦ ?_⟩⟩
  · rw [parabolicOperator, h.equation z hz, add_sub_cancel_left]
  · rw [← h.2 z hz, parabolicOperator, add_sub_cancel]

/-- The operator is linear on the class `C^{2,1}`. -/
theorem parabolicOperator_add_smul (hU : IsOpen U) (hu : IsC21On u U) (hv : IsC21On v U) (k : ℝ)
    (hz : z ∈ U) : parabolicOperator A b c (fun z ↦ u z + k • v z) z =
      parabolicOperator A b c u z + k • parabolicOperator A b c v z := by
  obtain ⟨-, h1, h2, h3⟩ := hu.add_smul hU hv k
  rw [parabolicOperator, h1 hz, h2 hz, h3 hz]
  beta_reduce
  rw [hessianTrace_add, hessianTrace_smul, add_apply, smul_apply, parabolicOperator,
    parabolicOperator]
  simp only [smul_eq_mul]
  ring

/-- The operator is homogeneous. -/
theorem parabolicOperator_smul (hU : IsOpen U) (hu : IsC21On u U) (k : ℝ) (hz : z ∈ U) :
    parabolicOperator A b c (fun z ↦ k • u z) z = k • parabolicOperator A b c u z := by
  have h1 : (fun z ↦ k • u z) = fun z ↦ u z + (k - 1) • u z := funext fun z ↦ by module
  rw [h1, parabolicOperator_add_smul hU hu hu (k - 1) hz]
  module

/-- The operator with interpolated coefficients. -/
theorem parabolicOperator_interpolate (t : ℝ) (u : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) :
    parabolicOperator (fun z ↦ (1 - t) • A z + t • A' z) (fun z ↦ (1 - t) • b z + t • b' z)
      (fun z ↦ (1 - t) • c z + t • c' z) u z = parabolicOperator A b c u z +
        t * (parabolicOperator A' b' c' u z - parabolicOperator A b c u z) := by
  simp only [parabolicOperator, hessianTrace, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The operator maps `C^{2+α,1+α/2}` to `C^{α,α/2}`.** -/
theorem parabolicHolderBound_parabolicOperator (hA : ParabolicHolderBound α M A U)
    (hb : ParabolicHolderBound α M b U) (hc : ParabolicHolderBound α M c U)
    (hu : ParabolicHolderTwoBound α K u U) :
    ParabolicHolderBound α (K + (2 * d + 4) * M * K) (parabolicOperator A b c u) U := by
  have hM : 0 ≤ M := hA.nonneg
  have hK : 0 ≤ K := hu.zero.nonneg
  have h0 := HolderBound.hessianTrace (X := ParabolicSpace (𝔼 d)) hA hu.two
  have h1 := hu.one.clm_apply hb
  have h2 := HolderBound.bilin (X := ParabolicSpace (𝔼 d)) (ContinuousLinearMap.mul ℝ ℝ) hc hu.zero
  have h3 := hu.time.sub ((h0.add h1).add h2)
  refine h3.mono Subset.rfl ?_
  have h4 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h5 : 0 ≤ M * K := mul_nonneg hM hK
  nlinarith

end Operator

/-! ### The spaces -/

section Spaces

variable {d : ℕ+} {α M : ℝ} {J : Set ℝ} {Ω : Set (𝔼 d)} {u v : ℝ × (𝔼 d) → ℝ}

/-- The function `u` belongs to `C^{2+α,1+α/2}(J × Ω)`, has zero lateral boundary values, and
**vanishes up to the time zero**. -/
structure IsCausal (α : ℝ) (J : Set ℝ) (Ω : Set (𝔼 d)) (u : ℝ × (𝔼 d) → ℝ) : Prop where
  /-- The function is of class `C^{2,1}`. -/
  isC21On : IsC21On u (J ×ˢ Ω)
  /-- The derivatives are bounded and Hölder continuous. -/
  exists_bound : ∃ K, ParabolicHolderTwoBound α K u (J ×ˢ Ω)
  /-- The lateral boundary values. -/
  tendsto_zero : ∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)
  /-- The function vanishes up to the time zero. -/
  eq_zero : ∀ z ∈ J ×ˢ Ω, z.1 ≤ 0 → u z = 0

/-- Linear combinations. -/
theorem IsCausal.add_smul (hu : IsCausal α J Ω u) (hv : IsCausal α J Ω v) (hJ : IsOpen J)
    (hΩ : IsOpen Ω) (k : ℝ) : IsCausal α J Ω fun z ↦ u z + k • v z := by
  obtain ⟨K, hK⟩ := hu.exists_bound
  obtain ⟨L, hL⟩ := hv.exists_bound
  refine ⟨(hu.isC21On.add_smul (hJ.prod hΩ) hv.isC21On k).1,
    ⟨_, hK.add_smul (hJ.prod hΩ) hu.isC21On hv.isC21On hL k⟩, fun t ht x hx ↦ ?_,
    fun z hz hz0 ↦ by simp [hu.eq_zero z hz hz0, hv.eq_zero z hz hz0]⟩
  simpa using (hu.tendsto_zero t ht x hx).add ((hv.tendsto_zero t ht x hx).const_smul k)

/-- The zero function. -/
theorem isCausal_zero (hJ : IsOpen J) (hΩ : IsOpen Ω) :
    IsCausal α J Ω (0 : ℝ × (𝔼 d) → ℝ) :=
  ⟨contDiffOn_const.isC21On (hJ.prod hΩ), ⟨0, parabolicHolderTwoBound_zero _⟩,
    fun _ _ _ _ ↦ tendsto_const_nhds, fun _ _ _ ↦ rfl⟩

/-- The **space of solutions** `C^{2+α,1+α/2}(ℝ × Ω)` with zero boundary values which vanish up to
the time zero. -/
def causalSpace (α : ℝ) (Ω : Opens (𝔼 d)) : Submodule ℝ (ℝ × (𝔼 d) → ℝ) where
  carrier := {u | IsCausal α univ Ω u}
  add_mem' {u v} hu hv := by
    have h1 := IsCausal.add_smul hu hv isOpen_univ Ω.isOpen 1
    simp only [one_smul] at h1
    exact h1
  zero_mem' := isCausal_zero isOpen_univ Ω.isOpen
  smul_mem' k u hu := by
    have h1 := (isCausal_zero (α := α) isOpen_univ Ω.isOpen).add_smul hu isOpen_univ Ω.isOpen k
    simp only [Pi.zero_apply, zero_add] at h1
    exact h1

/-- The space-time cylinder `ℝ × Ω` as a set in the space with the parabolic distance. -/
abbrev timeCylinderSet (Ω : Set (𝔼 d)) : Set (ParabolicSpace (𝔼 d)) :=
  (univ ×ˢ Ω : Set (ℝ × 𝔼 d))

/-- The **space of data** `C^{α,α/2}(ℝ × Ω)` which vanish up to the time zero. -/
def causalData (α : ℝ) (Ω : Set (𝔼 d)) :
    Submodule ℝ (HolderFunctions α (timeCylinderSet Ω) ℝ) where
  carrier := {f | ∀ z : timeCylinderSet Ω, (show ℝ × 𝔼 d from z.1).1 ≤ 0 → f z = 0}
  add_mem' {f g} hf hg z hz := by simp [hf z hz, hg z hz]
  zero_mem' _ _ := rfl
  smul_mem' k f hf z hz := by simp [hf z hz]

/-- The space of data is complete. -/
instance (Ω : Set (𝔼 d)) : CompleteSpace (causalData α Ω) := by
  have h : IsClosed (causalData α Ω : Set (HolderFunctions α (timeCylinderSet Ω) ℝ)) := by
    refine isClosed_of_closure_subset fun f hf z hz ↦ ?_
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
    have h1 : f z = (f - g) z := by rw [HolderFunctions.sub_apply, hg z hz, sub_zero]
    rw [h1, zero_add]
    rw [dist_eq_norm] at hfg
    exact ((f - g).norm_apply_le z).trans hfg.le
  exact h.completeSpace_coe

variable {Ω : Opens (𝔼 d)} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
  {c : ℝ × (𝔼 d) → ℝ}

/-- The operator maps functions which vanish up to the time zero to such functions. -/
theorem IsCausal.parabolicOperator_eq_zero {u : ℝ × (𝔼 d) → ℝ} (hu : IsCausal α univ Ω u)
    {z : ℝ × 𝔼 d} (hz : z ∈ univ ×ˢ (Ω : Set (𝔼 d))) (hz0 : z.1 ≤ 0) :
    parabolicOperator A b c u z = 0 := by
  have h1 : ∀ x ∈ Ω, spaceFDeriv u (z.1, x) = 0 := fun x hx ↦ by
    have h2 : (fun y ↦ u (z.1, y)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ hu.eq_zero (z.1, y) ⟨mem_univ _, hy⟩ hz0
    exact h2.fderiv_eq.trans (fderiv_const_apply _)
  have h3 : spaceFDeriv (spaceFDeriv u) z = 0 := by
    have h2 : (fun y ↦ spaceFDeriv u (z.1, y)) =ᶠ[𝓝 z.2] fun _ ↦ 0 :=
      eventually_of_mem (Ω.isOpen.mem_nhds hz.2) h1
    exact h2.fderiv_eq.trans (fderiv_const_apply _)
  have h4 : timeDeriv u z = 0 := by
    have h5 := (hu.isC21On.differentiableAt_time z hz).hasDerivAt.hasDerivWithinAt (s := Iic z.1)
    have h6 : HasDerivWithinAt (fun s ↦ u (s, z.2)) 0 (Iic z.1) z.1 :=
      (hasDerivWithinAt_const z.1 (Iic z.1) (0 : ℝ)).congr
        (fun s hs ↦ hu.eq_zero (s, z.2) ⟨mem_univ _, hz.2⟩ (le_trans hs hz0))
        (hu.eq_zero (z.1, z.2) hz hz0)
    exact (uniqueDiffWithinAt_Iic z.1).eq_deriv _ h5 h6
  rw [parabolicOperator, h4, h3, h1 z.2 hz.2, hu.eq_zero z hz hz0]
  simp [hessianTrace]

/-- The operator between the spaces. -/
def causalOperator (hA : ParabolicHolderBound α M A (univ ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M b (univ ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M c (univ ×ˢ (Ω : Set (𝔼 d)))) :
    causalSpace α Ω →ₗ[ℝ] causalData α (Ω : Set (𝔼 d)) where
  toFun u := ⟨HolderFunctions.mk (fun z ↦ parabolicOperator A b c u z.1)
    (holderBound_restrict_iff.2 (parabolicHolderBound_parabolicOperator hA hb hc
      u.2.exists_bound.choose_spec)), fun z hz ↦ u.2.parabolicOperator_eq_zero z.2 hz⟩
  map_add' u v := Subtype.ext <| HolderFunctions.ext fun z ↦ by
    have h1 := parabolicOperator_add_smul (A := A) (b := b) (c := c)
      (isOpen_univ.prod Ω.isOpen) u.2.isC21On v.2.isC21On 1 z.2
    simp only [one_smul] at h1
    exact h1
  map_smul' k u := Subtype.ext <| HolderFunctions.ext fun z ↦ by
    exact parabolicOperator_smul (isOpen_univ.prod Ω.isOpen) u.2.isC21On k z.2

end Spaces

/-! ### Existence -/

section Existence

variable {d : ℕ+} {α lam M N : ℝ} {Ω : Opens (𝔼 d)} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
  {b : ℝ × (𝔼 d) → 𝔼 d} {c f : ℝ × (𝔼 d) → ℝ}

/-- The heat operator `∂ₜ − Δ + 1` is surjective. -/
theorem surjective_causalOperator_heat (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d)))
    (hA : ParabolicHolderBound α M (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d))
      (univ ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M (0 : ℝ × (𝔼 d) → 𝔼 d) (univ ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M (fun _ ↦ (-1 : ℝ)) (univ ×ˢ (Ω : Set (𝔼 d)))) :
    Function.Surjective (causalOperator hA hb hc) := fun g ↦ by
  classical
  set g' : ℝ × (𝔼 d) → ℝ := fun z ↦
    if hz : z ∈ univ ×ˢ (Ω : Set (𝔼 d)) then g.1 ⟨z, hz⟩ else 0 with hg'
  have h1 : ∀ z (hz : z ∈ univ ×ˢ (Ω : Set (𝔼 d))), g' z = g.1 ⟨z, hz⟩ := fun z hz ↦ dite_eq_left hz
  have hg : ParabolicHolderBound α ‖g.1‖ g' (univ ×ˢ (Ω : Set (𝔼 d))) :=
    holderBound_restrict_iff.1 (g.1.holderBound.congr fun z _ ↦ h1 z.1 z.2)
  obtain ⟨u, hu, hK, hu0, hu1⟩ := exists_isClassicalSolution_heat hΩb hα hα1 hbd hg
    fun z hz hz0 ↦ (h1 z hz).trans (g.2 ⟨z, hz⟩ hz0)
  refine ⟨⟨u, hu.isC21On, hK, fun t _ ↦ hu0 t, hu1⟩, Subtype.ext <| HolderFunctions.ext fun z ↦ ?_⟩
  exact ((isClassicalSolution_iff.1 hu).2 z.1 z.2).trans (h1 z.1 z.2)

/-- **The estimate for the interpolation with the heat operator.** If `L_t = (1 - t) (∂ₜ − Δ + 1) +
t L`, then the functions in `C^{2+α,1+α/2}(ℝ × Ω)` with zero boundary values which vanish up to the
time zero satisfy `‖u‖ ≤ C ‖L_t u‖`, uniformly in `t ∈ [0, 1]`. -/
theorem exists_cauchyDirichlet_estimate_interpolate (hΩb : IsBounded (Ω : Set (𝔼 d)))
    (hα : 0 < α) (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam)
    (hlow : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hsym : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η))
    (hA : ParabolicHolderBound α M A (univ ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M b (univ ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M c (univ ×ˢ (Ω : Set (𝔼 d))))
    (hc0 : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), c z ≤ 0) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, IsCausal α univ (Ω : Set (𝔼 d)) u → ∀ N,
      ParabolicHolderBound α N (fun z ↦
        parabolicOperator (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -1) u z +
          t * (parabolicOperator A b c u z -
            parabolicOperator (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -1) u z))
        (univ ×ˢ (Ω : Set (𝔼 d))) →
      ParabolicHolderTwoBound α (C * N) u (univ ×ˢ (Ω : Set (𝔼 d))) := by
  obtain ⟨C, hC, hest⟩ := exists_cauchyDirichlet_estimate hΩb hα hα1 hbd (lt_min one_pos hlam)
    (1 + M)
  refine ⟨C, hC, fun t ht u hu N hN ↦ ?_⟩
  obtain ⟨K, hK⟩ := hu.exists_bound
  have hI1 : ParabolicHolderBound α 1 (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d))
      (univ ×ˢ (Ω : Set (𝔼 d))) := parabolicHolderBound_const ContinuousLinearMap.norm_id_le _
  have h01 : ParabolicHolderBound α 1 (0 : ℝ × (𝔼 d) → 𝔼 d) (univ ×ˢ (Ω : Set (𝔼 d))) :=
    parabolicHolderBound_const (v := (0 : 𝔼 d)) (norm_zero.trans_le zero_le_one) _
  have h02 : ParabolicHolderBound α 1 (fun _ ↦ (-1 : ℝ)) (univ ×ˢ (Ω : Set (𝔼 d))) :=
    parabolicHolderBound_const (by simp) _
  refine hest univ _ _ _ _ u N K isOpen_univ isLowerSet_univ
    (fun z hz ↦ (interpolate_id_elliptic ht (hlow z hz) (hsym z hz)).1)
    (fun z hz ↦ (interpolate_id_elliptic ht (hlow z hz) (hsym z hz)).2)
    (HolderBound.interpolate (X := ParabolicSpace (𝔼 d)) hI1 hA ht)
    (HolderBound.interpolate (X := ParabolicSpace (𝔼 d)) h01 hb ht)
    (HolderBound.interpolate (X := ParabolicSpace (𝔼 d)) h02 hc ht) (fun z hz ↦ ?_)
    (isClassicalSolution_iff.2 ⟨hu.isC21On, fun z _ ↦ parabolicOperator_interpolate
      (A := fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) (A' := A) (b := 0) (b' := b)
      (c := fun _ ↦ -1) (c' := c) t u z⟩) hK hu.tendsto_zero hu.eq_zero hN
  have h1 := mul_nonpos_of_nonneg_of_nonpos ht.1 (hc0 z hz)
  simp only [smul_eq_mul]
  linarith [ht.2]

/-- **Existence for the Cauchy–Dirichlet problem** with `c ≤ 0`, by the method of continuity. -/
theorem exists_isClassicalSolution_of_nonpos (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam)
    (hlow : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hsym : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η))
    (hA : ParabolicHolderBound α M A (univ ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M b (univ ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M c (univ ×ˢ (Ω : Set (𝔼 d))))
    (hc0 : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), c z ≤ 0)
    (hf : ParabolicHolderBound α N f (univ ×ˢ (Ω : Set (𝔼 d))))
    (hf0 : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), z.1 ≤ 0 → f z = 0) :
    ∃ u, IsClassicalSolution (univ ×ˢ (Ω : Set (𝔼 d))) A b c f u ∧ IsCausal α univ Ω u := by
  have hM : 0 ≤ M := hA.nonneg
  have hM1 : 1 ≤ 1 + M := le_add_of_nonneg_right hM
  have hM2 : M ≤ 1 + M := le_add_of_nonneg_left zero_le_one
  have hI1 : ParabolicHolderBound α (1 + M) (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d))
      (univ ×ˢ (Ω : Set (𝔼 d))) :=
    parabolicHolderBound_const (ContinuousLinearMap.norm_id_le.trans hM1) _
  have h01 : ParabolicHolderBound α (1 + M) (0 : ℝ × (𝔼 d) → 𝔼 d) (univ ×ˢ (Ω : Set (𝔼 d))) :=
    parabolicHolderBound_const (v := (0 : 𝔼 d)) (norm_zero.trans_le (zero_le_one.trans hM1)) _
  have h02 : ParabolicHolderBound α (1 + M) (fun _ ↦ (-1 : ℝ)) (univ ×ˢ (Ω : Set (𝔼 d))) :=
    parabolicHolderBound_const (by simpa using hM) _
  set L₀ := causalOperator hI1 h01 h02 with hL₀
  set L₁ := causalOperator hA hb hc with hL₁
  obtain ⟨C, hC, hest⟩ := exists_cauchyDirichlet_estimate_interpolate hΩb hα hα1 hbd hlam hlow hsym
    hA hb hc hc0
  have hsurj : Function.Surjective (L₀ + (L₁ - L₀)) := by
    refine surjective_of_continuity_method (K := 2 * ((1 + (2 * d + 4) * (1 + M)) * C))
      (fun t ht u ↦ ?_) (surjective_causalOperator_heat hΩb hα hα1 hbd hI1 h01 h02)
    have hu2 := hest t ht u.1 u.2 ‖(L₀ + t • (L₁ - L₀)) u‖ (holderBound_restrict_iff.1
      (((L₀ + t • (L₁ - L₀)) u).1.holderBound.congr fun z _ ↦ rfl))
    -- the difference of the operators
    have h1 := parabolicHolderBound_parabolicOperator hI1 h01 h02 hu2
    have h2 := parabolicHolderBound_parabolicOperator (hA.mono Subset.rfl hM2)
      (hb.mono Subset.rfl hM2)
      (hc.mono Subset.rfl hM2) hu2
    have h3 := HolderFunctions.norm_le (f := ((L₁ - L₀) u).1)
      (holderBound_restrict_iff.2 (h2.sub h1))
    exact h3.trans (le_of_eq (by ring))
  rw [add_sub_cancel] at hsurj
  obtain ⟨u, hu⟩ := hsurj ⟨HolderFunctions.mk (fun z ↦ f z.1) (holderBound_restrict_iff.2 hf),
    fun z hz ↦ hf0 z.1 z.2 hz⟩
  refine ⟨u, isClassicalSolution_iff.2 ⟨u.2.isC21On, fun z hz ↦ ?_⟩, u.2⟩
  exact congrArg (fun k : causalData α (Ω : Set (𝔼 d)) ↦ k.1 ⟨z, hz⟩) hu

end Existence

end EllipticRegularity.Parabolic

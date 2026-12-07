import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Symmetry principles for the Dirichlet problem

Let `E` be a finite-dimensional real inner product space and `Δ` Mathlib's Laplacian. The
Laplacian commutes with linear isometries (`PDEResLib.Laplace.laplacian_comp_linearIsometryEquiv`),
so uniqueness for the Dirichlet problem turns symmetries of the data into symmetries of the
solution.

## Main results

* `PDEResLib.Laplace.eq_comp_of_dirichlet_symmetric`: **isometry (reflection) symmetry**: if the
  bounded open set `Ω` and the Dirichlet datum `g` are invariant under a linear isometry `A`, the
  harmonic function `u ∈ C(Ω̄) ∩ C²(Ω)` with `u = g` on `∂Ω` satisfies `u = u ∘ A` on `Ω̄`;
  `PDEResLib.Laplace.fderiv_apply_eq_zero_of_eventuallyEq_comp`: then `∂ᵥu(p) = 0` at fixed
  points `p` of `A`, for directions `v` with `A v = −v`.
* `PDEResLib.Laplace.coordReflection`: the reflection `xᵢ ↦ −xᵢ` of `ℝⁿ` across a coordinate
  hyperplane, with its coordinate formulas.
* `PDEResLib.Laplace.IsBoundedHarmonic`: bounded harmonic functions on `D`, continuous up to the
  boundary `B` away from an exceptional set `V`; closed under constants, finite sums and linear
  isometries preserving `D`, `B`, `V`.
* `PDEResLib.Laplace.value_eq_inv_card_of_cyclic_symmetry`,
  `PDEResLib.Laplace.value_eq_inv_card_of_cyclic_symmetry_single`: the **cyclic symmetry
  principle**: if a linear isometry `R` fixing `0` and preserving `D`, `B`, `V` permutes `n` edges
  partitioning `B \ V` cyclically, the bounded harmonic function with datum `1` on one edge and
  `0` on the others takes the value `1/n` at `0` (for instance `1/4` at the centre of a square).

## Implementation notes

The cyclic symmetry principle takes the **uniqueness principle for bounded harmonic functions**
(two bounded harmonic functions continuous up to `B \ V` with the same boundary values agree) as
a hypothesis, since its domains (polygons with the vertices removed) are not covered by the weak
maximum principle on bounded open sets. Proof: `uⱼ ∘ R` is bounded harmonic with datum `1` on
`R⁻¹(edge j) = edge (j + 1)`, so `uⱼ(0) = uⱼ₊₁(0)`; and `Σⱼ uⱼ ≡ 1`. Pull-backs of the Dirichlet
hypotheses along similarities `y ↦ c • A y` are in `Operator/Invariance`.
-/

open InnerProductSpace Filter Set Topology
open scoped Laplacian

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `A ⁻¹' S = S` then `A` maps `S` into itself. -/
theorem mem_of_preimage_eq {A : E → E} {S : Set E} (hS : A ⁻¹' S = S) {p : E} (hp : p ∈ S) :
    A p ∈ S := by
  have : p ∈ A ⁻¹' S := by rw [hS]; exact hp
  exact this

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `A ⁻¹' S = S` then `A p ∈ S` implies `p ∈ S`. -/
theorem mem_of_apply_mem_of_preimage_eq {A : E → E} {S : Set E} (hS : A ⁻¹' S = S) {p : E}
    (hp : A p ∈ S) : p ∈ S := by
  have : p ∈ A ⁻¹' S := hp
  rwa [hS] at this

/-! ### Isometry symmetry -/

section Isometry

omit [FiniteDimensional ℝ E] in
/-- **Differentiating a symmetry identity.** If `u = u ∘ A` near a fixed point `p` of the isometry
`A` and `v` is reversed by `A` (`A v = -v`), then the directional derivative of `u` at `p` in the
direction `v` vanishes: `∂ᵥu(p) = -∂ᵥu(p)`. -/
theorem fderiv_apply_eq_zero_of_eventuallyEq_comp {A : E ≃ₗᵢ[ℝ] E} {u : E → ℝ} {p v : E}
    (hu : DifferentiableAt ℝ u p) (heq : u =ᶠ[𝓝 p] fun q => u (A q)) (hp : A p = p)
    (hv : A v = -v) : fderiv ℝ u p v = 0 := by
  have hu' : HasFDerivAt u (fderiv ℝ u p) (A p) := by
    rw [hp]; exact hu.hasFDerivAt
  have hcomp : HasFDerivAt (fun q => u (A q))
      ((fderiv ℝ u p).comp (A.toContinuousLinearEquiv : E →L[ℝ] E)) p :=
    hu'.comp p A.toContinuousLinearEquiv.hasFDerivAt
  have h1 : fderiv ℝ u p = (fderiv ℝ u p).comp (A.toContinuousLinearEquiv : E →L[ℝ] E) :=
    heq.fderiv_eq.trans hcomp.fderiv
  have h2 := congrArg (fun L : E →L[ℝ] ℝ => L v) h1
  simp only [ContinuousLinearMap.comp_apply] at h2
  have hAv : (A.toContinuousLinearEquiv : E →L[ℝ] E) v = A v := rfl
  rw [hAv, hv, map_neg] at h2
  linarith

/-- **Symmetry principle for the Dirichlet problem.** Let `Ω` be bounded, open and invariant under
the linear isometry `A` (`A⁻¹ Ω = Ω`). If `u ∈ C(Ω̄) ∩ C²(Ω)` is harmonic in `Ω` with `u = g` on
`∂Ω = closure Ω \ Ω` and the datum is symmetric, `g ∘ A = g` on `∂Ω`, then `u = u ∘ A` on
`closure Ω`: `u ∘ A` is again harmonic with the same boundary values, so Dirichlet uniqueness
applies. -/
theorem eq_comp_of_dirichlet_symmetric [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {A : E ≃ₗᵢ[ℝ] E} (hΩA : A ⁻¹' Ω = Ω) {u g : E → ℝ}
    (hu : ∀ p ∈ Ω, ContDiffAt ℝ 2 u p) (huc : ContinuousOn u (closure Ω))
    (huh : ∀ p ∈ Ω, Δ u p = 0) (hbc : ∀ p ∈ closure Ω \ Ω, u p = g p)
    (hg : ∀ p ∈ closure Ω \ Ω, g (A p) = g p) : ∀ p ∈ closure Ω, u p = u (A p) := by
  have hmaps : MapsTo A Ω Ω := fun p hp => mem_of_preimage_eq hΩA hp
  have hcl : MapsTo A (closure Ω) (closure Ω) := hmaps.closure A.continuous
  have hbd : MapsTo A (closure Ω \ Ω) (closure Ω \ Ω) := fun p hp =>
    ⟨hcl hp.1, fun h => hp.2 (mem_of_apply_mem_of_preimage_eq hΩA h)⟩
  refine eq_of_laplacian_eq_of_boundary_eq hΩ hb huc hu (huc.comp A.continuous.continuousOn hcl)
    (fun p hp => (hu (A p) (hmaps hp)).comp p A.contDiff.contDiffAt) (fun p hp => ?_)
    (fun p hp => ?_)
  · rw [huh p hp]
    exact (laplacian_comp_linearIsometryEquiv_eq_zero A (huh _ (hmaps hp))).symm
  · rw [hbc p hp, hbc (A p) (hbd hp), hg p hp]

end Isometry

/-! ### Coordinate reflections of `ℝⁿ` -/

section Coordinate

variable {n : ℕ}

/-- The reflection `xᵢ ↦ -xᵢ` of `ℝⁿ` across the coordinate hyperplane `{xᵢ = 0}`, as a linear
isometry (Mathlib's `Submodule.reflection` in the orthogonal complement of `eᵢ`). -/
noncomputable def coordReflection (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ (EuclideanSpace.single i (1 : ℝ)))ᗮ.reflection

/-- `coordReflection i p` equals `p - (2 * p i) • EuclideanSpace.single i (1 : ℝ)`. -/
theorem coordReflection_apply (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    coordReflection i p = p - (2 * p i) • EuclideanSpace.single i (1 : ℝ) := by
  have he : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simp [PiLp.norm_single]
  simp only [coordReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he, RCLike.ofReal_one, one_pow, div_one]
  rw [EuclideanSpace.inner_single_left]
  simp only [RCLike.conj_to_real, one_mul]
  rw [two_nsmul, two_mul, add_smul, sub_eq_add_neg, neg_add, ← add_smul]
  abel

/-- `coordReflection i p i` equals `-(p i)`. -/
@[simp] theorem coordReflection_apply_same (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    coordReflection i p i = -(p i) := by
  rw [coordReflection_apply]
  simp
  ring

/-- If `j ≠ i`, then `coordReflection i p j` equals `p j`. -/
@[simp] theorem coordReflection_apply_of_ne {i j : Fin n} (h : j ≠ i)
    (p : EuclideanSpace ℝ (Fin n)) : coordReflection i p j = p j := by
  rw [coordReflection_apply]
  simp [h]

/-- Points of the hyperplane `{xᵢ = 0}` are fixed by the coordinate reflection. -/
theorem coordReflection_eq_self {i : Fin n} {p : EuclideanSpace ℝ (Fin n)} (h : p i = 0) :
    coordReflection i p = p := by
  rw [coordReflection_apply, h, mul_zero, zero_smul, sub_zero]

end Coordinate

/-! ### The cyclic symmetry principle -/

section CyclicSymmetry

variable {D B V : Set E}

/-- A bounded harmonic function on `D`, continuous up to the boundary `B` away from the
exceptional set `V`. -/
structure IsBoundedHarmonic (D B V : Set E) (u : E → ℝ) : Prop where
  /-- `u` is twice continuously differentiable on `D`. -/
  contDiffOn : ContDiffOn ℝ 2 u D
  /-- For every `p ∈ D`, `Δ u p` vanishes. -/
  harmonic : ∀ p ∈ D, Δ u p = 0
  /-- There exists `M : ℝ` such that for every `p ∈ D`, the absolute value of `u p` is bounded
  above by `M`. -/
  bounded : ∃ M : ℝ, ∀ p ∈ D, |u p| ≤ M
  /-- `u` is continuous on `D ∪ (B \ V)`. -/
  cont : ContinuousOn u (D ∪ (B \ V))

namespace IsBoundedHarmonic

/-- Constants are bounded harmonic. -/
theorem const (D B V : Set E) (c : ℝ) : IsBoundedHarmonic D B V (fun _ => c) where
  contDiffOn := contDiffOn_const
  harmonic := fun x _ => by simp
  bounded := ⟨|c|, fun _ _ => le_rfl⟩
  cont := continuousOn_const

/-- Finite sums of bounded harmonic functions are bounded harmonic (`D` open). -/
theorem sum (hD : IsOpen D) {n : ℕ} {u : Fin n → E → ℝ}
    (hu : ∀ j, IsBoundedHarmonic D B V (u j)) : IsBoundedHarmonic D B V (∑ j, u j) where
  contDiffOn := by
    have : (∑ j, u j) = fun y => ∑ j, u j y := by funext y; simp [Finset.sum_apply]
    rw [this]
    exact ContDiffOn.sum fun j _ => (hu j).contDiffOn
  harmonic := fun p hp => by
    rw [laplacian_finset_sum Finset.univ u fun j _ =>
      (hu j).contDiffOn.contDiffAt (hD.mem_nhds hp)]
    exact Finset.sum_eq_zero fun j _ => (hu j).harmonic p hp
  bounded := by
    choose M hM using fun j => (hu j).bounded
    refine ⟨∑ j, M j, fun p hp => ?_⟩
    rw [Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hM j p hp)
  cont := by
    have : (∑ j, u j) = fun y => ∑ j, u j y := by funext y; simp [Finset.sum_apply]
    rw [this]
    exact continuousOn_finsetSum _ fun j _ => (hu j).cont

/-- Composition with a linear isometry preserving `D`, `B`, `V` (orthogonal invariance of the
Laplacian). -/
theorem comp (A : E ≃ₗᵢ[ℝ] E) (hD : A ⁻¹' D = D) (hB : A ⁻¹' B = B) (hV : A ⁻¹' V = V)
    {u : E → ℝ} (hu : IsBoundedHarmonic D B V u) : IsBoundedHarmonic D B V (u ∘ A) where
  contDiffOn :=
    hu.contDiffOn.comp A.toContinuousLinearEquiv.contDiff.contDiffOn
      fun p hp => mem_of_preimage_eq hD hp
  harmonic := fun p hp => by
    rw [laplacian_comp_linearIsometryEquiv]
    exact hu.harmonic (A p) (mem_of_preimage_eq hD hp)
  bounded := by
    obtain ⟨M, hM⟩ := hu.bounded
    exact ⟨M, fun p hp => hM (A p) (mem_of_preimage_eq hD hp)⟩
  cont := by
    refine hu.cont.comp A.continuous.continuousOn ?_
    intro p hp
    rcases hp with hp | ⟨hpB, hpV⟩
    · exact Or.inl (mem_of_preimage_eq hD hp)
    · exact Or.inr ⟨mem_of_preimage_eq hB hpB, fun h => hpV (mem_of_apply_mem_of_preimage_eq hV h)⟩

end IsBoundedHarmonic

/-- **Symmetry principle.** With `R` a linear isometry fixing `0`, preserving `D, B, V`, and
permuting the `n` edges cyclically (`R⁻¹(edge j) = edge (j+1)`), the bounded harmonic functions
`u j` with datum `𝟙_{edge j}` on `B \ V` satisfy `u 0 0 = 1/n`, assuming the Dirichlet
uniqueness principle `huniq` for bounded harmonic functions. -/
theorem value_eq_inv_card_of_cyclic_symmetry (hD : IsOpen D) (h0D : (0 : E) ∈ D)
    (R : E ≃ₗᵢ[ℝ] E) (hRD : R ⁻¹' D = D) (hRB : R ⁻¹' B = B) (hRV : R ⁻¹' V = V)
    (hR0 : R 0 = 0) {n : ℕ} [NeZero n] (edge : Fin n → Set E)
    (hpart : ∀ p ∈ B \ V, ∃! j, p ∈ edge j)
    (hRedge : ∀ j, R ⁻¹' edge j = edge (j + 1))
    (u : Fin n → E → ℝ) (hu : ∀ j, IsBoundedHarmonic D B V (u j))
    (hbc : ∀ j, ∀ p ∈ B \ V, u j p = (edge j).indicator (fun _ => (1:ℝ)) p)
    (huniq : ∀ v w : E → ℝ, IsBoundedHarmonic D B V v → IsBoundedHarmonic D B V w →
      (∀ p ∈ B \ V, v p = w p) → ∀ p ∈ D, v p = w p) :
    u 0 0 = 1 / n := by
  classical
  -- Step 1: `u (j+1) 0 = u j 0`
  have hstep : ∀ j, u (j + 1) 0 = u j 0 := by
    intro j
    have hcomp := (hu j).comp R hRD hRB hRV
    have hbc' : ∀ p ∈ B \ V, (u j ∘ R) p = u (j + 1) p := by
      intro p hp
      have hpR : R p ∈ B \ V :=
        ⟨mem_of_preimage_eq hRB hp.1, fun h => hp.2 (mem_of_apply_mem_of_preimage_eq hRV h)⟩
      rw [Function.comp_apply, hbc j (R p) hpR, hbc (j + 1) p hp, ← hRedge j]
      rfl
    have := huniq _ _ hcomp (hu (j + 1)) hbc' 0 h0D
    rw [Function.comp_apply, hR0] at this
    exact this.symm
  -- Step 2: all values at `0` agree
  have hall : ∀ k : ℕ, ∀ hk : k < n, u ⟨k, hk⟩ 0 = u 0 0 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hfin : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
        exact Nat.mod_eq_of_lt hk
      rw [← hfin, hstep, ih hk']
  have hall' : ∀ j : Fin n, u j 0 = u 0 0 := fun j => hall j.val j.isLt
  -- Step 3: the sum is the constant `1`
  have hsum : IsBoundedHarmonic D B V (∑ j, u j) := IsBoundedHarmonic.sum hD hu
  have hbcsum : ∀ p ∈ B \ V, (∑ j, u j) p = (fun _ => (1:ℝ)) p := by
    intro p hp
    obtain ⟨j₀, hj₀, huniq'⟩ := hpart p hp
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j₀]
    · rw [hbc j₀ p hp, Set.indicator_of_mem hj₀]
    · intro j _ hj
      rw [hbc j p hp, Set.indicator_of_notMem]
      exact fun hmem => hj (huniq' j hmem)
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have h1 := huniq _ _ hsum (IsBoundedHarmonic.const D B V 1) hbcsum 0 h0D
  rw [Finset.sum_apply] at h1
  simp only [hall'] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  field_simp
  linarith

/-! ### Iterates of the symmetry and the single-function form

In the applications only ONE solution `u` (datum `1` on the edge `j₀`, `0` on the others) is
given; the other `n − 1` single-edge solutions are its rotated copies `u ∘ Rᵏ`.  The lemmas below
make this bookkeeping reusable. -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Iterates of a map preserving `B` and `V` preserve `B \ V`. -/
theorem iterate_mem_diff_of_preimage_eq {B V : Set E} {R : E → E} (hRB : R ⁻¹' B = B)
    (hRV : R ⁻¹' V = V) {p : E} (hp : p ∈ B \ V) (k : ℕ) : R^[k] p ∈ B \ V := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨mem_of_preimage_eq hRB ih.1, fun h => ih.2 (mem_of_apply_mem_of_preimage_eq hRV h)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `Fin.ofNat n (k+1) = Fin.ofNat n k + 1`. -/
theorem finOfNat_succ (n : ℕ) [NeZero n] (k : ℕ) : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `R⁻¹(edge j) = edge (j+1)` for every `j`, then `(Rᵏ)⁻¹(edge i) = edge (i + k)`. -/
theorem preimage_iterate_of_cyclic {R : E → E} {n : ℕ} [NeZero n] {edge : Fin n → Set E}
    (hRedge : ∀ j, R ⁻¹' edge j = edge (j + 1)) (k : ℕ) (i : Fin n) :
    (R^[k]) ⁻¹' edge i = edge (i + Fin.ofNat n k) := by
  induction k with
  | zero => simp [Fin.ofNat]
  | succ k ih =>
    rw [Function.iterate_succ, preimage_comp, ih, hRedge, finOfNat_succ, add_assoc]

/-- Bounded harmonic functions stay bounded harmonic under the iterates of a linear isometry
preserving `D`, `B`, `V`. -/
theorem IsBoundedHarmonic.comp_iterate {D B V : Set E} (A : E ≃ₗᵢ[ℝ] E) (hD : A ⁻¹' D = D)
    (hB : A ⁻¹' B = B) (hV : A ⁻¹' V = V) {u : E → ℝ} (hu : IsBoundedHarmonic D B V u) (k : ℕ) :
    IsBoundedHarmonic D B V (u ∘ (⇑A)^[k]) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have := ih.comp A hD hB hV
    rwa [Function.comp_assoc, ← Function.iterate_succ] at this

/-- `IsBoundedHarmonic` from the "closure" form of the hypotheses: `u` is `C²` and harmonic in
`D`, bounded, and continuous on `closure D \ V`; here `B ⊆ closure D` and `D ∩ V = ∅`. -/
theorem IsBoundedHarmonic.mk_of_closure {D B V : Set E} (hB : B ⊆ closure D)
    (hDV : ∀ p ∈ D, p ∉ V) {u : E → ℝ} (h2 : ContDiffOn ℝ 2 u D) (hh : ∀ p ∈ D, Δ u p = 0)
    (hb : ∃ M : ℝ, ∀ p ∈ D, |u p| ≤ M) (hc : ContinuousOn u (closure D \ V)) :
    IsBoundedHarmonic D B V u where
  contDiffOn := h2
  harmonic := hh
  bounded := hb
  cont := by
    refine hc.mono ?_
    rintro p (hp | ⟨hpB, hpV⟩)
    · exact ⟨subset_closure hp, hDV p hp⟩
    · exact ⟨hB hpB, hpV⟩

/-- **Symmetry principle, single-function form.** Let `u` be a bounded harmonic function on `D`
(continuous up to `B \ V`) with boundary value `1` on the edge `edge j₀` and `0` on every other
edge, where the linear isometry `R` fixes `0`, preserves `D, B, V` and permutes the `n` edges
cyclically.  Assuming the Dirichlet uniqueness principle for bounded harmonic functions,
`u 0 = 1/n`.  (The other single-edge solutions are the rotated copies `u ∘ Rᵏ`.) -/
theorem value_eq_inv_card_of_cyclic_symmetry_single (hD : IsOpen D) (h0D : (0 : E) ∈ D)
    (R : E ≃ₗᵢ[ℝ] E) (hRD : R ⁻¹' D = D) (hRB : R ⁻¹' B = B) (hRV : R ⁻¹' V = V)
    (hR0 : R 0 = 0) {n : ℕ} [NeZero n] (edge : Fin n → Set E)
    (hpart : ∀ p ∈ B \ V, ∃! j, p ∈ edge j)
    (hRedge : ∀ j, R ⁻¹' edge j = edge (j + 1))
    (j₀ : Fin n) {u : E → ℝ} (hu : IsBoundedHarmonic D B V u)
    (hone : ∀ p ∈ edge j₀, u p = 1) (hzero : ∀ j, j ≠ j₀ → ∀ p ∈ edge j, u p = 0)
    (huniq : ∀ v w : E → ℝ, IsBoundedHarmonic D B V v → IsBoundedHarmonic D B V w →
      (∀ p ∈ B \ V, v p = w p) → ∀ p ∈ D, v p = w p) :
    u 0 = 1 / n := by
  classical
  -- the edges re-indexed from `j₀`, and the rotated copies of `u`
  set edge' : Fin n → Set E := fun j => edge (j + j₀) with hedge'
  set U : Fin n → E → ℝ := fun j => u ∘ (⇑R)^[(j : ℕ)] with hU
  have hU' : ∀ j, IsBoundedHarmonic D B V (U j) := fun j => hu.comp_iterate R hRD hRB hRV _
  have hpart' : ∀ p ∈ B \ V, ∃! j, p ∈ edge' j := by
    intro p hp
    obtain ⟨i, hi, hiu⟩ := hpart p hp
    refine ⟨i - j₀, ?_, fun j hj => ?_⟩
    · show p ∈ edge (i - j₀ + j₀)
      rwa [sub_add_cancel]
    · have := hiu (j + j₀) hj
      rw [← this]
      simp
  have hRedge' : ∀ j, R ⁻¹' edge' j = edge' (j + 1) := by
    intro j
    show R ⁻¹' edge (j + j₀) = edge (j + 1 + j₀)
    rw [hRedge, add_right_comm]
  have hbc : ∀ j, ∀ p ∈ B \ V, U j p = (edge' j).indicator (fun _ => (1 : ℝ)) p := by
    intro j p hp
    have hq : (⇑R)^[(j : ℕ)] p ∈ B \ V := iterate_mem_diff_of_preimage_eq hRB hRV hp _
    have hmem : p ∈ edge' j ↔ (⇑R)^[(j : ℕ)] p ∈ edge j₀ := by
      show p ∈ edge (j + j₀) ↔ _
      rw [← mem_preimage, preimage_iterate_of_cyclic hRedge, Fin.ofNat_val_eq_self, add_comm]
    by_cases hpe : p ∈ edge' j
    · rw [indicator_of_mem hpe]
      exact hone _ (hmem.mp hpe)
    · rw [indicator_of_notMem hpe]
      obtain ⟨i, hi, -⟩ := hpart _ hq
      have hij : i ≠ j₀ := fun h => hpe (hmem.mpr (h ▸ hi))
      exact hzero i hij _ hi
  have h := value_eq_inv_card_of_cyclic_symmetry hD h0D R hRD hRB hRV hR0 edge' hpart' hRedge'
    U hU' hbc huniq
  have hU0 : U 0 0 = u 0 := by simp [hU]
  rwa [hU0] at h

end CyclicSymmetry

end PDEResLib.Laplace

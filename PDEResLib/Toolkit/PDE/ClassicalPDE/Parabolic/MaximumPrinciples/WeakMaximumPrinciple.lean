import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.WeakMaximumPrinciple

/-!
# The Weak Maximum Principle for the Heat Operator on a General Domain

For a bounded open `U ⊆ ℝⁿ` and `T > 0`, the parabolic cylinder is
`U × (0, T]` and its **parabolic boundary** is

  `∂ₚ(U × (0,T]) = (Ū × {0}) ∪ (∂U × [0, T])`.

A subsolution of the heat equation (`z_t − Δz ≤ 0`) that is continuous on
`Ū × [0, T]` attains its maximum on the parabolic boundary. The proof is the
classical ε-perturbation `z − εt`: at an interior (or top-edge) maximum the
spatial Hessian is negative semidefinite (so `Δz ≤ 0`) while the time
derivative is `≥ 0` (one-sided at the top edge), contradicting a strict
subsolution; `ε → 0` removes the strictness.

The spatial second-order facts reuse the elliptic layer
(`PDEResLib.Laplace.iteratedFDeriv_two_nonpos_of_isLocalMax`,
`Elliptic.fderiv_eq_zero_at_interior_max`
from `PDE/Equations/Elliptic/MaximumPrinciples/WeakMaximumPrinciple.lean`).

The Laplacian is spelled through `Elliptic.hessianEntry` (the trace
`Σᵢ ∂ᵢᵢ z`), matching the elliptic layer's conventions.
-/

open Real Set Filter
open scoped Topology

namespace Parabolic

variable {n : ℕ}

/-- The spatial-trace Laplacian `Δ z = Σᵢ ∂ᵢᵢ z` of a time slice, spelled via
the elliptic layer's `hessianEntry`. -/
noncomputable def spatialLaplacian (z : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∑ i, Elliptic.hessianEntry (fun y ↦ z y t) x i i

/-- The parabolic boundary of the cylinder `U × (0, T]`:
initial slice `Ū × {0}` together with the lateral boundary `∂U × [0, T]`. -/
def parabolicBoundary (U : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T)

/-! ### Strict case helper -/

/-- Strict subsolution of the heat equation: max over the parabolic cylinder
is on the parabolic boundary. -/
private theorem strict_case {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 ≤ T) {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hw_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hw_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (w x) (deriv (w x) t) t)
    (hw_strict : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (w x) t - spatialLaplacian w x t < 0) :
    ∃ p ∈ parabolicBoundary U T,
      ∀ q ∈ closure U ×ˢ Icc 0 T, w q.1 q.2 ≤ w p.1 p.2 := by
  have hK_compact : IsCompact (closure U ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure).prod isCompact_Icc
  have hK_ne : (closure U ×ˢ Icc 0 T).Nonempty :=
    ⟨⟨hUne.closure.some, 0⟩, mk_mem_prod hUne.closure.some_mem (left_mem_Icc.mpr hT)⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hw_cont
  -- If p₀ is on the parabolic boundary, done
  suffices hp₀_pb : p₀ ∈ parabolicBoundary U T from
    ⟨p₀, hp₀_pb, fun q hq ↦ hp₀_max hq⟩
  -- Otherwise derive contradiction
  by_contra hp₀_not_pb
  set x₀ := p₀.1; set t₀ := p₀.2
  have hx₀_cl : x₀ ∈ closure U := (mem_prod.mp hp₀_mem).1
  have ht₀_Icc : t₀ ∈ Icc 0 T := (mem_prod.mp hp₀_mem).2
  -- p₀ ∉ parabolicBoundary: not on initial slice and not on lateral boundary
  have hp₀_not_init : t₀ ≠ 0 := fun h ↦
    hp₀_not_pb (Or.inl ⟨hx₀_cl, h⟩)
  have hp₀_not_lat : x₀ ∉ frontier U := fun h ↦
    hp₀_not_pb (Or.inr ⟨h, ht₀_Icc⟩)
  -- x₀ ∈ closure U \ frontier U ⊆ U (for open U: interior U = U)
  have hx₀_U : x₀ ∈ U := by
    rcases closure_eq_self_union_frontier U ▸ hx₀_cl with h | h
    · exact h
    · exact absurd h hp₀_not_lat
  -- t₀ ∈ (0, T]
  have ht₀_Ioc : t₀ ∈ Ioc 0 T :=
    ⟨lt_of_le_of_ne ht₀_Icc.1 (Ne.symm hp₀_not_init), ht₀_Icc.2⟩
  -- (i) Spatial: the slice y ↦ w y t₀ has a local max at x₀
  have hslice_max : IsLocalMax (fun y ↦ w y t₀) x₀ := by
    have : ∀ᶠ y in 𝓝 x₀, w y t₀ ≤ w x₀ t₀ := by
      filter_upwards [hUopen.mem_nhds hx₀_U] with y hy
      exact hp₀_max (mk_mem_prod (subset_closure hy) ht₀_Icc)
    exact this
  -- Hessian NSD: spatialLaplacian ≤ 0
  have hslap_nonpos : spatialLaplacian w x₀ t₀ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      PDEResLib.Laplace.iteratedFDeriv_two_nonpos_of_isLocalMax (hw_space x₀ hx₀_U t₀ ht₀_Ioc)
        hslice_max
        (EuclideanSpace.single i 1)
  -- (ii) Time: deriv ≥ 0 via left difference quotients
  have htime_nonneg : 0 ≤ deriv (w x₀) t₀ := by
    have hwd := hw_time x₀ hx₀_U t₀ ht₀_Ioc
    rw [hwd.deriv]
    -- tendsto_slope_zero_left: h⁻¹ • (w x₀ (t₀+h) - w x₀ t₀) → deriv as h → 0⁻
    apply ge_of_tendsto hwd.tendsto_slope_zero_left
    -- For h ∈ (-t₀, 0), both factors nonpositive ⟹ product nonneg
    filter_upwards [Ioo_mem_nhdsLT (show (-t₀ : ℝ) < 0 by linarith [ht₀_Ioc.1])] with h hh
    simp only [smul_eq_mul]
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact inv_nonpos.mpr (le_of_lt hh.2)
    · have hmem : (x₀, t₀ + h) ∈ closure U ×ˢ Icc 0 T :=
        mk_mem_prod (subset_closure hx₀_U) ⟨by linarith [hh.1], by linarith [ht₀_Ioc.2, hh.2]⟩
      have hle : w x₀ (t₀ + h) ≤ w x₀ t₀ := hp₀_max hmem
      linarith
  -- Contradiction
  linarith [hw_strict x₀ hx₀_U t₀ ht₀_Ioc]

/-- **The weak parabolic maximum principle** for the heat operator on a
bounded open spatial domain: a subsolution (`z_t − Δz ≤ 0` on `U × (0, T]`,
with `z` continuous on `Ū × [0, T]`, `C²` in space and differentiable in time
at points of `U × (0, T]`) attains its maximum over `Ū × [0, T]` on the
parabolic boundary. -/
theorem weak_max_principle {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {z : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hz_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ z p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hz_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (z x)
      (deriv (z x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (z x) t - spatialLaplacian z x t ≤ 0) :
    ∃ p ∈ parabolicBoundary U T,
      ∀ q ∈ closure U ×ˢ Icc 0 T, z q.1 q.2 ≤ z p.1 p.2 := by
  -- Compact and nonempty data
  have hK_compact : IsCompact (closure U ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure).prod isCompact_Icc
  have hpb_sub : parabolicBoundary U T ⊆ closure U ×ˢ Icc 0 T := by
    intro ⟨x, t⟩ hp
    rcases hp with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · have h0 : t = 0 := mem_singleton_iff.mp ht
      subst h0
      exact mk_mem_prod hx ⟨le_refl 0, hT.le⟩
    · exact mk_mem_prod (frontier_subset_closure hx) ht
  have hpb_compact : IsCompact (parabolicBoundary U T) := by
    refine hK_compact.of_isClosed_subset ?_ hpb_sub
    exact (isClosed_closure.prod (isClosed_singleton)).union
      (isClosed_frontier.prod isCompact_Icc.isClosed)
  have hpb_ne : (parabolicBoundary U T).Nonempty :=
    ⟨⟨hUne.closure.some, 0⟩, Or.inl ⟨hUne.closure.some_mem, rfl⟩⟩
  -- For each ε > 0: z_ε = z - ε·t is a strict subsolution, so max on ∂ₚ
  have heps : ∀ ε : ℝ, 0 < ε → ∃ p ∈ parabolicBoundary U T,
      ∀ q ∈ closure U ×ˢ Icc 0 T, (z q.1 q.2 - ε * q.2) ≤ (z p.1 p.2 - ε * p.2) := by
    intro ε hε
    refine strict_case hUopen hUbdd hUne hT.le
      (w := fun x t ↦ z x t - ε * t) ?_ ?_ ?_ ?_
    · -- continuity
      exact hz_cont.sub ((continuous_const.mul continuous_snd).continuousOn)
    · -- C² in space
      intro x hx t ht
      exact (hz_space x hx t ht).sub contDiffAt_const
    · -- time derivative
      intro x hx t ht
      have hd_eps : HasDerivAt (fun s ↦ ε * s) ε t := by
        simpa using (hasDerivAt_id t).const_mul ε
      have hzd := hz_time x hx t ht
      have hwd : HasDerivAt (fun s ↦ z x s - ε * s) (deriv (z x) t - ε) t :=
        hzd.sub hd_eps
      rw [hwd.deriv]; exact hwd
    · -- strict subsolution
      intro x hx t ht
      have hd_eps : HasDerivAt (fun s ↦ ε * s) ε t := by
        simpa using (hasDerivAt_id t).const_mul ε
      have hzd := hz_time x hx t ht
      have hwd : HasDerivAt (fun s ↦ z x s - ε * s) (deriv (z x) t - ε) t :=
        hzd.sub hd_eps
      -- spatialLaplacian of z_ε = spatialLaplacian of z
      have hslap_eq : spatialLaplacian (fun x t ↦ z x t - ε * t) x t = spatialLaplacian z x t := by
        simp only [spatialLaplacian, Elliptic.hessianEntry]
        congr 1; ext i
        have hfn : (fun y ↦ z y t - ε * t) = (fun y ↦ z y t) - fun _ ↦ ε * t := by ext; simp
        rw [hfn, iteratedFDeriv_sub_apply (hz_space x hx t ht) contDiffAt_const]
        simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
      rw [hwd.deriv, hslap_eq]
      linarith [hsub x hx t ht]
  -- Max of z on ∂ₚ
  obtain ⟨pb, hpb_mem, hpb_max⟩ :=
    hpb_compact.exists_isMaxOn hpb_ne (hz_cont.mono hpb_sub)
  refine ⟨pb, hpb_mem, fun q hq ↦ ?_⟩
  -- For all ε > 0: z q ≤ z pb + ε * T
  suffices h : ∀ ε : ℝ, 0 < ε → z q.1 q.2 ≤ z pb.1 pb.2 + ε * T by
    by_contra hcon; push Not at hcon
    have hδ : (0 : ℝ) < z q.1 q.2 - z pb.1 pb.2 := by linarith
    set δ := z q.1 q.2 - z pb.1 pb.2
    have h2T : (0 : ℝ) < 2 * (T + 1) := by linarith
    have h1 := h (δ / (2 * (T + 1))) (div_pos hδ h2T)
    -- δ/(2(T+1)) * T < δ
    have h2 : δ / (2 * (T + 1)) * T < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h2T]
      nlinarith
    linarith
  intro ε hε
  obtain ⟨pε, hpε_mem, hpε_max⟩ := heps ε hε
  have hpε_sub := hpb_sub hpε_mem
  have hpε2 : pε.2 ∈ Icc 0 T := (mem_prod.mp hpε_sub).2
  have hq2 : q.2 ∈ Icc 0 T := (mem_prod.mp hq).2
  have h1 := hpε_max q hq -- z q - ε * q.2 ≤ z pε - ε * pε.2
  have h2 : z pε.1 pε.2 ≤ z pb.1 pb.2 := hpb_max hpε_mem
  nlinarith [hpε2.1, hq2.1, hq2.2]

/-- **Comparison principle** for the Dirichlet heat equation: two solutions
ordered at time `0` and equal on the lateral boundary stay ordered. -/
theorem comparison_le {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₁ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₂_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₁_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (h₂_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (h₁_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u₁ x) (spatialLaplacian u₁ x t) t)
    (h₂_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u₂ x) (spatialLaplacian u₂ x t) t)
    (hinit : ∀ x ∈ closure U, u₁ x 0 ≤ u₂ x 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t) :
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t := by
  -- w = u₁ - u₂
  have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₁ p.1 p.2 - u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T) := h₁_cont.sub h₂_cont
  have hw_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      ContDiffAt ℝ 2 (fun y ↦ u₁ y t - u₂ y t) x := fun x hx t ht ↦
    (h₁_space x hx t ht).sub (h₂_space x hx t ht)
  -- The time derivative of w
  have hw_deriv : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s ↦ u₁ x s - u₂ x s)
        (spatialLaplacian u₁ x t - spatialLaplacian u₂ x t) t := fun x hx t ht ↦
    (h₁_heat x hx t ht).sub (h₂_heat x hx t ht)
  -- spatialLaplacian of w = difference of spatialLaplacians
  have hslap_eq : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      spatialLaplacian (fun x t ↦ u₁ x t - u₂ x t) x t =
        spatialLaplacian u₁ x t - spatialLaplacian u₂ x t := by
    intro x hx t ht
    simp only [spatialLaplacian, Elliptic.hessianEntry]
    rw [← Finset.sum_sub_distrib]
    congr 1; ext i
    have : (fun y ↦ u₁ y t - u₂ y t) = (fun y ↦ u₁ y t) - fun y ↦ u₂ y t := by ext; simp
    rw [this, iteratedFDeriv_sub_apply (h₁_space x hx t ht) (h₂_space x hx t ht)]
    simp
  -- w is a subsolution: deriv(w) - Δw = 0 ≤ 0
  have hw_sub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (fun s ↦ u₁ x s - u₂ x s) t -
        spatialLaplacian (fun x t ↦ u₁ x t - u₂ x t) x t ≤ 0 := by
    intro x hx t ht
    rw [(hw_deriv x hx t ht).deriv, hslap_eq x hx t ht, sub_self]
  -- w has the right HasDerivAt form for weak_max_principle
  have hw_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s ↦ u₁ x s - u₂ x s)
        (deriv (fun s ↦ u₁ x s - u₂ x s) t) t := by
    intro x hx t ht
    rw [(hw_deriv x hx t ht).deriv]
    exact hw_deriv x hx t ht
  -- Apply weak_max_principle
  obtain ⟨p, hp_pb, hp_max⟩ := weak_max_principle hUopen hUbdd hUne hT
    hw_cont hw_space hw_time hw_sub
  -- w ≤ 0 on the parabolic boundary
  have hw_pb : u₁ p.1 p.2 - u₂ p.1 p.2 ≤ 0 := by
    rcases hp_pb with ⟨hx_cl, ht0⟩ | ⟨hx_fr, ht⟩
    · rw [mem_singleton_iff.mp ht0]; linarith [hinit p.1 hx_cl]
    · linarith [hlat p.1 hx_fr p.2 ht]
  -- Conclude
  intro x hx t ht
  have := hp_max (x, t) (mk_mem_prod hx ht)
  linarith [hw_pb]

/-- **Comparison principle for the heat equation** (equal lateral boundary values): the special
case of `comparison_le` in which `u₁ = u₂` on `∂U × [0, T]`. -/
theorem comparison {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₁ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₂_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₁_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (h₂_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (h₁_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u₁ x) (spatialLaplacian u₁ x t) t)
    (h₂_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u₂ x) (spatialLaplacian u₂ x t) t)
    (hinit : ∀ x ∈ closure U, u₁ x 0 ≤ u₂ x 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t) :
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t :=
  comparison_le hUopen hUbdd hUne hT h₁_cont h₂_cont h₁_space h₂_space h₁_heat h₂_heat hinit
    (fun x hx t ht ↦ le_of_eq (hlat x hx t ht))

end Parabolic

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

The argument (`Parabolic.exists_forall_le_of_deriv_le_mul_laplacian`) is given for `∂ₜz ≤ αΔz` on a
finite-dimensional real inner product space with Mathlib's `Δ`, and contains
`Parabolic.weak_max_principle_laplacian` and `Parabolic.comparison_le_laplacian`. On
`EuclideanSpace ℝ (Fin n)` the Laplacian is also spelled through `Elliptic.hessianEntry` (the trace
`Σᵢ ∂ᵢᵢ z`), matching the elliptic layer's conventions; the two agree
(`Parabolic.spatialLaplacian_eq_laplacian`).
-/

open Real Set Filter InnerProductSpace
open scoped Topology Laplacian

/-- The one-sided first derivative test: if `f` has a local maximum at `t` relative to `(−∞, t]`,
its derivative at `t` from the left is nonnegative. -/
theorem HasDerivWithinAt.nonneg_of_isLocalMaxOn_Iic {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivWithinAt f f' (Iic t) t) (hmax : IsLocalMaxOn f (Iic t) t) : 0 ≤ f' := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
    (hf.mono Iio_subset_Iic_self)) ?_
  filter_upwards [hmax.filter_mono (nhdsWithin_mono t Iio_subset_Iic_self), self_mem_nhdsWithin]
    with s hs hst
  simpa [slope_def_field] using div_nonneg_of_nonpos (sub_nonpos.2 hs) (sub_nonpos.2 (le_of_lt hst))

namespace Elliptic

/-- The trace of the coordinate Hessian is Mathlib's Laplacian (unconditionally). -/
theorem sum_hessianEntry_eq_laplacian {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, hessianEntry w x i i = Δ w x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis w (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [hessianEntry, EuclideanSpace.basisFun_apply]

end Elliptic

namespace Parabolic

/-! ### The maximum principle on a finite-dimensional inner product space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Derivative tests on a parabolic cylinder**: if `v` attains its maximum over `U × (0, T]`,
`U` open, at `(x₀, t₀) ∈ U × (0, T]`, then `Δv(·, t₀)(x₀) ≤ 0` and the time derivative of `v` from
below is nonnegative. -/
theorem laplacian_nonpos_and_deriv_nonneg_of_isMaxOn {U : Set E} (hU : IsOpen U) {T : ℝ}
    {v : E → ℝ → ℝ} {x₀ : E} {t₀ d : ℝ} (hx₀ : x₀ ∈ U) (ht₀ : t₀ ∈ Ioc 0 T)
    (hmax : IsMaxOn (fun p : E × ℝ ↦ v p.1 p.2) (U ×ˢ Ioc 0 T) (x₀, t₀))
    (hspace : ContDiffAt ℝ 2 (fun x ↦ v x t₀) x₀)
    (htime : HasDerivWithinAt (v x₀) d (Iic t₀) t₀) : Δ (fun x ↦ v x t₀) x₀ ≤ 0 ∧ 0 ≤ d := by
  refine ⟨PDEResLib.Laplace.laplacian_nonpos_of_isLocalMax hspace ?_,
    htime.nonneg_of_isLocalMaxOn_Iic ?_⟩
  · filter_upwards [hU.mem_nhds hx₀] with x hx using hmax (mk_mem_prod hx ht₀)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀.1), self_mem_nhdsWithin] with t h0
      ht using hmax (mk_mem_prod hx₀ ⟨h0, le_trans ht ht₀.2⟩)

/-- **Weak parabolic maximum principle**: let `U` be bounded, open and nonempty, `α ≥ 0`, and let
`z` be continuous on `Ū × [0, T]` with `∂ₜz ≤ αΔz` on `U × (0, T]`, where `∂ₜz = z'` is the
derivative from below. Then `z` attains its maximum over `Ū × [0, T]` on the parabolic boundary. -/
theorem exists_forall_le_of_deriv_le_mul_laplacian {U : Set E}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 ≤ α) {z z' : E → ℝ → ℝ}
    (hz_cont : ContinuousOn (fun p : E × ℝ ↦ z p.1 p.2) (closure U ×ˢ Icc 0 T))
    (hz_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (z x) (z' x t) (Iic t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, z' x t ≤ α * Δ (fun y ↦ z y t) x) :
    ∃ p ∈ (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T),
      ∀ q ∈ closure U ×ˢ Icc 0 T, z q.1 q.2 ≤ z p.1 p.2 := by
  obtain ⟨x₁, hx₁⟩ := hUne
  have hK : IsCompact (closure U ×ˢ Icc 0 T) := hUbdd.isCompact_closure.prod isCompact_Icc
  have hΓK : (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T) ⊆ closure U ×ˢ Icc 0 T :=
    union_subset (prod_mono_right (singleton_subset_iff.2 (left_mem_Icc.2 hT.le)))
      (prod_mono_left frontier_subset_closure)
  obtain ⟨p, hp, hpmax⟩ := (hK.of_isClosed_subset ((isClosed_closure.prod isClosed_singleton).union
    (isClosed_frontier.prod isClosed_Icc)) hΓK).exists_isMaxOn
    ⟨(x₁, 0), .inl ⟨subset_closure hx₁, rfl⟩⟩ (hz_cont.mono hΓK)
  refine ⟨p, hp, fun q hq ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  -- a maximum point of `z − εt`, `ε = δ / T`, lies on the parabolic boundary
  have hε : 0 < δ / T := by positivity
  obtain ⟨⟨x₀, t₀⟩, hp₀, hmax⟩ := hK.exists_isMaxOn ⟨q, hq⟩
    (hz_cont.sub (by fun_prop : ContinuousOn (fun p : E × ℝ ↦ δ / T * p.2) _))
  have hΓ : (x₀, t₀) ∈ (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T) := by
    by_contra h
    have hx₀ : x₀ ∈ U := by
      by_contra hx
      exact h (.inr ⟨hUopen.frontier_eq ▸ ⟨hp₀.1, hx⟩, hp₀.2⟩)
    have ht₀ : t₀ ∈ Ioc 0 T :=
      ⟨hp₀.2.1.lt_of_ne fun h0 ↦ h (.inl ⟨hp₀.1, h0.symm⟩), hp₀.2.2⟩
    obtain ⟨h1, h2⟩ := laplacian_nonpos_and_deriv_nonneg_of_isMaxOn
      (v := fun x t ↦ z x t - δ / T * t) hUopen hx₀ ht₀
      (hmax.of_subset (prod_mono subset_closure Ioc_subset_Icc_self))
      ((hz_space x₀ hx₀ t₀ ht₀).sub contDiffAt_const)
      ((hz_time x₀ hx₀ t₀ ht₀).sub ((hasDerivWithinAt_id _ _).const_mul (δ / T)))
    have h3 : Δ (fun x ↦ z x t₀ - δ / T * t₀) x₀ = Δ (fun x ↦ z x t₀) x₀ :=
      ((hz_space x₀ hx₀ t₀ ht₀).laplacian_sub contDiffAt_const).trans (by simp [laplacian_const])
    rw [h3] at h1
    linarith [hsub x₀ hx₀ t₀ ht₀, mul_nonpos_of_nonneg_of_nonpos hα h1]
  have h1 : z q.1 q.2 - δ / T * q.2 ≤ z x₀ t₀ - δ / T * t₀ := hmax hq
  have h2 : δ / T * q.2 ≤ δ := by
    simpa [div_mul_eq_mul_div, div_le_iff₀ hT] using mul_le_mul_of_nonneg_left hq.2.2 hδ.le
  have h3 : z x₀ t₀ ≤ z p.1 p.2 := hpmax hΓ
  linarith [mul_nonneg hε.le hp₀.2.1]

/-- **Weak parabolic maximum principle** in Mathlib's `Δ` on a finite-dimensional inner product
space: a subsolution `z_t − Δz ≤ 0` on `U × (0, T]`, continuous on `Ū × [0, T]`, attains its
maximum over `Ū × [0, T]` on the parabolic boundary `(Ū × {0}) ∪ (∂U × [0, T])`. -/
theorem weak_max_principle_laplacian {U : Set E}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {z : E → ℝ → ℝ}
    (hz_cont : ContinuousOn (fun p : E × ℝ ↦ z p.1 p.2) (closure U ×ˢ Icc 0 T))
    (hz_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (z x) (deriv (z x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (z x) t - Δ (fun y ↦ z y t) x ≤ 0) :
    ∃ p ∈ (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T),
      ∀ q ∈ closure U ×ˢ Icc 0 T, z q.1 q.2 ≤ z p.1 p.2 :=
  exists_forall_le_of_deriv_le_mul_laplacian hUopen hUbdd hUne hT zero_le_one hz_cont hz_space
    (fun x hx t ht ↦ (hz_time x hx t ht).hasDerivWithinAt)
    fun x hx t ht ↦ by linarith [hsub x hx t ht]

/-- **Comparison principle** for the Dirichlet heat equation `u_t = Δu` (Mathlib's `Δ`) on a
finite-dimensional inner product space: two solutions ordered at time `0` and on the lateral
boundary stay ordered on `Ū × [0, T]`. -/
theorem comparison_le_laplacian {U : Set E}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : E → ℝ → ℝ}
    (h₁_cont : ContinuousOn (fun p : E × ℝ ↦ u₁ p.1 p.2) (closure U ×ˢ Icc 0 T))
    (h₂_cont : ContinuousOn (fun p : E × ℝ ↦ u₂ p.1 p.2) (closure U ×ˢ Icc 0 T))
    (h₁_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (h₂_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (h₁_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₁ x) (Δ (fun y ↦ u₁ y t) x) t)
    (h₂_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₂ x) (Δ (fun y ↦ u₂ y t) x) t)
    (hinit : ∀ x ∈ closure U, u₁ x 0 ≤ u₂ x 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t) :
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t := by
  obtain ⟨p, hp, hpmax⟩ := exists_forall_le_of_deriv_le_mul_laplacian
    (z := fun x t ↦ u₁ x t - u₂ x t) hUopen hUbdd hUne hT zero_le_one (h₁_cont.sub h₂_cont)
    (fun x hx t ht ↦ (h₁_space x hx t ht).sub (h₂_space x hx t ht))
    (fun x hx t ht ↦ ((h₁_heat x hx t ht).sub (h₂_heat x hx t ht)).hasDerivWithinAt)
    fun x hx t ht ↦ by
      rw [one_mul]
      exact ((h₁_space x hx t ht).laplacian_sub (h₂_space x hx t ht)).ge
  have hpb : u₁ p.1 p.2 ≤ u₂ p.1 p.2 := by
    rcases hp with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · rw [mem_singleton_iff.mp ht]
      exact hinit p.1 hx
    · exact hlat p.1 hx p.2 ht
  exact fun x hx t ht ↦ by linarith [hpmax (x, t) ⟨hx, ht⟩]

end General

/-! ### The coordinate form -/

variable {n : ℕ}

/-- The spatial-trace Laplacian `Δ z = Σᵢ ∂ᵢᵢ z` of a time slice, spelled via
the elliptic layer's `hessianEntry`. -/
noncomputable def spatialLaplacian (z : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∑ i, Elliptic.hessianEntry (fun y ↦ z y t) x i i

/-- The parabolic layer's spatial Laplacian of a time slice is Mathlib's `Δ` of that slice. -/
theorem spatialLaplacian_eq_laplacian (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialLaplacian u x t = Δ (fun y ↦ u y t) x :=
  Elliptic.sum_hessianEntry_eq_laplacian _ x

/-- The parabolic boundary of the cylinder `U × (0, T]`:
initial slice `Ū × {0}` together with the lateral boundary `∂U × [0, T]`. -/
def parabolicBoundary (U : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T)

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
      ∀ q ∈ closure U ×ˢ Icc 0 T, z q.1 q.2 ≤ z p.1 p.2 :=
  weak_max_principle_laplacian hUopen hUbdd hUne hT hz_cont hz_space hz_time
    (by simpa only [spatialLaplacian_eq_laplacian] using hsub)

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
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t :=
  comparison_le_laplacian hUopen hUbdd hUne hT h₁_cont h₂_cont h₁_space h₂_space
    (by simpa only [spatialLaplacian_eq_laplacian] using h₁_heat)
    (by simpa only [spatialLaplacian_eq_laplacian] using h₂_heat) hinit hlat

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

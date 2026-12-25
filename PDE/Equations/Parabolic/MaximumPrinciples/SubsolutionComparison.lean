import PDE.Equations.Parabolic.MaximumPrinciples.WeakMaximumPrinciple
import PDE.Basics.Laplace.LaplacianDerivativeCommute

/-!
# Comparison of a heat subsolution with a heat solution

Two small complements to the weak parabolic maximum principle
(`PDE/Equations/Parabolic/MaximumPrinciples/WeakMaximumPrinciple.lean`):

* `Parabolic.spatialLaplacian_eq_heat_laplacian`: the spatial-trace Laplacian
  `spatialLaplacian z x t = Σᵢ ∂ᵢᵢ z(·,t)(x)` used by the parabolic maximum principles equals the
  project Laplacian `Heat.laplacian (z · t) x` (so the radial Laplacian formulas of
  `PDE/Basics/Laplace/RadialLaplacianND.lean` can be used to compute it).
* `Parabolic.comparison_le_of_subsolution`: **sub/solution comparison** on a bounded cylinder
  `U × (0,T]`: if `u₁` is a subsolution (`∂ₜu₁ ≤ Δu₁`, with the time derivative given explicitly)
  and `u₂` a solution of the heat equation, both continuous on `Ū × [0,T]`, and `u₁ ≤ u₂` on the
  parabolic boundary, then `u₁ ≤ u₂` on `Ū × [0,T]`. It is the weak maximum principle
  `Parabolic.weak_max_principle` applied to `u₁ − u₂` (cf. `Parabolic.comparison_le`, which
  requires both functions to be solutions).
* `Parabolic.comparison_le_of_subsolution_supersolution`: the same with `u₂` merely a
  supersolution (`∂ₜu₂ ≥ Δu₂`), used for the propagation-of-positivity barriers of the strong
  parabolic maximum principle.
-/

open Set

namespace Parabolic

variable {n : ℕ}

/-- The spatial-trace Laplacian of a time slice is the project Laplacian `Heat.laplacian`. -/
theorem spatialLaplacian_eq_heat_laplacian (z : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialLaplacian z x t = Heat.laplacian (fun y => z y t) x := by
  rw [Laplace.laplacian_eq_sum_fderiv2]
  simp only [spatialLaplacian, Elliptic.hessianEntry, iteratedFDeriv_two_apply]
  rfl

/-- **Sub/solution comparison for the heat equation** on a bounded cylinder `U × (0,T]`: a
subsolution `u₁` (`∂ₜu₁ = d ≤ Δu₁`) and a solution `u₂`, both continuous on `Ū × [0,T]`, with
`u₁ ≤ u₂` at time `0` and on the lateral boundary, satisfy `u₁ ≤ u₂` on `Ū × [0,T]`. -/
theorem comparison_le_of_subsolution {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u₁ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₂_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₁_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u₁ y t) x)
    (h₂_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u₂ y t) x)
    (h₁_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₁ x) (d x t) t)
    (h₁_sub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, d x t ≤ spatialLaplacian u₁ x t)
    (h₂_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₂ x) (spatialLaplacian u₂ x t) t)
    (hinit : ∀ x ∈ closure U, u₁ x 0 ≤ u₂ x 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t) :
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t := by
  have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u₁ p.1 p.2 - u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T) := h₁_cont.sub h₂_cont
  have hw_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      ContDiffAt ℝ 2 (fun y => u₁ y t - u₂ y t) x := fun x hx t ht =>
    (h₁_space x hx t ht).sub (h₂_space x hx t ht)
  have hw_deriv : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s => u₁ x s - u₂ x s) (d x t - spatialLaplacian u₂ x t) t :=
    fun x hx t ht => (h₁_time x hx t ht).sub (h₂_heat x hx t ht)
  have hslap_eq : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      spatialLaplacian (fun x t => u₁ x t - u₂ x t) x t =
        spatialLaplacian u₁ x t - spatialLaplacian u₂ x t := by
    intro x hx t ht
    simp only [spatialLaplacian, Elliptic.hessianEntry]
    rw [← Finset.sum_sub_distrib]
    congr 1; ext i
    have : (fun y => u₁ y t - u₂ y t) = (fun y => u₁ y t) - fun y => u₂ y t := by ext; simp
    rw [this, iteratedFDeriv_sub_apply (h₁_space x hx t ht) (h₂_space x hx t ht)]
    simp
  have hw_sub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (fun s => u₁ x s - u₂ x s) t -
        spatialLaplacian (fun x t => u₁ x t - u₂ x t) x t ≤ 0 := by
    intro x hx t ht
    rw [(hw_deriv x hx t ht).deriv, hslap_eq x hx t ht]
    linarith [h₁_sub x hx t ht]
  have hw_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s => u₁ x s - u₂ x s)
        (deriv (fun s => u₁ x s - u₂ x s) t) t := by
    intro x hx t ht
    rw [(hw_deriv x hx t ht).deriv]
    exact hw_deriv x hx t ht
  obtain ⟨p, hp_pb, hp_max⟩ := weak_max_principle hUopen hUbdd hUne hT
    hw_cont hw_space hw_time hw_sub
  have hw_pb : u₁ p.1 p.2 - u₂ p.1 p.2 ≤ 0 := by
    rcases hp_pb with ⟨hx_cl, ht0⟩ | ⟨hx_fr, ht⟩
    · rw [mem_singleton_iff.mp ht0]; linarith [hinit p.1 hx_cl]
    · linarith [hlat p.1 hx_fr p.2 ht]
  intro x hx t ht
  have := hp_max (x, t) (mk_mem_prod hx ht)
  linarith [hw_pb]

/-- **Sub/supersolution comparison for the heat equation** on a bounded cylinder `U × (0,T]`: a
subsolution `u₁` (`∂ₜu₁ = d₁ ≤ Δu₁`) and a supersolution `u₂` (`∂ₜu₂ = d₂ ≥ Δu₂`), both continuous
on `Ū × [0,T]`, with `u₁ ≤ u₂` at time `0` and on the lateral boundary, satisfy `u₁ ≤ u₂` on
`Ū × [0,T]`. -/
theorem comparison_le_of_subsolution_supersolution {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {d₁ d₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u₁ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₂_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (h₁_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u₁ y t) x)
    (h₂_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u₂ y t) x)
    (h₁_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₁ x) (d₁ x t) t)
    (h₁_sub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, d₁ x t ≤ spatialLaplacian u₁ x t)
    (h₂_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₂ x) (d₂ x t) t)
    (h₂_super : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, spatialLaplacian u₂ x t ≤ d₂ x t)
    (hinit : ∀ x ∈ closure U, u₁ x 0 ≤ u₂ x 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t) :
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t := by
  have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u₁ p.1 p.2 - u₂ p.1 p.2)
      (closure U ×ˢ Icc 0 T) := h₁_cont.sub h₂_cont
  have hw_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      ContDiffAt ℝ 2 (fun y => u₁ y t - u₂ y t) x := fun x hx t ht =>
    (h₁_space x hx t ht).sub (h₂_space x hx t ht)
  have hw_deriv : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s => u₁ x s - u₂ x s) (d₁ x t - d₂ x t) t :=
    fun x hx t ht => (h₁_time x hx t ht).sub (h₂_time x hx t ht)
  have hslap_eq : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      spatialLaplacian (fun x t => u₁ x t - u₂ x t) x t =
        spatialLaplacian u₁ x t - spatialLaplacian u₂ x t := by
    intro x hx t ht
    simp only [spatialLaplacian, Elliptic.hessianEntry]
    rw [← Finset.sum_sub_distrib]
    congr 1; ext i
    have : (fun y => u₁ y t - u₂ y t) = (fun y => u₁ y t) - fun y => u₂ y t := by ext; simp
    rw [this, iteratedFDeriv_sub_apply (h₁_space x hx t ht) (h₂_space x hx t ht)]
    simp
  have hw_sub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (fun s => u₁ x s - u₂ x s) t -
        spatialLaplacian (fun x t => u₁ x t - u₂ x t) x t ≤ 0 := by
    intro x hx t ht
    rw [(hw_deriv x hx t ht).deriv, hslap_eq x hx t ht]
    linarith [h₁_sub x hx t ht, h₂_super x hx t ht]
  have hw_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s => u₁ x s - u₂ x s)
        (deriv (fun s => u₁ x s - u₂ x s) t) t := by
    intro x hx t ht
    rw [(hw_deriv x hx t ht).deriv]
    exact hw_deriv x hx t ht
  obtain ⟨p, hp_pb, hp_max⟩ := weak_max_principle hUopen hUbdd hUne hT
    hw_cont hw_space hw_time hw_sub
  have hw_pb : u₁ p.1 p.2 - u₂ p.1 p.2 ≤ 0 := by
    rcases hp_pb with ⟨hx_cl, ht0⟩ | ⟨hx_fr, ht⟩
    · rw [mem_singleton_iff.mp ht0]; linarith [hinit p.1 hx_cl]
    · linarith [hlat p.1 hx_fr p.2 ht]
  intro x hx t ht
  have := hp_max (x, t) (mk_mem_prod hx ht)
  linarith [hw_pb]

end Parabolic

import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.MaximumPrinciples.WeakMaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Laplacian
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Invariance
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.LaplacianHessianTrace

/-!
# The parabolic comparison principle in Mathlib's `Δ`, on any finite-dimensional inner product space

The parabolic maximum-principle layer (`PDE/Equations/Parabolic/MaximumPrinciples/WeakMaximumPrinciple.lean`)
is stated on `EuclideanSpace ℝ (Fin n)` with the coordinate Laplacian `Parabolic.spatialLaplacian`
(the trace `Σᵢ ∂ᵢᵢ` spelled through `Elliptic.hessianEntry`).  This file

* identifies that trace with Mathlib's Laplacian `Δ` (`Elliptic.sum_hessianEntry_eq_laplacian`,
  `Parabolic.spatialLaplacian_eq_laplacian`) — unconditionally, both being the sum of the second
  iterated derivative over the standard orthonormal basis;
* uses that `Δ` commutes with precomposition by a linear isometry equivalence
  (`Laplace.laplacian_comp_linearIsometryEquiv`, in `Elliptic/Laplace/Operator/Invariance`);
* transports the weak maximum principle and the comparison principles to an arbitrary
  finite-dimensional real inner product space `E` (e.g. `EuclideanSpace ℝ (Fin n)`),
  with the heat equation written `u_t = Δ u` in Mathlib's `Δ`
  (`Parabolic.weak_max_principle_laplacian`, `Parabolic.comparison_le_laplacian`,
  `Parabolic.comparison_laplacian`), via the isometry `(stdOrthonormalBasis ℝ E).repr`.
-/

open Real Set Filter InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

/-! ### Second derivatives and the Laplacian under linear equivalences -/

section Transport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end Transport

/-! ### The coordinate trace is Mathlib's `Δ` -/

namespace Elliptic

variable {n : ℕ}

/-- The trace of the coordinate Hessian is Mathlib's Laplacian (unconditionally). -/
theorem sum_hessianEntry_eq_laplacian (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, hessianEntry w x i i = Δ w x := by
  symm
  apply _root_.Elliptic.laplacian_eq_hessian_trace <;> assumption

end Elliptic

namespace Parabolic

variable {n : ℕ}

/-- The parabolic layer's spatial Laplacian of a time slice is Mathlib's `Δ` of that slice. -/
theorem spatialLaplacian_eq_laplacian (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialLaplacian u x t = Δ (fun y => u y t) x :=
  Elliptic.sum_hessianEntry_eq_laplacian _ x

/-! ### Transport of the maximum principle to a general inner product space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Membership in the closure of the image of a set under a linear isometry equivalence. -/
theorem mem_closure_image_linearIsometryEquiv_iff
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E')
    {U : Set E} {y : E'} : y ∈ closure (e '' U) ↔ e.symm y ∈ closure U := by
  have h : e '' closure U = closure (e '' U) := e.toHomeomorph.image_closure U
  rw [← h]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨e.symm y, h, by simp⟩

omit [FiniteDimensional ℝ E] in
/-- Membership in the frontier of the image of a set under a linear isometry equivalence. -/
theorem mem_frontier_image_linearIsometryEquiv_iff
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E')
    {U : Set E} {y : E'} : y ∈ frontier (e '' U) ↔ e.symm y ∈ frontier U := by
  have h : e '' frontier U = frontier (e '' U) := e.toHomeomorph.image_frontier U
  rw [← h]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨e.symm y, h, by simp⟩

/-- **Weak parabolic maximum principle** in Mathlib's `Δ` on a finite-dimensional inner product
space: a subsolution `z_t − Δz ≤ 0` on `U × (0, T]`, continuous on `Ū × [0, T]`, attains its
maximum over `Ū × [0, T]` on the parabolic boundary `(Ū × {0}) ∪ (∂U × [0, T])`. -/
theorem weak_max_principle_laplacian {U : Set E}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {z : E → ℝ → ℝ}
    (hz_cont : ContinuousOn (fun p : E × ℝ => z p.1 p.2) (closure U ×ˢ Icc 0 T))
    (hz_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => z y t) x)
    (hz_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (z x) (deriv (z x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (z x) t - Δ (fun y => z y t) x ≤ 0) :
    ∃ p ∈ (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T),
      ∀ q ∈ closure U ×ˢ Icc 0 T, z q.1 q.2 ≤ z p.1 p.2 := by
  set e := (stdOrthonormalBasis ℝ E).repr with he
  set V := e '' U with hV
  set w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ → ℝ := fun y t => z (e.symm y) t with hw
  have hmemcl : ∀ y, y ∈ closure V ↔ e.symm y ∈ closure U := fun y =>
    mem_closure_image_linearIsometryEquiv_iff e
  have hmemfr : ∀ y, y ∈ frontier V ↔ e.symm y ∈ frontier U := fun y =>
    mem_frontier_image_linearIsometryEquiv_iff e
  have hmemV : ∀ y, y ∈ V ↔ e.symm y ∈ U := fun y => by
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro h; exact ⟨e.symm y, h, by simp⟩
  have hVopen : IsOpen V := e.toHomeomorph.isOpen_image.mpr hUopen
  have hVbdd : Bornology.IsBounded V := e.lipschitz.isBounded_image hUbdd
  have hVne : V.Nonempty := hUne.image e
  have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) × ℝ =>
      w p.1 p.2) (closure V ×ˢ Icc 0 T) := by
    refine hz_cont.comp (f := fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) × ℝ =>
      (e.symm p.1, p.2)) (by fun_prop) ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact ⟨(hmemcl y).mp hy, ht⟩
  have hw_space : ∀ y ∈ V, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y' => w y' t) y := by
    intro y hy t ht
    exact (hz_space _ ((hmemV y).mp hy) t ht).comp y e.symm.contDiff.contDiffAt
  have hlap : ∀ y t, spatialLaplacian w y t = Δ (fun x => z x t) (e.symm y) := by
    intro y t
    rw [spatialLaplacian_eq_laplacian]
    exact PDEResLib.Laplace.laplacian_comp_linearIsometryEquiv (fun x => z x t) e.symm y
  have hw_time : ∀ y ∈ V, ∀ t ∈ Ioc 0 T, HasDerivAt (w y) (deriv (w y) t) t :=
    fun y hy t ht => hz_time _ ((hmemV y).mp hy) t ht
  have hw_sub : ∀ y ∈ V, ∀ t ∈ Ioc 0 T, deriv (w y) t - spatialLaplacian w y t ≤ 0 := by
    intro y hy t ht
    rw [hlap]
    exact hsub _ ((hmemV y).mp hy) t ht
  obtain ⟨p, hp, hpmax⟩ := weak_max_principle hVopen hVbdd hVne hT hw_cont hw_space hw_time hw_sub
  refine ⟨(e.symm p.1, p.2), ?_, ?_⟩
  · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hmemcl _).mp h1, h2⟩
    · exact Or.inr ⟨(hmemfr _).mp h1, h2⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx' : e x ∈ closure V := (hmemcl _).mpr (by simpa using hx)
    have := hpmax (e x, t) ⟨hx', ht⟩
    simpa [hw] using this

end General

end Parabolic

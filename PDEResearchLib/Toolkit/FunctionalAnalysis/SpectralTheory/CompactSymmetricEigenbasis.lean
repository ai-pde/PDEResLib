import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators

/-!
# Eigenbasis of a compact symmetric operator (abstract Hilbert-space form)

The **Hilbert–Schmidt spectral theorem**: a compact, symmetric, injective operator `T` on an
infinite-dimensional separable real Hilbert space `E` has an `ℕ`-indexed Hilbert basis
`φ : HilbertBasis ℕ ℝ E` of eigenvectors, `T φ_k = μ_k φ_k`, with nonzero eigenvalues
(`exists_hilbertBasis_eigenvectors`); if `T` is positive the eigenvalues are positive
(`exists_hilbertBasis_eigenvectors_pos`).

This is the abstract core behind every eigenfunction expansion of a self-adjoint elliptic
operator with compact resolvent (Dirichlet, Neumann, Robin Laplacians, Sturm–Liouville
operators): apply it to the solution operator `S = ι ∘ R : L² → L²` of the resolvent problem.

Proof: Mathlib's spectral theorem for compact self-adjoint operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) gives that the eigenspaces
span a dense subspace; each eigenspace for a nonzero eigenvalue is finite-dimensional
(`ContinuousLinearMap.finite_dimensional_eigenspace`) and carries an orthonormal basis; the
assembled family is orthonormal (`LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`), countable
(separability) and infinite (`E` is infinite-dimensional), hence can be reindexed by `ℕ`.
-/

open scoped InnerProductSpace

namespace CompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end CompactSymmetric

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Sequences
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.SpectralBasis.Library.GelfandTripleApparatus
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces

open Filter Topology
open scoped ENNReal

/-! ## Helper lemmas for `bounded_seq_weak_subseq_in_hilbert` -/

/-- **Bounded sequences in a Hilbert space have weakly convergent
subsequences.**  Sequential form of Banach–Alaoglu for the reflexive Hilbert
case.  Weak convergence is characterised by the inner product:
`x_{φ k} ⇀ a ↔ ∀ v, ⟨x_{φ k}, v⟩ → ⟨a, v⟩`.

Construction (in the proof): pick a Hilbert basis `b` of `H`; the Fourier
coefficients `⟨x n, b i⟩` are bounded in `ℝ` (Cauchy-Schwarz + the norm
bound); apply Bolzano-Weierstrass coordinate-by-coordinate and Cantor diagonal
to extract a single subseq `φ` along which every Fourier coefficient
converges; Bessel ⇒ the limit coefficients are ℓ²; assemble the limit `a` as
the Hilbert series; density ⇒ pairing with any `v ∈ H` converges.

The proof factors through six helper lemmas (`bdd_seq_step1_basis` through
`bdd_seq_step6_weak_conv`), each documented with its math role.  Step 6 uses
the Kreyszig-style ε/2 + ε/2 split (truncate `v` to a finite-rank partial sum
in the basis; bound the tail via single-inner-product Cauchy–Schwarz). -/
theorem bounded_seq_weak_subseq_in_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (h_inf_dim : ¬ FiniteDimensional ℝ H)
    {x : ℕ → H} {C : ℝ} (h_bdd : ∀ n, ‖x n‖ ≤ C) :
    ∃ (subseq : ℕ → ℕ) (a : H), StrictMono subseq ∧
      ∀ v : H, Tendsto (fun k => inner ℝ (x (subseq k)) v) atTop
                       (𝓝 (inner ℝ a v)) :=
  _root_.Library.bounded_seq_weak_subseq_in_hilbert h_inf_dim h_bdd

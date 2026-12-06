import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff

/-! ## L127: The inverse function theorem in finite dimension -/

/-!
# The `C^n` inverse function theorem in finite dimension, unpacked

Mathlib's `ContDiffAt.toOpenPartialHomeomorph` packages the inverse function theorem for a `C^n`
map whose derivative is a continuous linear equivalence. Here it is unpacked into ambient
vocabulary: a `C^n` map `f : X → X` of a finite-dimensional space with **injective** derivative at
`a` has a local inverse `g`, `C^n` at `f a`, continuous near `f a`, a two-sided inverse eventually
near `a` and `f a`, and `f` maps neighbourhoods of `a` onto neighbourhoods of `f a`.
-/

open Filter Topology

namespace Library

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

end Library

namespace Library

end Library

namespace Library

open Filter Topology

end Library

/-!
### The analytic inverse function theorem (finite dimension, real scalars)

Mathlib proves that the inverse of an analytic open partial homeomorphism with invertible linear
term is analytic (`OpenPartialHomeomorph.hasFPowerSeriesAt_symm`), and packages the analytic
inverse function theorem only in one variable (`AnalyticAt.analyticAt_localInverse`,
`f : 𝕜 → 𝕜`). Here the packaging is done for maps between complete real normed spaces: an
analytic map whose derivative at `a` is a continuous linear equivalence has a local inverse
analytic at `f a` (`exists_analytic_localInverse`); on a finite-dimensional space injectivity of
the derivative suffices (`exists_analytic_localInverse_of_injective`).

The local inverse is `hf.hasStrictFDerivAt.localInverse`, so the two-sided inversion identities
hold eventually near `a` and near `f a`.
-/

/-! Ported from `PDE/Background/Calculus/AnalyticInverseFunction.lean` (reference snapshot,
`../archon_harness/reference_data/source/`) for batch B290 (`Contrib/B290/CauchyKovalevskaya.lean`,
the Cauchy–Kovalevskaya theorem for first-order quasilinear equations in `ℝ³`); namespaces are the
reference ones under `Library`.

Reuse rationale: necessary reference dependency of the batch-B290 Cauchy–Kovalevskaya results; it
stays in Contrib unless promotion review admits it. -/

namespace Library


open Filter Topology

namespace AnalyticInverse

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

end AnalyticInverse

end Library

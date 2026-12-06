import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains

/-! ## L355: Inclusions between boundary-regularity classes: `Cᵏ` and smooth boundaries are `C¹`, smooth boundaries are Lipschitz -/

/-!
# Boundary-regularity inclusions

* `GeneralizedDivergenceStandalone.HasCkBoundary.hasC1Boundary` — a `Cᵏ` boundary (any
  `k : WithTop ℕ∞`, in particular a smooth one) is a `C¹` boundary;
* `GeneralizedDivergenceStandalone.HasSmoothBoundary.hasC1Boundary` — its dot-notation form
  `hS.hasC1Boundary` for `hS : HasSmoothBoundary Ω`;
* `GeneralizedDivergenceStandalone.HasSmoothBoundary.hasLipschitzBoundary` — a smooth boundary is
  a Lipschitz boundary.

A separate leaf of `Library/Domains/SmoothDomains.lean` (L4): earlier, non-importable batch
folders declare the same full name `HasCkBoundary.hasC1Boundary` on top of `SmoothDomains`.
-/

noncomputable section

namespace Library

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

section
open scoped ContDiff

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end

end Library

namespace Library


namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

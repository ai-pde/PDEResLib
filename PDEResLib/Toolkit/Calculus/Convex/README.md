# Convex analysis

Results about convex functions on finite-dimensional real inner product spaces, used across the
library. Mathlib's counterpart is `Mathlib/Analysis/Convex/`. Created 2026-12-05 from
`Toolkit/Geometry/ConvexEnvelope.lean` and `Toolkit/OptimalTransport/ConvexAE.lean` (moves only;
declarations unchanged).

```
lake build PDEResLib.Toolkit.Calculus.Convex.All
```

| File | Lines | Contents | Used by |
|---|---|---|---|
| [ConvexEnvelope.lean](ConvexEnvelope.lean) | 179 | convex envelope `convexEnvelope s g` (supremum of affine minorants), slope sets `subdiff`; slopes lemma at contact points `ball_subset_subdiff_contact`; pinching bound `volume_subdiff_ball_le`. The geometric half of the Alexandrov–Bakelman–Pucci estimate | `EllipticRegularity/Foundations/Mechanisms/ABP.lean` |
| [ConvexAE.lean](ConvexAE.lean) | 99 | Rademacher on open sets `ae_differentiableAt_of_locallyLipschitzOn`; `ConvexOn.ae_differentiableAt`; a local subgradient at a point of differentiability is the gradient (`gradient_eq_of_eventually_le`) | `OptimalTransport/Brenier.lean` |
| [Alexandrov.lean](Alexandrov.lean) | 479 | second-order expansions `HasTaylorTwoAt`; subgradients `IsSubgradientAt` and supporting planes; the proximal map; Alexandrov's theorem `ConvexOn.ae_exists_hasTaylorTwoAt` | `EllipticRegularity/Elliptic/FullyNonlinear/` |
| [Semiconvex.lean](Semiconvex.lean) | 235 | Jensen's lemma `exists_mem_ball_forall_le_add_inner`; second-order expansions of semiconvex functions | `EllipticRegularity/Elliptic/FullyNonlinear/` |
| [SupConvolution.lean](SupConvolution.lean) | 131 | sup-convolutions `supConvolution K ε u` over compact sets and their semiconvexity | `EllipticRegularity/Elliptic/FullyNonlinear/` |
| [SupConvolutionContact.lean](SupConvolutionContact.lean) | 192 | contact points of sup-convolutions `exists_supConvolution_contact` (doubling of variables); linear part of a second-order expansion at a contact point | `EllipticRegularity/Elliptic/FullyNonlinear/`, `EllipticRegularity/Parabolic/FullyNonlinear/` |
| [SecondDifferenceBounds.lean](SecondDifferenceBounds.lean) | 438 | second differences `secondDifference w h x`; bounds from almost everywhere second derivatives `le_secondDifference_of_ae_tendsto`; Lipschitz bound of the derivative `norm_sub_le_of_secondDifference` | `EllipticRegularity/Elliptic/FullyNonlinear/` |

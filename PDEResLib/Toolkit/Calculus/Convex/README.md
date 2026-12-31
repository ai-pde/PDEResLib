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
| [ConvexEnvelope.lean](ConvexEnvelope.lean) | 182 | convex envelope `convexEnvelope s g` (supremum of affine minorants), slope sets `subdiff`; slopes lemma at contact points `ball_subset_subdiff_contact`; pinching bound `volume_subdiff_ball_le`. The geometric half of the Alexandrov–Bakelman–Pucci estimate | `EllipticRegularity/Foundations/Mechanisms/ABP.lean` |
| [ConvexAE.lean](ConvexAE.lean) | 100 | Rademacher on open sets `ae_differentiableAt_of_locallyLipschitzOn`; `ConvexOn.ae_differentiableAt`; a local subgradient at a point of differentiability is the gradient (`gradient_eq_of_eventually_le`) | `OptimalTransport/Brenier.lean` |

# Coverage audit: old Sobolev layer → Core (summary, 25 Nov 2026)

Sources: `COVERAGE-A-2026-11-25.{tsv,md}` (Fractional, Embeddings, Traces, Extension) and
`COVERAGE-B-2026-11-25.{tsv,md}` (all other folders, plus Rev). Every ledger row
(`PDEResLib/tools/sobolev-coverage.tsv`) marked headline (`Y`) or definition (`def`) was
classified. Helper rows (`N`) are not required to have counterparts.

## Totals (2,391 rows: 1,542 headline theorems, 849 definitions)

| Status | All rows | Headline theorems |
|---|---|---|
| covered (same or more general) | 1,187 | 954 |
| covered-corollary (one or two lines from Core) | 89 | 82 |
| superseded (old-convention plumbing, not needed) | 784 | 294 |
| deferred (user decision: R13 TimeDependent, R14 `H^{s,p}`, `p ≠ 2`) | 84 | 54 |
| missing | 247 | 158 |

Headline theorems: **66% covered or corollary, 19% superseded, 4% deferred, 10% missing.**

## What is missing, by theme

Estimates: old lines to port; new lines bottom-up → calibrated (1.5–1.9×).

| Theme | Rows | Old lines | New lines |
|---|---|---|---|
| T. Traces (trace operator, W₀ = ker trace, Gauss–Green with traces, trace Poincaré); needs surface measure on graph boundaries and the T design note | 70 | ≈ 5.7k | 3.5–5k → 5–8k |
| E2. Extension operators (W^{1,p} on C¹ domains, Hᵏ on Cᵏ domains, cube/ball) and what waits on them (C² representatives up to the boundary) | 76 | ≈ 4.7k | 2.6–3.7k → 4–6.5k |
| L2. `H^t(Ω) ⋐ W^{s,q}(Ω)` across exponents (13 old regime files → one compact-operator theorem) and the Lyapunov embedding | 36 | ≈ 5.2k | 2–3k → 3–5k |
| D/H/F. Higher-order domain embeddings (k ≥ 2), Hölder/continuity up to the boundary, Lipschitz ⇒ W^{1,∞} | 18 | ≈ 3.0k | 1.1–1.8k → 1.6–3k |
| M1. Band/strip boundary-layer estimates on Lipschitz domains (nothing in Core needs them) | 18 | ≈ 2.0k | 1.0–1.5k → 1.5–2.8k |
| Small items: Ḣˢ completeness modulo polynomials, weak Laplacian on W^{k+2,p}, separability for unbounded Ω, W₀ under diffeomorphisms, Cⁿ(Ū) bounds, Hardy on a ball, gradient interpolation `p > 2`, boundary C² gluing, exercise-level lower bounds | 29 | ≈ 1.9k | 1.3–2k → 2–3.5k |
| **Total** | **247** | **≈ 22.5k** | **≈ 11.5–17k → 17–29k** |

Also not stated but one-line corollaries (wave E1): Rellich, Ehrling, Poincaré–Wirtinger and the critical
embedding on C¹ domains (Cᵏ ⇒ Lipschitz ⇒ cone condition); the bundled W^{k,p} → W^{k,q} map;
H¹₀ → H⁻¹; the explicit 1-D Poincaré constant.

## Findings

- Everything the status notes call done was found; the open items they list are indeed open.
- The ledger under-marks traces: the main trace inequalities (≈ 1.9k lines) are flagged as helpers;
  they are included in theme T.
- Domain theory currently stops at first order, and `HasCkBoundary` is used only for density.
- `Core/MIGRATION-Basic-WeakDerivatives-Classical-Euclidean.md` is stale (its "missing" Euclidean
  rows are now covered by R3 and the mollifier/cube-bound port).
- M4 (separability of `WkpSpace`/`HkZero`/`HkNeg` on unbounded Ω, ~50 lines) is the one gap with live
  demand (Galerkin and the old H⁻¹ users).

## Decisions (user, 25 Nov 2026)

- M1 band/strip boundary-layer estimates: **port** (not superseded).
- Order of the remaining work: (a) E1 C¹-domain corollaries + separability on unbounded Ω (M4);
  (b) E2 extension operators; (c) trace design note (for review), then traces; (d) L2 cross-exponent
  compactness; (e) remaining small items (incl. M1, higher-order/Hölder/Lipschitz ⇒ W^{1,∞}).

## Progress after the audit

- (a) done 25 Nov 2026: E1 C^m-domain corollaries (`Compactness/Lipschitz/CkDomain.lean`, `Embeddings/CkDomain.lean`;
  rows 1157–1164, 2096, 2097, 2125, 2358, 4391, 4392, 4395), H¹₀ → H⁻¹ (`Basic/Dual/Inclusion.lean`; rows 337,
  339, 340), 1-D Poincaré with constant |U| (`Poincare/OneDimensional.lean`; row 4386), separability on
  any open Ω (`Basic/Separable.lean`; rows 353, 354). Rows 22, 31 were already covered by
  `WkpSpace.exponentInclusion` (`Basic/MemWkpDeriv.lean`); the audit missed it.
- (b) E2, first part done 25 Nov 2026: reflection machinery moved to `Domains/Atlas/Reflection.lean`;
  W^{1,p} extension on bounded C¹ domains, all 1 ≤ p ≤ ∞, Banach F (`Extension/{HalfSpace,C1Domain,
  C1DomainSpace}.lean`; rows 3102, 3090, 2766–2767, 2914–2936, 2970–2971, 3005, 2329, B 1156, B 4390).
  Remaining in E2: Hᵏ on Cᵏ domains (rows 2768–2841, 2846–2913, B 1328–1330; running), cube
  extension (rows 3006, 3007, 3021, 3027; user decision pending).
- (b) E2 Hᵏ part done 25 Nov 2026: Babich higher-order reflection and Hᵏ (W^{n,p}, n ≤ k) extension on
  bounded Cᵏ domains, all 1 ≤ p ≤ ∞, Banach F, one operator per order, explicit Lᵖ constants
  (`Extension/{HigherReflection,HigherOrder,CkDomain,CkDomainSpace,Representative}.lean`; rows
  2768–2841, 2846–2913, B 1328–1330). E2 now complete except the cube (rows 3006, 3007, 3021, 3027),
  pending the Lipschitz-extension decision.
- Decisions 25 Nov 2026: Lipschitz W^{1,p} extension approved (bi-Lipschitz invariance first; the
  cube extension, rows 3006/3007/3021/3027, becomes a corollary). Trace design note approved
  (`TRACES-DESIGN-2026-11-25.md`); fractional trace W^{1−1/p,p}(∂Ω) wanted after T3.
- (d) L2 done 25 Nov 2026 (`Fractional/{CrossExponent,CrossExponentCompact,Lyapunov,Morrey,ConeHigherOrder}.lean`,
  1,632 lines): W^{t,p}(Ω) ⊂ W^{s,q}(Ω) and its compactness on bounded Lipschitz domains for all real
  s < t, q ≤ ∞, under the strict Sobolev condition; Lyapunov embedding on any bounded set; fractional
  Morrey; Lᵠ embedding of all orders on cone domains. All 36 L2 rows covered or superseded except the
  endpoint Morrey exponent α = 1 − n/p (rows 3713/3714) → step (e) theme H.
- Lipschitz W^{1,p} extension done 25 Nov 2026 (`Calculus/ChangeOfVariables/{BiLipschitz,Lipschitz,LipschitzSpace}.lean`,
  `Extension/{LipschitzDomain,LipschitzDomainSpace}.lean`, 1,253 lines): Lusin (N) and change of variables for
  injective Lipschitz maps; W^{1,p} invariance under bi-Lipschitz maps with explicit constants; Lipschitz ⇒
  W^{1,p} (all p); W^{1,p} extension on bounded Lipschitz domains (all p, Banach F); cube/box corollaries.
  Rows A 3006, 3007 superseded; A 3021, 3027, 2088, 2109, 2110 covered; A 2111 corollary. E2 now complete.
- M1 done 25 Nov 2026 (`Domains/BoundaryLayer/Cover.lean`, `Traces/BoundaryLayer.lean`, 1,056 lines): all 18
  band/strip rows covered, corollary or superseded; global boundary-layer bound for every δ, Banach F.
- Traces T0, T1 done 25 Nov 2026 (see `TRACES-DESIGN-2026-11-25.md`, Progress); T2 running.
- Traces T2 done 25 Nov 2026 (W₀ = ker trace; Poincaré variants incl. 4R²/n²). T3a/T3b running.
- (e) themes D/H + L2 follow-ups done 25 Nov 2026 (`Embeddings/{ConeHigherOrderInteger,HolderDomain}.lean`,
  `Compactness/Cone/HigherOrderLq.lean`, 1,158 lines): higher-order embeddings on cone domains incl. the
  critical (endpoint) exponent and W^{2,2} ⊂ L^∞ (n ≤ 3); Hölder/Morrey up to the boundary on bounded
  Lipschitz domains incl. the sharp exponent 1 − n/p and C^{i,γ} representatives; integer-target compactness
  on cone domains. Remaining from these themes: rows 3745 and 3746 for θ ≥ 1 (cone-cover Campanato route),
  fractional Hölder endpoint for non-integer t > 1, endpoint cross-exponent for non-integer orders.

- (e) small items done 25 Nov 2026 (8 files, 2,168 lines): M2 (rows 3301, 3309, 3316 covered; 3302, 3310, 3311,
  3314, 3315 superseded by the 21 Nov seminorm-only decision), M3 weak Laplacian (all p), M5 W₀ under affine maps,
  C^k diffeomorphisms and bi-Lipschitz maps, M6 Cⁿ(Ū) bounds, G Hardy on a ball (old constant), P gradient
  interpolation p > 2 (ported with the old, conditional hypothesis), B boundary C² gluing, X singular lower bounds.
  Remaining: rows 3745/3746 for θ ≥ 1 (cone-condition Campanato route; running).
- Rows 3745/3746 done 25 Nov 2026 (`Fractional/Cone/Holder.lean`, 637 lines): fractional Morrey on cone-condition
  domains for all orders (Gagliardo hypothesis), Lipschitz corollary for all orders (row 3746 θ ≥ 1 covered);
  row 3744 superseded by the cone-average lemmas. Row 3745 only partly covered: the old hypothesis
  `HasBallTranslationEstimate` is weaker than a Gagliardo bound — translation-estimate form running.
- Traces T3c done (divergence theorem, Green's identities, tangent cone); T3d running.
- Row 3745 translation form done 25 Nov 2026 (`Fractional/Cone/HolderTranslation.lean`); seminorm results now its
  corollaries; duplicate Lipschitz Hölder theorem moved into `Fractional/Cone/Holder.lean` as a corollary. **Not yet fully
  covered (rows 3745 and 1781):** the Core versions need the translation estimate with a larger room constant
  (3745: L = 8(3+2θ)/θ vs old Λ+2; 1781: L = 8(‖c‖+r)/r) — a stronger hypothesis than the old one. Fixed-axis
  variants with the old constants running.

- Traces T3d done 25 Nov 2026 — theme T complete (all rows covered, corollary or superseded).
- Rows 3745 and 1781 fully covered 25 Nov 2026 (`Fractional/Cone/FixedAxis.lean`): fixed-axis variants with exactly the
  old room constant Λ + 2, and weaker other hypotheses (no boundedness/measurability/openness; q = ∞ allowed;
  Banach G). **All audit rows are now covered, corollaries, superseded or deferred.**

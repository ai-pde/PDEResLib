# Coercivity in the non-isotropic norm

Alexandre–Morimoto–Ukai–Xu–Yang, *The Boltzmann equation without angular cutoff in the whole
space: I, Global existence for soft potential*, J. Funct. Anal. 262 (2012), 915–1010 (AMUXY),
Theorem 1.1 and the lower bound of (2.2): on the microscopic part `(I − P)g`, the dissipation
`linearizedDirichletForm K g` is equivalent to the non-isotropic energy `|||(I − P)g|||²` and
controls the `H^s_{γ/2}` and `L²_{s+γ/2}` norms. Dimension three, `0 < s < 1`, `γ > −3`. The
absorption step uses the weighted coercivity of Mouhot–Strain in `../WeightedCoercivity`. Design
note: `Design-Note/Foundation/B3.md`.

| File | Content |
|---|---|
| `DirichletForm` | single-particle form; `(Lg, g)` as perturbation pairings; upper bound of Prop. 2.1 |
| `ParticleLower` | `|||g|||²` by the single-particle form and the Maxwellian difference, (2.17) |
| `AngularLimit` | removal of the angular cutoff by Fatou's lemma |
| `MixedPairing` | pre/post symmetrization of the mixed pairing (gain minus loss) |
| `PowerCancellation` | cancellation lemma for the kinetic power |
| `GaussianRemainder` | Maxwellian convolution of `|v − w|^γ`; even Gaussian remainder, Lemma 2.15 |
| `MixedGaussianEstimate` | integrated even Gaussian remainder |
| `MixedCancellation` | mixed pairing = even remainder + cancellation-kernel pairing |
| `CancellationEstimate` | weighted bound of the cancellation-kernel pairing |
| `CutoffIntegrability` | integrability of the cutoff gain/loss factors for finite weighted moments |
| `LowerBound` | Prop. 2.16 form: `|||g|||² ≤ 4 (Lg, g) + B ‖g‖²_{L²_{s+γ/2}}` for measurable `g` |
| `Absorption` | AMUXY angular bound → Mouhot–Strain grazing bound; B2 weighted estimate |
| `Sobolev` | lower bound of Prop. 2.2 on Schwartz inputs |
| `SchwartzProjection` | `(I − P)` on the Schwartz class |
| `Coercivity` | absorption of the defect on the Schwartz core |
| `Main` | Theorem 1.1 with the lower bound of (2.2) on the Schwartz core |
| `FormDomain` | Theorem 1.1 with the `L²_{s+γ/2}` bound for measurable `g ∈ L²` |

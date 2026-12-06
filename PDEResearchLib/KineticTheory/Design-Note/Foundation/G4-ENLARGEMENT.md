# G4 for Alonso–Morimoto–Sun–Yang

Section 4.2 of [11] uses Gualdani–Mischler–Mouhot, Theorem 2.1 and Remark
2.2(1). The bounded part of the decomposition maps the large space into
the small space directly, so the application uses one resolvent factor.
The operator `B` below denotes the generator of the dissipative part,
which is written as `−B` in [11]. Corollary 4.2 also needs decay on
the complement of the equilibrium modes.

- `SpectralTheory/Enlargement.lean` gives the one-step resolvent formula
  and equality of the spectra in the right half-plane. It allows a
  countable exceptional set, as in [11, §4.1]. The proof initializes at
  a point on a real ray where the perturbation of the dissipative
  resolvent has norm below one, then uses analytic uniqueness.
- The same module identifies the enlarged Riesz subspace with the
  image of the reference Riesz subspace and transfers its finite
  dimension and eigenvectors. The analytic dissipative resolvent
  contribution has zero contour integral.
- `Semigroup/Stability/Enlargement.lean` obtains the resolvent
  hypotheses from a dissipative semigroup bound. Its decay theorem
  uses one Duhamel integral and preserves the reference decay exponent
  whenever it is strictly above the dissipative growth bound.
- The same module derives semigroup generation from closedness,
  dissipativity and a sufficiently large real reference resolvent
  point. Its range contains the dense reference space, and the
  dissipativity estimate bounds the inverse on the closed graph.
  Lumer–Phillips and bounded perturbation then give the two generators
  and the original dissipative growth bound.

The Boltzmann specialization still needs the hypotheses on the concrete
operators. These include the reference spectral localization in
Theorem 4.2, the numerical range bound in Theorem 4.3, the closedness
and domain compatibility of the realizations, and the cross-space
bound in Proposition 4.8. The abstract argument supplies the
range condition from these inputs.

## Relative compactness in §4.1

`SpectralTheory/RelativeCompact.lean` proves the spectral conclusion of
the Kato argument used in Proposition 4.5. A compact map on the graph
of the reference operator factors through a bounded compact map on
the ambient space using one reference resolvent. Analytic Fredholm
theory then gives a countable set of isolated eigenvalues in the
connected open reference resolvent region. The assumption at one
point is absence of a perturbed eigenvalue, which suffices by the
compact Fredholm alternative.

On an isolating contour the resolvent difference is compact. The
reference resolvent has zero contour integral, so the perturbed Riesz
projection is a compact idempotent and has finite rank. The compact
operator integral and projection lemmas are shared with
`SpectralTheory/QuasiCompact.lean`.

The Boltzmann application must still verify the compactness in Lemma
4.1, the reference resolvent region, and the common regular point.
The abstract Calderón–Vaillancourt estimate for §5 is now in Toolkit.
The separate Boltzmann symbol verification is recorded in
`Foundation/G4-CORDES.md`.

The full `lake build PDEResLib` passed all 5,228 jobs. The relative
compactness audit covered seven declarations, including the existing
quasi-compact Riesz projection result. The earlier enlargement
audit covered 20 public declarations. Both found only standard
Lean axioms. See `Foundation/statements/G4.tsv` and
`Foundation/statements/G4-KATO.tsv`.

See [Proposition 4.5 of [11]](https://arxiv.org/pdf/1812.05299#page=24),
[§4.2 of [11]](https://arxiv.org/pdf/1812.05299#page=25), and
[Gualdani–Mischler–Mouhot, §2](https://arxiv.org/pdf/1006.5523#page=8).

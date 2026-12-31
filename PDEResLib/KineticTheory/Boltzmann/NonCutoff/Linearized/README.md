# Linearized operator (non-cutoff)

Coercivity of the linearized Boltzmann operator without angular cutoff, following Mouhot–Strain,
*Spectral gap and coercivity estimates for linearized Boltzmann collision operators without angular
cutoff*, J. Math. Pures Appl. 87 (2007), §4. The kernel-general Dirichlet form is in
`../../Operator/LinearizedDirichletForm`, the bounded model in `../../Cutoff/Linearized/`.

| File | Content |
|---|---|
| `SmallDisplacement/` | the small-displacement model form: frequencies, splitting, annular and cross-loss terms |
| `WeightedCoercivity/NullSpace` | zero model form forces `g/√M` to be a collision invariant (almost everywhere) |
| `WeightedCoercivity/CollisionDifferenceMap` | the model collision difference as a bounded map on velocity L² |
| `WeightedCoercivity/CompactError` | weighted coercivity up to a compact error |
| `WeightedCoercivity/WeightedCoercivity` | weighted coercivity on the complement of the macroscopic projection |
| `TripleNormCoercivity/` | AMUXY JFA (2012), Thm 1.1: dissipation ≃ non-isotropic norm of `(I − P)g`, lower (2.2) |

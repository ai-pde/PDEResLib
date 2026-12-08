# Non-cutoff Boltzmann operator

Kernels without angular cutoff: kernel classes, the weak form, Bobylev's formula, the cancellation
lemma, the non-isotropic norm and the trilinear upper bounds for `⟨Q(g, h), f⟩`. Imports only go
downward in the following layers.

| Layer | Folder | Content |
|---|---|---|
| 1 | `Basic`, `AngularKernel/` | non-cutoff kernels; tail bounds, angular and segment moments, momentum transfer |
| 1 | `WeakForm/` | signed weak form, Schwartz truncation, separated weak form |
| 1 | `KineticBlocks/` | dyadic blocks of the kinetic factor `\|z\|^γ` and their Fourier estimates |
| 1 | `BobylevFormula/` | Bobylev's formula, Maxwellian case, kinetic factor, frequency localization |
| 1 | `CancellationLemma/` | cancellation lemma (ADVW) and its multiplier/pairing forms |
| 2 | `NonIsotropicNorm/` | triple norm, collision energies, Carleman representation, Maxwellian backgrounds |
| 3 | `TrilinearEstimates/DyadicMethod/` | dyadic decomposition method for the trilinear bounds |
| 4 | `../Papers/*` | arguments used by one paper only |
| 5 | `TrilinearEstimates/` | headline trilinear theorems |
| 5 | `Linearized/` | Mouhot–Strain (2007) coercivity of the linearized operator (null space, weighted coercivity); AMUXY (2012) Thm 1.1 in `Linearized/TripleNormCoercivity/` |

Layer 0 is the cutoff-independent foundation in `Equations/Boltzmann/` (`Basic`, `WeakForm`, `Conservation`,
`CollisionAdjoint`, `LinearizedDirichletForm`, `CollisionGeometry/`, `Cutoff/`, the latter including
`Cutoff/Linearized/`, the compact gain part of a bounded model kernel). One documented exception:
the foundation `Equations/Boltzmann/WeakForm` (weak form in cancellation form) uses the angular truncation
defined in `CancellationLemma/Cancellation`, which itself imports only `CollisionGeometry/Geometry`
and Toolkit.

`KineticBlocks/` sits in layer 1 because `BobylevFormula/FrequencyLocalization` and
`CancellationLemma/CancellationMultiplier` use it.

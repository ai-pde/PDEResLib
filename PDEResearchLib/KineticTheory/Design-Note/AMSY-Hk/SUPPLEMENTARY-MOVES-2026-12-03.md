# AMSY-Hk Supplementary, first pass (2026-12-03): file moves

Final state after a correction: the first scan missed imports written over two lines and moved
27 files; 14 of them are imported by the Thm 1.2 code and were moved back the same evening.
Kept in `Supplementary/` (13 files, about 2.9k lines):

| Old | New |
|---|---|
| `Coercivity/WeightedSpatial.lean` | `Supplementary/Energy/WeightedSpatial.lean` |
| `Energy/CollisionDifferenceBound.lean` | `Supplementary/Energy/CollisionDifferenceBound.lean` |
| `Energy/CutoffLimit.lean` | `Supplementary/Energy/CutoffLimit.lean` |
| `Energy/SpatialCommutator.lean` | `Supplementary/Energy/SpatialCommutator.lean` |
| `Energy/SpatialVelocityDissipation.lean` | `Supplementary/Energy/SpatialVelocityDissipation.lean` |
| `Existence/AdjointSource.lean` | `Supplementary/Energy/AdjointSource.lean` |
| `Existence/ViscousDuality.lean` | `Supplementary/Energy/ViscousDuality.lean` |
| `Spectral/DMS/Enlargement.lean` | `Supplementary/Spectral/Enlargement.lean` |
| `Spectral/GrazingCommutator.lean` | `Supplementary/Spectral/GrazingCommutator.lean` |
| `Spectral/GaussianSpectrum/EssentialSpectrum.lean` | `Supplementary/Spectral/EssentialSpectrum.lean` |
| `Spectral/GaussianSpectrum/NullSpace.lean` | `Supplementary/Spectral/NullSpace.lean` |
| `Spectral/WeightedDissipation/Dissipativity.lean` | `Supplementary/Spectral/Dissipativity.lean` |
| `Spectral/WeightedDissipation/FormDomain.lean` | `Supplementary/Spectral/FormDomain.lean` |

Rule: a file moves only if no file of the Thm 1.1 / Thm 1.2 code (closure of `Existence/Local*`,
`Existence/Global*`) imports it, imports parsed over multiple lines. Main code never imports
`Supplementary/`.

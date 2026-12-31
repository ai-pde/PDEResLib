# Trilinear estimates for Q (non-cutoff)

Upper bounds for `⟨Q(g, h), f⟩`.

| File | Result |
|---|---|
| `MainEstimates/WeightedCollision` | He (2018), §2.3: velocity summation of the weighted trilinear estimates on the Schwartz core |
| `MainEstimates/SharpUpperBound` | He (2018), Theorem 1.1, on the real Schwartz core |
| `MainEstimates/Extension` | He (2018), Theorem 1.1, extended to the weighted Sobolev input spaces |
| `MainEstimates/SoftPotentials` | AMUXY, ARMA 2011, Proposition 2.9: unweighted bounds below He's threshold |
| `MainEstimates/PerturbativeExtension` | AMUXY, JFA 2012, Theorem 1.2: perturbative pairing in the energy space |

`DyadicMethod/` is the shared proof machinery (He's dyadic decomposition), used by all three
results:

| Subfolder | Role |
|---|---|
| `Decompositions/` | velocity and frequency decompositions, regrouping of the weak form |
| `SeparatedInput/` | separated frequencies, input-difference term (He, Lemma 2.1, `D₁`) |
| `SeparatedBlocks/` | separated frequencies, cancellation term and blocks (He, Lemma 2.1, `D₂`) |
| `SmallOutput/` | small output frequency (He, Lemma 2.2) |
| `Assembly/` | comparable frequencies and summation (He, Lemma 2.3, (2.14)–(2.15)) |
| `Calculations/` | dyadic sums and window calculations used by the assembly |

`GaussianLocalization/` contains the kernel-independent Gaussian and
kinetic estimates used in the perturbative bounds. It includes Gaussian
redistribution, square-integral bounds for localized collision differences,
regularized kinetic powers and the local Hardy estimate for the singular
kinetic factor.

Arguments used by one paper only are in `Equations/Boltzmann/Papers/`.

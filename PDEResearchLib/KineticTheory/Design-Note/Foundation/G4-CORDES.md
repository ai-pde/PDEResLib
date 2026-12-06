# Cordes's left-quantization estimate

The G4 target is Cordes's finite-derivative estimate for left quantization
in three velocity dimensions. The symbol bound uses two derivatives in
each variable, including mixed derivatives. The downstream application
is the commutator after equation (5.57) of [11].

Localize the position and frequency variables separately with fixed
smooth windows. Plancherel bounds the Fourier transform of each
localized symbol with a quadratic weight in each dual variable.
Cauchy–Schwarz against the reciprocal weights separates the two
localized input norms. A second integration then uses Plancherel and
translation invariance. The localized symbol can be taken smooth and
compactly supported in both variables for the Fourier calculation.

References are [Cordes, Theorem B₂′](https://www.sciencedirect.com/science/article/pii/0022123675900208)
and [the application in [11]](https://arxiv.org/pdf/1812.05299#page=55).

## Formalized statement

`PDEResLib.exists_bounded_leftQuantization` gives a constant depending
only on the ambient space in dimensions at most three. For every smooth
symbol with a uniform bound `M` on the derivatives through order two in
each block, it gives a bounded complex-linear operator on `L²` with
operator norm at most `C * M`. On Schwartz inputs the operator agrees
almost everywhere with the left-quantization Fourier integral.
The derivative bounds include the symbol itself and mixed derivatives
with up to two position and two frequency derivatives. Smoothness is
used to run the localization proof on Schwartz symbols.

The proof uses compactly supported windows, a two-block Helmholtz
identity, the global short-time Plancherel identity, and a mixed-kernel
Cauchy–Schwarz estimate. The symbol itself is allowed to have unbounded
support. Riesz representation identifies the bounded pairing with the
Fourier integral, and density gives the extension to `L²`.

The statement log is `Foundation/statements/G4-CORDES.tsv`. Applying the
theorem to [11] still requires identifying the symbol after (5.57) and
checking its symbol bounds.

## Verification

`lake build PDEResLib` passed all 5,235 jobs. The axiom audit of 45
public declarations found only Lean's standard axioms. The batch added
1,319 Lean lines across five new modules and the short-time Fourier
module. That count includes imports, comments, and blank lines.

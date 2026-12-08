import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import PDEBlueprint.Statements

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "PDEResLib blueprint" =>

# De Giorgi iteration

The level–radius argument reduces vanishing on an inner ball to decay of a sequence.

:::theorem "fast-convergence"
{pdeStatement "EllipticRegularity.tendsto_zero_of_recurrence"}
:::

:::proof "fast-convergence"
The smallness threshold balances the geometric growth against the superlinear power of the
previous term. Iteration gives a geometric upper bound tending to zero.
:::

:::theorem "level-radius"
Under the level–radius iteration hypotheses, the energy vanishes at the limiting level and inner radius.
:::

:::proof "level-radius"
Choose increasing levels and decreasing radii. Applying {uses "fast-convergence"}[] to the
resulting sequence gives convergence to zero. Monotonicity bounds the energy at the limiting
level and inner radius by every term of this sequence.
:::

{blueprint_graph}

# References

{pdeBibliography}

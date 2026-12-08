import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.EnergyCombination

/-!
# AMUXY JFA energy combination

The global energy estimate of Section 6.1 (p. 999) takes a linear combination of the interaction
estimate (6.8) and the microscopic energy estimate (6.9), with the modified energy
`ℰ_N = C₁ E_N − C₂ ∑_{|α|≤N−1} (…)`, equivalent to `E_N` for a suitable choice of `C₁, C₂`. The
algebra of this combination is proved once, for all macro–micro energy methods, in
`MacroMicro/EnergyCombination`. This file re-exports it under the paper's namespace.

## Main results

* `macroMicro_modifiedEnergy_comparable`: `E/2 ≤ E + δ I ≤ 3E/2` when `|I| ≤ K E` and `δ K ≤ 1/2`.
* `exists_macroMicro_energy_combination`: the choice of `δ` that makes the combined inequality
  dissipative at small energy (Proposition 6.5).
-/

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The modified energy `E + δ I` is comparable to the energy `E`: if `|I| ≤ K E` and `δ K E ≤ E/2`,
then `E/2 ≤ E + δ I ≤ 3E/2`. This is the equivalence `c₁ E_N ≤ ℰ_N ≤ c₂ E_N` on p. 999. -/
alias macroMicro_modifiedEnergy_comparable := KineticTheory.Boltzmann.macroMicro_modifiedEnergy_comparable

/-- The combination of (6.8) and (6.9): for a small weight `δ` and small energy, the sum of the
microscopic energy inequality and `δ` times the interaction inequality controls both dissipations,
which gives `d/dt ℰ_N + c D_N ≤ 0` as in Proposition 6.5. -/
alias exists_macroMicro_energy_combination := KineticTheory.Boltzmann.exists_macroMicro_energy_combination

end KineticTheory.Boltzmann.AMUXY.JFA

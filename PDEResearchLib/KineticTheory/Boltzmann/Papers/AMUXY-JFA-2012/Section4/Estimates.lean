import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.DifferentiatedParticleCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.MixedFormExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.SpatialMixedForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.PureDissipationTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PureWeightedTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionDerivative

/-!
# Estimates from Section 4 used in the whole-space existence arguments

This umbrella module imports the Section 4 results (pp. 973–984 of the paper) that the local and
global existence proofs of Sections 5 and 6 use:

* the weighted coercivity of the first linearized operator, Proposition 4.8, with its differentiated
  form (`Coercivity/DifferentiatedParticleCoercivity`);
* the integrated coercivity (4.2) of Lemma 4.1 (`Coercivity/MacroProjectionEnergy`);
* the bilinear estimates of Propositions 4.3 and 4.6 for the mixed and spatial derivatives of `Γ`
  (`MixedPhase/`, `Spatial/`, `WeightedForm/`).
-/

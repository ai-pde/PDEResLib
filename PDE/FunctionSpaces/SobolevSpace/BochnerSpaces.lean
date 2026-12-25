import PDE.FunctionSpaces.SobolevSpace.GelfandTriple

/-!
# Bochner spaces used by weak parabolic solutions

The underlying abbreviations are defined by `HkSpaces`. This module caches the principal
Hilbert-space instances at their public type heads so downstream Galerkin proofs do not
repeatedly elaborate the Sobolev and dual towers.
-/

open MeasureTheory ENNReal Filter Topology

noncomputable instance instNormedAddCommGroupL2TH10U {d : ℕ+} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} {T : ℝ} : NormedAddCommGroup (L2TH10U d U hU T) := inferInstance

noncomputable instance instInnerProductSpaceL2TH10U {d : ℕ+} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} {T : ℝ} : InnerProductSpace ℝ (L2TH10U d U hU T) := inferInstance

noncomputable instance instCompleteSpaceL2TH10U {d : ℕ+} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} {T : ℝ} : CompleteSpace (L2TH10U d U hU T) := inferInstance

noncomputable instance instNormedAddCommGroupL2TH10U_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ} :
    NormedAddCommGroup (L2TH10U_dual d U hU T) := inferInstance

noncomputable instance instInnerProductSpaceL2TH10U_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ} :
    InnerProductSpace ℝ (L2TH10U_dual d U hU T) := inferInstance

noncomputable instance instCompleteSpaceL2TH10U_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ} :
    CompleteSpace (L2TH10U_dual d U hU T) := inferInstance

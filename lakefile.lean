import Lake
open Lake DSL
deriving instance Lean.ToExpr for Glob

package PDEResearchLib

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.0-rc1"

/-- Expand the directory path leading to the frozen archive. Sibling directories
use ordinary recursive Lake globs so every source in those topics is built. -/
private def activeGlobs (dir : System.FilePath) (mod : Lean.Name)
    (archivePath : List String) : IO (Array Glob) := do
  match archivePath with
  | [] => return #[]
  | next :: rest =>
    let mut globs := #[]
    for entry in (← dir.readDir) do
      let name := entry.fileName
      if ← entry.path.isDir then
        let child := mod.str name
        if name == next then
          globs := globs ++ (← activeGlobs entry.path child rest)
        else
          globs := globs.push (.submodules child)
      else if entry.path.extension == some "lean" then
        globs := globs.push (.one (mod.str entry.path.fileStem.get!))
    return globs

-- Each entry is a buildable tip of the frozen archive. Together their imports
-- cover its 40 buildable modules. The remaining 59 sources are retained in place.
private def archiveTips : Array Lean.Name := #[
  `Energy.AdjointSource, `Energy.CollisionDifferenceBound, `Energy.CollisionProfiles,
  `Energy.CutoffLimit, `Energy.WeightedCoercivity, `Existence.GlobalGaussianKernel,
  `Existence.NonNegativity, `Spectral.Dissipativity, `Spectral.Enlargement,
  `Spectral.FormDomain, `Spectral.GaussianSpectrum.FormUpperBound,
  `Spectral.GaussianSpectrum.Weyl, `Spectral.GrazingCommutator, `Spectral.NullSpace,
  `UpperBounds.SpatialCollisionJetExtension
]

@[default_target]
lean_lib PDEResearchLib where
  globs := (run_io do
    activeGlobs (__dir__ / "PDEResearchLib") `PDEResearchLib
      ["KineticTheory", "Boltzmann", "Papers", "AMSY-Hk", "Supplementary"]) ++
    archiveTips.map fun tip =>
      .one (`PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary ++ tip)

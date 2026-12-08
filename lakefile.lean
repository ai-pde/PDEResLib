import Lake
open Lake DSL

package PDEResearchLib

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.0-rc1"

@[default_target]
lean_lib PDEResearchLib where
  globs := #[.submodules `PDEResearchLib]

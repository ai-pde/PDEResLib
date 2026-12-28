import Lake
open Lake DSL

package PDEResLib where
  -- These files do not use the module system. Without this option Lake repeats one warning per
  -- Mathlib import through all dependent files, and the logs grow until Lake crashes.
  allowNonModules := true

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib PDEResLib where
  globs := #[.submodules `PDEResLib]

-- Original PDE modules used by the undergraduate and graduate demos.
-- Not a default target until these files are ported to Lean v4.37.
lean_lib PDE where
  globs := #[.submodules `PDE]

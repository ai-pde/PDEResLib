import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"40b1e569b776503a182d0add30530d21d5bf93ff"

package PDEBlueprint where
  fixedToolchain := true
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩, ⟨`weak.verso.blueprint.project, "PDEBlueprint"⟩,
    ⟨`weak.verso.blueprint.policies, "[]"⟩]

@[default_target]
lean_lib PDEBlueprint where

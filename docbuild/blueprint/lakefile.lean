import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"158d4c997a8df80c3dc0c9e69f9c8ad768599518"
package PDEBlueprint where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩, ⟨`weak.verso.blueprint.project, "PDEBlueprint"⟩]

@[default_target]
lean_lib PDEBlueprint where

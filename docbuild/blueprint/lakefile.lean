import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"e0d667222e8222ac4bfd74780f69a2e89cd4655f"
require «verso-slides» from git "https://github.com/leanprover/verso-slides"@"e65ed1fcbe0bfa8ee94b4a267a01075f41983343"
require proofwidgets from git "https://github.com/leanprover-community/ProofWidgets4"@"b1436dc749e722c9920036b52cdc43b3451d0b69"
require verso from git "https://github.com/leanprover/verso.git"@"6af30619664960f9c816b27157dff3ceb1500dcf"

package PDEBlueprint where
  fixedToolchain := true
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩, ⟨`weak.verso.blueprint.project, "PDEBlueprint"⟩]

@[default_target]
lean_lib PDEBlueprint where

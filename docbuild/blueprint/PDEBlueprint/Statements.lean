import VersoBlueprint.Docstring.Manual
import PDEBlueprint.Generated

open Lean Verso Doc Elab ArgParse

open Verso.Genre Manual

-- HTML pages use a shared base in blueprint/. The PDF is served one directory higher.
block_extension Block.pdeMarkdown where
  traverse := fun _ _ _ => pure none
  toHtml := some <| fun _ go _ _ contents => go (.concat contents)
  toTeX := some <| fun _ go _ _ contents => do
    let rendered ← go (.concat contents)
    pure <| .raw (rendered.asString.replace "\\href{../api/" "\\href{api/")


def statementBlock (markdown : String) : Verso.Doc.Block Manual :=
  .other Block.pdeMarkdown (Informal.Docstring.manualBlocks (.inl markdown))

structure PDEStatementConfig where
  name : String

instance : FromArgs PDEStatementConfig DocElabM where
  fromArgs := PDEStatementConfig.mk <$> .positional `name .string

@[block_command]
meta def pdeStatement : BlockCommandOf PDEStatementConfig := fun cfg => do
  let some (_, markdown) := pdeStatements.find? (·.1 == cfg.name)
    | throwError "Declaration is missing from the public API catalog: {cfg.name}"
  `(statementBlock $(quote markdown))

@[block_command]
meta def pdeBibliography : BlockCommandOf Unit := fun _ =>
  `(Verso.Doc.Block.concat (Informal.Docstring.manualBlocks (.inl $(quote pdeReferences))))

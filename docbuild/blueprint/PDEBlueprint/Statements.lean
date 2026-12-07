import VersoManual.Markdown
import VersoManual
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


private meta def markdownBlocks (source : String) : DocElabM (Array Term) := do
  let some doc := MD4Lean.parse source MD4Lean.MD_FLAG_LATEXMATHSPANS
    | throwError "Could not parse blueprint Markdown"
  doc.blocks.mapM fun block =>
    Markdown.blockFromMarkdown block Markdown.strongEmphHeaders

structure PDEStatementConfig where
  name : String

instance : FromArgs PDEStatementConfig DocElabM where
  fromArgs := PDEStatementConfig.mk <$> .positional `name .string

@[block_command]
meta def pdeStatement : BlockCommandOf PDEStatementConfig := fun cfg => do
  let some (_, markdown) := pdeStatements.find? (·.1 == cfg.name)
    | throwError "Declaration is missing from the public API catalog: {cfg.name}"
  ``(Verso.Doc.Block.other Block.pdeMarkdown #[$[$(← markdownBlocks markdown)],*])

@[block_command]
meta def pdeBibliography : BlockCommandOf Unit := fun _ => do
  ``(Verso.Doc.Block.concat #[$[$(← markdownBlocks pdeReferences)],*])

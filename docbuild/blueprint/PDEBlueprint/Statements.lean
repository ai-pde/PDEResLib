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
    let rendered := Verso.Output.TeX.seq ((← contents.mapM go).toList.intersperse .paragraphBreak).toArray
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

block_extension Block.pdeTopic (label path : String) where
  data := toJson (label, path)
  traverse _ _ _ := pure none
  toHtml := open Verso.Output.Html in some fun _ go _ data contents => do
    let .ok (label, path) := fromJson? (α := String × String) data
      | reportError "Invalid PDE topic" *> pure .empty
    pure {{ <details class="pde-topic" id={{path.replace " " "-"}} data-topic={{path}}>
      <summary>{{label}}</summary><div style="margin-inline-start: 1.25em">{{← contents.mapM go}}</div>
    </details> }}
  toTeX := some fun _ go _ data contents => do
    let .ok (_, path) := fromJson? (α := String × String) data | return .empty
    return .seq #[.raw "\\par\\medskip\\noindent\\textbf{", .text (path.replace "/" " / "),
      .raw "}\\par\n", .seq ((← contents.mapM go).toList.intersperse .paragraphBreak).toArray]

private meta partial def topicBlock (parent : String) (topic : Json) : DocElabM Term := do
  let label : String ← ofExcept <| topic.getObjValAs? String "label"
  let desc ← ofExcept <| topic.getObjValAs? String "description"
  let path := if parent.isEmpty then label else parent ++ "/" ++ label
  let mut body ← markdownBlocks desc
  for name in (topic.getObjValAs? (Array String) "declarations").toOption.getD #[] do
    let some (_, md) := pdeStatements.find? (·.1 == name)
      | throwError "Missing API declaration {name} for {path}"
    body := body.push (← ``(Verso.Doc.Block.other Block.pdeMarkdown #[$[$(← markdownBlocks md)],*]))
  for child in (topic.getObjValAs? (Array Json) "children").toOption.getD #[] do
    body := body.push (← topicBlock path child)
  ``(Verso.Doc.Block.other (Block.pdeTopic $(quote label) $(quote path)) #[$[$body],*])

@[block_command]
meta def pdeTopicTree : BlockCommandOf Unit := fun _ => do
  let topics ← ofExcept <| Json.parse pdeTopicsJson >>= Json.getArr?
  let blocks ← topics.mapM (topicBlock "")
  ``(Verso.Doc.Block.concat #[$[$blocks],*])

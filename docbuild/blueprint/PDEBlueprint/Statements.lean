import VersoBlueprint
import VersoManual.Markdown
import VersoManual
import PDEBlueprint.Generated

open Lean Verso Doc Elab ArgParse

open Verso.Genre Manual

-- HTML pages use a shared base in blueprint/. The PDF is served one directory higher.
block_extension Block.pdeMarkdown where
  traverse := fun _ _ _ ↦ pure none
  toHtml := some <| fun _ go _ _ contents ↦ go (.concat contents)
  toTeX := some <| fun _ go _ _ contents ↦ do
    let rendered := Verso.Output.TeX.seq ((← contents.mapM go).toList.intersperse .paragraphBreak).toArray
    pure <| .raw (rendered.asString.replace "\\href{../api/" "\\href{api/")


private meta def markdownBlocks (source : String) : DocElabM (Array Term) := do
  let some doc := MD4Lean.parse source MD4Lean.MD_FLAG_LATEXMATHSPANS
    | throwError "Could not parse blueprint Markdown"
  doc.blocks.mapM fun block ↦
    Markdown.blockFromMarkdown block Markdown.strongEmphHeaders

structure PDEStatementConfig where
  name : String

instance : FromArgs PDEStatementConfig DocElabM where
  fromArgs := PDEStatementConfig.mk <$> .positional `name .string

@[block_command]
meta def pdeStatement : BlockCommandOf PDEStatementConfig := fun cfg ↦ do
  let some (_, markdown) := pdeStatements.find? (·.1 == cfg.name)
    | throwError "Declaration is missing from the public API catalog: {cfg.name}"
  ``(Verso.Doc.Block.other Block.pdeMarkdown #[$[$(← markdownBlocks markdown)],*])

@[block_command]
meta def pdeBibliography : BlockCommandOf Unit := fun _ ↦ do
  ``(Verso.Doc.Block.concat #[$[$(← markdownBlocks pdeReferences)],*])

block_extension Block.pdeTopic (label path : String) where
  extraJs := [include_str "TopicFolding.js"]
  data := toJson (label, path)
  traverse _ _ _ := pure none
  toHtml := open Verso.Output.Html in some fun _ go _ data contents ↦ do
    let .ok (label, path) := fromJson? (α := String × String) data
      | reportError "Invalid PDE topic" *> pure .empty
    pure {{ <details class="pde-topic" id={{path.replace " " "-"}} data-topic={{path}}>
      <summary>{{label}}</summary><div style="margin-inline-start: 1.25em">{{← contents.mapM go}}</div>
    </details> }}
  toTeX := some fun _ go _ data contents ↦ do
    let .ok (_, path) := fromJson? (α := String × String) data | return .empty
    return .seq #[.raw "\\par\\medskip\\noindent\\textbf{", .text (path.replace "/" " / "),
      .raw "}\\par\n", .seq ((← contents.mapM go).toList.intersperse .paragraphBreak).toArray]

@[block_command]
meta def pdeTopicIntro : BlockCommandOf PDEStatementConfig := fun cfg ↦ do
  ``(Verso.Doc.Block.concat #[$[$(← markdownBlocks cfg.name)],*])

private meta partial def topicLabels (topic : Json) : List String :=
  let children := (topic.getObjValAs? (Array Json) "children").toOption.getD #[]
  ((topic.getObjValAs? String "label").toOption.getD "") :: children.toList.flatMap topicLabels

private meta partial def topicBlock (labels : List String) (parent parentLabel : String)
    (topic : Json) : DocElabM Term := do
  let label : String ← ofExcept <| topic.getObjValAs? String "label"
  let desc ← ofExcept <| topic.getObjValAs? String "description"
  let path := if parent.isEmpty then label else parent ++ "/" ++ label
  let graphLabel := if labels.count label > 1 then path else label
  let mut args : Array (TSyntax ``Lean.Doc.Parser.arg) :=
    #[← `(Lean.Doc.Parser.arg| $(Syntax.mkStrLit graphLabel):str)]
  if !parent.isEmpty then
    args := args.push (← `(Lean.Doc.Parser.arg| ($(mkIdent `uses):ident := $(Syntax.mkStrLit parentLabel):str)))
  let mut contents : Array (TSyntax ``Lean.Doc.Parser.block) :=
    #[← `(Lean.Doc.Parser.block| {$(mkIdent `pdeTopicIntro):ident $(Syntax.mkStrLit desc):str})]
  for name in (topic.getObjValAs? (Array String) "declarations").toOption.getD #[] do
    contents := contents.push (← `(Lean.Doc.Parser.block| {$(mkIdent `pdeStatement):ident $(Syntax.mkStrLit name):str}))
  let node ← elabBlock (← `(Lean.Doc.Parser.block| ::: $(mkIdent `definition):ident $args:arg* $contents:block* :::))
  let mut body := #[node]
  for child in (topic.getObjValAs? (Array Json) "children").toOption.getD #[] do
    body := body.push (← topicBlock labels path graphLabel child)
  ``(Verso.Doc.Block.other (Block.pdeTopic $(quote label) $(quote path)) #[$[$body],*])

@[block_command]
meta def pdeTopicTree : BlockCommandOf PDEStatementConfig := fun cfg ↦ do
  let topics ← ofExcept <| Json.parse pdeTopicsJson >>= Json.getArr?
  let labels := topics.toList.flatMap topicLabels
  let some root := topics.find? (fun topic ↦ (topic.getObjValAs? String "label").toOption == some cfg.name)
    | throwError "Unknown topic chapter: {cfg.name}"
  topicBlock labels "" "" root

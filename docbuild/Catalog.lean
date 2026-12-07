import Lean
import PDEResearchLib.EllipticRegularity.Iteration

open Lean Elab Command in
/-- Export selected declarations using the same environment that elaborates their names. -/
private def exportAPI (names : Array Name) : CommandElabM Unit := liftTermElabM do
  let env ← getEnv
  let mut entries := #[]
  for name in names do
    if names.count name > 1 then throwError "duplicate API entry: {name}"
    let some mod ← findModuleOf? name | throwError "missing defining module for {name}"
    unless Name.isPrefixOf `PDEResearchLib mod do
      throwError "{name} belongs to {mod}; choose a PDEResearchLib declaration"
    let some doc ← findDocString? env name | throwError "{name} needs a declaration docstring"
    let signature ← PrettyPrinter.ppSignature name
    let info ← getConstInfo name
    let used := info.getUsedConstantsAsSet
    let externalNames := info.type.getUsedConstants.filter fun n => Id.run do
      let some i := env.getModuleIdxFor? n | return false
      return !(Name.isPrefixOf `PDEResearchLib env.allImportedModuleNames[i.toNat]!)
    entries := entries.push <| Json.mkObj [
      ("name", toJson name), ("module", toJson mod), ("doc", toJson doc),
      ("signature", toJson (signature.fmt.pretty 90)),
      ("constructors", toJson (if info.isInductive then info.inductiveVal!.ctors else [])),
      ("external", toJson externalNames), ("uses", toJson (names.filter fun n => n != name && used.contains n))]
  if let some path ← IO.getEnv "PDE_DOCS_CATALOG" then
    IO.FS.writeFile path (Json.arr entries).compress

-- Add an import above and a fully qualified declaration below to publish an entry.
run_cmd exportAPI #[
  ``EllipticRegularity.tendsto_zero_of_recurrence,
  ``EllipticRegularity.exists_eq_zero_of_level_radius
]

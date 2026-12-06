import Lean

/-! Elaboration support for forwarding declarations while keeping Toolkit's original interfaces. -/

namespace PDEResLib.Toolkit
open Lean Meta Elab Term

/-- Reuse a definition's implementation directly so one `unfold` still exposes its formula. -/
elab "toolkit_unfold% " t:term : term <= expected => do
  let e ← instantiateMVars (← elabTermEnsuringType t expected)
  let some body ← delta? e | throwErrorAt t "expected an application of a definition"
  return body

/-- Read a field type from a migrated constructor, applied to its parameters and earlier fields. -/
elab "toolkit_field% " t:term : term => do
  let e ← elabTerm t none
  let .forallE _ domain _ _ ← whnf (← inferType e) | throwErrorAt t "expected a constructor with a remaining field"
  return domain

/-- Present a migrated value in the reduction form expected by callers of the original definition.
Elaboration fails if the displayed formula and the migrated implementation diverge. -/
elab "toolkit_formula% " donor:term " presenting " formula:term : term <= expected => do
  let d ← elabTermEnsuringType donor expected
  let f ← elabTermEnsuringType formula (some (← inferType d))
  synthesizeSyntheticMVarsNoPostponing
  unless ← withTransparency .all (isDefEq d f) do
    throwErrorAt formula "the displayed formula is not definitionally equal to the migrated value"
  return f

/-- Materialize previously exported equation and congruence lemmas in the definition's own
module so independent importers share them. -/
elab "toolkit_realize" ids:ident+ : command => Elab.Command.liftTermElabM do
  for id in ids do
    let name := id.getId
    unless (← getEnv).contains name do
      if name.getString!.startsWith "eq_" then
        discard <| getEqnsFor? name.getPrefix
      else
        executeReservedNameAction name
    unless (← getEnv).contains name do throwErrorAt id "unable to generate {name}"

end PDEResLib.Toolkit

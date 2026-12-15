module

public import EntropyFluctuation
public import Lean.Util.CollectAxioms

@[expose] public section

/-! Machine-readable recursive axiom audit of every declaration in this
package's namespaces, including private implementation declarations. -/
open Lean Elab Command

private def isPackageDeclaration (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "EntropyFluctuation." || s.startsWith "NetworkInformation." ||
    s.startsWith "_private.EntropyFluctuation."

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    if isPackageDeclaration name then
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
      let type ← liftTermElabM <| Meta.ppExpr info.type
      let record := Json.mkObj [
        ("name", toJson name.toString),
        ("kind", toJson (if info.isTheorem then "theorem" else "declaration")),
        ("type", toJson type.pretty),
        ("axioms", toJson (axioms.map Name.toString))]
      liftIO <| IO.println ("AXIOM_AUDIT " ++ record.compress)
      count := count + 1
  if count == 0 then
    throwError "No package declarations were audited"
  liftIO <| IO.println ("AXIOM_AUDIT_COUNT " ++ toString count)

end -- Palomar public export section

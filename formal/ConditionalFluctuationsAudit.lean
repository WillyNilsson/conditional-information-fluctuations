module

import all ConditionalFluctuationsPort
import Lean.Util.CollectAxioms

/-! Audit of exported declarations from each authored and vendored proof module.
Lean's collectAxioms may use imported axiom metadata. The separate
ConditionalFluctuationsRawAudit loads the full private environment and walks
stored bodies without that metadata, including private declarations.
The independent Challenge is deliberately absent from this environment. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv ← liftIO <| importModules #[{ module := `ConditionalFluctuationsPort }] {}
    (level := OLeanLevel.private)
  let allowed : Array Name := #[`propext, `Quot.sound, `Classical.choice]
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `ConditionalFluctuationsChallenge then
      throwError "Challenge was imported into the proof environment"
    unless (`EntropyFluctuation).isPrefixOf mod || (`QICLean).isPrefixOf mod ||
        mod == `ConditionalFluctuationsSolution || mod == `ConditionalFluctuationsPort do
      continue
    modules := modules + 1
    for name in data.constNames do
      let some exportedInfo := env.checked.get.find? name
        | throwError "Cannot inspect exported declaration {name}"
      let some info := fullEnv.checked.get.find? name
        | throwError "Cannot inspect full declaration {name}"
      unless exportedInfo.name == name && info.name == name do
        throwError "Declaration name mismatch for {name}"
      unless info.type == exportedInfo.type && info.levelParams == exportedInfo.levelParams do
        throwError "Declaration signature mismatch for {name}"
      if let .axiomInfo _ := info then throwError "Project axiom {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
      let type ← liftTermElabM <| Meta.ppExpr info.type
      let record := Json.mkObj [
        ("module", toJson mod.toString),
        ("name", toJson name.toString),
        ("kind", toJson (if info.isTheorem then "theorem" else "declaration")),
        ("type", toJson type.pretty),
        ("axioms", toJson ((axioms.map Name.toString).qsort (· < ·)))]
      liftIO <| IO.println ("PORT_AXIOM_AUDIT " ++ record.compress)
      count := count + 1
  if count == 0 || modules == 0 then throwError "Empty substantive audit"
  liftIO <| IO.println ("PORT_AXIOM_AUDIT_COUNT " ++ toString count)
  liftIO <| IO.println ("PORT_MODULE_COUNT " ++ toString modules)

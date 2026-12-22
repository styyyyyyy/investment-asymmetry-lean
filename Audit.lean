import IA
import Lean.Util.CollectAxioms

/-! # Transitive axiom audit for the public IA namespace -/

open Lean Elab Command in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  -- Shared dependencies only need one traversal of the checked environment.
  let mut checked : CollectAxioms.State := {}
  let mut count := 0
  for (name, info) in env.constants.toList do
    let isProof := match info with
      | .thmInfo _ | .axiomInfo _ => true
      | _ => false
    if (`IA).isPrefixOf name && isProof then
      let (_, next) := ((CollectAxioms.collect name).run env).run checked
      let unexpected := next.axioms.filter fun n => !allowed.contains n
      unless unexpected.isEmpty do
        throwError "axiom audit failed for {name}: {unexpected}"
      checked := next
      count := count + 1
  if count == 0 then throwError "axiom audit did not find any IA theorems"
  logInfo m!"Axiom audit passed for {count} IA theorems and axiom declarations."

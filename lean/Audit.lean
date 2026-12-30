import CrystalLean
import Lean

/- Run with 'lake env lean Audit.lean' after the build. Inspect declarations
   by originating module, including internal and private declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (n, _) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    if (`CrystalLean).isPrefixOf mod then names := names.push n
  let mut checked := 0
  let mut named := 0
  for n in names.qsort Name.quickLt do
    let some info := env.find? n | throwError "missing declaration {n}"
    if let .axiomInfo _ := info then throwError "new axiom {n}"
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "unexpected dependency {ax} in {n}"
    if let .thmInfo _ := info then
      checked := checked + 1
      if (`CrystalLean).isPrefixOf n && !n.isInternal then
        named := named + 1
        IO.println s!"{n}  {deps}"
  if named == 0 then throwError "no project theorems found"
  IO.println s!"Audited {names.size} declarations, including {checked} theorem constants."
  IO.println s!"{named} non-internal theorem names in the CrystalLean namespace."
  IO.println "PASS. No new axioms or dependencies outside propext, Classical.choice and Quot.sound."

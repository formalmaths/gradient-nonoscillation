import Lean
import DefinableGradient

/-!
# Axiom audit for the paper

This separate default build target depends on the proof library, never the
reverse. To force a fresh audit after a build, run `lake env lean Audit.lean`.
Check by defining module, not by declaration name: private helpers and
generated declarations in the imported library also count.
-/

open Lean

-- These also catch a missing or renamed headline result. Unlike the
-- diagnostic #print commands, the check below enforces the allowlist.
example : DefinableGradient.EuclideanIncidenceStatement :=
  DefinableGradient.euclidean_original
example : DefinableGradient.LocalIncidenceStatement :=
  DefinableGradient.local_incidence_original
example : DefinableGradient.AmbientIncidenceStatement :=
  DefinableGradient.ambient_original
example : DefinableGradient.AnnularIncidenceStatement :=
  DefinableGradient.annular_original

run_cmd do
  let env ← getEnv
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut axioms : NameSet := {}
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`DefinableGradient).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if ci.isAxiom then throwError "Local axiom {n}"
    declarations := declarations + 1
    if ci.isTheorem then theorems := theorems + 1
    for a in ← collectAxioms n do
      unless [`Quot.sound, `Classical.choice, `propext].contains a do
        throwError "Unexpected axiom {a} in {n}"
      axioms := axioms.insert a
  if theorems == 0 then throwError "No paper theorems found"
  logInfo m!"Checked {declarations} declarations ({theorems} theorems): {axioms.toList}"

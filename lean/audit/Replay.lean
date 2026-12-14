import Lean.CoreM
import Lean.Replay

/-!
Replay the entire family of additional declarations over a separately imported
Mathlib environment. Inspect dependencies in kernel declarations directly.
This program is a check on trusted local builds, not a reader for untrusted objects.
-/
open Lean

def roots : List Name :=
  [`Rank41.Nine.no_forty, `Rank41.lower41, `Rank41.lower41_rat, `Rank41.rational41,
   `Rank47Anchors.exact_criterion, `Rank47Anchors.hidden_iff, `Rank47R1.iffH2,
   `ZeroFrames.exact_criterion, `MatMulRank.rank_four_two_four_ge_26,
   `RectangularRank26.length_at_least_26, `CoefficientRankSum.all_rank_sums,
   `LowerBoundScalarExtension.complex_formula_of_catalogue]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}] {}
  let loaded ← importModules #[{module := `Rank41Audit}] {}
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut thms := 0
  let mut skipped := 0
  let mut queue : Array Name := #[]
  for m in loaded.header.moduleNames, data in loaded.header.moduleData do
    if (base.getModuleIdx? m).isSome then continue
    modules := modules + 1
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"axiom declaration {ci.name} in {m}"
      if let .thmInfo _ := ci then
        thms := thms + 1
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
      else
        queue := queue.push ci.name
      extra := extra.insert ci.name ci
  IO.println s!"Additional modules {modules}, distinct constants {extra.size}, theorem entries {thms}, unsafe/partial entries {skipped}"
  unless modules == 1337 do
    throw <| IO.userError "unexpected import closure"
  for n in roots do
    unless extra.contains n do
      throw <| IO.userError s!"missing theorem {n}"
  let checked ← base.replay extra
  for n in roots do
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"missing after replay {n}"
  IO.println "Kernel replay succeeded"
  IO.println s!"Checked {roots.length} named results"
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := checked.toKernelEnv.find? n
      | throw <| IO.userError s!"unresolved dependency {n}"
    if let .axiomInfo _ := ci then
      axs := axs.insert n
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then queue := queue.push k
  IO.println s!"Inspected {seen.size} reachable declarations"
  for n in axs do IO.println s!"Axiom {n}"

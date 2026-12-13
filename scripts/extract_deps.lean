import Lean
import RequestProject

/-!
# Lean Kernel Dependency Extractor

Extracts exact module imports and kernel-level constant dependencies across all
`RequestProject` modules into `docs/dependency-data.json`.

Usage:
  lake env lean scripts/extract_deps.lean
-/

open Lean

private def constKind : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "defn"
  | .thmInfo _    => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

#eval show MetaM Unit from do
  let env ← getEnv
  let mut constToMod : Std.HashMap Name Name := {}
  for (name, _) in env.constants.map₁.toList do
    if let some modIdx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[modIdx.toNat]!
      if modName.getRoot == `RequestProject then
        constToMod := constToMod.insert name modName

  let mut modEntries : Array (String × Json) := #[]
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.getRoot == `RequestProject then
      let imps := env.header.moduleData[idx]!.imports.map (·.module)
        |>.filter (fun n => n.getRoot == `RequestProject)
        |>.map (·.toString)
        |>.qsort (· < ·)
      let modJson := Json.mkObj [
        ("name", Json.str modName.toString),
        ("imports", Json.arr (imps.map Json.str))
      ]
      modEntries := modEntries.push (modName.toString, modJson)
  modEntries := modEntries.qsort (fun a b => a.1 < b.1)

  let mut declEntries : Array (String × Json) := #[]
  let mut nonInternalCount : Nat := 0
  for (name, modName) in constToMod.toList do
    if let some cinfo := env.find? name then
      let isInternal := name.isInternal
      if !isInternal then
        nonInternalCount := nonInternalCount + 1
      let used := cinfo.getUsedConstantsAsSet.toArray
        |>.filter (fun u => u != name && constToMod.contains u)
        |>.map (·.toString)
        |>.qsort (· < ·)
      let declJson := Json.mkObj [
        ("name", Json.str name.toString),
        ("module", Json.str modName.toString),
        ("kind", Json.str (constKind cinfo)),
        ("isInternal", Json.bool isInternal),
        ("used", Json.arr (used.map Json.str))
      ]
      declEntries := declEntries.push (name.toString, declJson)
  declEntries := declEntries.qsort (fun a b => a.1 < b.1)

  let rootJson := Json.mkObj [
    ("modules", Json.arr (modEntries.map (·.2))),
    ("declarations", Json.arr (declEntries.map (·.2)))
  ]
  IO.FS.writeFile "docs/dependency-data.json" (rootJson.pretty ++ "\n")
  IO.println s!"Extracted {modEntries.size} modules, {declEntries.size} total constants ({nonInternalCount} non-internal) to docs/dependency-data.json"

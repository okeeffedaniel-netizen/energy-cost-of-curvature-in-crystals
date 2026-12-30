import CrystalLean.MeasuredSelection
import Lean

/- Walk the actual checked constants used by Theorem A(v), starting at
its type and proof term. Stop at imports outside this project. This is
an additional dependency inspection, separate from Lean's kernel replay
and from the project-wide axiom audit. -/
open Lean CrystalLean.Classification.Polytope CrystalLean.Classification.ModelUnfolding
set_option maxHeartbeats 10000000 in
run_cmd do
  let env ← getEnv
  let mut todo := [``theorem_A_v_explicit]
  let mut used : NameSet := {}
  let mut modules : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if used.contains n then continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    if !(`CrystalLean).isPrefixOf mod then continue
    used := used.insert n
    modules := modules.insert mod
    let some info := env.find? n | throwError "Missing project declaration {n}"
    if let .axiomInfo _ := info then throwError "Unexpected axiom {n}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some val := info.value? true then
      todo := val.getUsedConstants.toList ++ todo
    if let .inductInfo k := info then todo := k.ctors ++ todo
    if let .recInfo k := info then
      for rule in k.rules do todo := rule.rhs.getUsedConstants.toList ++ todo
  for required in [``FiniteHull.edgeFans, ``VertexSection.vertex_bound, ``CrystalLean.Census.weighted_triangle,
       ``ChartTransport.unique, ``theorem_10_1, ``Frames.classify,
       ``CrystalLean.Shell.surface_brick, ``CrystalLean.Shell.volume_brick,
       ``CrystalLean.Shell.surface_halfspaces, ``CrystalLean.Shell.volumeRatio_similarity,
       ``CrystalLean.Classification.SimplexModelHull.surface_region,
       ``CrystalLean.Classification.PrismModelHull.surface_region,
       ``CrystalLean.Classification.PrismModelHull.volume_region,
       ``CrystalLean.Classification.SimplexModelHull.volume_region,
       ``CrystalLean.Ratios.box_optimum, ``CrystalLean.Ratios.prism_optimum,
       ``CrystalLean.Ratios.prism_below_cube, ``listed_ratio] do
    unless used.contains required do throwError "Missing proof dependency {required}"
    IO.println s!"Used {required}"
  for absent in [``SphericalLinks, ``classification_from_links, ``LinkFibres, ``DegreeFibre, ``CrystalLean.Shell.b3_from_recovery,
       ``CrystalLean.Shell.b4_from_cube_recovery] do
    if used.contains absent then throwError "Unexpected dependency {absent}"
    IO.println s!"Independent of {absent}"
  IO.println s!"Checked {used.toArray.size} project constants from {modules.toArray.size} modules."
  for m in modules.toArray.qsort Name.lt do IO.println m



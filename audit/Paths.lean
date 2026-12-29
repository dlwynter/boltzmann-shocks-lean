import Lean

/-! Trace paths in the actual proof bodies of the solution library. -/
open Lean

private abbrev ProofGraph := Std.HashMap Name (Array Name)

private def graph : IO ProofGraph := do
  let mut pending := [`Shock]
  let mut seen : NameHashSet := {}
  let mut edges : ProofGraph := {}
  repeat
    let m :: rest := pending | break
    pending := rest
    if seen.contains m then continue
    seen := seen.insert m
    let (data, _) ← readModuleData (← findOLean m)
    for dep in data.imports do
      if (`Shock).isPrefixOf dep.module then pending := dep.module :: pending
    for ci in data.constants do
      let some body := ci.value? (allowOpaque := true) | continue
      edges := edges.insert ci.name body.getUsedConstants
  return edges

private def reportProofPaths (edges : ProofGraph) (root : Name) (targets : Array Name)
    (excluded : Array Name := #[]) : IO Unit := do
  let mut queue := #[(root, [root])]
  let mut seen : NameHashSet := {}
  seen := seen.insert root
  let mut i := 0
  while i < queue.size do
    let (n, path) := queue[i]!
    i := i + 1
    if targets.contains n then IO.println (String.intercalate " → " (path.reverse.map toString))
    for dep in edges.getD n #[] do
      if seen.contains dep || !edges.contains dep then continue
      seen := seen.insert dep
      queue := queue.push (dep, dep :: path)
  for n in targets do
    unless seen.contains n do throw (IO.userError s!"No proof path from {root} to {n}")

  for n in excluded do
    if seen.contains n then throw (IO.userError s!"Unexpected proof path from {root} to {n}")
    IO.println s!"No proof dependency from {root} to {n}."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let edges ← graph
  reportProofPaths edges `Shock.strong_shock
    #[`Shock.Fredholm.physical_existence, `Shock.isCompact_phased_profiles,
      `Shock.sonic_limit, `Shock.Fredholm.physical_index,
      `Shock.Fredholm.Continuation.parity_contradiction, `Shock.EntropyInequality.rigid]
  reportProofPaths edges `Shock.EntropyInequality.rigid
    #[`Shock.balance_of_dissipation, `Shock.Fluxes.equilibrium, `Shock.equilibrium_shape,
      `Shock.DetailedBalance.positive, `Shock.Fredholm.invariant_polynomial]
  reportProofPaths edges `Shock.weak_profile_uniqueness
    #[`Shock.Fredholm.exhaustive_weak, `Shock.Fredholm.weak_exhaustive, `Shock.sonic_limit]

  reportProofPaths edges `HardSphereShock.existence
    #[`Shock.strong_shock, `Shock.Profile.recover_fourth, `Shock.uniform_density,
      `Shock.short_intervals, `Shock.Fredholm.Phi_index]
  reportProofPaths edges `HardSphereShock.weak_uniqueness
    #[`HardSphereShock.IsProfile.to_internal, `HardSphereShock.invariant_of_unique,
      `HardSphereShock.Q_isometry, `Shock.weak_profile_uniqueness,
      `Shock.Fredholm.fixed_neighborhood_unique, `Shock.sonic_limit]
  reportProofPaths edges `HardSphereShock.exponential_localization
    #[`HardSphereShock.IsProfile.to_internal, `Shock.exponential_localization,
      `Shock.Fredholm.Localization.endControl, `Shock.Fredholm.Localization.uniformEntry,
      `Shock.Fredholm.Localization.windowGraph, `Shock.Fredholm.Localization.shockResidual,
      `Shock.Fredholm.reference_inverse, `Shock.Fredholm.exhaustive_weak,
      `Shock.Assembly.slab_compact, `Shock.Assembly.sonic_limit_full]
  reportProofPaths edges `HardSphereShock.classical_solution
    #[`SpatialRegularity.spatial_regularity, `SpatialRegularity.SmoothDecay.physical,
      `HardSphereShock.source_regular]
  reportProofPaths edges `HardSphereShock.derivative_decay
    #[`SpatialRegularity.spatial_regularity, `SpatialRegularity.SmoothDecay.pointwise]
  reportProofPaths edges `SpatialRegularity.spatial_regularity
    #[`Shock.Fredholm.Localization.oriented, `SpatialRegularity.smooth_weighted_orbit,
      `SpatialRegularity.reconstruct_decay, `SpatialRegularity.smooth_curve,
      `SpatialRegularity.split, `Shock.Fredholm.full_line_fredholm,
      `Shock.Fredholm.transport_injective]

  reportProofPaths edges `HardSphereShock.analytic_profile
    #[`Shock.Fredholm.Gevrey.analytic_curve, `Shock.Fredholm.Gevrey.fixed_bounds,
      `Shock.Fredholm.Gevrey.fixed_recovery, `Shock.Fredholm.Gevrey.pair_bound,
      `Shock.Fredholm.Gevrey.differentiated, `Shock.Fredholm.Gevrey.quadratic,
      `Shock.Fredholm.Gevrey.weighted_end, `Shock.Fredholm.Gevrey.factorial_majorant,
      `Shock.Fredholm.Gevrey.analytic_of_factorial, `Shock.Fredholm.Gevrey.taylor_series,
      `SpatialRegularity.split]
    #[`Shock.Fredholm.Gevrey.translated_phase, `Shock.Fredholm.Gevrey.unweighted,
      `Shock.Fredholm.Gevrey.slab_bound, `HardSphereShock.gevrey_decay]
  reportProofPaths edges `Shock.Fredholm.Gevrey.fixed_recovery
    #[`SpatialRegularity.split, `Shock.Fredholm.full_line_fredholm,
      `SpatialRegularity.Akin_injective]
  reportProofPaths edges `HardSphereShock.gevrey_decay
    #[`Shock.Fredholm.Gevrey.uniform_bounds, `Shock.Fredholm.Gevrey.unweighted,
      `Shock.Fredholm.Gevrey.translated_phase, `Shock.Fredholm.Gevrey.slab_bound,
      `Shock.Fredholm.Gevrey.recover_phase, `Shock.Fredholm.Gevrey.normalized_graph,
      `Shock.Fredholm.Gevrey.differentiated, `Shock.Fredholm.Gevrey.quadratic,
      `Shock.Fredholm.Gevrey.weighted_end, `Shock.Fredholm.Gevrey.factorial_majorant,
      `Shock.Fredholm.Gevrey.pointwise]
  reportProofPaths edges `Shock.Fredholm.Gevrey.translated_phase
    #[`Shock.Fredholm.Gevrey.centred_reference, `Shock.Fredholm.Gevrey.reference_lip,
      `Shock.Fredholm.Gevrey.reference_phase_bound, `Shock.Fredholm.reference_inverse,
      `Shock.Fredholm.starting_shock, `Shock.Fredholm.exhaustive_weak,
      `Shock.Assembly.sonic_limit_full]
  reportProofPaths edges `Shock.Fredholm.Gevrey.slab_bound
    #[`Shock.Assembly.slab_compact, `Shock.Fredholm.kinetic_cont,
      `Shock.Fredholm.Gevrey.compact_pair, `SpatialRegularity.split]
  reportProofPaths edges `Shock.Fredholm.Gevrey.weighted_end
    #[`Shock.Fredholm.Localization.endControl, `Shock.Fredholm.Localization.oriented,
      `Shock.Fredholm.Localization.windowGraph]

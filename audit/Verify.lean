import Shock
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Read-only audit of all local declarations reachable from the solution root. -/
open Lean
open scoped ZeroAtInfty ContDiff
set_option autoImplicit false

example : Shock.Y = C₀(HardSpheres.V, ℝ) := rfl
example : Shock.Y = Shock.Fredholm.Velocity := rfl
example : Shock.Z = Shock.Fredholm.Velocity := rfl
example (g : Shock.Y) : Shock.phys g = Shock.Fredholm.physical g := rfl
example : (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
example : (∞ : WithTop ℕ∞) ≠ ⊤ := WithTop.coe_ne_top
example : (ω : WithTop ℕ∞) = ⊤ := rfl
example (f : ℝ → ℝ) : ContDiff ℝ ω f ↔ AnalyticOnNhd ℝ f Set.univ :=
  contDiff_omega_iff_analyticOnNhd
#check @Shock.hasDeriv_collision
#check @Shock.Damping.solve
#check @Shock.Fredholm.compact_minimum
#check @Shock.Fredholm.lossField_apply
#check @Shock.Fredholm.invariant_polynomial
#check @Shock.Fredholm.Gas.lift_apply
#check @Shock.Fredholm.flux_apply
#check @Shock.Fredholm.Gas.kernel_dimension
#check @Shock.Fredholm.Gas.corrected_liouville
#check @Shock.Fredholm.Gas.advected_modes
#check @Shock.Fredholm.full_line_fredholm
#check @Shock.Fredholm.physical_index
#check @Shock.Fredholm.Phi_index
#check @Shock.Fredholm.signed_start
#check @Shock.Fredholm.reference_index
#check @Shock.Fredholm.shifted_inverse
#check @Shock.Fredholm.transverse_inverse
#check @Shock.Fredholm.fixed_neighborhood_unique
#check @Shock.Fredholm.exhaustive_weak
#check @Shock.Fredholm.Phi_zero
#check @Shock.columns_exist
#check @Shock.DetailedBalance.log_form
#check @Shock.Fluxes.equilibrium
#check @Shock.Taper.pair_bound
#check @Shock.Profile.taper_derivative
#check @Shock.Profile.first_of_bulk_three
#check @Shock.Profile.recover_fourth
#check @Shock.short_intervals
#check @Shock.uniform_normal_flux
#check @Shock.uniform_density
#check @Shock.no_cold_concentration
#check @Shock.uniform_moments
#check @Shock.frequency_bounds
#check @Shock.isCompact_phased_profiles
#check @Shock.sonic_limit
#check @Shock.Assembly.slab_compact
#check @Shock.Assembly.sonic_limit_full
#check @HardSphereShock.profile_iff
#check @HardSphereShock.profile_estimates
#check @HardSphereShock.compression_gt_one
#check @HardSphereShock.sonic_profile

#check @Shock.Fredholm.global_existence
#check @Shock.strong_shock
#check @Shock.weak_profile_uniqueness
#check @HardSphereShock.IsProfile.isometry
#check @HardSphereShock.existence
#check @HardSphereShock.weak_uniqueness
#check @Shock.Fredholm.Localization.endControl
#check @Shock.Fredholm.Localization.uniformEntry
#check @Shock.Fredholm.Localization.windowGraph
#check @Shock.Fredholm.Localization.shockResidual
#check @Shock.exponential_localization
#check @SpatialRegularity.split
#check @SpatialRegularity.smooth_shift
#check @SpatialRegularity.spatial_regularity
#check @HardSphereShock.exponential_localization
#check @HardSphereShock.classical_solution
#check @HardSphereShock.derivative_decay
#check @Shock.Fredholm.Gevrey.normalized_graph
#check @Shock.Fredholm.Gevrey.differentiated
#check @Shock.Fredholm.Gevrey.quadratic
#check @Shock.Fredholm.Gevrey.weighted_end
#check @Shock.Fredholm.Gevrey.factorial_majorant
#check @Shock.Fredholm.Gevrey.fixed_recovery
#check @Shock.Fredholm.Gevrey.fixed_bounds
#check @Shock.Fredholm.Gevrey.taylor_series
#check @Shock.Fredholm.Gevrey.analytic_curve
#check @Shock.Fredholm.Gevrey.centred_reference
#check @Shock.Fredholm.Gevrey.reference_phase_bound
#check @Shock.Fredholm.Gevrey.translated_phase
#check @Shock.Fredholm.Gevrey.slab_bound
#check @Shock.Fredholm.Gevrey.recover_phase
#check @Shock.Fredholm.Gevrey.uniform_bounds
#check @HardSphereShock.gevrey_decay
#check @HardSphereShock.analytic_profile
#print axioms HardSphereShock.existence
#print axioms HardSphereShock.weak_uniqueness
#print axioms HardSphereShock.exponential_localization
#print axioms HardSphereShock.classical_solution
#print axioms HardSphereShock.derivative_decay
#print axioms Shock.Fredholm.Gevrey.centred_reference
#print axioms Shock.Fredholm.Gevrey.translated_phase
#print axioms Shock.Fredholm.Gevrey.analytic_curve
#print axioms HardSphereShock.gevrey_decay
#print axioms HardSphereShock.analytic_profile

-- Determine ownership by module, including generated auxiliary declarations.
set_option maxHeartbeats 20000000 in
run_elab do
  let env ← getEnv
  if env.header.moduleNames.contains `Challenge then throwError "Solution imports Challenge"
  for lib in #[`Shock, `HardSpheres, `OAI] do
    let mut modules := 0
    let mut decls := 0
    let mut axioms : NameSet := {}
    for mod in env.header.moduleNames, data in env.header.moduleData do
      unless lib.isPrefixOf mod do continue
      modules := modules + 1
      decls := decls + data.constNames.size
      for n in data.constNames do
        let some ci := env.find? n | throwError "Missing constant {n}"
        if let .axiomInfo _ := ci then throwError "Local axiom {n}"
        for ax in ← collectAxioms n do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected transitive axiom {ax} in {n}"
          axioms := axioms.insert ax
    if decls == 0 then throwError "No declarations from {lib}"
    IO.println s!"{lib} has {decls} declarations in {modules} modules. Transitive axioms {axioms.toList}."



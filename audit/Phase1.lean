import Challenge
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.Sorry

/-! Read-only review of the compiled statement. This audit is specific to Phase A. -/
open Lean HardSphereShock
open scoped ContDiff

-- The inner top denotes smoothness. The outer top would assert analyticity.
example : (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
example : (∞ : WithTop ℕ∞) ≠ ⊤ := WithTop.coe_ne_top

#check @HardSphereShock.existence
#check @HardSphereShock.weak_uniqueness
#check @HardSphereShock.compression_gt_one
#check @HardSphereShock.sonic_profile
#check @HardSphereShock.exponential_localization
#check (@HardSphereShock.classical_solution :
  ∀ {M : ℝ}, 1 < M → ∀ m ∈ Set.Ioc 1 M, ∀ F : ℝ → V → ℝ, IsProfile m F → Phase m F →
    (∀ v : V, ContDiff ℝ ∞ (fun x => F x v)) ∧
    ∀ (x : ℝ) (v : V), axial v * deriv (fun y => F y v) x = Q (F x) v)
#check @HardSphereShock.derivative_decay
#print axioms HardSphereShock.IsProfile

example : (ω : WithTop ℕ∞) = ⊤ := rfl
example : (∞ : WithTop ℕ∞) ≠ ω := WithTop.coe_ne_top
example (f : ℝ → ℝ) : ContDiff ℝ ω f ↔ AnalyticOnNhd ℝ f Set.univ :=
  contDiff_omega_iff_analyticOnNhd
#check contDiff_omega_iff_analyticOnNhd
#check (@HardSphereShock.gevrey_decay :
    ∀ {M : ℝ}, 1 < M →
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ m ∈ Set.Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ n : ℕ, 1 ≤ n → ∀ (x : ℝ) (v : V),
        W v * |iteratedDeriv n (fun y => F y v) x| ≤
          C * (Nat.factorial n : ℝ) * (A * (m - 1)) ^ n * (m - 1) *
            Real.exp (-(δ * (m - 1) * |x|)))
#check (@HardSphereShock.analytic_profile :
    ∀ {m : ℝ}, 1 < m → ∀ F : ℝ → V → ℝ, IsProfile m F → Phase m F →
      ∀ v : V, AnalyticOnNhd ℝ (fun x => F x v) Set.univ)

run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[``HardSphereShock.existence, ``HardSphereShock.weak_uniqueness,
    ``rate_integrable, ``rate_normalization, ``weighted_bound, ``collision_integrable,
    ``observables_integrable, ``source_regular, ``grazing, ``end_parameters_pos,
    ``maxwellian_weighted, ``maxwellian_equilibrium, ``end_state_fluxes, ``gain_normalization,
    ``compression_gt_one, ``sonic_profile, ``exponential_localization, ``classical_solution,
    ``derivative_decay, ``gevrey_decay, ``analytic_profile]
  let mut checked := 0
  let mut holes : NameSet := {}
  let mut axioms : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `Challenge do continue
    for n in data.constNames do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      checked := checked + 1
      if ci.isAxiom then throwError "Local axiom {n}"
      -- A target may have an unfinished proof, but its type must stand on its own.
      for dep in ci.type.getUsedConstants do
        for ax in ← collectAxioms dep do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in type of {n}"
      for ax in ← collectAxioms n do
        if ax == ``sorryAx then
          unless targets.contains n && ci.isTheorem do
            throwError "Unexpected placeholder dependency in {n}"
          let some body := ci.value? (allowOpaque := true) | throwError "Missing body {n}"
          unless body.hasSorry && !body.hasSyntheticSorry do
            throwError "Expected an explicit proof placeholder in {n}"
          holes := holes.insert n
        else
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
          axioms := axioms.insert ax
  for n in targets do
    unless holes.contains n do throwError "Missing Phase A target or placeholder {n}"
  IO.println s!"Checked {checked} declarations in Challenge, including generated declarations."
  IO.println s!"Axioms apart from the listed theorem placeholders {axioms.toList}"
  IO.println s!"Only these {targets.size} theorem bodies use sorryAx"
  for n in targets do IO.println s!"  {n}"
  IO.println "Phase A audit passed. No local axioms or placeholders in definitions or types."

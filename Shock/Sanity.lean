import Shock.PlainSpace
import Shock.EndChecks

/-! The fourteen convergence, normalization and end-state checks at
the plain-function interface. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HardSphereShock

theorem rate_integrable (v w : V) : Integrable (rate v w) sphereArea := by
  exact HardSpheres.integrable_rate_sphere v w

theorem rate_normalization (v w : V) : ∫ ω : S, rate v w ω ∂sphereArea = ‖v - w‖ := by
  exact HardSpheres.integral_rate_sphere v w

theorem weighted_bound {g : V → ℝ} (hg : WeightedC0 g) :
    ∃ C : ℝ, ∀ v, W v * |g v| ≤ C := by
  exact ⟨‖hg.pack‖,fun v => by
    have h := Shock.phys_bound hg.pack v
    rw [hg.unpack] at h
    exact h⟩

theorem collision_integrable {g : V → ℝ} {C : ℝ} (hg : Continuous g)
    (hC : ∀ v, W v * |g v| ≤ C) (v : V) :
    Integrable (fun p : V × S =>
        rate v p.1 p.2 * g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2))
      ((volume : Measure V).prod sphereArea) ∧
    Integrable (fun w => ‖v - w‖ * g w) := by
  have hb : 0 ≤ C := (mul_nonneg (HardSpheres.W_pos v).le (abs_nonneg (g v))).trans (hC v)
  exact ⟨HardSpheres.signed_integrable_gain hb hg.measurable hC v,
    HardSpheres.signed_integrable_frequency hg.measurable hC v⟩

/-- Density and the five integrands in `Fluxes`. -/
theorem observables_integrable {g : V → ℝ} (hg : WeightedC0 g) :
    Integrable g ∧
    Integrable (fun v => axial v * 1 * g v) ∧
    (∀ i : Fin 3, Integrable (fun v : V => axial v * v i * g v)) ∧
    Integrable (fun v => axial v * ‖v‖ ^ 2 * g v) := by
  rw [← hg.unpack]
  exact ⟨Shock.mass_integrable _,Shock.cubic_mass.flux_integrable _,
    fun i => (Shock.cubic_coord i).flux_integrable _,Shock.cubic_energy.flux_integrable _⟩

/-- Only the two regularity conditions are needed, before imposing the balance law. -/
theorem source_regular {F : ℝ → V → ℝ}
    (hw : ∀ x, WeightedC0 (F x))
    (hc : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → WClose (F y) (F x) ε)
    (v : V) :
    Continuous (fun z => Q (F z) v) ∧
    ∀ x y : ℝ, IntervalIntegrable (fun z => Q (F z) v) volume x y := by
  have ht : Continuous (fun z => Q (F z) v) := by
    have he : (fun z => Q (F z) v) =
        fun z => HardSpheres.velocityQ (Shock.phys (hw z).pack) v := by
      funext z
      rw [(hw z).unpack]
      rfl
    rw [he]
    exact (Shock.continuous_Q v).comp (continuous_pack hw hc)
  exact ⟨ht,fun x y => ht.intervalIntegrable x y⟩

/-- The pointwise grazing law follows from balance on every interval. -/
theorem grazing {m : ℝ} {F : ℝ → V → ℝ} (hF : IsProfile m F)
    (x : ℝ) (v : V) (hv : axial v = 0) : Q (F x) v = 0 := by
  have hc := (source_regular hF.weighted hF.cont_x v).1
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (x-1) x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : HasDerivAt (fun _ : ℝ => (0:ℝ)) (Q (F x) v) x := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show x-1 < x by linarith)] with y hy
    rw [← hF.equation (x-1) y hy v,hv,zero_mul]
  exact he.unique (hasDerivAt_const _ _)

theorem end_parameters_pos (m : ℝ) : 0 < compression m ∧ 0 < temperature m := by
  exact ⟨Shock.compression_pos m,Shock.temperature_pos m⟩

theorem maxwellian_weighted {ρ u T : ℝ} (hT : 0 < T) :
    WeightedC0 (maxwellian ρ u T) := by
  rw [maxwellian_eq ρ u hT]
  exact weighted_phys _

theorem maxwellian_equilibrium {ρ u T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 < T) (v : V) :
    Q (maxwellian ρ u T) v = 0 := by
  rw [maxwellian_eq ρ u hT]
  exact Shock.maxwell_Q hρ u T hT v

theorem end_state_fluxes {m : ℝ} (hm : 1 < m) :
    Fluxes m (upstreamState m) ∧ Fluxes m (downstreamState m) ∧
      density (upstreamState m) = 1 ∧ density (downstreamState m) = compression m := by
  rw [upstream_eq,downstream_eq]
  exact ⟨Shock.left_fluxes m,Shock.right_fluxes m,Shock.density_left m,Shock.density_right m⟩

theorem gain_normalization :
    gain (fun v => Real.exp (-Real.pi * ‖v‖ ^ 2)) 0 = 2 / Real.pi := by
  rw [show (fun v : V => Real.exp (-Real.pi * ‖v‖^2)) = Shock.phys Shock.unitGaussian from
    (funext Shock.unitGaussian_eq).symm]
  exact Shock.gaussian_normalization

theorem compression_gt_one {m : ℝ} (hm : 1 < m) : 1 < compression m := by
  exact Shock.compression_strict hm

theorem sonic_profile : IsProfile 1 (fun _ => upstreamState 1) := by
  have h : downstreamState 1 = upstreamState 1 := by
    rw [downstream_eq,upstream_eq,Shock.right_one]
  refine ⟨fun _ => maxwellian_weighted one_pos,?_,?_,?_,?_,?_⟩
  · exact fun _ _ hε => ⟨1,one_pos,fun _ _ v => by simpa using hε.le⟩
  · exact fun _ hε => ⟨0,fun _ _ v => by simpa using hε.le⟩
  · rw [h]
    exact fun _ hε => ⟨0,fun _ _ v => by simpa using hε.le⟩
  · intro x v
    rw [upstream_eq]
    exact (Shock.left_pos _ _).le
  intro x y _ v
  have hz : Q (upstreamState 1) v = 0 := maxwellian_equilibrium zero_le_one one_pos _
  simp [hz]

end HardSphereShock

import Mathlib

/-!
# Hard-sphere shock profiles in the full weighted velocity space

`F x v` is the physical distribution in the shock frame with normal `e₃`.
The profile class imposes no symmetry. The weak uniqueness theorem concludes invariance.

Collision geometry adapted from OpenAI, Mathematics, commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, OAI/MathematicalPhysics/Boltzmann/Model.lean
(Apache-2.0). The normalization and shock data follow Dominic Wynter's hard-sphere project.
-/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace HardSphereShock

/-! ## Velocity space and hard-sphere collisions -/

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : V) 1

/-- Surface measure on the unit sphere (total mass `4π`). -/
def sphereArea : Measure S := (volume : Measure V).toSphere

/-- Velocity along the shock normal, the third coordinate. -/
def axial (v : V) : ℝ := v (Fin.last 2)

/-- The vector `u e₃`. -/
def axis (u : ℝ) : V := EuclideanSpace.single (Fin.last 2) u

def E (v : V) : ℝ := 1 + ‖v‖ ^ 2

/-- `⟨v⟩⁸`. -/
def W (v : V) : ℝ := E v ^ 4

def normalComponent (v w ω : V) : ℝ := inner ℝ (v - w) ω
def scatterLeft (v w ω : V) : V := v - normalComponent v w ω • ω
def scatterRight (v w ω : V) : V := w + normalComponent v w ω • ω
def collisionKernel (v w ω : V) : ℝ := |normalComponent v w ω|

/-- The hard-sphere rate integrates to `‖v - w‖` over the whole unit sphere. -/
def rate (v w : V) (ω : S) : ℝ := collisionKernel v w ω / (2 * Real.pi)

def gain (g : V → ℝ) (v : V) : ℝ :=
  ∫ p : V × S, rate v p.1 p.2 * g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2)
    ∂((volume : Measure V).prod sphereArea)

/-- Collision frequency `ν_g(v) = ∫ |v - w| g(w) dw`. -/
def frequency (g : V → ℝ) (v : V) : ℝ := ∫ w, ‖v - w‖ * g w

/-- Hard-sphere collision operator `Q(g, g) = Q⁺(g, g) - g ν_g`. -/
def Q (g : V → ℝ) (v : V) : ℝ := gain g v - g v * frequency g v

/-! ## Maxwellians, Mach number and Rankine–Hugoniot end states -/

/-- Maxwellian with density `ρ`, mean `axis u` and temperature `T`. Used only for `0 < T`. -/
def maxwellian (ρ u T : ℝ) (v : V) : ℝ :=
  ρ / (2 * Real.pi * T) ^ ((3 : ℝ) / 2) * Real.exp (-(‖v - axis u‖ ^ 2) / (2 * T))

/-- Upstream density and temperature are one, with sound speed `√(5/3)`.
As in the original project, extend all three Mach formulas by their sonic values below one. -/
def speed (m : ℝ) : ℝ := Real.sqrt (5 / 3) * max 1 m
def compression (m : ℝ) : ℝ := 4 * (max 1 m) ^ 2 / ((max 1 m) ^ 2 + 3)
def temperature (m : ℝ) : ℝ :=
  (5 * (max 1 m) ^ 2 - 1) * ((max 1 m) ^ 2 + 3) / (16 * (max 1 m) ^ 2)

def upstreamState (m : ℝ) : V → ℝ := maxwellian 1 (speed m) 1
def downstreamState (m : ℝ) : V → ℝ :=
  maxwellian (compression m) (speed m / compression m) (temperature m)

/-! ## Observables -/

def density (g : V → ℝ) : ℝ := ∫ v, g v
def flux (φ : V → ℝ) (g : V → ℝ) : ℝ := ∫ v, axial v * φ v * g v

/-- Mass, momentum (all three components) and energy fluxes of the upstream state. -/
def Fluxes (m : ℝ) (g : V → ℝ) : Prop :=
  flux (fun _ => 1) g = speed m ∧
  (∀ i : Fin 3, flux (fun v => v i) g = axis (speed m ^ 2 + 1) i) ∧
  flux (fun v => ‖v‖ ^ 2) g = speed m * (speed m ^ 2 + 5)

/-! ## Profiles in the full weighted space -/

/-- `W g` is continuous and vanishes at velocity infinity. -/
def WeightedC0 (g : V → ℝ) : Prop :=
  Continuous g ∧ ∀ ε > 0, ∃ R > 0, ∀ v : V, R ≤ ‖v‖ → W v * |g v| ≤ ε

/-- One bound for all velocities. -/
def WClose (g h : V → ℝ) (ε : ℝ) : Prop := ∀ v, W v * |g v - h v| ≤ ε

/-- The balance law includes velocities with zero normal component. -/
structure IsProfile (m : ℝ) (F : ℝ → V → ℝ) : Prop where
  weighted : ∀ x, WeightedC0 (F x)
  cont_x : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → WClose (F y) (F x) ε
  left_limit : ∀ ε > 0, ∃ R : ℝ, ∀ x ≤ R, WClose (F x) (upstreamState m) ε
  right_limit : ∀ ε > 0, ∃ R : ℝ, ∀ x ≥ R, WClose (F x) (downstreamState m) ε
  nonneg : ∀ x v, 0 ≤ F x v
  equation : ∀ x y : ℝ, x < y → ∀ v : V,
    axial v * (F y v - F x v) = ∫ z in x..y, Q (F z) v

/-- The density at `x = 0` is the mean of the two end densities. -/
def Phase (m : ℝ) (F : ℝ → V → ℝ) : Prop := density (F 0) = (1 + compression m) / 2

/-- Invariance under all rotations about the normal and reflections in planes containing it. -/
def AxisInvariant (F : ℝ → V → ℝ) : Prop :=
  ∀ R : V ≃ₗᵢ[ℝ] V, R (axis 1) = axis 1 → ∀ x v, F x (R v) = F x v

/-! ## Main theorems -/

theorem existence {m : ℝ} (hm : 1 < m) :
    ∃ F : ℝ → V → ℝ, IsProfile m F ∧ Phase m F ∧ (∀ x v, 0 < F x v) ∧
      ∀ x, Fluxes m (F x) := by
  sorry

theorem weak_uniqueness :
    ∃ b : ℝ, 1 < b ∧ ∀ m ∈ Ioo 1 b, ∃ F : ℝ → V → ℝ,
      IsProfile m F ∧ Phase m F ∧ AxisInvariant F ∧
      (∀ G : ℝ → V → ℝ, IsProfile m G → Phase m G → G = F) ∧
      ∀ G : ℝ → V → ℝ, IsProfile m G → ∃! s : ℝ, (fun x v => G (x + s) v) = F := by
  sorry

/-! ## Convergence and normalization -/

theorem rate_integrable (v w : V) : Integrable (rate v w) sphereArea := by
  sorry

theorem rate_normalization (v w : V) : ∫ ω : S, rate v w ω ∂sphereArea = ‖v - w‖ := by
  sorry

theorem weighted_bound {g : V → ℝ} (hg : WeightedC0 g) :
    ∃ C : ℝ, ∀ v, W v * |g v| ≤ C := by
  sorry

theorem collision_integrable {g : V → ℝ} {C : ℝ} (hg : Continuous g)
    (hC : ∀ v, W v * |g v| ≤ C) (v : V) :
    Integrable (fun p : V × S =>
        rate v p.1 p.2 * g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2))
      ((volume : Measure V).prod sphereArea) ∧
    Integrable (fun w => ‖v - w‖ * g w) := by
  sorry

/-- Density and the five integrands in `Fluxes`. -/
theorem observables_integrable {g : V → ℝ} (hg : WeightedC0 g) :
    Integrable g ∧
    Integrable (fun v => axial v * 1 * g v) ∧
    (∀ i : Fin 3, Integrable (fun v : V => axial v * v i * g v)) ∧
    Integrable (fun v => axial v * ‖v‖ ^ 2 * g v) := by
  sorry

/-- Only the two regularity conditions are needed, before imposing the balance law. -/
theorem source_regular {F : ℝ → V → ℝ}
    (hw : ∀ x, WeightedC0 (F x))
    (hc : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → WClose (F y) (F x) ε)
    (v : V) :
    Continuous (fun z => Q (F z) v) ∧
    ∀ x y : ℝ, IntervalIntegrable (fun z => Q (F z) v) volume x y := by
  sorry

/-- The pointwise grazing law follows from balance on every interval. -/
theorem grazing {m : ℝ} {F : ℝ → V → ℝ} (hF : IsProfile m F)
    (x : ℝ) (v : V) (hv : axial v = 0) : Q (F x) v = 0 := by
  sorry

theorem end_parameters_pos (m : ℝ) : 0 < compression m ∧ 0 < temperature m := by
  sorry

theorem maxwellian_weighted {ρ u T : ℝ} (hT : 0 < T) :
    WeightedC0 (maxwellian ρ u T) := by
  sorry

theorem maxwellian_equilibrium {ρ u T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 < T) (v : V) :
    Q (maxwellian ρ u T) v = 0 := by
  sorry

theorem end_state_fluxes {m : ℝ} (hm : 1 < m) :
    Fluxes m (upstreamState m) ∧ Fluxes m (downstreamState m) ∧
      density (upstreamState m) = 1 ∧ density (downstreamState m) = compression m := by
  sorry

theorem gain_normalization :
    gain (fun v => Real.exp (-Real.pi * ‖v‖ ^ 2)) 0 = 2 / Real.pi := by
  sorry

theorem compression_gt_one {m : ℝ} (hm : 1 < m) : 1 < compression m := by
  sorry

theorem sonic_profile : IsProfile 1 (fun _ => upstreamState 1) := by
  sorry

end HardSphereShock

namespace HardSphereShock
open scoped ContDiff

/-! ## Exponential localization and spatial regularity -/

theorem exponential_localization {M : ℝ} (hM : 1 < M) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ (x : ℝ) (v : V),
        (x ≤ 0 → W v * |F x v - upstreamState m v| ≤
          C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) ∧
        (0 ≤ x → W v * |F x v - downstreamState m v| ≤
          C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) := by
  sorry

theorem classical_solution {M : ℝ} (hM : 1 < M) :
    ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ, IsProfile m F → Phase m F →
      (∀ v : V, ContDiff ℝ ∞ (fun x => F x v)) ∧
      ∀ (x : ℝ) (v : V), axial v * deriv (fun y => F y v) x = Q (F x) v := by
  sorry

theorem derivative_decay {M : ℝ} (hM : 1 < M) :
    ∃ δ > (0 : ℝ), ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ n : ℕ, 1 ≤ n → ∃ C > (0 : ℝ),
        ∀ (x : ℝ) (v : V), W v * |iteratedDeriv n (fun y => F y v) x| ≤
          C * Real.exp (-(δ * (m - 1) * |x|)) := by
  sorry

end HardSphereShock

namespace HardSphereShock

/-! ## Uniform Gevrey decay and spatial analyticity -/

theorem gevrey_decay {M : ℝ} (hM : 1 < M) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ n : ℕ, 1 ≤ n → ∀ (x : ℝ) (v : V),
        W v * |iteratedDeriv n (fun y => F y v) x| ≤
          C * n.factorial * (A * (m - 1)) ^ n * (m - 1) *
            Real.exp (-(δ * (m - 1) * |x|)) := by
  sorry

theorem analytic_profile {m : ℝ} (hm : 1 < m) :
    ∀ F : ℝ → V → ℝ, IsProfile m F → Phase m F →
      ∀ v : V, AnalyticOnNhd ℝ (fun x => F x v) Set.univ := by
  sorry

end HardSphereShock

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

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

end HardSphereShock

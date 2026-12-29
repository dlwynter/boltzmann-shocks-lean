import HardSpheres.CollisionBounds
import OAI.MathematicalPhysics.Boltzmann.Collision.CollisionWeakMarginals

/-! Conversion between the physical gain and loss and the unnormalized collision densities. -/
noncomputable section
open MeasureTheory
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness

namespace HardSpheres

theorem gain_eq_upstream (g : Slice) (z : Z) :
    gain g z = gainDensity g z / (2 * Real.pi) := by
  rw [gainDensity_formula, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with p
  unfold gainTerm rate fiber
  ring

theorem loss_eq_upstream (g : Slice) (z : Z) :
    loss g z = lossDensity g z / (2 * Real.pi) := by
  rw [lossDensity_formula, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with p
  unfold lossTerm rate fiber
  ring

end HardSpheres

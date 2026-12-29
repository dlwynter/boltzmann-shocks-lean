import HardSpheres.Geometry
import OAI.MathematicalPhysics.Boltzmann.Collision.AngularPairTests

/-! Exact normalization of loss, with Fubini used only under integrability. -/
noncomputable section
open MeasureTheory
open OAI.BoltzmannNonuniqueness

namespace HardSpheres

theorem integrable_rate_sphere (v w : V) :
    Integrable (fun n : S => rate v (w, n)) sphereArea :=
  (integrable_collisionKernel_sphereArea v w).div_const _

theorem integral_rate_sphere (v w : V) :
    (∫ n : S, rate v (w, n) ∂sphereArea) = ‖v - w‖ := by
  simp only [rate, integral_div, integral_collisionKernel_sphereArea]
  field_simp

theorem integral_lossTerm_sphere (g : V → ℝ) (v w : V) :
    (∫ n : S, lossTerm g v (w, n) ∂sphereArea) = ‖v - w‖ * g v * g w := by
  simp only [lossTerm, integral_mul_const, integral_rate_sphere]

theorem loss_eq_frequency (g : Slice) (z : Z)
    (hi : Integrable (lossTerm (fiber g z.1) z.2) pairVol) :
    loss g z = g z * (∫ w : V, ‖z.2 - w‖ * g (z.1, w)) := by
  unfold loss pairVol at *
  rw [integral_prod _ hi]
  simp_rw [integral_lossTerm_sphere]
  simp only [fiber]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  ring

end HardSpheres

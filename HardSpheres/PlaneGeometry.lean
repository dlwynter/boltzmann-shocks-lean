import HardSpheres.Geometry
import OAI.MathematicalPhysics.Boltzmann.Branching.PlaneChart

noncomputable section
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.VelocityWeight
open OAI.BoltzmannNonuniqueness.TransverseLine
open OAI.BoltzmannNonuniqueness.TransverseAverage
open OAI.BoltzmannNonuniqueness.PlaneChart
open scoped RealInnerProductSpace

namespace HardSpheres

/-- Tangential coordinate of the frozen output velocity. -/
def tangentOrigin (v p : V) : ℝ :=
  inner ℝ (quarterTurn (direction (normal v p))) (transverse v)

theorem chart_displacement_exact (v p : V) (α β : ℝ) (hn : normal v p ≠ 0) :
    ‖chart v p α β - v‖ ^ 2 =
      (1 + slope v p ^ 2) * α ^ 2 + (β - tangentOrigin v p) ^ 2 := by
  have he := norm_direction hn
  have hr := line_reconstruct (direction (normal v p)) (transverse v) he
  have hline :
      line (direction (normal v p)) (offset v p - slope v p * α) β - transverse v =
      line (direction (normal v p)) (-slope v p * α) (β - tangentOrigin v p) := by
    conv_lhs => rhs; rw [← hr]
    simp only [line, offset, tangentOrigin]
    module
  rw [chart_displacement_norm_sq, hline, norm_line_sq _ _ _ he]
  ring

/-- The coefficient required for scaling the axial chart to Euclidean plane area. -/
theorem chart_slope_factor (v p : V) (hn : normal v p ≠ 0) :
    1 + slope v p ^ 2 = ‖v - p‖ ^ 2 / ‖normal v p‖ ^ 2 := by
  have hsplit : ‖v - p‖ ^ 2 = ‖normal v p‖ ^ 2 + VelocityWeight.axial (v - p) ^ 2 :=
    norm_sq_split (v - p)
  have hb : ‖normal v p‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  unfold PlaneChart.slope
  field_simp
  nlinarith [hsplit]

theorem chart_displacement_scaled (v p : V) (α β : ℝ) (hn : normal v p ≠ 0) :
    ‖chart v p α β - v‖ ^ 2 =
      (‖v - p‖ / ‖normal v p‖ * α) ^ 2 + (β - tangentOrigin v p) ^ 2 := by
  rw [chart_displacement_exact v p α β hn, chart_slope_factor v p hn]
  ring

end HardSpheres

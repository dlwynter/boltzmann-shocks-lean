import Shock.Equation
import Shock.Observables

/-! Loss projections valid without a constraint on transverse momentum. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open scoped RealInnerProductSpace
namespace Shock

variable {g : Y} {m : ℝ}

theorem inner_integrable (g : Y) (v : V) :
    Integrable (fun w => ⟪v,w⟫ * phys g w) := by
    apply ((moment_integrable 1 (by decide) g).norm.const_mul ‖v‖).mono'
      (by exact (show Continuous (fun w => ⟪v,w⟫ * phys g w) by fun_prop).aestronglyMeasurable)
    filter_upwards [] with w
    simp only [Real.norm_eq_abs,pow_one,abs_mul,abs_norm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)

theorem project_inner (hn : ∀ v, 0 ≤ phys g v) (v : V) :
    density g * ‖v‖^2 - (∫ w, ⟪v,w⟫ * phys g w) ≤ ‖v‖ * frequency8 (phys g) v := by
  have hi := (mass_integrable g).mul_const (‖v‖^2)
  have hj := inner_integrable g v
  have hk := frequency_integrable g v
  rw [density,frequency8,← integral_mul_const,← integral_const_mul,← integral_sub hi hj]
  apply integral_mono (hi.sub hj) (hk.const_mul _)
  intro w
  have hx := real_inner_le_norm v (v-w)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hx
  simp only [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right hx (hn w)]

theorem Fluxes.project_normal (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) (v : V) :
    speed m - density g * axial v ≤ frequency8 (phys g) v := by
  have hk := frequency_integrable g v
  rw [← h.mass,density,← integral_mul_const,
    ← integral_sub (axial_integrable g) ((mass_integrable g).mul_const _)]
  apply integral_mono ((axial_integrable g).sub ((mass_integrable g).mul_const _)) hk
  intro w
  have hx : axial w - axial v ≤ ‖v-w‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self (axial (w-v))).trans (abs_axial_le_norm _)
  simp only [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right hx (hn w)]

def cone (t : ℝ) := {v : V | |axial v| ≤ t*‖v‖}
theorem cone_meas (t) : MeasurableSet (cone t) :=
  measurableSet_le (by unfold axial; fun_prop) (by fun_prop)

end Shock

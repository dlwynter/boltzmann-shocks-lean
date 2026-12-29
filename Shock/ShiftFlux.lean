import Shock.Observables
import Shock.VelocityShift
import HardSpheres.Directions

/-! Transport fluxes of sums and translations tangent to the shock. -/
noncomputable section
open MeasureTheory HardSpheres
open scoped RealInnerProductSpace
namespace Shock

theorem phys_add (g h : Y) (v : V) : phys (g+h) v = phys g v + phys h v := add_div _ _ _

theorem density_add (g h : Y) : density (g+h) = density g + density h := by
  simp only [density,phys_add]
  exact integral_add (mass_integrable g) (mass_integrable h)

theorem Cubic.flux_add {φ : V → ℝ} {C : ℝ} (h : Cubic φ C) (g k : Y) :
    flux φ (g+k) = flux φ g + flux φ k := by
  simp only [flux,phys_add,mul_add]
  exact integral_add (h.flux_integrable g) (h.flux_integrable k)

theorem flux_velocityShift {a : V} (ha : axial a = 0) (g : Y) (φ : V → ℝ) :
    flux φ (velocityShift a g) = flux (fun v => φ (v+a)) g := by
  have he (v : V) : axial (v+a) = axial v := by
    change axial v + axial a = _
    rw [ha,add_zero]
  unfold flux
  rw [← integral_add_right_eq_self (fun v => axial v * φ v * phys (velocityShift a g) v) a]
  simp only [he,phys_velocityShift,add_sub_cancel_right]

theorem mass_flux_velocityShift {a : V} (ha : axial a = 0) (g : Y) :
    flux (fun _ => 1) (velocityShift a g) = flux (fun _ => 1) g := flux_velocityShift ha g _

theorem coord_flux_velocityShift {a : V} (ha : axial a = 0) (g : Y) (i : Fin 3) :
    flux (fun v => v i) (velocityShift a g) =
      flux (fun v => v i) g + a i * flux (fun _ => 1) g := by
  rw [flux_velocityShift ha]
  unfold flux
  rw [← integral_const_mul,← integral_add ((cubic_coord i).flux_integrable g)
    ((cubic_mass.flux_integrable g).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with v
  change axial v * (v i + a i) * phys g v = _
  ring

theorem axial_axis8_zero : axial (axis8 0) = 0 := by simp [axial,axis8]

theorem energy_flux_velocityShift (g : Y) :
    flux (fun v => ‖v‖^2) (velocityShift (axis8 0) g) =
      flux (fun v => ‖v‖^2) g + 2 * flux (fun v => v 0) g + flux (fun _ => 1) g := by
  rw [flux_velocityShift axial_axis8_zero]
  have hi : Integrable (fun v => axial v * ‖v‖^2 * phys g v + 2 * (axial v * v 0 * phys g v)) :=
    (cubic_energy.flux_integrable g).add (((cubic_coord 0).flux_integrable g).const_mul 2)
  unfold flux
  rw [← integral_const_mul,← integral_add (cubic_energy.flux_integrable g)
    (((cubic_coord 0).flux_integrable g).const_mul _),← integral_add hi (cubic_mass.flux_integrable g)]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [add_comm v, norm_add_sq_real,axis8_norm,axis8_inner]
  ring

end Shock

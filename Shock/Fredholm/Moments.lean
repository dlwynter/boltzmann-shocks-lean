import Shock.Fredholm.Invariants
import Shock.Fredholm.HighInverse

/-! The five physical moments and the midpoint phase. -/
noncomputable section
open MeasureTheory HardSpheres
open scoped ZeroAtInfty
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

variable {φ : V → ℝ}

lemma test_bound (hφ : ∀ v, |φ v| ≤ E v) (g : Velocity) (v : V) :
    ‖φ v * source g v‖ ≤ ‖g‖ * (E v ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_mul, le_mul_inv_iff₀ (pow_pos (E_pos v) _)]
  have he := mul_le_mul_of_nonneg_right (hφ v) (abs_nonneg (source g v))
  have hi := mul_le_mul_of_nonneg_right he (sq_nonneg (E v))
  linarith only [hi, source_bound g v]

lemma test_integrable (hc : Continuous φ) (hφ : ∀ v, |φ v| ≤ E v) (g : Velocity) :
    Integrable (fun v => φ v * source g v) := by
  apply ((integrable_inv_E_pow 2 le_rfl).const_mul ‖g‖).mono'
    (hc.mul (source_cont g)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (test_bound hφ g)

def momentLM (hc : Continuous φ) (hφ : ∀ v, |φ v| ≤ E v) : Velocity →ₗ[ℝ] ℝ where
  toFun g := ∫ v, φ v * source g v
  map_add' f g := by
    rw [← integral_add (test_integrable hc hφ f) (test_integrable hc hφ g)]
    apply integral_congr_ae
    filter_upwards [] with v
    change φ v * ((f.val v + g.val v) / load v) = _
    rw [add_div,mul_add]
    rfl
  map_smul' c f := by
    change (∫ v, φ v * source (c • f) v) = c * ∫ v, φ v * source f v
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    change φ v * ((c * f.val v) / load v) = _
    rw [mul_div_assoc,mul_left_comm]
    rfl

theorem moment_bound (hc : Continuous φ) (hφ : ∀ v, |φ v| ≤ E v) (f : Velocity) :
    ‖momentLM hc hφ f‖ ≤ velocityMass * ‖f‖ := by
  refine (norm_integral_le_of_norm_le ((integrable_inv_E_pow 2 le_rfl).const_mul ‖f‖)
    (Filter.Eventually.of_forall (test_bound hφ f))).trans_eq ?_
  rw [integral_const_mul,mul_comm]
  rfl

abbrev Functional (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

def moment (φ : V → ℝ) (hc : Continuous φ) (hφ : ∀ v, |φ v| ≤ E v) :
    Functional Velocity :=
  LinearMap.mkContinuous (E := Velocity) (F := ℝ) (σ := RingHom.id ℝ)
    (momentLM hc hφ) velocityMass (moment_bound hc hφ)

def massRow := moment (fun _ => 1) continuous_const (fun v => by simp [one_le_E v])
def momentumRow := moment axial (by unfold axial; fun_prop)
  (fun v => (abs_axial_le_norm v).trans (norm_le_E v))
def energyRow := moment (fun v => ‖v‖^2) (by fun_prop) (fun v => by
  rw [abs_of_nonneg (sq_nonneg _), E]; linarith)

def coordRow (i : Fin 3) := moment (fun v => v i) (by fun_prop)
  (fun v => (coord_bound8 v i).trans (norm_le_E v))

def moments : Velocity →L[ℝ] Moments :=
  massRow.prod (momentumRow.prod (energyRow.prod ((coordRow 0).prod (coordRow 1))))
def flux := moments.comp transport

def density := moment (fun v => (speed v)⁻¹)
  (speed_cont.inv₀ (fun v => (speed_pos v).ne')) (fun v => by
    rw [abs_of_pos (inv_pos.mpr (speed_pos v))]
    exact (inv_le_one_of_one_le₀ (one_le_speed v)).trans (one_le_E v))

def phase : Functional KineticPath := density.comp (eval (Y := Velocity) 0)

lemma density_apply (f : Velocity) : density f = ∫ v, physical f v := by
  have he (v : V) : (speed v)⁻¹ * source f v = physical f v := by
    rw [source,physical,load,div_div_eq_mul_div]
    have := speed_pos v
    have := W_pos v
    field_simp
  change (∫ v, (speed v)⁻¹ * source f v) = _
  simp_rw [he]

theorem phase_apply (h : KineticPath) : phase h = ∫ v, physical (h 0) v := density_apply _

theorem flux_apply (h : Velocity) :
    flux h = (∫ v, (1:ℝ) * (axial v * physical h v),
      ∫ v, axial v * (axial v * physical h v),
      ∫ v, ‖v‖ ^ 2 * (axial v * physical h v),
      ∫ v : V, v 0 * (axial v * physical h v),
      ∫ v : V, v 1 * (axial v * physical h v)) := by
  simp_rw [← transport_physical]
  rfl

end Shock.Fredholm

import Shock.Spec
import Shock.PathLimits

/-! Linear observables of a full velocity slice and absolutely convergent fluxes. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
namespace Shock

structure Cubic (φ : V → ℝ) (C : ℝ) : Prop where
  meas : Measurable φ
  nn : 0 ≤ C
  bound : ∀ v, |φ v| ≤ C * (E v * bracket v)


variable {φ : V → ℝ} {C : ℝ}

theorem Cubic.transport_bound (h : Cubic φ C) (v : V) :
    |axial v * φ v| ≤ C * E v ^ 2 := by
  have hl := (abs_axial_le_norm v).trans (norm_le_bracket v)
  rw [abs_mul]
  refine (mul_le_mul hl (h.bound _) (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq ?_
  linear_combination C * E v * bracket_sq v

theorem Cubic.flux_integrable (h : Cubic φ C) (g : Y) :
    Integrable (fun v => axial v * φ v * phys g v) :=
  test_integrable ((show Measurable axial by unfold axial; fun_prop).mul h.meas)
    h.transport_bound g

theorem Cubic.flux_continuous (h : Cubic φ C) : Continuous (flux φ) :=
  (testCLM _ ((show Measurable axial by unfold axial; fun_prop).mul h.meas)
    h.transport_bound).continuous


theorem cubic_mass : Cubic (fun _ => 1) 1 := by
  refine ⟨measurable_const,zero_le_one,fun v => ?_⟩
  rw [abs_one,one_mul]
  exact one_le_mul_of_one_le_of_one_le (one_le_E v) (one_le_bracket v)

theorem cubic_coord (i : Fin 3) : Cubic (fun v => v i) 1 := by
  refine ⟨by fun_prop,zero_le_one,fun v => ?_⟩
  have hn := PiLp.norm_apply_le v i
  rw [Real.norm_eq_abs] at hn
  rw [one_mul]
  exact hn.trans ((norm_le_E v).trans (le_mul_of_one_le_right (E_pos v).le (one_le_bracket v)))

theorem cubic_energy : Cubic (fun v => ‖v‖^2) 1 := by
  refine ⟨by fun_prop,zero_le_one,fun v => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _),one_mul]
  exact (show ‖v‖^2 ≤ E v by unfold E; linarith).trans
    (le_mul_of_one_le_right (E_pos v).le (one_le_bracket v))



def pressure (m : ℝ) := speed m ^ 2 + 1
def heat (m : ℝ) := speed m * (speed m ^ 2 + 5)

theorem speed_sq (m : ℝ) : speed m ^ 2 = 5/3 * (max 1 m)^2 := by
  rw [speed,mul_pow,Real.sq_sqrt (by norm_num)]

theorem speed_lower (m : ℝ) : 1 ≤ speed m := by
  have h : 0 ≤ speed m := by unfold speed; positivity
  nlinarith [speed_sq m,le_max_left (1:ℝ) m]

theorem pressure_pos (m : ℝ) : 0 < pressure m := by unfold pressure; positivity

theorem moment_integrable (k : ℕ) (hk : k ≤ 4) (g : Y) :
    Integrable (fun v => ‖v‖ ^ k * phys g v) := by
  apply test_integrable (C := 1) (by fun_prop)
  intro v
  rw [abs_of_nonneg (by positivity),one_mul]
  calc
    _ ≤ bracket v ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket _) _
    _ ≤ bracket v ^ 4 := pow_le_pow_right₀ (one_le_bracket v) hk
    _ = E v ^ 2 := by rw [show 4 = 2*2 from rfl,pow_mul,bracket_sq]

theorem mass_integrable (g : Y) : Integrable (phys g) := by
  simpa using moment_integrable 0 (by decide) g

theorem axial_integrable (g : Y) : Integrable (fun v => axial v * phys g v) := by
  simpa using cubic_mass.flux_integrable g

theorem normal_pressure_integrable (g : Y) :
    Integrable (fun v => axial v * axial v * phys g v) :=
  (cubic_coord (Fin.last 2)).flux_integrable g

variable {m : ℝ} {g : Y}

theorem Fluxes.mass (h : Fluxes m g) : (∫ v, axial v * phys g v) = speed m := by
  simpa [flux] using h.1

theorem Fluxes.normal (h : Fluxes m g) :
    (∫ v, axial v * axial v * phys g v) = Shock.pressure m := by
  exact (h.2.1 (Fin.last 2)).trans (axial_axis _)

/-- Cauchy–Schwarz in a form avoiding the construction of a new measure. -/
theorem Fluxes.square (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v)
    {φ : V → ℝ} (hi : Integrable (fun v => φ v ^ 2 * phys g v))
    (hj : Integrable (fun v => axial v * φ v * phys g v)) :
    flux φ g ^ 2 ≤ pressure m * ∫ v, φ v ^ 2 * phys g v := by
  let P := pressure m
  let A := flux φ g
  have ht := normal_pressure_integrable g
  have hpos : 0 ≤ ∫ v, (P^2 * (φ v ^ 2 * phys g v) + A^2 * (axial v * axial v * phys g v)) -
      (2*P*A) * (axial v * φ v * phys g v) := by
    apply integral_nonneg
    intro v
    simp only [Pi.zero_apply]
    linarith only [mul_nonneg (sq_nonneg (P*φ v-A*axial v)) (hn v)]
  have hk : Integrable (fun v => P^2 * (φ v ^ 2 * phys g v) + A^2 *
      (axial v * axial v * phys g v)) :=
    (hi.const_mul _).add (ht.const_mul _)
  rw [integral_sub hk (hj.const_mul _), integral_add (hi.const_mul _) (ht.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,h.normal] at hpos
  apply le_of_mul_le_mul_left _ (pressure_pos m)
  unfold A P flux at *
  linarith only [hpos]

theorem Fluxes.density_bound (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    speed m ^ 2 ≤ pressure m * density g := by
  have hi : Integrable (fun v => (1:ℝ) ^ 2 * phys g v) := by simpa using mass_integrable g
  have hu := h.square hn hi (cubic_mass.flux_integrable g)
  rw [h.1] at hu
  simpa [density] using hu

theorem Fluxes.fourth_bound (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    heat m ^ 2 ≤ pressure m * moment 4 g := by
  have hi : Integrable (fun v => (‖v‖ ^ 2) ^ 2 * phys g v) := by
    simpa only [← pow_mul] using moment_integrable 4 le_rfl g
  have hu := h.square hn hi (cubic_energy.flux_integrable g)
  rw [h.2.2] at hu
  simpa only [← pow_mul,moment,heat] using hu

theorem Fluxes.density_floor (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    5/8 ≤ density g := by
  apply le_of_mul_le_mul_left _ (pressure_pos m)
  refine le_trans ?_ (h.density_bound hn)
  unfold pressure
  nlinarith [speed_sq m,le_max_left (1:ℝ) m]

end Shock

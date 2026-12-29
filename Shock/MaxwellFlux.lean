import Shock.GaussianFlux

noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
namespace Shock
variable {T : ℝ}

theorem maxwell_mass_flux (ρ u : ℝ) (hT : 0 < T) :
    flux (fun _ => 1) (maxwell ρ u T hT) = ρ*u := by
  have h := maxwell_tensor ρ u hT (fun _ => 1) (fun _ => 1) (fun x => x)
  simp only [one_mul,line_first hT] at h
  unfold flux
  simp only [mul_one]
  refine h.trans ?_
  unfold J
  have he := amplitude_J ρ hT
  unfold J at he
  linear_combination u * he

theorem maxwell_momentum_flux (ρ u : ℝ) (hT : 0 < T) (i : Fin 3) :
    flux (fun v => v i) (maxwell ρ u T hT) = axis (ρ*(u^2+T)) i := by
  have h₀ := maxwell_tensor ρ u hT (fun x => x) (fun _ => 1) (fun x => x)
  have h₁ := maxwell_tensor ρ u hT (fun _ => 1) (fun x => x) (fun x => x)
  have h₂ := maxwell_tensor ρ u hT (fun _ => 1) (fun _ => 1) (fun x => x^2)
  simp only [one_mul,mul_one,line_first hT,line_second hT,zero_mul,mul_zero] at h₀ h₁ h₂
  fin_cases i
  · simpa [flux,axial,axis,mul_comm] using h₀
  · simpa [flux,axial,axis,mul_comm] using h₁
  · simp [flux,axial,axis,← sq]
    rw [h₂]
    have he := amplitude_J ρ hT
    unfold J at *
    linear_combination (u^2+T) * he

theorem cubic_coord_sq (i : Fin 3) : Cubic (fun v => v i ^ 2) 1 := by
  refine ⟨by fun_prop,zero_le_one,?_⟩
  intro v
  rw [abs_of_nonneg (sq_nonneg _),one_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (E_pos v).le (one_le_bracket v))
  have hn := PiLp.norm_apply_le v i
  rw [Real.norm_eq_abs] at hn
  unfold E
  nlinarith [sq_abs (v i),pow_le_pow_left₀ (abs_nonneg _) hn 2]

theorem energy_decompose (g : Y) :
    flux (fun v => ‖v‖^2) g = flux (fun v => v 0 ^ 2) g +
      flux (fun v => v 1 ^ 2) g + flux (fun v => v 2 ^ 2) g := by
  have h := fun i => (cubic_coord_sq i).flux_integrable g
  have hi : Integrable (fun v => axial v * (v 0 ^ 2) * phys g v +
    axial v * (v 1 ^ 2) * phys g v) := (h 0).add (h 1)
  unfold flux
  rw [← integral_add (h 0) (h 1),← integral_add hi (h 2)]
  apply integral_congr_ae
  filter_upwards [] with v
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  ring

theorem maxwell_energy_flux (ρ u : ℝ) (hT : 0 < T) :
    flux (fun v => ‖v‖^2) (maxwell ρ u T hT) = ρ*u*(u^2+5*T) := by
  have h₀ := maxwell_tensor ρ u hT (fun x => x^2) (fun _ => 1) (fun x => x)
  have h₁ := maxwell_tensor ρ u hT (fun _ => 1) (fun x => x^2) (fun x => x)
  have h₂ := maxwell_tensor ρ u hT (fun _ => 1) (fun _ => 1) (fun x => x^3)
  simp only [one_mul,mul_one,line_first hT,line_second hT,line_third hT] at h₀ h₁ h₂
  rw [energy_decompose]
  unfold flux
  have hz (v : V) : axial v = v 2 := rfl
  have he (v : V) (i : Fin 3) : v 2 * v i ^ 2 = v i ^ 2 * v 2 := mul_comm _ _
  have he₂ (v : V) : v 2 ^ 2 * v 2 = v 2 ^ 3 := by ring
  simp_rw [hz, he, he₂]
  rw [h₀,h₁,h₂]
  have he := amplitude_J ρ hT
  unfold J at *
  linear_combination u * (u^2+5*T) * he

end Shock

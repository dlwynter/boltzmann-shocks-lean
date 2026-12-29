import Shock.MaxwellFlux
import HardSpheres.Directions

/-! The unweighted second moment needed to control collision frequency. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock

theorem coord_sq_integrable (g : Y) (i : Fin 3) :
    Integrable (fun v => (v i)^2 * phys g v) := by
  apply test_integrable (C := 1) (by fun_prop)
  intro v
  rw [abs_of_nonneg (sq_nonneg _),one_mul,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((coord_bound8 v i).trans (norm_le_E v)) 2

theorem moment_two_decompose (g : Y) :
    moment 2 g = (∫ v, (v 0)^2 * phys g v) + (∫ v, (v 1)^2 * phys g v) +
      ∫ v, (v 2)^2 * phys g v := by
  have hi : Integrable (fun v => (v 0)^2 * phys g v + (v 1)^2 * phys g v) :=
    (coord_sq_integrable g 0).add (coord_sq_integrable g 1)
  rw [moment,← integral_add (coord_sq_integrable g 0) (coord_sq_integrable g 1),
    ← integral_add hi (coord_sq_integrable g 2)]
  apply integral_congr_ae
  filter_upwards [] with v
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,add_mul]

theorem moment_two_maxwell {T : ℝ} (ρ u : ℝ) (hT : 0 < T) :
    moment 2 (maxwell ρ u T hT) = ρ * (u^2+3*T) := by
  have h₀ := maxwell_tensor ρ u hT (fun x => x^2) (fun _ => 1) (fun _ => 1)
  have h₁ := maxwell_tensor ρ u hT (fun _ => 1) (fun x => x^2) (fun _ => 1)
  have h₂ := maxwell_tensor ρ u hT (fun _ => 1) (fun _ => 1) (fun x => x^2)
  simp only [one_mul,mul_one,line_second hT,line_zero] at h₀ h₁ h₂
  rw [moment_two_decompose,h₀,h₁,h₂]
  linear_combination (u^2+3*T) * amplitude_J ρ hT

end Shock

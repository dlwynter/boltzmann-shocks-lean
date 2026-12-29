import Shock.MaxwellFlux
import Shock.Equation

/-! End-state algebra and the gain at the unit Gaussian. The last
calculation is adapted from the original Shock.Checks. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock

theorem compression_speed (m : ℝ) :
    compression m * (speed m ^ 2 + 5) = 4 * speed m ^ 2 := by
  rw [speed_sq,compression]
  field_simp

theorem temperature_speed (m : ℝ) :
    (speed m / compression m) ^ 2 + 5 * temperature m = speed m ^ 2 + 5 := by
  have h : 0 < max 1 m := lt_max_of_lt_left one_pos
  rw [div_pow,speed_sq,temperature,compression]
  field_simp
  ring

theorem pressure_speed (m : ℝ) :
    compression m * ((speed m / compression m)^2 + temperature m) = speed m^2+1 := by
  have h : 0 < max 1 m := lt_max_of_lt_left one_pos
  rw [div_pow,speed_sq,temperature,compression]
  field_simp
  ring

theorem left_fluxes (m : ℝ) : Fluxes m (left m) := by
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [left,maxwell_mass_flux,one_mul]
  · rw [left,maxwell_momentum_flux,one_mul]
  · rw [left,maxwell_energy_flux,one_mul,mul_one]

theorem right_fluxes (m : ℝ) : Fluxes m (right m) := by
  have hc := mul_div_cancel₀ (speed m) (compression_pos m).ne'
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [right,maxwell_mass_flux,hc]
  · rw [right,maxwell_momentum_flux,pressure_speed]
  · rw [right,maxwell_energy_flux,hc,temperature_speed]

def unitGaussian := gaussian 1 0 Real.pi Real.pi_pos

theorem unitGaussian_eq (v) : phys unitGaussian v = Real.exp (-Real.pi * ‖v‖^2) := by
  have he : axis 0 = 0 := norm_eq_zero.mp (by simp)
  rw [unitGaussian,phys_gaussian,he,sub_zero,one_mul]

theorem unitGaussian_frequency : frequency8 (phys unitGaussian) 0 = 2/Real.pi := by
  have hg : Real.Gamma 2 = 1 := by simp
  have hh := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
    (by norm_num : (-1:ℝ) < 3) Real.pi_pos
  rw [show -((3:ℝ)+1)/2 = -2 by norm_num,show ((3:ℝ)+1)/2 = 2 by norm_num,
    Real.rpow_neg Real.pi_pos.le,hg] at hh
  simp only [Real.rpow_ofNat,mul_one] at hh
  have hv : (volume : Measure V).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  simp only [frequency8,unitGaussian_eq,zero_sub,norm_neg]
  rw [integral_fun_norm_addHaar (volume : Measure V) (fun r : ℝ => r*Real.exp (-Real.pi*r^2))]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,hv]
  have he (r : ℝ) : r^2*(r*Real.exp (-Real.pi*r^2)) = r^3 * Real.exp (-Real.pi*r^2) := by ring
  simp_rw [he]
  rw [hh]
  have := Real.pi_pos; field_simp; ring

theorem gaussian_normalization : GainV (phys unitGaussian) 0 = 2/Real.pi := by
  have hp := Real.pi_pos
  have he : unitGaussian = maxwell 1 0 (1/(2*Real.pi)) (by positivity) := by
    have ha : amplitude 1 (1/(2*Real.pi)) = 1 := by
      rw [amplitude,mul_one_div_cancel (show 2*Real.pi ≠ 0 by positivity),Real.one_rpow,div_one]
    have hb : 1/(2*(1/(2*Real.pi))) = Real.pi := by field_simp
    simp only [unitGaussian,maxwell,ha,hb]
  have hq : velocityQ (phys unitGaussian) 0 = 0 := by
    rw [he]; exact maxwell_Q zero_le_one _ _ _ _
  rw [velocityQ,unitGaussian_frequency,unitGaussian_eq] at hq
  simpa using sub_eq_zero.mp hq

end Shock

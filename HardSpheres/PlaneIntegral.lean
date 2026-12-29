import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic

/-! A sharp two-dimensional plane integral for the weight of order eight. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HardSpheres

private theorem radial_primitive_deriv (r : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / 6 : ℝ) * ((1 + t ^ 2) ^ 3)⁻¹)
      (r / (1 + r ^ 2) ^ 4) r := by
  have hp : (1 + r ^ 2) ^ 3 ≠ 0 := by positivity
  convert! ((((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).pow 2)).pow 3).inv hp).const_mul
    (-(1 / 6 : ℝ)) using 1
  simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

private theorem radial_primitive_limit :
    Tendsto (fun t : ℝ => -(1 / 6 : ℝ) * ((1 + t ^ 2) ^ 3)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (1 + t ^ 2) ^ 3) atTop atTop := by
    exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  simpa using h.inv_tendsto_atTop.const_mul (-(1 / 6 : ℝ))

theorem integrable_radial_plane_weight :
    IntegrableOn (fun r : ℝ => r / (1 + r ^ 2) ^ 4) (Ioi 0) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun r _ => radial_primitive_deriv r)
    (fun r hr => div_nonneg hr.le (by positivity))
    radial_primitive_limit

theorem integral_radial_plane_weight :
    (∫ r : ℝ in Ioi 0, r / (1 + r ^ 2) ^ 4) = 1 / 6 := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ => radial_primitive_deriv r)
    (fun r hr => div_nonneg hr.le (by positivity))
    radial_primitive_limit

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem integrable_plane_weight :
    Integrable (fun u : Plane => ((1 + ‖u‖ ^ 2) ^ 4)⁻¹) := by
  have hi := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure Plane)) (r := 8) (by norm_num)
  simpa only [show (- (8 : ℝ) / 2) = -(4 : ℕ) by norm_num,
    Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using hi

theorem integral_plane_weight :
    (∫ u : Plane, ((1 + ‖u‖ ^ 2) ^ 4)⁻¹) = Real.pi / 3 := by
  rw [integral_fun_norm_addHaar (volume : Measure Plane)
    (fun r : ℝ => ((1 + r ^ 2) ^ 4)⁻¹)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
    pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (∫ r : ℝ in Ioi 0, r * ((1 + r ^ 2) ^ 4)⁻¹) = 1 / 6 from
    by simpa only [div_eq_mul_inv] using integral_radial_plane_weight]
  have hv : (volume : Measure Plane).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal,
      Real.pi_nonneg]
  rw [hv]
  ring

theorem integrable_plane_weight_scaled {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : Plane => ((1 + ‖u‖ ^ 2 / s ^ 2) ^ 4)⁻¹) := by
  have hi := integrable_plane_weight.comp_smul (inv_ne_zero hs.ne')
  simpa only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
    mul_pow, inv_pow, div_eq_mul_inv, mul_comm] using hi

theorem integral_plane_weight_scaled {s : ℝ} (hs : 0 < s) :
    (∫ u : Plane, ((1 + ‖u‖ ^ 2 / s ^ 2) ^ 4)⁻¹) = Real.pi * s ^ 2 / 3 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    (fun u : Plane => ((1 + ‖u‖ ^ 2) ^ 4)⁻¹) hs.le
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
    mul_pow, inv_pow, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    integral_plane_weight] at h
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

end HardSpheres

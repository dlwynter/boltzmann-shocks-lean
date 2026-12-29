import Shock.SmoothGain

/-! Linearity and bounds for the collision frequency. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

theorem freq_linear (s t : ℝ) (g h : Y) (v : V) :
    frequency8 (phys (s • g + t • h)) v =
      s*frequency8 (phys g) v + t*frequency8 (phys h) v := by
  unfold frequency8
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((frequency_integrable g v).const_mul _) ((frequency_integrable h v).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [phys_add,phys_smul]
  ring

theorem freq_abs (g : Y) (v : V) : |frequency8 (phys g) v| ≤ bracket v * (2*velocityMass) * ‖g‖ := by
  have hn (w) := And.intro (abs_nonneg (phys g w)) (phys_bound g w)
  have hi := integrable_frequency8 (phys_continuous g).measurable.abs hn
  have h := frequency_sixth hi (fun w => (hn w).1) (sixth_le_eighth hn) v
  have hh : |frequency8 (phys g) v| ≤ frequency8 (fun w => |phys g w|) v := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi v)
    filter_upwards [] with w
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  refine hh.trans (h.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (show 1+‖v‖ ≤ 2*bracket v by
    linarith [one_le_bracket v,norm_le_bracket v]) (mul_nonneg (norm_nonneg g) velocityMass_nonneg)]
end Shock

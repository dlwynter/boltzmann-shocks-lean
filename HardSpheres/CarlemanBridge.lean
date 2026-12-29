import HardSpheres.CollisionBounds
import OAI.MathematicalPhysics.Boltzmann.Collision.CarlemanIdentity

/-! The Carleman formula for pointwise gain. -/

noncomputable section
open MeasureTheory
open OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace HardSpheres

theorem nonnegativeGain_self (g : V → ℝ≥0∞) (v : V) :
    nonnegativeGain g g v =
      ∫⁻ p : V × S, ENNReal.ofReal (collisionKernel v p.1 p.2) *
        (g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2)) ∂pairVol := by
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (collisionKernel v p.1 p.2) / 2 *
    (g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2) +
     g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2)) = _
  rw [← two_mul, div_eq_mul_inv]
  calc
    _ = (ENNReal.ofReal (collisionKernel v p.1 p.2) * ((2 : ℝ≥0∞)⁻¹ * 2)) *
        (g (scatterLeft v p.1 p.2) * g (scatterRight v p.1 p.2)) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

theorem ofReal_gain_integral_eq_chart {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ}
    (hm : Measurable g) (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    ENNReal.ofReal (∫ p, gainTerm g v p ∂pairVol) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        chartGain (volume.withDensity (fun w => ENNReal.ofReal (g w)))
          (fun w => ENNReal.ofReal (g w)) v := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_gainTerm hM hm hg v)
    (Filter.Eventually.of_forall (gainTerm_nonneg (fun w => (hg w).1) v))]
  rw [← nonnegativeGain_eq_chartGain
    (f := fun w => ENNReal.ofReal (g w)) (g := fun w => ENNReal.ofReal (g w))
    (by fun_prop) (by fun_prop) v, nonnegativeGain_self]
  have hmeas : Measurable (fun p : V × S =>
      ENNReal.ofReal (collisionKernel v p.1 p.2) *
        (ENNReal.ofReal (g (scatterLeft v p.1 p.2)) *
          ENNReal.ofReal (g (scatterRight v p.1 p.2)))) := by
    unfold collisionKernel scatterLeft scatterRight normalComponent
    fun_prop
  rw [← lintegral_const_mul _ hmeas]
  apply lintegral_congr
  intro p
  rw [gainTerm, ENNReal.ofReal_mul (mul_nonneg (rate_nonneg v p) (hg _).1),
    ENNReal.ofReal_mul (rate_nonneg v p)]
  rw [rate, ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [div_eq_mul_inv]
  ac_rfl

end HardSpheres

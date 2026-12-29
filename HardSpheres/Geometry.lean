import HardSpheres.Spec
import Mathlib.Tactic

/-! Collision geometry in polynomial velocity weights. -/

noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace

namespace HardSpheres

theorem E_pos (v : V) : 0 < E v := by
  unfold E
  positivity

theorem one_le_E (v : V) : 1 ≤ E v := by
  unfold E
  nlinarith [sq_nonneg ‖v‖]

theorem W_pos (v : V) : 0 < W v := pow_pos (E_pos v) _

theorem one_le_W (v : V) : 1 ≤ W v := one_le_pow₀ (one_le_E v)

theorem scatter_E (v w : V) (n : S) :
    E (scatterLeft v w n) + E (scatterRight v w n) = E v + E w := by
  have h := scatter_energy v w n (mem_sphere_zero_iff_norm.mp n.property)
  simp only [E]
  linarith

theorem scatter_displacement_sq (v w : V) (n : S) :
    ‖scatterLeft v w n - v‖ ^ 2 + ‖scatterRight v w n - v‖ ^ 2 = ‖w - v‖ ^ 2 := by
  simpa using scatter_centered_energy v w v n
    (mem_sphere_zero_iff_norm.mp n.property)

theorem scatterLeft_dist_le (v w : V) (n : S) :
    ‖scatterLeft v w n - v‖ ≤ ‖w - v‖ := by
  have h := scatter_displacement_sq v w n
  nlinarith [sq_nonneg ‖scatterRight v w n - v‖,
    norm_nonneg (scatterLeft v w n - v), norm_nonneg (w - v)]

theorem scatterRight_dist_le (v w : V) (n : S) :
    ‖scatterRight v w n - v‖ ≤ ‖w - v‖ := by
  have h := scatter_displacement_sq v w n
  nlinarith [sq_nonneg ‖scatterLeft v w n - v‖,
    norm_nonneg (scatterRight v w n - v), norm_nonneg (w - v)]

theorem scatter_product_E (v w : V) (n : S) :
    E v + E w - 1 ≤ E (scatterLeft v w n) * E (scatterRight v w n) := by
  have h := scatter_E v w n
  nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_E (scatterLeft v w n)))
    (sub_nonneg.mpr (one_le_E (scatterRight v w n)))]

theorem scatter_product_W (v w : V) (n : S) :
    (E v + E w - 1) ^ 4 ≤ W (scatterLeft v w n) * W (scatterRight v w n) := by
  rw [W, W, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith [one_le_E v, one_le_E w])
    (scatter_product_E v w n) _

theorem rate_nonneg (v : V) (p : V × S) : 0 ≤ rate v p :=
  div_nonneg (collisionKernel_nonneg _ _ _) (by positivity)

end HardSpheres

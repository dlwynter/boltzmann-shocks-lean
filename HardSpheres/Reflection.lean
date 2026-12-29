import HardSpheres.WeakForm
import OAI.MathematicalPhysics.Boltzmann.Branching.NormalOutgoingSymmetry

/-! Change from impact normals to outgoing directions. -/

noncomputable section
open MeasureTheory Set Filter Topology
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace HardSpheres
open OAI.BoltzmannNonuniqueness.ReferenceGeometry
open scoped ENNReal RealInnerProductSpace

abbrev VelPair8 := V × V

def angularCost8 (F : VelPair8 → ℝ) (p : VelPair8) :=
  ∫ n : S, collisionKernel p.1 p.2 n * F (scatterPair n p) ∂sphereArea

theorem measurable_scatter8 (p : VelPair8) :
    Measurable (fun n : S => scatterPair n p) := by
  unfold scatterPair scatterLeft scatterRight normalComponent
  fun_prop

theorem angular_integrable8 {F : VelPair8 → ℝ} {C : ℝ} (hm : Measurable F)
    (hf : ∀ p, |F p| ≤ C) (p : VelPair8) :
    Integrable (fun n : S => collisionKernel p.1 p.2 n * F (scatterPair n p)) sphereArea := by
  have h := integrable_collisionKernel_sphereArea p.1 p.2
  have h' : Measurable (fun n : S => F (scatterPair n p)) := hm.comp (measurable_scatter8 p)
  apply (h.mul_const C).mono' (h.aestronglyMeasurable.mul h'.aestronglyMeasurable)
  filter_upwards [] with n
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (collisionKernel_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf _) (collisionKernel_nonneg _ _ _)

theorem angular_id8 {F : VelPair8 → ℝ} {C : ℝ} (hm : Measurable F)
    (hf : ∀ p, |F p| ≤ C) (hp : ∀ p, 0 ≤ F p) (p : VelPair8) :
    ENNReal.ofReal (angularCost8 F p) =
      (ENNReal.ofReal ‖p.1-p.2‖*(2:ℝ≥0∞)⁻¹) * ∫⁻ n : S,
        ENNReal.ofReal (F (child p.1 p.2 n.1,p.1+p.2-child p.1 p.2 n.1)) ∂sphereArea := by
  let G := fun w => ENNReal.ofReal (F (w,p.1+p.2-w))
  have hg : Measurable G := ENNReal.measurable_ofReal.comp (hm.comp
    (show Measurable (fun w => (w,p.1+p.2-w)) by fun_prop))
  unfold angularCost8
  rw [ofReal_integral_eq_lintegral_ofReal (angular_integrable8 hm hf p)
    (Eventually.of_forall fun n => mul_nonneg (collisionKernel_nonneg _ _ _) (hp _))]
  refine Eq.trans ?_ (normal_left_integral p.1 p.2 hg)
  apply lintegral_congr
  intro n
  have hs := scatter_momentum p.1 p.2 n.1
  have he : p.1+p.2-scatterLeft p.1 p.2 n.1 = scatterRight p.1 p.2 n.1 := by
    rw [← hs,add_sub_cancel_left]
  rw [ENNReal.ofReal_mul (collisionKernel_nonneg _ _ _)]
  unfold G
  rw [he]
  rfl

end HardSpheres

import Shock.Cylinder

/-! Individual gain and loss marginals for the cubic test class. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

open OAI.BoltzmannNonuniqueness.CollisionCompactness

def birth (φ : V → ℝ) (v w : V) :=
  (∫ n : S, collisionKernel v w n * φ (scatterLeft v w n) ∂sphereArea) / (2*Real.pi)

end Shock

import HardSpheres.Spec
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! Full velocity space in weighted coordinates. The value stored for a distribution
at velocity v is W(v) times its physical value. The same space stores sources
with the source weight W(v) / √E(v). -/
noncomputable section
open scoped ZeroAtInfty
namespace Shock

open HardSpheres (V)

/-- Bundle the standard norm and the metric it induces together for iterated
function spaces. Every continuous function vanishing at infinity is allowed. -/
def Weighted := C₀(V, ℝ)
instance : NormedAddCommGroup Weighted := inferInstanceAs (NormedAddCommGroup C₀(V, ℝ))
instance : NormedSpace ℝ Weighted := inferInstanceAs (NormedSpace ℝ C₀(V, ℝ))
instance : CompleteSpace Weighted := inferInstanceAs (CompleteSpace C₀(V, ℝ))

def Weighted.val (g : Weighted) : C₀(V, ℝ) := g

@[fun_prop] theorem Weighted.continuous_val : Continuous Weighted.val :=
  continuous_id (X := C₀(V, ℝ))

end Shock

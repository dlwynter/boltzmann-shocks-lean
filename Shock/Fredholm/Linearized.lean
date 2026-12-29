import Shock.Fredholm.Velocity
import HardSpheres.Expansion
import HardSpheres.HighVelocity

noncomputable section
open HardSpheres
namespace Shock.Fredholm

/-- Exact differentiation at the level of the physical, signed collision integral. -/
def linearized (f h : Velocity) (v : V) :=
  linearPart (physical f) (physical h) v - frequency8 (physical f) v * physical h v

theorem expansion (f h : Velocity) (e : ℝ) (v : V) :
    velocityQ (physical (f + e • h)) v = velocityQ (physical f) v +
      e * (linearized f h v + e * velocityQ (physical h) v) := by
  have he : physical (f + e • h) = fun v => physical f v + e * physical h v := by
    funext w
    change (f.val w + e * h.val w) / W w = _
    rw [add_div,mul_div_assoc]; rfl
  rw [he]
  exact velocityQ_expansion (norm_nonneg f) (norm_nonneg h)
    (physical_cont f).measurable (physical_cont h).measurable
    (physical_bound f) (physical_bound h) e v

end Shock.Fredholm

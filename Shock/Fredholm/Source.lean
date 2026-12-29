import Shock.Fredholm.Bilinear

/-! Physical values, source weights and the pointwise absolute value. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory
open scoped ZeroAtInfty
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma physical_ext {f g : Velocity} (h : ∀ v, physical f v = physical g v) : f = g :=
  (ZeroAtInftyContinuousMap.ext fun v =>
    (div_left_inj' (W_pos v).ne').mp (h v))

lemma source_speed (f : Velocity) (v : V) : source f v = speed v * physical f v := by
  rw [source,load,div_div_eq_mul_div,physical,mul_div_assoc',mul_comm]

def modulus (f : Velocity) : Velocity :=
  ⟨⟨fun v => ‖f.val v‖,f.val.continuous.norm⟩,by simpa using (zero_at_infty f.val).norm⟩

lemma modulus_apply (f : Velocity) (v : V) : physical (modulus f) v = |physical f v| := by
  change ‖f.val v‖ / W v = |f.val v / W v|
  rw [abs_div,Real.norm_eq_abs,abs_of_pos (W_pos _)]

end Shock.Fredholm

import Shock.Maxwell

/-! A velocity translation acts on the full weighted space. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open scoped ZeroAtInfty
namespace Shock

private theorem shifted_decay (a : V) (g : Y) :
    Tendsto (fun v => W v * phys g (v-a)) (cocompact V) (𝓝 0) := by
  have hs : Tendsto (fun v => v-a) (cocompact V) (cocompact V) := by
    simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-a)).map_cocompact.le
  let C := 2 * E a
  have ht := ((zero_at_infty g.val).comp hs).norm.const_mul (C^4)
  rw [norm_zero,mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun v => norm_nonneg _) (fun v => ?_) ht
  have h : E v ≤ C * E (v-a) := by
    have ha := norm_add_le (v-a) a
    rw [sub_add_cancel] at ha
    unfold C E
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2,
      sq_nonneg (‖v-a‖-‖a‖),mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖v-a‖)]
  simp only [Real.norm_eq_abs,Function.comp_apply,abs_mul,abs_of_pos (W_pos v),← weighted_abs]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa only [W,mul_pow] using pow_le_pow_left₀ (E_pos v).le h 4

def velocityShift (a : V) (g : Y) : Y :=
  { toFun := fun v => W v * phys g (v-a)
    continuous_toFun := by unfold W E; fun_prop
    zero_at_infty' := shifted_decay a g }

@[simp] theorem phys_velocityShift (a : V) (g : Y) (v : V) :
    phys (velocityShift a g) v = phys g (v-a) :=
  mul_div_cancel_left₀ _ (W_pos v).ne'

@[simp] theorem density_velocityShift (a : V) (g : Y) :
    density (velocityShift a g) = density g := by
  simp only [density,phys_velocityShift]
  exact integral_sub_right_eq_self (phys g) a

end Shock

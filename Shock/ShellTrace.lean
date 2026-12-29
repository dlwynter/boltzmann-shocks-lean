import Shock.ShellInversion
import Shock.Lower

/-! The spherical density is continuous even at zero radius. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped ENNReal
namespace Shock

def centered (g : Y) (v p : V) : ℂ := phys g (v+p)
def inputs (v : V) (z : ShellPoint) := (v + (shellPair z).1,v + (shellPair z).2)
def amplitudePair (g : Y) (v : V) (z : ShellPoint) :=
  jac z * phys g (inputs v z).1 * phys g (inputs v z).2

theorem pull_center (g : Y) (v z) :
    pull (tensor (centered g v) (centered g v)) z = (amplitudePair g v z : ℂ) := by
  simp only [pull,tensor,centered,amplitudePair,inputs,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem E_sub (a b : V) : E (a-b) ≤ 4*E a*E b := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  unfold E
  nlinarith [sq_nonneg (‖a‖-‖b‖),mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)]

theorem shell_weight (v : V) (z : ShellPoint) :
    E z.1.1 ≤ (64*E v^2) * (E (inputs v z).1 * E (inputs v z).2) := by
  let a := (inputs v z).1
  let b := (inputs v z).2
  have hw : z.1.1 = (a-v) - (v-b) := by
    unfold a b inputs shellPair pair half
    dsimp
    module
  calc
    E z.1.1 = E ((a-v)-(v-b)) := congrArg E hw
    _ ≤ 4*E (a-v)*E (v-b) := E_sub _ _
    _ ≤ 4*(4*E a*E v)*(4*E v*E b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (E_sub _ _) (by norm_num)) (E_sub _ _)
        (E_pos _).le (by have := E_pos a; have := E_pos v; positivity)
    _ = _ := by unfold a b; ring

theorem jac_le (v : V) (z : ShellPoint) :
    jac z ≤ E (inputs v z).1 * E (inputs v z).2 := by
  let a := (inputs v z).1
  let b := (inputs v z).2
  have h : a-b = (2 * radius z.1.1 z.2) • (z.1.2 : V) := by
    unfold a b inputs shellPair pair
    dsimp
    module
  have ht := norm_sub_le a b
  have hn : 0 ≤ radius z.1.1 z.2 := Real.sqrt_nonneg _
  rw [h,norm_smul,Real.norm_of_nonneg (by positivity),mem_sphere_zero_iff_norm.mp z.1.2.property] at ht
  change radius z.1.1 z.2 / 2 ≤ E a * E b
  nlinarith [one_le_E a,one_le_E b,norm_le_E a,norm_le_E b]

theorem shell_dom (g : Y) (v : V) (z : ShellPoint) :
    |amplitudePair g v z| ≤ (64*E v^2)^2 * ‖g‖^2 * (E z.1.1 ^ 2)⁻¹ := by
  let a := (inputs v z).1
  let b := (inputs v z).2
  have hA := E_pos a
  have hB := E_pos b
  have hh : jac z * E z.1.1 ^ 2 ≤ (64*E v^2)^2 * (W a * W b) := by
    have h := mul_le_mul (jac_le v z)
      (pow_le_pow_left₀ (E_pos _).le (shell_weight v z) 2) (sq_nonneg _)
      (show 0 ≤ E a * E b by positivity)
    have hx := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_E a) (one_le_E b))
      (by decide : 3 ≤ 4)
    unfold W
    linarith only [h,mul_le_mul_of_nonneg_left hx (sq_nonneg (64*E v^2))]
  rw [amplitudePair,abs_mul,abs_mul,abs_of_nonneg (jac_nonneg _),le_mul_inv_iff₀ (pow_pos (E_pos _) _)]
  have hi := mul_le_mul (phys_bound g a) (phys_bound g b)
    (mul_nonneg (W_pos _).le (abs_nonneg _)) (norm_nonneg _)
  change jac z * |phys g a| * |phys g b| * E z.1.1 ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ |phys g a| * |phys g b| by positivity),
    mul_le_mul_of_nonneg_left hi (sq_nonneg (64*E v^2))]

theorem amplitudePair_cont (g : Y) (v : V) : Continuous (amplitudePair g v) := by
  unfold amplitudePair inputs shellPair pair jac radius half
  fun_prop

theorem amplitudePair_int (g : Y) (v : V) (s : ℝ) :
    Integrable (fun p => amplitudePair g v (p,s)) directions := by
  apply (((integrable_inv_E_pow 2 le_rfl).const_mul ((64*E v^2)^2 * ‖g‖^2)).comp_fst sphereArea).mono'
    ((amplitudePair_cont g v).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  exact Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (shell_dom g v (p,s))

theorem continuous_trace (g : Y) (v : V) :
    Continuous (tracePair (tensor (centered g v) (centered g v))) := by
  unfold tracePair
  simp_rw [pull_center]
  refine continuous_iff_continuousAt.mpr fun s => ?_
  apply continuousAt_of_dominated (Eventually.of_forall fun t =>
    (amplitudePair_int g v t).ofReal.aestronglyMeasurable) _
    (((integrable_inv_E_pow 2 le_rfl).const_mul ((64*E v^2)^2 * ‖g‖^2)).comp_fst sphereArea)
  · exact Eventually.of_forall fun p =>
      (Complex.continuous_ofReal.comp ((amplitudePair_cont g v).comp (continuous_const.prodMk continuous_id))).continuousAt
  filter_upwards [] with t
  filter_upwards [] with p
  exact (Complex.norm_real _).trans_le ((Real.norm_eq_abs _).trans_le (shell_dom g v (p,t)))

end Shock

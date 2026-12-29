import Shock.Grazing
import Shock.Sublinear

/-! The weighted L² estimate on spatial increments retains enough powers
for the frequency and both Fourier bounds. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open scoped ENNReal
namespace Shock

def sizeFn (g : Y) (v : V) := E v ^ 2 * |phys g v|
def size (g : Y) := Real.sqrt (∫ v, sizeFn g v ^ 2)
def timeCost (B : ℝ) := Real.sqrt (((2*B)^2+(2*qBound B)^2)*Real.pi^3)

theorem sizeFn_nn (g v) : 0 ≤ sizeFn g v := by unfold sizeFn; positivity
theorem size_nn (g) : 0 ≤ size g := Real.sqrt_nonneg _

theorem size_control (g : Y) (v) :
    sizeFn g v ^ 2 ≤ ‖g‖^2 * (E v ^ 2)⁻¹ := by
  have hp := E_pos v
  have ha : E v * sizeFn g v ≤ ‖g‖ := by
    refine le_trans ?_ (phys_bound g v)
    unfold W sizeFn
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_E v) (by decide : 3 ≤ 4))
      (abs_nonneg (phys g v))]
  rw [le_mul_inv_iff₀ (by positivity)]
  have ht := pow_le_pow_left₀ (mul_nonneg hp.le (sizeFn_nn _ _)) ha 2
  rwa [mul_pow,mul_comm] at ht

theorem size_int (g : Y) : Integrable (fun v => sizeFn g v ^ 2) :=
  ((integrable_inv_E_pow 2 le_rfl).const_mul (‖g‖^2)).mono'
    (by apply Continuous.aestronglyMeasurable; unfold sizeFn E; fun_prop)
    (Eventually.of_forall fun v => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (size_control g v))

theorem size_bound (g : Y) : size g ≤ ‖g‖ * Real.sqrt velocityMass := by
  have ht := integral_mono (size_int g) ((integrable_inv_E_pow 2 le_rfl).const_mul (‖g‖^2))
    (size_control g)
  rw [integral_const_mul] at ht
  exact (Real.sqrt_le_sqrt ht).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]; rfl)

theorem energy_L1 (g : Y) :
    (∫ v, E v * |phys g v|) ≤ Real.sqrt velocityMass * size g := by
  have hi : MemLp (fun v => (E v)⁻¹) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      ((show Continuous E by unfold E; fun_prop).inv₀ (fun v => (E_pos v).ne')).aestronglyMeasurable).mpr
    simpa only [Pi.inv_apply,Real.norm_of_nonneg (inv_nonneg.mpr (E_pos _).le),inv_pow] using
      (integrable_inv_E_pow 2 le_rfl)
  have hj : MemLp (sizeFn g) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (by apply Continuous.aestronglyMeasurable; unfold sizeFn E; fun_prop)).mpr
    simpa only [Real.norm_of_nonneg (sizeFn_nn _ _)] using size_int g
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun v => (E v)⁻¹) (g := sizeFn g)
    (Eventually.of_forall fun v => inv_nonneg.mpr (E_pos v).le) (Eventually.of_forall (sizeFn_nn g))
    (by simpa using hi) (by simpa using hj)
  have he (v) : (E v)⁻¹ * sizeFn g v = E v * |phys g v| := by
    have := E_pos v
    unfold sizeFn
    field_simp
  simpa only [he,Real.rpow_ofNat,inv_pow,← Real.sqrt_eq_rpow,size,velocityMass] using h

theorem Equation.increment_size {F : Path} (hf : Equation F) {B : ℝ} (hb : ‖F‖ ≤ B)
    (x y : ℝ) : size (F x - F y) ≤ timeCost B * Real.sqrt |x-y| := by
  have h₁ (v) : E v^3 * |phys (F x - F y) v| ≤ 2*B := by
    have h := (phys_bound (F x - F y) v).trans (norm_sub_le _ _)
    refine le_trans ?_ (h.trans ?_)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_E v) (by decide : 3 ≤ 4)) (abs_nonneg _)
    linarith [F.norm_coe_le_norm x,F.norm_coe_le_norm y]
  by_cases he : x = y
  · subst y
    unfold size sizeFn
    simp_rw [phys_sub,sub_self]
    simp
  obtain ⟨hi,hu⟩ := grazing_integral (abs_pos.mpr (sub_ne_zero.mpr he))
  have ht := integral_mono (size_int (F x - F y)) (hi.const_mul ((2*B)^2+(2*qBound B)^2))
    (fun v => grazing_majorant (abs_pos.mpr (sub_ne_zero.mpr he)) v (h₁ v)
      (by rw [phys_sub]; exact hf.increment hb x y v))
  rw [integral_const_mul,hu,← mul_assoc] at ht
  exact (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_mul (by positivity) _)

end Shock

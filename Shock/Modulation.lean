import Shock.OscDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Vary just one center at a time. A translation in the first coordinate
becomes multiplication by a character in the second coordinate. -/
noncomputable section
open MeasureTheory Filter Set Topology HardSpheres
open scoped RealInnerProductSpace FourierTransform
namespace Shock

def modulation (f : V → ℂ) (t : ℝ) (d p : V) := (wave t d p - 1) * f p

theorem modulation_int {f : V → ℂ} (hf : Integrable f) (t d) : Integrable (modulation f t d) := by
  have hi := (innerWave_integrable hf t d).sub hf
  exact hi.congr (Eventually.of_forall fun p => by simp [modulation,sub_mul])

theorem wave_diff (t : ℝ) (d p : V) :
    ‖wave t d p - 1‖ ≤ 2 * Real.pi * |t| * ‖d‖ * ‖p‖ := by
  rw [wave,Real.fourierChar_apply,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm d p)
    (show 0 ≤ 2*Real.pi*|t| by positivity)]

theorem modulation_bound (g : Y) (t : ℝ) (d v : V) {R : ℝ} (hv : ‖v‖ ≤ R) :
    MemLp (modulation (centered g v) t d) 2 volume ∧
    twoNorm (modulation (centered g v) t d) ≤ 2*Real.pi*(1+R)*|t| * ‖d‖*size g := by
  let C := 2*Real.pi*(1+R)*|t| * ‖d‖
  have hr := (norm_nonneg _).trans hv
  have hc : 0 ≤ C := by unfold C; positivity
  let f := modulation (centered g v) t d
  have hi := modulation_int (centered_int g v) t d
  have hu (p : V) : ‖f p‖ ^ 2 ≤ C^2 * (sizeFn g (v+p) ^ 2) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold f modulation
    rw [norm_mul,centered,Complex.norm_real,Real.norm_eq_abs]
    unfold sizeFn C
    have hw : ‖p‖ ≤ (1+R) * E (v+p)^2 := by
      have ht := norm_sub_le (v+p) v
      rw [add_sub_cancel_left] at ht
      have hl := one_le_E (v+p)
      nlinarith [norm_le_E (v+p),mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 2)) hr]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [wave_diff t d p,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 2*Real.pi*|t| * ‖d‖ by positivity)]
  have hm : Integrable (fun p => C^2 * (sizeFn g (v+p) ^ 2)) :=
    ((size_int g).comp_add_left v).const_mul _
  have hj : Integrable (fun p => ‖f p‖ ^ 2) := by
    apply hm.mono' (hi.aestronglyMeasurable.norm.pow 2)
    filter_upwards [] with p
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hu p)
  refine ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hj,?_⟩
  have hh := integral_mono hj hm hu
  rw [integral_const_mul,integral_add_left_eq_self (fun p => sizeFn g p ^ 2) v] at hh
  exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]; rfl)

theorem wave_add (t : ℝ) (p d q : V) : wave t (p+d) q = wave t p q * wave t d q := by
  rw [wave,wave,wave,inner_add_left,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem mixed_translate (g h : Y) (v u w : V) (t : ℝ) :
    mixed g h v w t - mixed g h u w t =
    osc (centered g u) (modulation (centered h w) t (u-v)) t := by
  have he (p : V) : innerWave (modulation (centered h w) t (u-v)) t p =
      innerWave (centered h w) t (p+(u-v)) - innerWave (centered h w) t p := by
    unfold innerWave
    rw [← integral_sub (innerWave_integrable (centered_int _ _) _ _)
      (innerWave_integrable (centered_int _ _) _ _)]
    apply integral_congr_ae
    filter_upwards [] with q
    rw [wave_add,modulation]
    ring
  have hi := (osc_integrable (centered_int g v) (centered_int h w) t).comp_add_right (u-v)
  have hj := osc_integrable (centered_int g u) (centered_int h w) t
  unfold mixed osc
  rw [← integral_add_right_eq_self (fun p => centered g v p * innerWave (centered h w) t p)
    (u-v),← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [he,centered,centered,show v+(p+(u-v)) = u+p by abel,mul_sub]

theorem mixed_low (g h : Y) (v u w : V) {t R : ℝ} (ht : t ≠ 0) (hw : ‖w‖ ≤ R) :
    ‖mixed g h v w t - mixed g h u w t‖ ≤
      |t| ^ (-(1/2:ℝ)) * (2*Real.pi*(1+R)*‖v-u‖*size g*size h) := by
  rw [mixed_translate]
  have hg := centered_size (g := g) u
  have hh := modulation_bound h t (u-v) w hw
  refine (osc_two hg.1 (modulation_int (centered_int _ _) _ _) hh.1 ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hg.2.1 hh.2
    (Real.sqrt_nonneg _) (size_nn _)) (by positivity : 0 ≤ |t| ^ (-(3/2:ℝ)))).trans_eq ?_
  rw [norm_sub_rev u v,show -(1/2:ℝ) = -(3/2:ℝ) + 1 by norm_num,
    Real.rpow_add (abs_pos.mpr ht),Real.rpow_one]
  ring

end Shock

import Shock.Observables

/-! The test is fixed in the laboratory frame. Its angular correction
vanishes continuously at the edge of a narrow equatorial cone. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock

def capGain (v : V) := ‖v‖^2 * max (‖v‖ - 262144 * |axial v|) 0
def taper (v : V) := ‖v‖^3 + capGain v

lemma capGain_nonneg (v : V) : 0 ≤ capGain v := by unfold capGain; positivity
lemma capGain_le (v : V) : capGain v ≤ ‖v‖^3 := by
  rw [capGain,pow_succ]
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (by positivity)) (norm_nonneg _))
    (sq_nonneg _)

lemma taper_nonneg (v : V) : 0 ≤ taper v :=
  add_nonneg (by positivity) (capGain_nonneg _)

lemma taper_le (v : V) : taper v ≤ 2 * ‖v‖^3 := by
  unfold taper
  linarith [capGain_le v]

lemma taper_ge (v : V) : 2 * ‖v‖^3 - 262144 * |axial v| * ‖v‖^2 ≤ taper v := by
  unfold taper capGain
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (‖v‖ - 262144 * |axial v|) 0)
    (sq_nonneg ‖v‖)]

lemma capGain_cubic : Cubic capGain 1 := by
  refine ⟨by unfold capGain axial; fun_prop,zero_le_one,fun v => ?_⟩
  rw [abs_of_nonneg (capGain_nonneg v),one_mul]
  refine (capGain_le v).trans ?_
  rw [pow_succ]
  exact mul_le_mul (by unfold E; linarith) (norm_le_bracket _) (norm_nonneg _) (E_pos _).le

lemma taper_cubic : Cubic taper 2 := by
  refine ⟨by unfold taper capGain axial; fun_prop,by norm_num,fun v => ?_⟩
  rw [abs_of_nonneg (taper_nonneg v)]
  refine (taper_le v).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [pow_succ]
  exact mul_le_mul (by unfold E; linarith) (norm_le_bracket _) (norm_nonneg _) (E_pos _).le

namespace Taper

lemma cube_step {x y L r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxL : x ≤ L) (hyL : y ≤ L)
    (hr : 0 ≤ r) (hd : x-y ≤ r) : x^3 ≤ y^3 + 3*L^2*r := by
  have hL := hx.trans hxL
  have h : x^2+x*y+y^2 ≤ 3*L^2 := by
    linarith only [pow_le_pow_left₀ hx hxL 2,pow_le_pow_left₀ hy hyL 2,
      mul_le_mul hxL hyL hy hL]
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ x^2+x*y+y^2 by positivity),
    mul_le_mul_of_nonneg_right h hr]

lemma cube_near {p v : V} {L r : ℝ} (hp : ‖p‖ ≤ L) (hv : ‖v‖ ≤ L) (hd : ‖p-v‖ ≤ r) :
    ‖p‖^3 ≤ ‖v‖^3 + 3*L^2*r :=
  cube_step (norm_nonneg _) (norm_nonneg _) hp hv ((norm_nonneg _).trans hd)
    ((norm_sub_norm_le _ _).trans hd)

lemma lip {p v : V} {L r : ℝ} (hp : ‖p‖ ≤ L) (hv : ‖v‖ ≤ L) (hd : ‖p-v‖ ≤ r) :
    taper p ≤ taper v + 262150 * L^2 * r := by
  have hr := (norm_nonneg _).trans hd
  have hL := (norm_nonneg _).trans hp
  have hn := (norm_sub_norm_le _ _).trans hd
  have hz : |axial v| - |axial p| ≤ r := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    change |axial (v-p)| ≤ r
    exact (abs_axial_le_norm _).trans ((norm_sub_rev _ _).le.trans hd)
  let t := fun u : V => max (‖u‖ - 262144 * |axial u|) 0
  have ht : t p ≤ t v + 262145*r := by
    unfold t
    refine max_le ?_ (by positivity)
    linarith only [le_max_left (‖v‖ - 262144 * |axial v|) 0,hn,hz]
  have ht' : t v ≤ L := max_le ((sub_le_self _ (by positivity)).trans hv) hL
  have hs : ‖p‖^2 - ‖v‖^2 ≤ 2*L*r := by
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ ‖p‖+‖v‖ by positivity),
      mul_le_mul_of_nonneg_right (add_le_add hp hv) hr]
  change ‖p‖^3 + ‖p‖^2 * t p ≤ ‖v‖^3 + ‖v‖^2 * t v + _
  linarith only [cube_near hp hv hd,mul_le_mul_of_nonneg_left ht (sq_nonneg ‖p‖),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) hr,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ t v by unfold t; positivity),
    mul_le_mul_of_nonneg_right ht' (show 0 ≤ L*r by positivity)]

lemma horizontal {v w : V} {L r : ℝ} (he : L^2 = ‖v‖^2 + ‖w‖^2)
    (hv : 16777216 * |axial v| ≤ r) (hw : 16777216 * |axial w| ≤ r) :
    2 * (‖v‖^3+‖w‖^3) - L^2*r/64 ≤ taper v + taper w := by
  rw [he]
  linarith only [taper_ge v,taper_ge w,mul_le_mul_of_nonneg_right hv (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hw (sq_nonneg ‖w‖)]

end Taper
end Shock

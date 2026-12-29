import Shock.Frequency
import Shock.TaperChange

/-! Center at an incoming velocity. The flux identities hold against the
translated energy for every center, so they can be averaged over centers. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock

def around (g : Y) (v : V) := ∫ w, ‖v-w‖^4 * phys g w

variable {m : ℝ} {g : Y}

theorem around_nonneg (hn : ∀ v, 0 ≤ phys g v) (v : V) : 0 ≤ around g v :=
  integral_nonneg fun w => mul_nonneg (by positivity) (hn w)

theorem around_integrable (v : V) (g : Y) :
    Integrable (fun w => ‖v-w‖^4 * phys g w) := by
  have hi := (mass_integrable g).norm.const_mul (‖v‖^4)
  have hj := (moment_integrable 4 le_rfl g).norm
  refine ((hi.add hj).const_mul 8).mono' (show Continuous
    (fun w => ‖v-w‖^4 * phys g w) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [] with w
  simp only [Pi.add_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  linarith only [mul_le_mul_of_nonneg_right (fourth_triangle (norm_nonneg _) (norm_sub_le v w))
    (abs_nonneg (phys g w))]

theorem relFourth_eq (hn : ∀ v, 0 ≤ phys g v) :
    Integrable (fun v => around g v * phys g v) ∧
    relFourth g = ∫ v, around g v * phys g v := by
  have hi := relFourth_integrable hn
  rw [Measure.volume_eq_prod] at hi
  have he (v : V) : (∫ w, tensorTest g (fun p q => ‖p-q‖^4) (v,w)) =
      around g v * phys g v := by
    unfold around
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with w
    unfold tensorTest
    dsimp only
    ring
  refine ⟨hi.integral_prod_left.congr (Filter.Eventually.of_forall he),?_⟩
  rw [relFourth,Measure.volume_eq_prod,integral_prod _ hi]
  simp only [he]

theorem Fluxes.center_fourth (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) (v : V) :
    ‖v‖^4 ≤ 8 * pressure m * around g v + 32 * pressure m ^ 4 := by
  let A := heat m - 2 * pressure m * axial v + speed m * ‖v‖^2
  have hi : Integrable (fun w => (‖v-w‖^2)^2 * phys g w) := by
    simpa only [← pow_mul] using around_integrable v g
  have hc : A^2 ≤ pressure m * around g v := by
    have hu := h.square hn hi (h.shifted v).1
    rw [flux,(h.shifted v).2] at hu
    simpa only [← pow_mul,around,A] using hu
  have hn' : ‖v‖^2/2 ≤ A + 2 * pressure m ^ 2 := by
    have ha : axial v ^ 2 ≤ ‖v‖^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_axial_le_norm v) 2
    have hs := speed_lower m
    have hh : 0 ≤ heat m := by unfold heat; exact mul_nonneg (by linarith) (by positivity)
    unfold A
    linarith only [hh,sq_nonneg (axial v - 2*pressure m),ha,
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]
  linarith only [pow_le_pow_left₀ (by positivity) hn' 2,hc,sq_nonneg (A-2*pressure m^2)]

theorem Fluxes.fourth_relative (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    moment 4 g ≤ 8 * pressure m * relFourth g + 32 * pressure m ^ 4 * density g := by
  obtain ⟨hi,he⟩ := relFourth_eq hn
  have hj := mass_integrable g
  rw [he,density,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  apply integral_mono (moment_integrable 4 le_rfl g) ((hi.const_mul _).add (hj.const_mul _))
  intro v
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_right (h.center_fourth hn v) (hn v)]

lemma absorb_second (hn : ∀ v, 0 ≤ phys g v) (K : ℝ) :
    K * moment 2 g ≤ moment 4 g + K^2 * density g := by
  have hi := moment_integrable 2 (by decide) g
  have hj := moment_integrable 4 le_rfl g
  have hk := mass_integrable g
  rw [moment,moment,density,← integral_const_mul,← integral_const_mul,
    ← integral_add hj (hk.const_mul _)]
  apply integral_mono (hi.const_mul _) (hj.add (hk.const_mul _))
  intro v
  simp only [Pi.add_apply]
  linarith only [mul_nonneg (sq_nonneg (‖v‖^2-K)) (hn v),
    mul_nonneg (pow_nonneg (norm_nonneg v) 4) (hn v),mul_nonneg (sq_nonneg K) (hn v)]

def taperCost (m : ℝ) :=
  (32 * pressure m ^ 4 + (8 * pressure m * 8192 * Taper.errorCoeff * pressure m)^2)
    / (8 * pressure m * 8192)

theorem Fluxes.taper_coercive (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) :
    changeTest taper g + relFourth g / 8192 ≤ taperCost m * density g := by
  have hp := pressure_pos m
  rw [taperCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.taper_change hn)
    (by positivity : 0 ≤ 8 * pressure m * 8192),h.fourth_relative hn,
    absorb_second hn (8 * pressure m * 8192 * Taper.errorCoeff * pressure m)]

end Shock

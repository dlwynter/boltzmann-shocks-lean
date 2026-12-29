import Shock.Frequency
import Shock.Isolation

/-! Strict high-output estimate with independent control of the two large inputs. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

def farInput (v : V) (g : V → ℝ) := (lowSet v)ᶜ.indicator g

theorem farInput_meas {g : V → ℝ} (hm : Measurable g) (v) : Measurable (farInput v g) :=
  hm.indicator (measurableSet_lowSet v).compl

theorem high_le {g : V → ℝ} {D : ℝ} {v : V} (hn : ∀ w, 0 ≤ g w) (hd : 0 ≤ D)
    (ht : ∀ w, w ∉ lowSet v → W w * g w ≤ D) (w : V) :
    0 ≤ farInput v g w ∧ W w * farInput v g w ≤ D := by
  by_cases h : w ∈ (lowSet v)ᶜ
  · rw [farInput,indicator_of_mem h]
    exact ⟨hn _,ht w h⟩
  simp [farInput,h,hd]

theorem split_point {g : V → ℝ} {D : ℝ} {v : V} (hn : ∀ w, 0 ≤ g w)
    (ht : ∀ w, w ∉ lowSet v → W w * g w ≤ D) (p : V × S) :
    gainTerm g v p ≤ D * restrictedGain (lowPair v) (splice8 g v) v p +
      gainTerm (farInput v g) v p := by
  let x := (childPair v p).1
  let y := (childPair v p).2
  have hh (w) (h : w ∉ lowSet v) : g w ≤ D * eighthProfile w := by
    rw [eighthProfile,le_mul_inv_iff₀ (W_pos w),mul_comm]
    exact ht w h
  rw [← linear_low_eq]
  change rate v p * g x * g y ≤ D * (rate v p * ((lowSet v).indicator g x * eighthProfile y +
    eighthProfile x * (lowSet v).indicator g y)) + rate v p * farInput v g x * farInput v g y
  unfold farInput
  by_cases hx : x ∈ lowSet v
  · have hy : y ∉ lowSet v := not_two_low _ _ hx
    rw [indicator_of_mem hx,indicator_of_notMem hy,indicator_of_notMem (notMem_compl_iff.mpr hx)]
    linarith only [mul_le_mul_of_nonneg_left (hh _ hy) (mul_nonneg (rate_nonneg v p) (hn x))]
  by_cases hy : y ∈ lowSet v
  · rw [indicator_of_notMem hx,indicator_of_mem hy,indicator_of_notMem (notMem_compl_iff.mpr hy)]
    linarith only [mul_le_mul_of_nonneg_left (hh _ hx) (mul_nonneg (rate_nonneg v p) (hn y))]
  simp [hx,hy]

theorem split_gain {g : V → ℝ} {M D : ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) (hd : 0 ≤ D)
    (ht : ∀ w, w ∉ lowSet v → W w * g w ≤ D) :
    W v * GainV g v ≤ D * (15/16 * frequency8 g v +
      (1+gainFluxConstant) * frequency8 (farInput v g) v) := by
  have hM : 0 ≤ M := (mul_nonneg (W_pos v).le (hg v).1).trans (hg v).2
  have hi := (integrable_gainTerm (le_max_of_le_left hM) (measurable_splice8 hm v)
    (splice8_bound hg v) v).indicator (measurable_childPair v (measurableSet_lowPair v))
  have hb := high_le (fun w => (hg w).1) hd ht
  have hh := integrable_gainTerm hd (farInput_meas hm v) hb v
  have hs := integral_mono (integrable_gainTerm hM hm hg v) ((hi.const_mul D).add hh)
    (split_point (fun w => (hg w).1) ht)
  simp only [Pi.add_apply] at hs
  rw [integral_add (hi.const_mul D) hh,integral_const_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs (W_pos v).le).trans ?_
  have ha := mul_le_mul_of_nonneg_left (sharp_low_gain hm hg v) hd
  have hc := full_gain_frequency hd (farInput_meas hm v) hb v
  unfold restrictedGain at ha
  unfold GainV at hc
  linarith only [ha,hc]

theorem high_frequency_fourth {g : Y} {R : ℝ} (hr : 1 ≤ R) (hn : ∀ w, 0 ≤ phys g w)
    (v : V) (hv : 65536*(1+R^2) ≤ E v) :
    frequency8 (farInput v (phys g)) v ≤ 2 / R * bracket v * moment 4 g := by
  have hp : 0 < R := by linarith
  have hi := high_le hn (norm_nonneg g) (v := v) (fun w _ =>
    (abs_of_nonneg (hn w)) ▸ phys_bound g w)
  rw [frequency8,moment,← integral_const_mul]
  apply integral_mono (integrable_frequency8 (farInput_meas (phys_continuous _).measurable v) hi v)
    ((moment_integrable 4 le_rfl g).const_mul _)
  intro w
  dsimp only
  have hb : 0 < bracket v := zero_lt_one.trans_le (one_le_bracket v)
  by_cases hw : w ∈ (lowSet v)ᶜ
  · rw [farInput,indicator_of_mem hw,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hn w)
    change ¬ E w ≤ (1/256:ℝ)^2 * E v at hw
    have hw' : R ≤ ‖w‖ := by
      have : 1+R^2 ≤ E w := by linarith
      unfold E at this
      nlinarith [norm_nonneg w]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
    have h₁ : ‖v-w‖ ≤ 2 * bracket v * ‖w‖ := by
      linarith [norm_sub_le v w,norm_le_bracket v,
        mul_le_mul_of_nonneg_left (hr.trans hw') hb.le,
        mul_le_mul_of_nonneg_right (one_le_bracket v) (norm_nonneg w)]
    have h₂ := pow_le_pow_right₀ (hr.trans hw') (by decide : 2 ≤ 4)
    linarith only [mul_le_mul h₁ hw' hp.le (by positivity),
      mul_le_mul_of_nonneg_left h₂ hb.le]
  rw [farInput,indicator_of_notMem hw,mul_zero]
  have := hn w
  positivity

end Shock

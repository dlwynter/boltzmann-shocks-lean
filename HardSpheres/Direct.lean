import HardSpheres.CollisionBounds

/-! Direct collision integrals and absolute bounds on the full velocity space.
The definitions and estimates here do not require a change of collision coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OAI.BoltzmannNonuniqueness
namespace HardSpheres

def frequency8 (g : V → ℝ) (v : V) := ∫ p, ‖v-p‖ * g p

theorem integrable_frequency8 {B : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B) (v : V) :
    Integrable (fun p => ‖v-p‖ * g p) volume :=
  integrable_frequency_integrand (fun z => g z.2) 0 v
    (integrable_velocity_envelope hm hg) (integrable_velocity_first_moment hm hg)

theorem frequency8_nonneg {g : V → ℝ} (hg : ∀ w, 0 ≤ g w) (v : V) :
    0 ≤ frequency8 g v := integral_nonneg fun p => mul_nonneg (norm_nonneg _) (hg p)

def eighthProfile (w : V) := (W w)⁻¹

theorem eighthProfile_measurable : Measurable eighthProfile := measurable_W.inv

theorem eighthProfile_bound (w : V) : 0 ≤ eighthProfile w ∧ W w * eighthProfile w ≤ 1 :=
  ⟨inv_nonneg.mpr (W_pos _).le,(mul_inv_cancel₀ (W_pos _).ne').le⟩

def GainV (g : V → ℝ) (v : V) := ∫ p, gainTerm g v p ∂pairVol
def velocityQ (g : V → ℝ) (v : V) := GainV g v - g v * frequency8 g v

theorem abs_gainTerm (g : V → ℝ) (v : V) (p : V × S) :
    |gainTerm g v p| = gainTerm (fun w => |g w|) v p := by
  rw [gainTerm,abs_mul,abs_mul,abs_of_nonneg (rate_nonneg _ _)]
  rfl

theorem bound_by_eighthProfile {g : V → ℝ} {B : ℝ} (hg : ∀ w, W w * |g w| ≤ B)
    (w : V) : |g w| ≤ B * eighthProfile w := by
  rw [eighthProfile,le_mul_inv_iff₀ (W_pos _),mul_comm]
  exact hg w

theorem signed_integrable_frequency {B : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, W w * |g w| ≤ B) (v : V) :
    Integrable (fun w => ‖v-w‖ * g w) volume := by
  apply (integrable_frequency8 (continuous_abs.measurable.comp hm) (fun w => ⟨abs_nonneg _,hg w⟩) v).mono'
    (((measurable_const.sub measurable_id).norm.mul hm).aestronglyMeasurable)
  filter_upwards [] with w
  change ‖‖v-w‖ * g w‖ ≤ ‖v-w‖ * |g w|
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]

theorem signed_integrable_gain {B : ℝ} (hB : 0 ≤ B) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, W w * |g w| ≤ B) (v : V) : Integrable (gainTerm g v) pairVol := by
  apply (integrable_gainTerm hB (continuous_abs.measurable.comp hm) (fun w => ⟨abs_nonneg _,hg w⟩) v).mono'
    (measurable_gainTerm hm v).aestronglyMeasurable
  filter_upwards [] with p
  rw [Real.norm_eq_abs,abs_gainTerm]
  exact le_rfl

theorem freq_norm_bound (v w : V) : ‖v-w‖ ≤ (‖v‖+1) * E w := by
  have h₁ := mul_le_mul_of_nonneg_left (one_le_E w) (norm_nonneg v)
  linarith [norm_le_E w,norm_sub_le v w]

theorem frequency_sixth {g : V → ℝ} (hi : ∀ v, Integrable (fun w => ‖v-w‖ * g w) volume)
    (hn : ∀ w, 0 ≤ g w) {D : ℝ} (hg : ∀ w, E w^3 * g w ≤ D) (v : V) :
    frequency8 g v ≤ (1+‖v‖) * D * velocityMass := by
  rw [frequency8,velocityMass,← integral_const_mul]
  apply integral_mono (hi v) ((integrable_inv_E_pow 2 le_rfl).const_mul _)
  intro w
  have he : E w * g w ≤ D * (E w ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (pow_pos (E_pos _) _)]
    linarith only [hg w]
  have hu := mul_le_mul_of_nonneg_right (freq_norm_bound v w) (hn w)
  linarith only [hu,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+‖v‖)]

theorem sixth_le_eighth {g : V → ℝ} {B : ℝ} (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ B)
    (w : V) : E w^3 * g w ≤ B := by
  have h : E w^3 ≤ W w := pow_le_pow_right₀ (one_le_E w) (by norm_num : 3 ≤ 4)
  exact (mul_le_mul_of_nonneg_right h (hg w).1).trans (hg w).2

end HardSpheres

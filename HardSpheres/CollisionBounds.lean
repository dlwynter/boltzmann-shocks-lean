import HardSpheres.Moments
import HardSpheres.Normalization
import OAI.MathematicalPhysics.Boltzmann.Branching.LossIntegrability
import Mathlib.Analysis.Real.Pi.Bounds

/-! Genuine inner collision integrability under the polynomial envelope.
These bounds are for the unbounded hard-sphere operator. -/
noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace

namespace HardSpheres

theorem integrable_inv_W : Integrable (fun w : V => (W w)⁻¹) :=
  integrable_inv_E_pow 4 (by norm_num)

theorem norm_mul_inv_W_le (w : V) : ‖w‖ * (W w)⁻¹ ≤ (E w ^ 3)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_iff₀ (W_pos w)]
  have h : (E w ^ 3)⁻¹ * W w = E w := by
    unfold W
    field_simp
  rw [h]
  exact norm_le_E w

theorem integrable_norm_mul_inv_W : Integrable (fun w : V => ‖w‖ * (W w)⁻¹) := by
  apply (integrable_inv_E_pow 3 (by norm_num)).mono' (by unfold W E; fun_prop)
  filter_upwards [] with w
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (norm_nonneg w) (inv_nonneg.mpr (W_pos w).le))]
  exact norm_mul_inv_W_le w

theorem integrable_velocity_envelope {M : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) : Integrable g := by
  apply (integrable_inv_W.const_mul M).mono' hm.aestronglyMeasurable
  filter_upwards [] with w
  rw [Real.norm_eq_abs, abs_of_nonneg (hg w).1]
  exact (le_mul_inv_iff₀ (W_pos w)).mpr (by simpa [mul_comm] using (hg w).2)

theorem integrable_velocity_first_moment {M : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) :
    Integrable (fun w : V => ‖w‖ * g w) := by
  apply (integrable_norm_mul_inv_W.const_mul M).mono'
    (measurable_norm.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards [] with w
  change ‖‖w‖ * g w‖ ≤ M * (‖w‖ * (W w)⁻¹)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg w).1)]
  have h := (le_mul_inv_iff₀ (W_pos w)).mpr
    (show g w * W w ≤ M by simpa [mul_comm] using (hg w).2)
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg w)]

theorem measurable_gainTerm {g : V → ℝ} (hg : Measurable g) (v : V) :
    Measurable (gainTerm g v) := by
  have hl : Measurable (fun p : V × S => scatterLeft v p.1 p.2) := by
    unfold scatterLeft normalComponent
    fun_prop
  have hr : Measurable (fun p : V × S => scatterRight v p.1 p.2) := by
    unfold scatterRight normalComponent
    fun_prop
  have hk : Measurable (rate v) := by unfold rate collisionKernel normalComponent; fun_prop
  exact (hk.mul (hg.comp hl)).mul (hg.comp hr)

theorem gainTerm_nonneg {g : V → ℝ} (hg : ∀ w, 0 ≤ g w) (v : V) (p : V × S) :
    0 ≤ gainTerm g v p :=
  mul_nonneg (mul_nonneg (rate_nonneg _ _) (hg _)) (hg _)

theorem rate_le_speed (v : V) (p : V × S) : rate v p ≤ ‖v‖ + ‖p.1‖ := by
  apply le_trans (div_le_self (collisionKernel_nonneg v p.1 p.2)
    (by have := Real.pi_gt_three; linarith : 1 ≤ 2 * Real.pi))
  exact (collisionKernel_le_norm v p.1 p.2).trans (norm_sub_le _ _)

theorem scatter_W_le_product (v w : V) (n : S) :
    W w ≤ W (scatterLeft v w n) * W (scatterRight v w n) := by
  apply le_trans _ (scatter_product_W v w n)
  exact pow_le_pow_left₀ (E_pos w).le (by linarith [one_le_E v]) _

theorem gain_product_bound {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ}
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v w : V) (n : S) :
    g (scatterLeft v w n) * g (scatterRight v w n) ≤ M ^ 2 * (W w)⁻¹ := by
  apply (le_mul_inv_iff₀ (W_pos w)).mpr
  have hm := mul_le_mul (hg (scatterLeft v w n)).2 (hg (scatterRight v w n)).2
    (mul_nonneg (W_pos _).le (hg _).1) hM
  have hw := mul_le_mul_of_nonneg_right (scatter_W_le_product v w n)
    (mul_nonneg (hg (scatterLeft v w n)).1 (hg (scatterRight v w n)).1)
  nlinarith only [hm, hw]

theorem gainTerm_bound {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ}
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) (p : V × S) :
    gainTerm g v p ≤ M ^ 2 * (‖v‖ * (W p.1)⁻¹ + ‖p.1‖ * (W p.1)⁻¹) := by
  have h := mul_le_mul (rate_le_speed v p) (gain_product_bound hM hg v p.1 p.2)
    (mul_nonneg (hg _).1 (hg _).1) (by positivity : 0 ≤ ‖v‖ + ‖p.1‖)
  unfold gainTerm
  nlinarith only [h]

theorem integrable_gainTerm {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    Integrable (gainTerm g v) pairVol := by
  have hi := (((integrable_inv_W.const_mul ‖v‖).add integrable_norm_mul_inv_W).const_mul
    (M ^ 2)).comp_fst sphereArea
  apply hi.mono' (measurable_gainTerm hm v).aestronglyMeasurable
  filter_upwards [] with p
  change ‖gainTerm g v p‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (gainTerm_nonneg (fun w => (hg w).1) v p)]
  exact gainTerm_bound hM hg v p

theorem integrable_lossTerm {M : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    Integrable (lossTerm g v) pairVol := by
  change Integrable (lossTerm g v) ((volume : Measure V).prod sphereArea)
  have hi := (integrable_loss_of_moments (fun z => g z.2) 0 v
    (integrable_velocity_envelope hm hg) (integrable_velocity_first_moment hm hg)).div_const
      (2 * Real.pi)
  convert hi using 1
  funext p
  unfold lossTerm rate
  ring

theorem abs_axial_le_norm (w : V) : |axial w| ≤ ‖w‖ := by
  simpa only [axial, Real.norm_eq_abs] using PiLp.norm_apply_le w (Fin.last 2)

theorem abs_axial_sub_le (v w : V) : |axial w - axial v| ≤ ‖w‖ + ‖v‖ :=
  (abs_sub _ _).trans (add_le_add (abs_axial_le_norm w) (abs_axial_le_norm v))

theorem integrable_fluxTerm {M : ℝ} {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v : V) :
    Integrable (fluxTerm g v) volume := by
  have hi : Integrable (fun w : V => |axial w - axial v| * g w) := by
    apply ((integrable_velocity_first_moment hm hg).add
      ((integrable_velocity_envelope hm hg).const_mul ‖v‖)).mono'
        (by unfold axial; fun_prop)
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg w).1)]
    have h := mul_le_mul_of_nonneg_right (abs_axial_sub_le v w) (hg w).1
    simpa only [add_mul, Pi.add_apply] using h
  exact hi.indicator (measurableSet_le measurable_const measurable_E)

def inGain (f : Slice) (z : Z) := gainTerm (fiber f z.1) z.2
def inLoss (f : Slice) (z : Z) := lossTerm (fiber f z.1) z.2

theorem integrable_inputs {B : ℝ} (hB : 0 ≤ B) {f : Slice} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ B) (z : Z) :
    Integrable (inGain f z) pairVol ∧ Integrable (inLoss f z) pairVol := by
  have h := hm.comp (measurable_prodMk_left (x := z.1) (β := V))
  exact ⟨integrable_gainTerm hB h (fun w => hf (z.1,w)) z.2,
    integrable_lossTerm h (fun w => hf (z.1,w)) z.2⟩

end HardSpheres

import Shock.Fredholm.Velocity
import Shock.Fredholm.Tails

/-! Uniform loss frequency and a strict high velocity estimate for a compact
family. The normalized pencil includes the sphere of directions at infinity. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory Set Metric
open scoped ZeroAtInfty
namespace Shock.Fredholm

set_option backward.isDefEq.respectTransparency false

def Nonnegative (f : Velocity) : Prop := ∀ v, 0 ≤ physical f v
def Active (f : Velocity) : Prop := Nonnegative f ∧ ∃ v, 0 < physical f v

lemma positive_bound {f : Velocity} (hf : Nonnegative f) (w : V) :
    0 ≤ physical f w ∧ W w * physical f w ≤ ‖f‖ :=
  ⟨hf w, by simpa only [abs_of_nonneg (hf w)] using physical_bound f w⟩

theorem frequency_upper (f : Velocity) (v : V) :
    |frequency8 (physical f) v| ≤ (1+‖v‖) * ‖f‖ * velocityMass := by
  have hg (w : V) : 0 ≤ |physical f w| ∧ W w * |physical f w| ≤ ‖f‖ :=
    ⟨abs_nonneg _,physical_bound _ _⟩
  have hi := integrable_frequency8 (physical_cont f).abs.measurable hg
  refine le_trans ?_ (frequency_sixth hi (fun w => (hg w).1) (sixth_le_eighth hg) v)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hi v) (Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)])

def pencil (p : Velocity × ℝ × V) (w : V) := ‖p.2.2 - p.2.1 • w‖ * physical p.1 w

lemma pencil_cont (p : Velocity × ℝ × V) : Continuous (pencil p) := by
  unfold pencil
  fun_prop

lemma pencil_bound (p : Velocity × ℝ × V) (hp : p.2 ∈ sphere 0 1)
    {B : ℝ} (hb : ‖p.1‖ ≤ B) (w : V) :
    ‖pencil p w‖ ≤ B * ((W w)⁻¹ + ‖w‖ * (W w)⁻¹) := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hp
  have h := max_le_iff.mp hp.le
  have hn : ‖p.2.2 - p.2.1 • w‖ ≤ 1 + ‖w‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact add_le_add h.2 (mul_le_of_le_one_left (norm_nonneg _) h.1)
  rw [pencil, Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  have hw := bound_by_eighthProfile (fun v => (physical_bound p.1 v).trans hb) w
  refine (mul_le_mul hn hw (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold eighthProfile
  ring

lemma pencil_pos (p : Velocity × ℝ × V) (hp : p.2 ∈ sphere 0 1) (hf : Active p.1) :
    0 < ∫ w, pencil p w := by
  have hi : Integrable (pencil p) := by
    apply ((integrable_inv_W.add integrable_norm_mul_inv_W).const_mul ‖p.1‖).mono'
      (pencil_cont p).aestronglyMeasurable
    exact Eventually.of_forall (pencil_bound p hp le_rfl)
  have hx : ∃ w, 0 < physical p.1 w ∧ p.2.2 ≠ p.2.1 • w := by
    obtain ⟨w,hw⟩ := hf.2
    by_contra! h
    obtain ⟨z,hz,hzw⟩ := (((physical_cont p.1).continuousAt.continuousWithinAt
      (s := {w}ᶜ)).eventually (lt_mem_nhds hw) |>.and
        (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] w, z ≠ w)).exists
    have he : p.2.1 • z = p.2.1 • w := (h z hz).symm.trans (h w hw)
    have ht : p.2.1 = 0 := by
      by_contra ht
      exact hzw (smul_right_injective V ht he)
    have hv := h w hw
    rw [ht, zero_smul] at hv
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, ht,hv] at hp
    simp at hp
  obtain ⟨w,hw,hn⟩ := hx
  exact integral_pos_of_integrable_nonneg_nonzero (x := w) (pencil_cont p) hi
    (fun t => mul_nonneg (norm_nonneg _) (hf.1 t))
    (mul_pos (norm_sub_pos_iff.mpr hn) hw).ne'

theorem frequency_floor {K : Set Velocity} (hK : IsCompact K) (ha : ∀ f ∈ K, Active f) :
    ∃ c > 0, ∀ f ∈ K, ∀ v, c * speed v ≤ frequency8 (physical f) v := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  let S := K ×ˢ sphere (0 : ℝ × V) 1
  have hs : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hc : ContinuousOn (fun p => ∫ w, pencil p w) S := by
    apply continuousOn_of_dominated (fun p _ => (pencil_cont p).aestronglyMeasurable) _
      ((integrable_inv_W.add integrable_norm_mul_inv_W).const_mul B)
    · refine Eventually.of_forall fun w => Continuous.continuousOn ?_
      have he : Continuous (fun p : Velocity × ℝ × V => p.1.val w) :=
        eval_cont (Weighted.continuous_val.comp continuous_fst) continuous_const
      unfold pencil physical
      exact Continuous.mul (by fun_prop) (he.div_const _)
    · exact fun p hp => Eventually.of_forall (pencil_bound p hp.2 (hB _ hp.1))
  obtain ⟨d,hd,hmin⟩ := hs.exists_forall_le' hc
    (fun p hp => pencil_pos p hp.2 (ha _ hp.1))
  refine ⟨d/2,half_pos hd,fun f hf v => ?_⟩
  let q : ℝ × V := (1,v)
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simp [q])
  have hu : ‖q‖⁻¹ • q ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),
      inv_mul_cancel₀ hq.ne']
  have ht := hmin (f,‖q‖⁻¹ • q) ⟨hf,hu⟩
  have he (w : V) : pencil (f,‖q‖⁻¹ • q) w = ‖q‖⁻¹ * (‖v-w‖ * physical f w) := by
    change ‖‖q‖⁻¹ • v - (‖q‖⁻¹ * 1) • w‖ * physical f w = _
    rw [mul_one,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),mul_assoc]
  simp_rw [he] at ht
  rw [integral_const_mul, inv_mul_eq_div, le_div_iff₀ hq] at ht
  have hsp : speed v ≤ 2 * ‖q‖ := by
    rw [Prod.norm_def]
    change speed v ≤ 2 * max ‖(1:ℝ)‖ ‖v‖
    rw [norm_one]
    linarith [speed_le v, le_max_left (1:ℝ) ‖v‖,le_max_right (1:ℝ) ‖v‖]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hsp hd.le] :
    d/2 * speed v ≤ d * ‖q‖) ht

end Shock.Fredholm

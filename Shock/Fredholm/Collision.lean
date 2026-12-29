import HardSpheres.Directions
import Shock.Fredholm.StrictTail

/-! Weighted collision map on signed distributions. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology
open OAI.BoltzmannNonuniqueness (scatterLeft scatterRight collisionKernel normalComponent sphereArea)
open scoped ZeroAtInfty
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma continuous_frequency (f : Velocity) : Continuous (frequency8 (physical f)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let B := ‖u‖ + 1
  have hi := ((integrable_inv_W.const_mul B).add integrable_norm_mul_inv_W).const_mul ‖f‖
  have hc : ContinuousOn (frequency8 (physical f)) {v | ‖v‖ < B} := by
    apply continuousOn_of_dominated
      (fun v _ => (signed_integrable_frequency (physical_cont f).measurable
        (physical_bound f) v).aestronglyMeasurable) _ hi
    · exact Eventually.of_forall fun w => (show Continuous (fun v : V => ‖v-w‖ * physical f w)
        by fun_prop).continuousOn
    intro v hv
    refine Eventually.of_forall fun w => ?_
    change ‖‖v-w‖ * physical f w‖ ≤ ‖f‖ * (B * (W w)⁻¹ + ‖w‖ * (W w)⁻¹)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
    have hn := (norm_sub_le v w).trans (add_le_add_left (show ‖v‖ < B from hv).le ‖w‖)
    refine (mul_le_mul hn (bound_by_eighthProfile (physical_bound f) w)
      (abs_nonneg _) ((norm_nonneg _).trans hn)).trans_eq ?_
    unfold eighthProfile
    ring
  exact hc.continuousAt (continuous_norm.continuousAt (gt_mem_nhds
    (show ‖u‖ < B from lt_add_one _)))

lemma continuous_gain (f : Velocity) : Continuous (GainV (physical f)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let B := ‖u‖ + 1
  have hi := (((integrable_inv_W.const_mul B).add integrable_norm_mul_inv_W).const_mul
    (‖f‖ ^ 2)).comp_fst sphereArea
  have hc : ContinuousOn (GainV (physical f)) {v | ‖v‖ < B} := by
    apply continuousOn_of_dominated
      (fun v _ => (measurable_gainTerm (physical_cont f).measurable v).aestronglyMeasurable) _ hi
    · refine Eventually.of_forall fun p => Continuous.continuousOn ?_
      unfold gainTerm rate collisionKernel scatterLeft scatterRight normalComponent
      fun_prop
    intro v hv
    refine Eventually.of_forall fun p => ?_
    change ‖gainTerm (physical f) v p‖ ≤ ‖f‖ ^ 2 * (B * (W p.1)⁻¹ + ‖p.1‖ * (W p.1)⁻¹)
    rw [Real.norm_eq_abs,abs_gainTerm]
    apply (gainTerm_bound (norm_nonneg f) (fun w => ⟨abs_nonneg _,physical_bound f w⟩) v p).trans
    gcongr
    · exact inv_nonneg.mpr (W_pos _).le
    · exact (show ‖v‖ < B from hv).le
  exact hc.continuousAt (continuous_norm.continuousAt (gt_mem_nhds
    (show ‖u‖ < B from lt_add_one _)))

lemma normalized_frequency (f : Velocity) (v : V) :
    |frequency8 (physical f) v| ≤ ‖f‖ * (2 * velocityMass) * speed v := by
  have hh : 1+‖v‖ ≤ 2 * speed v := by linarith [one_le_speed v,norm_le_speed v]
  exact (frequency_upper f v).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (norm_nonneg f)) velocityMass_nonneg).trans_eq (by ring))

lemma two_outputs (f : Velocity) {δ R : ℝ} (h : ∀ z, R ≤ E z → W z * |physical f z| ≤ δ)
    (v : V) (hv : 2*R ≤ E v) (p : V × S) :
    ‖gainTerm (physical f) v p‖ ≤ (δ * ‖f‖) * gainTerm eighthProfile v p := by
  let x := (childPair v p).1
  let y := (childPair v p).2
  have hs : R ≤ E x ∨ R ≤ E y := by
    have hh : E x + E y = E v + E p.1 := scatter_E v p.1 p.2
    by_contra! h'
    linarith [E_pos p.1]
  have hb (z : V) (hz : R ≤ E z) : |physical f z| ≤ δ * eighthProfile z := by
    rw [eighthProfile,le_mul_inv_iff₀ (W_pos z),mul_comm]
    exact h z hz
  have hp (z : V) := bound_by_eighthProfile (physical_bound f) z
  rw [Real.norm_eq_abs,abs_gainTerm]
  change rate v p * |physical f x| * |physical f y| ≤
    δ * ‖f‖ * (rate v p * eighthProfile x * eighthProfile y)
  rw [mul_assoc]
  rcases hs with hx|hy
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul (hb x hx) (hp y) (abs_nonneg _)
      ((abs_nonneg _).trans (hb x hx))) (rate_nonneg _ _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul (hp x) (hb y hy) (abs_nonneg _)
      ((abs_nonneg _).trans (hp x))) (rate_nonneg _ _)).trans_eq (by ring)

def collisionConstant : ℝ := (2 + gainFluxConstant) * (2 * velocityMass)

lemma collisionConstant_nn : 0 ≤ collisionConstant := by
  have := gainFluxConstant_pos
  have := velocityMass_nonneg
  unfold collisionConstant
  positivity

lemma weighted_tail (f : Velocity) {δ R : ℝ} (hd : 0 ≤ δ) (hR : 0 ≤ R)
    (h : ∀ z, R ≤ E z → W z * |physical f z| ≤ δ) (v : V) (hv : 2*R ≤ E v) :
    ‖load v * velocityQ (physical f) v‖ ≤ δ * (collisionConstant * ‖f‖) := by
  have hg : |GainV (physical f) v| ≤ (δ*‖f‖) * GainV eighthProfile v := by
    rw [← Real.norm_eq_abs,GainV,GainV,← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrable_gainTerm zero_le_one eighthProfile_measurable eighthProfile_bound v).const_mul _)
      (Eventually.of_forall (two_outputs f h v hv))
  have hk := (full_gain_frequency zero_le_one eighthProfile_measurable eighthProfile_bound v).trans
    (mul_le_mul_of_nonneg_left (eighth_upper v) (by have := gainFluxConstant_pos; positivity))
  have hg' := mul_le_mul_of_nonneg_left hg (W_pos v).le
  have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg hd (norm_nonneg f))
  have hl := mul_le_mul (h v (by linarith)) (normalized_frequency f v) (abs_nonneg _) hd
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (load_pos v),load,div_mul_eq_mul_div,
    div_le_iff₀ (speed_pos v),velocityQ,collisionConstant]
  have hj := mul_le_mul_of_nonneg_left
    (abs_sub (GainV (physical f) v) (physical f v * frequency8 (physical f) v)) (W_pos v).le
  rw [abs_mul] at hj
  linarith only [hj,hg',hk',hl]

theorem collision_decay (f : Velocity) :
    Tendsto (fun v => load v * velocityQ (physical f) v) (cocompact V) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt he (collisionConstant * ‖f‖)
  rw [mul_comm] at hδ
  obtain ⟨R,hR,h⟩ := uniform_velocity_tail (isCompact_singleton (x := f)) hd
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (2*R))] with v hv
  rw [dist_zero_right]
  exact (weighted_tail f hd.le hR.le (fun z hz => by rw [physical_eq]; exact h z hz f rfl)
    v (hv.trans (norm_le_E _))).trans_lt hδ

def collision (f : Velocity) : Velocity :=
  ⟨⟨fun v => load v * velocityQ (physical f) v,
    load_cont.mul ((continuous_gain f).sub ((physical_cont f).mul (continuous_frequency f)))⟩,
    collision_decay f⟩

theorem source_collision (f : Velocity) (v : V) :
    source (collision f) v = velocityQ (physical f) v :=
  mul_div_cancel_left₀ _ (load_pos v).ne'

theorem collision_bound (f : Velocity) :
    ‖collision f‖ ≤ ‖f‖ * (collisionConstant * ‖f‖) := by
  have := collisionConstant_nn
  exact sup_le (f := (collision f).val) (by positivity) fun v =>
    weighted_tail f (norm_nonneg f) (le_refl 0) (fun z _ => physical_bound f z) v
      (by linarith [E_pos v])

end Shock.Fredholm

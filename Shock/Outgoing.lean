import Shock.Birth

/-! One outgoing particle under normalized surface area. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child child_energy child_pair_energy
  child_energy_le_total sphereProbability sphereProbability_neg sphere_abs_inner_integral
  sphere_abs_inner_integrable energyRadius_le)

variable {φ : V → ℝ} {C : ℝ}

theorem Cubic.ball (h : Cubic φ C) {v : V} {L : ℝ} (hv : ‖v‖^2 ≤ L) :
    |φ v| ≤ C * ((1+L)*Real.sqrt (1+L)) := by
  have hx : E v ≤ 1+L := by unfold E; linarith
  exact (h.bound _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hx (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) ((E_pos v).le.trans hx)) h.nn)

theorem Cubic.outgoing (h : Cubic φ C) (v w : V) (μ : Measure S) [IsFiniteMeasure μ] :
    Integrable (fun n : S => φ (child v w n)) μ := by
  apply (integrable_const (C*((1+(‖v‖^2+‖w‖^2))*Real.sqrt (1+(‖v‖^2+‖w‖^2))))).mono'
    (h.meas.comp (by unfold child; fun_prop)).aestronglyMeasurable
  filter_upwards [] with n
  rw [Real.norm_eq_abs]
  exact h.ball (child_energy_le_total v w n (mem_sphere_zero_iff_norm.mp n.property))

theorem Cubic.birth_eq (h : Cubic φ C) (hn : ∀ v, 0 ≤ φ v) (v w : V) :
    birth φ v w = ‖v-w‖ * ∫ n : S, φ (child v w n) ∂sphereProbability := by
  have hi : Integrable (fun n : S => collisionKernel v w n * φ (scatterLeft v w n)) sphereArea := by
    have hh := integrable_collisionKernel_sphereArea v w
    apply (hh.mul_const (C*((1+(‖v‖^2+‖w‖^2))*Real.sqrt (1+(‖v‖^2+‖w‖^2))))).mono'
      (hh.aestronglyMeasurable.mul
        (h.meas.comp (by unfold scatterLeft normalComponent; fun_prop)).aestronglyMeasurable)
    filter_upwards [] with n
    simp only [Pi.mul_apply,Function.comp_apply]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (collisionKernel_nonneg _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (collisionKernel_nonneg _ _ _)
    apply h.ball
    linarith only [scatter_energy v w n (mem_sphere_zero_iff_norm.mp n.property),
      sq_nonneg ‖scatterRight v w n‖]
  have hs (n : S) : 0 ≤ collisionKernel v w n * φ (scatterLeft v w n) :=
    mul_nonneg (collisionKernel_nonneg _ _ _) (hn _)
  have hg (n : S) : 0 ≤ φ (child v w n) := hn _
  have ht := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hs)
  simp_rw [ENNReal.ofReal_mul (collisionKernel_nonneg _ _ _)] at ht
  rw [normal_left_integral v w h.meas.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (h.outgoing v w sphereArea) (Eventually.of_forall hg)] at ht
  replace ht := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_ofReal (integral_nonneg hs),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg hg)] at ht
  rw [birth,ht,sphereProbability,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  norm_num
  ring

theorem height_probability (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sphereProbability.real (heightSet c t) ≤ 3*t/2 := by
  rw [sphereProbability,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),inv_mul_le_iff₀ (by positivity)]
  simpa only [Measure.real,show 4*Real.pi*(3*t/2)=6*Real.pi*t by ring] using height_area c ht

theorem Cubic.slab (h : Cubic φ C) (hn : ∀ v, 0 ≤ φ v) (v w : V) {L A : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hp : ∀ p : V, ‖p‖^2 ≤ ‖v‖^2+‖w‖^2 → φ p ≠ 0 → |axial p| ≤ L ∧ φ p ≤ A) :
    birth φ v w ≤ 3*L*A := by
  rw [h.birth_eq hn]
  by_cases he : ‖v-w‖ = 0
  · rw [he,zero_mul]; positivity
  have hd := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  let c := -(axial v + axial w)/‖v-w‖
  let t := 2*L/‖v-w‖
  have ht : 0 ≤ t := by unfold t; positivity
  have hi := (integrable_const (μ := sphereProbability) A).indicator (heightMeas c t)
  have hs : (∫ n : S, φ (child v w n) ∂sphereProbability) ≤
      ∫ n : S, (heightSet c t).indicator (fun _ => A) n ∂sphereProbability := by
    apply integral_mono (h.outgoing v w _) hi
    intro n
    dsimp only
    by_cases hz : φ (child v w n) = 0
    · rw [hz]; exact indicator_nonneg (fun _ _ => hA) _
    obtain ⟨hx,hy⟩ := hp _ (child_energy_le_total v w n
      (mem_sphere_zero_iff_norm.mp n.property)) hz
    have hm : n ∈ heightSet c t := by
      change |axial n - c| ≤ t
      change |1/2 * (axial v + axial w) + ‖v-w‖/2 * axial n| ≤ L at hx
      rw [abs_le] at hx ⊢
      unfold t c
      constructor <;> field_simp <;> linarith
    rw [indicator_of_mem hm]
    exact hy
  rw [integral_indicator (heightMeas c t),setIntegral_const,smul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_left (hs.trans
    (mul_le_mul_of_nonneg_right (height_probability c ht) hA)) hd.le).trans_eq ?_
  unfold t
  field_simp
end Shock

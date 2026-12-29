import Shock.Oscillation

/-! The absolutely convergent frequency integral and a freely chosen cutoff. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

def tailKernel (r D : ℝ) := (Ioi r).indicator (fun t => t ^ (-(3/2:ℝ)) * D)
def freqKernel (r A D t : ℝ) := (Icc (-r) r).indicator (fun _ => A) t +
  tailKernel r D t + tailKernel r D (-t)

theorem split_kernel {r : ℝ} (hr : 0 < r) (A D : ℝ) :
    Integrable (freqKernel r A D) ∧
    (∫ t, freqKernel r A D t) = 2*r*A + 4 / Real.sqrt r * D := by
  have ha : Integrable ((Icc (-r) r).indicator (fun _ => A)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have ht : Integrable (tailKernel r D) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hr).mul_const D)
  refine ⟨(ha.add ht).add ht.comp_neg,?_⟩
  have ht' : (∫ t, tailKernel r D t) = 2 / Real.sqrt r * D := by
    rw [tailKernel,integral_indicator measurableSet_Ioi,integral_mul_const,
      integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hr,
      show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num,Real.rpow_neg hr.le,Real.sqrt_eq_rpow]
    ring
  have hh : Integrable (fun t => (Icc (-r) r).indicator (fun _ => A) t + tailKernel r D t) :=
    ha.add ht
  unfold freqKernel
  rw [integral_add hh ht.comp_neg,integral_add ha ht,integral_neg_eq_self,ht',
    integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  ring

theorem freqKernel_dom {r A D : ℝ} (hr : 0 < r) {p : ℝ → ℂ}
    (hl : ∀ t, ‖p t‖ ≤ A) (hh : ∀ t, t ≠ 0 → ‖p t‖ ≤ |t| ^ (-(3/2:ℝ)) * D) (t) :
    ‖p t‖ ≤ freqKernel r A D t := by
  unfold freqKernel tailKernel
  rcases lt_or_ge t (-r) with ht|ht
  · have ht' : t < 0 := by linarith
    have hi : ¬ -r ≤ t := ht.not_ge
    simpa [indicator,hi,show ¬r < t by linarith,show r < -t by linarith,
      abs_of_neg ht'] using hh t ht'.ne
  rcases lt_or_ge r t with he|he
  · have ht' := hr.trans he
    simpa [indicator,he.not_ge,he,show ¬r < -t by linarith,abs_of_pos ht'] using hh t ht'.ne'
  simpa [indicator,ht,he,he.not_gt,show ¬r < -t by linarith] using hl t

theorem osc_continuous {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Continuous (osc f g) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply continuousAt_of_dominated (Eventually.of_forall fun s =>
    (osc_integrable hf hg s).aestronglyMeasurable) _ (hf.norm.mul_const (oneNorm g))
  · filter_upwards [] with p
    exact (continuous_const.mul ((innerWave_continuous hg).comp
      (continuous_id.prodMk continuous_const))).continuousAt
  filter_upwards [] with s
  filter_upwards [] with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (innerWave_bound _ _ _) (norm_nonneg _)

theorem osc_cut {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf' : MemLp f 2 volume) (hg' : MemLp g 2 volume) {r : ℝ} (hr : 0 < r) :
    Integrable (osc f g) ∧
    (∫ t, ‖osc f g t‖) ≤ 2*r*(oneNorm f * oneNorm g) +
      4 / Real.sqrt r * (twoNorm f * twoNorm g) := by
  obtain ⟨hi,he⟩ := split_kernel hr (oneNorm f * oneNorm g) (twoNorm f * twoNorm g)
  have hh := freqKernel_dom hr (osc_one hf g) (fun _ ht => osc_two hf' hg hg' ht)
  have hx := hi.mono' (osc_continuous hf hg).aestronglyMeasurable (Eventually.of_forall hh)
  exact ⟨hx,(integral_mono hx.norm hi hh).trans_eq he⟩

end Shock

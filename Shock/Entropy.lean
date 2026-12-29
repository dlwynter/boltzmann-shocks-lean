import Shock.Equation

/-! Entropy flux in Y. Factoring out W before estimating the logarithm
controls the axial factor even for signed perturbations and at zeros. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
namespace Shock

def entropyIntegrand (g : Y) (v : V) :=
  axial v * (phys g v * Real.log (phys g v) - phys g v)

theorem entropy_majorant {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ g : Y, ‖g‖ ≤ B → ∀ v,
      ‖entropyIntegrand g v‖ ≤ C * (E v ^ 2)⁻¹ := by
  let H (t : ℝ) := t * Real.log t - t
  have hc : Continuous H := Real.continuous_mul_log.sub continuous_id
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hc.abs.continuousOn
  have hc' : 0 ≤ C := (abs_nonneg (H 0)).trans
    (hC ⟨0,⟨neg_nonpos.mpr hB,hB⟩,rfl⟩)
  refine ⟨C + 4*B,?_⟩
  intro g hg v
  have he := one_le_E v
  have hv := E_pos v
  have hw := W_pos v
  have hm := (coord_le g v).trans hg
  have hl : |Real.log (W v)| ≤ 4 * E v := by
    rw [abs_of_nonneg (Real.log_nonneg (one_le_W _)),W,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hv]
  have hh : W v * H (phys g v) = H (g.val v) - g.val v * Real.log (W v) := by
    rw [← weighted_phys]
    by_cases hz : phys g v = 0
    · simp [hz,H]
    unfold H
    rw [Real.log_mul hw.ne' hz]
    ring
  have ha : |H (g.val v)| ≤ C := hC ⟨_,abs_le.mp hm,rfl⟩
  have ht : W v * |H (phys g v)| ≤ (C + 4*B) * E v := by
    rw [← abs_of_pos hw,← abs_mul,hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [ha, mul_le_mul hm hl (abs_nonneg _) hB,
      mul_le_mul_of_nonneg_left he hc']
  change ‖axial v * H (phys g v)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul]
  apply le_of_mul_le_mul_left _ hw
  have hb := (abs_axial_le_norm v).trans (norm_le_E v)
  have ht' := mul_le_mul hb ht (mul_nonneg hw.le (abs_nonneg _)) hv.le
  have hid : W v * ((C+4*B)*(E v^2)⁻¹) = E v * ((C+4*B)*E v) := by
    unfold W
    field_simp
  rw [hid]
  linarith only [ht']

theorem continuous_entropy_integrand (g : Y) : Continuous (entropyIntegrand g) :=
  (show Continuous axial by unfold axial; fun_prop).mul
    ((Real.continuous_mul_log.comp (phys_continuous g)).sub (phys_continuous g))

theorem integrable_entropyFlux (g : Y) : Integrable (entropyIntegrand g) := by
  obtain ⟨C,hC⟩ := entropy_majorant (norm_nonneg g)
  exact ((integrable_inv_E_pow 2 le_rfl).const_mul C).mono'
    (continuous_entropy_integrand g).aestronglyMeasurable (Eventually.of_forall (hC g le_rfl))

theorem continuous_entropyFlux : Continuous entropyFlux := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  obtain ⟨C,hC⟩ := entropy_majorant (show 0 ≤ ‖f‖ + 1 by positivity)
  change ContinuousAt (fun g : Y => ∫ v, entropyIntegrand g v) f
  apply continuousAt_of_dominated _ _ ((integrable_inv_E_pow 2 le_rfl).const_mul C)
  · exact Eventually.of_forall fun v =>
      (continuous_const.mul ((Real.continuous_mul_log.comp
        (phys_continuous_left v)).sub (phys_continuous_left v))).continuousAt
  · exact Eventually.of_forall fun g => (integrable_entropyFlux g).aestronglyMeasurable
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖f‖ < ‖f‖+1 by linarith))] with g hg
  exact Eventually.of_forall (hC g hg.le)

theorem EntropyInequality.antitone {F : Path} (h : EntropyInequality F) :
    Antitone (entropyFlux ∘ F) := by
  intro x y hxy
  exact hxy.eq_or_lt.elim (fun he => by rw [he]) (fun he => (h x y he).1)

end Shock

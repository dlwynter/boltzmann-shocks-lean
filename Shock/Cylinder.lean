import Shock.Observables
import HardSpheres.Reflection

/-! In cylindrical coordinates, the pushforward by height and squared
speed is dominated by π times planar Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

abbrev Transverse := EuclideanSpace ℝ (Fin 2)

theorem transverse_radial :
    MeasurePreserving (fun p : Transverse => ‖p‖ ^ 2) volume
      (ENNReal.ofReal Real.pi • volume.restrict (Ioi 0)) := by
  let μ := ENNReal.ofReal Real.pi • volume.restrict (Ioi (0:ℝ))
  let ν := (volume : Measure Transverse).map (fun p => ‖p‖^2)
  have h (r : ℝ) : ν (Iic r) = μ (Iic r) := by
    rw [show ν = _ from rfl,Measure.map_apply (by fun_prop) measurableSet_Iic]
    simp only [μ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioi,Real.volume_Ioc,sub_zero]
    by_cases hr : 0 ≤ r
    · have he : (fun p : Transverse => ‖p‖^2) ⁻¹' Iic r = Metric.closedBall 0 (Real.sqrt r) := by
        ext p
        simp [Real.le_sqrt (norm_nonneg p) hr]
      rw [he,EuclideanSpace.volume_closedBall_fin_two,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt hr,mul_comm]
    have he : (fun p : Transverse => ‖p‖^2) ⁻¹' Iic r = ∅ :=
      eq_empty_of_forall_notMem fun p hp => hr ((sq_nonneg ‖p‖).trans hp)
    simp [he,ENNReal.ofReal_of_nonpos (le_of_not_ge hr)]
  refine ⟨by fun_prop,Eq.symm (Measure.ext_of_Ioc' μ ν ?_ ?_)⟩
  · intro a b _
    simp only [μ,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ((Measure.restrict_le_self _).trans_lt measure_Ioc_lt_top))
  intro a b hab
  have hx : μ (Iic a) ≠ ⊤ := by
    simp only [μ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioi,Real.volume_Ioc]
    finiteness
  rw [show Ioc a b = Iic b \ Iic a by ext; simp,measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet hx,
    measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet (by rwa [h]),h,h]

theorem cylindrical_split {H : ℝ × ℝ → ℝ≥0∞} (hm : Measurable H) :
    (∫⁻ v : V, H (axial v,‖v‖^2)) = ∫⁻ z : ℝ, ∫⁻ p : Transverse, H (z,‖p‖^2+z^2) := by
  let f (v : V) := H (axial v,‖v‖^2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have he : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove _ _).symm _
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding f,
    ← he.lintegral_comp_emb e.symm.measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod _ (by
      have hf : Measurable f := hm.comp (by unfold axial; fun_prop)
      exact ((hf.comp (PiLp.volume_preserving_toLp (Fin 3)).measurable).comp he.measurable).aemeasurable)]
  refine lintegral_congr fun z => ?_
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine lintegral_congr fun p => ?_
  simp [f,e,axial,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc,
    MeasurableEquiv.piFinSuccAbove_symm_apply,← Fin.succAbove_last]
  rfl

theorem cylindrical_bound {H : ℝ × ℝ → ℝ≥0∞} (hm : Measurable H) :
    (∫⁻ v : V, H (axial v,‖v‖^2)) ≤ ENNReal.ofReal Real.pi * ∫⁻ s, ∫⁻ z, H (z,s) := by
  rw [cylindrical_split hm,← lintegral_lintegral_swap (f := fun z s => H (z,s)) hm.aemeasurable,
    ← lintegral_const_mul _ hm.lintegral_prod_right']
  refine lintegral_mono fun z => ?_
  rw [transverse_radial.lintegral_comp (f := fun t => H (z,t+z^2))
    (hm.comp (by fun_prop)),lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _ |>.trans_eq
    (lintegral_add_right_eq_self (fun t => H (z,t)) (z^2))) _

def heightSet (c t : ℝ) := {n : S | |axial n - c| ≤ t}
theorem heightMeas (c t : ℝ) : MeasurableSet (heightSet c t) :=
  measurableSet_le (by unfold axial; fun_prop) measurable_const

theorem height_area (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sphereArea.real (heightSet c t) ≤ 6*Real.pi*t := by
  let A := {p : ℝ × ℝ | p.2 ∈ Ico 0 1 ∧ |p.1 - c * Real.sqrt p.2| ≤ t}
  have hm : MeasurableSet A := (measurable_snd measurableSet_Ico).inter
    (measurableSet_le (show Measurable (fun p : ℝ × ℝ => |p.1 - c * Real.sqrt p.2|) by fun_prop) measurable_const)
  let H := A.indicator (1 : ℝ × ℝ → ℝ≥0∞)
  have hb := cylindrical_bound (H := H) (measurable_const.indicator hm)
  have hu : (∫⁻ s : ℝ, ∫⁻ z : ℝ, H (z,s)) ≤ ENNReal.ofReal (2*t) := by
    suffices (∫⁻ s, ∫⁻ z, H (z,s)) ≤ ∫⁻ s : ℝ, (Ico (0:ℝ) 1).indicator
        (fun _ => ENNReal.ofReal (2*t)) s by
      simpa [lintegral_indicator measurableSet_Ico] using this
    apply lintegral_mono
    intro s
    by_cases hs : s ∈ Ico (0:ℝ) 1
    · rw [indicator_of_mem hs]
      let L := c * Real.sqrt s
      have hx : (fun z => H (z,s)) =
          (Icc (L-t) (L+t)).indicator (1 : ℝ → ℝ≥0∞) := by
        funext z
        have he : (z,s) ∈ A ↔ z ∈ Icc (L-t) (L+t) := by
          simp only [A,mem_ofPred_eq,hs,true_and,mem_Icc,L,abs_le]
          constructor <;> intro h <;> constructor <;> linarith
        simp [H,indicator,he]
      dsimp only
      rw [hx,lintegral_indicator_one measurableSet_Icc,Real.volume_Icc,
        show L+t-(L-t) = 2*t by ring]
    simp only [H,indicator,A,mem_ofPred_eq,hs,false_and,↓reduceIte]; simp
  let one : Ioi (0:ℝ) := ⟨1,by simp⟩
  have hl : sphereArea (heightSet c t) * ENNReal.ofReal (1/3) ≤
      ∫⁻ v : V, H (axial v,‖v‖^2) := by
    rw [lintegral_velocity_polar (by unfold H; exact (Measurable.indicator
      (show Measurable (1 : ℝ × ℝ → ℝ≥0∞) from measurable_const) hm).comp (by unfold axial; fun_prop)),
      ← lintegral_indicator_one (heightMeas c t),← lintegral_mul_const _ ((show Measurable (1 : S → ℝ≥0∞) from measurable_const).indicator (heightMeas c t))]
    apply lintegral_mono
    intro n
    dsimp only
    by_cases hn : n ∈ heightSet c t
    · rw [indicator_of_mem hn,Pi.one_apply,one_mul]
      have hr : ENNReal.ofReal (1/3) = (Measure.volumeIoiPow 2) (Iio one) := by
        rw [Measure.volumeIoiPow_apply_Iio]; norm_num [one]
      rw [hr,← lintegral_indicator_one measurableSet_Iio]
      apply lintegral_mono
      intro r
      dsimp only
      by_cases h : r ∈ Iio one
      · have hx : (r:ℝ) < 1 := h
        have hy : 0 < (r:ℝ) := r.property
        have hw : (axial ((r:ℝ) • (n:V)), ‖(r:ℝ) • (n:V)‖^2) ∈ A := by
          simp only [A,mem_ofPred_eq,mem_Ico,norm_smul,Real.norm_eq_abs,abs_of_pos hy,
            mem_sphere_zero_iff_norm.mp n.property,mul_one,Real.sqrt_sq hy.le]
          refine ⟨⟨sq_nonneg _,by nlinarith⟩,?_⟩
          change |(r:ℝ) * axial n - c*r| ≤ t
          rw [mul_comm c,← mul_sub,abs_mul,abs_of_pos hy]
          exact (mul_le_of_le_one_left (abs_nonneg _) hx.le).trans hn
        unfold H
        rw [indicator_of_mem h,indicator_of_mem hw]
        exact le_rfl
      rw [indicator_of_notMem h]
      exact zero_le
    simp [hn]
  have h := hl.trans (hb.trans (mul_le_mul_right hu _))
  replace h := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal Real.pi_pos.le,ENNReal.toReal_ofReal (by positivity)] at h
  unfold Measure.real
  linarith only [h]

end Shock

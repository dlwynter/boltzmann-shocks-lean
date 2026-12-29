import Shock.Fredholm.PhysicalField
import HardSpheres.ChartMeasure

/-! A positive chart kernel whose first collision child is the integration variable. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology Set
open OAI.BoltzmannNonuniqueness.PlaneChart
open OAI.BoltzmannNonuniqueness (scatterLeft scatterRight collisionKernel normalComponent sphereArea)
open scoped ENNReal
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

@[fun_prop] lemma eighth_cont : Continuous eighthProfile :=
  (show Continuous W by unfold W E; fun_prop).inv₀ (fun w => (W_pos w).ne')

def kernel (v : V) (p : ChartParameters) : ℝ := (chartDensity eighthProfile v p).toReal

lemma kernel_nn (v : V) (p : ChartParameters) : 0 ≤ kernel v p := ENNReal.toReal_nonneg

lemma kernel_meas (v : V) : Measurable (kernel v) :=
  (measurable_chartDensity eighthProfile_measurable v).ennreal_toReal

lemma chart_finite (v : V) (p : ChartParameters) : chartDensity eighthProfile v p < ⊤ := by
  unfold chartDensity
  have hh : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  finiteness

lemma kernel_mass (v : V) : ∫⁻ p, chartDensity eighthProfile v p =
    ENNReal.ofReal (GainV eighthProfile v) := by
  have h := gainLaw_univ zero_le_one eighthProfile_measurable eighthProfile_bound v
  rw [gainLaw_eq_chartLaw zero_le_one eighthProfile_measurable eighthProfile_bound,
    chartLaw, Measure.map_apply (measurable_chartChildPair v) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  exact h

lemma kernel_integrable (v : V) : Integrable (kernel v) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_chartDensity eighthProfile_measurable v).aemeasurable
    (by rw [kernel_mass]; exact ENNReal.ofReal_ne_top)

lemma kernel_integral (v : V) : ∫ p, kernel v p = GainV eighthProfile v := by
  unfold kernel
  rw [integral_toReal (measurable_chartDensity eighthProfile_measurable v).aemeasurable
    (Eventually.of_forall (chart_finite v)),kernel_mass,ENNReal.toReal_ofReal]
  exact integral_nonneg (gainTerm_nonneg (fun w => (eighthProfile_bound w).1) v)

lemma kernel_integral_cont : Continuous fun v => ∫ p, kernel v p := by
  simp only [kernel_integral]
  apply continuous_iff_continuousAt.mpr
  intro u
  let B := ‖u‖ + 1
  have hi := (((integrable_inv_W.const_mul B).add integrable_norm_mul_inv_W).const_mul
    ((1:ℝ) ^ 2)).comp_fst sphereArea
  have hc : ContinuousOn (GainV eighthProfile) {v | ‖v‖ < B} := by
    apply continuousOn_of_dominated
      (fun v _ => (measurable_gainTerm eighthProfile_measurable v).aestronglyMeasurable) _ hi
    · refine Eventually.of_forall fun p => Continuous.continuousOn ?_
      unfold gainTerm rate collisionKernel scatterLeft scatterRight normalComponent
      fun_prop
    intro v hv
    refine Eventually.of_forall fun p => ?_
    change ‖gainTerm eighthProfile v p‖ ≤ (1:ℝ) ^ 2 * (B * (W p.1)⁻¹ + ‖p.1‖ * (W p.1)⁻¹)
    rw [Real.norm_eq_abs, abs_of_nonneg (gainTerm_nonneg (fun w => (eighthProfile_bound w).1) v p)]
    apply (gainTerm_bound zero_le_one eighthProfile_bound v p).trans
    gcongr
    · exact inv_nonneg.mpr (W_pos _).le
    · exact (show ‖v‖ < B from hv).le
  exact hc.continuousAt (continuous_norm.continuousAt (gt_mem_nhds
    (show ‖u‖ < B from lt_add_one _)))

lemma mixed_chart (f h : Velocity) (v : V) :
    (∫ p, linearGainTerm (physical f) (physical h) v p ∂pairVol) =
      2 * ∫ p, kernel v p * (h.val p.1 * f.val (chartChildPair v p).2) := by
  let μ := gainLaw eighthProfile v
  let H : V × V → ℝ := fun q => h.val q.1 * f.val q.2
  have hm : Measurable H := (h.val.continuous.measurable.comp measurable_fst).mul
    (f.val.continuous.measurable.comp measurable_snd)
  have hs := gainLaw_swap zero_le_one eighthProfile_measurable eighthProfile_bound v
  have : IsFiniteMeasure μ := gainLaw_finite zero_le_one eighthProfile_measurable eighthProfile_bound v
  have hi : Integrable H μ := (integrable_const (‖h‖ * ‖f‖)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (fun q => (norm_mul_le _ _).trans
      (mul_le_mul (point_le h.val q.1) (point_le f.val q.2) (norm_nonneg _) (norm_nonneg h))))
  have hj : Integrable (H ∘ Prod.swap) μ :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_swap.aemeasurable).mp
      (by change Integrable H (Measure.map Prod.swap (gainLaw eighthProfile v)); rw [hs]; exact hi)
  have he : (∫ q, H (Prod.swap q) ∂μ) = ∫ q, H q ∂μ := by
    rw [← integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
    unfold μ
    rw [hs]
  calc
    _ = ∫ q, (H ∘ Prod.swap) q + H q ∂μ := by
      have hm' : Measurable (fun q => (H ∘ Prod.swap) q + H q) := (hm.comp measurable_swap).add hm
      unfold μ gainLaw
      rw [integral_map (measurable_childPair v).aemeasurable hm'.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_gainTerm eighthProfile_measurable v).ennreal_ofReal
          (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      dsimp only
      rw [ENNReal.toReal_ofReal (gainTerm_nonneg (fun w => (eighthProfile_bound w).1) v p)]
      change linearGainTerm _ _ v p = (rate v p * eighthProfile (childPair v p).1 *
        eighthProfile (childPair v p).2) * (H (Prod.swap (childPair v p)) + H (childPair v p))
      simp only [linearGainTerm,H,Prod.fst_swap,Prod.snd_swap,physical,eighthProfile,div_eq_mul_inv]
      ring
    _ = 2 * ∫ q, H q ∂μ := by rw [integral_add hj hi,Function.comp_def,he,two_mul]
    _ = _ := by
      unfold μ
      rw [gainLaw_eq_chartLaw zero_le_one eighthProfile_measurable eighthProfile_bound,
        chartLaw, integral_map (measurable_chartChildPair v).aemeasurable hm.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_chartDensity eighthProfile_measurable v) (Eventually.of_forall (chart_finite v))]
      rfl

end Shock.Fredholm

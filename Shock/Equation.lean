import Shock.Spec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open scoped ZeroAtInfty
open OAI.BoltzmannNonuniqueness
namespace Shock

theorem frequency_integrable (g : Y) (v : V) : Integrable (fun w => ‖v-w‖ * phys g w) :=
  signed_integrable_frequency (phys_continuous g).measurable (phys_bound g) v

theorem gain_integrable (g : Y) (v : V) : Integrable (gainTerm (phys g) v) pairVol :=
  signed_integrable_gain (norm_nonneg _) (phys_continuous g).measurable (phys_bound g) v

theorem continuous_frequency (v : V) : Continuous (fun g : Y => frequency8 (phys g) v) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  unfold frequency8
  apply continuousAt_of_dominated _ _
    ((integrable_frequency8 eighthProfile_measurable eighthProfile_bound v).const_mul (‖g‖+1))
  · exact Eventually.of_forall fun w =>
      (continuous_const.mul (phys_continuous_left w)).continuousAt
  · exact Eventually.of_forall fun f => (frequency_integrable f v).aestronglyMeasurable
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖g‖ < ‖g‖+1 by linarith))] with f hf
  filter_upwards [] with w
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound_by_eighthProfile
    (fun z => (phys_bound f z).trans hf.le) w) (norm_nonneg _)

theorem continuous_gain (v : V) : Continuous (fun g : Y => GainV (phys g) v) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  unfold GainV
  apply continuousAt_of_dominated _ _
    ((integrable_gainTerm zero_le_one eighthProfile_measurable eighthProfile_bound v).const_mul
      ((‖g‖+1)^2))
  · exact Eventually.of_forall fun p =>
      ((continuous_const.mul (phys_continuous_left _)).mul (phys_continuous_left _)).continuousAt
  · exact Eventually.of_forall fun f => (gain_integrable f v).aestronglyMeasurable
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖g‖ < ‖g‖+1 by linarith))] with f hf
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_gainTerm]
  have ht := bound_by_eighthProfile (fun z => (phys_bound f z).trans hf.le)
  unfold gainTerm
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ht _) (rate_nonneg _ _)) (ht _)
    (abs_nonneg _) (mul_nonneg (rate_nonneg _ _) ((abs_nonneg _).trans (ht _)))).trans_eq ?_
  ring

theorem continuous_Q (v : V) : Continuous (fun g : Y => velocityQ (phys g) v) :=
  (continuous_gain v).sub ((phys_continuous_left v).mul (continuous_frequency v))

variable {F : Path} {m : ℝ}

theorem Equation.deriv (h : Equation F) (x : ℝ) (v : V) (ha : axial v ≠ 0) :
    HasDerivAt (fun y => phys (F y) v) (velocityQ (phys (F x)) v / axial v) x := by
  have hc := (continuous_Q v).comp F.continuous
  let a := x-1
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((hd.div_const (axial v)).add_const (phys (F a) v)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show a < x by unfold a; linarith)] with y hy
  change phys (F y) v = (∫ z in a..y, velocityQ (phys (F z)) v) / axial v + _
  rw [← h.balance a y hy v,mul_div_cancel_left₀ _ ha,sub_add_cancel]

theorem Equation.at_min (h : Equation F) {x : ℝ} {v : V}
    (hm : ∀ y, phys (F x) v ≤ phys (F y) v) : velocityQ (phys (F x)) v = 0 := by
  by_cases ha : axial v = 0
  · exact h.grazing x v ha
  have he : IsLocalMin (fun t => phys (F t) v) x := Eventually.of_forall hm
  exact (div_eq_zero_iff.mp (he.hasDerivAt_eq_zero (h.deriv x v ha))).resolve_right ha

theorem Profile.translate (h : Profile m F) (a : ℝ) : Profile m (Shock.translate F a) where
  nonneg x := h.nonneg (a+x)
  upstream := h.upstream.comp (tendsto_atBot_add_const_left _ a tendsto_id)
  downstream := h.downstream.comp (tendsto_atTop_add_const_left _ a tendsto_id)
  grazing x := h.grazing (a+x)
  balance x y hxy v := by
    change axial v * (phys (F (a+y)) v - phys (F (a+x)) v) =
      ∫ z in x..y, velocityQ (phys (F (a+z))) v
    rw [intervalIntegral.integral_comp_add_left (fun z => velocityQ (phys (F z)) v)]
    exact h.balance _ _ (by linarith) v

theorem Signed.deviation (h : Signed m F) : ∃ d : Deviation, reconstruct m d = F := by
  let d : Deviation := {
    toFun := fun x => F x - reference m x
    continuous_toFun := F.continuous.sub (reference m).continuous
    zero_at_infty' := by
      rw [cocompact_eq_atBot_atTop,tendsto_sup]
      exact ⟨by simpa using h.upstream.sub (reference_bot m),
        by simpa using h.downstream.sub (reference_top m)⟩ }
  refine ⟨d,?_⟩
  ext x
  change reference m x + (F x - reference m x) = F x
  exact add_sub_cancel _ _

theorem Profile.phase_exists (h : Profile m F) (hm : 1 < m) :
    ∃ a, Phase m (Shock.translate F a) := by
  have hl := (continuous_density.tendsto _).comp h.upstream
  have hr := (continuous_density.tendsto _).comp h.downstream
  rw [density_left] at hl
  rw [density_right] at hr
  have hs := compression_strict hm
  obtain ⟨x,hx⟩ := (hl.eventually (gt_mem_nhds
    (show 1 < (1 + compression m)/2 by linarith))).exists
  obtain ⟨y,hy⟩ := (hr.eventually (lt_mem_nhds
    (show (1 + compression m)/2 < compression m by linarith))).exists
  obtain ⟨a,ha⟩ := intermediate_value_univ x y (continuous_density.comp F.continuous)
    (show (1 + compression m)/2 ∈ Icc _ _ from ⟨hx.le,hy.le⟩)
  refine ⟨a,?_⟩
  change density (F (a+0)) = _
  rwa [add_zero]

theorem maxwell_Q {ρ : ℝ} (hρ : 0 ≤ ρ) (u T : ℝ) (hT : 0 < T) (v : V) :
    velocityQ (phys (maxwell ρ u T hT)) v = 0 := by
  let g := phys (maxwell ρ u T hT)
  have h : gainTerm g v = lossTerm g v := by
    funext p
    unfold gainTerm lossTerm g maxwell
    simp only [phys_gaussian]
    rw [mul_assoc (rate v p),mul_assoc (rate v p)]
    exact congrArg (rate v p * ·) (gaussian_detailed_balance (amplitude ρ T) (1/(2*T))
      (axis u) v p.1 p.2 (mem_sphere_zero_iff_norm.mp p.2.property))
  have hi : Integrable (lossTerm g v) pairVol := h ▸ (show Integrable (gainTerm g v) pairVol from gain_integrable _ _)
  change GainV g v - g v * frequency8 g v = 0
  rw [GainV,h,sub_eq_zero]
  exact loss_eq_frequency (fun z => g z.2) (0,v) hi

def sonic : Path := BoundedContinuousFunction.const ℝ (left 1)

theorem sonic_profile : Profile 1 sonic where
  nonneg _ v := (left_pos _ v).le
  upstream := tendsto_const_nhds
  downstream := by rw [right_one]; exact tendsto_const_nhds
  grazing _ v _ := maxwell_Q zero_le_one _ _ one_pos v
  balance x y _ v := by
    have hz (z : ℝ) : velocityQ (phys (sonic z)) v = 0 := maxwell_Q zero_le_one _ _ one_pos v
    simp_rw [hz]
    simp [sonic]

theorem sonic_phase : Phase 1 sonic := by
  change density (left 1) = _
  norm_num

theorem sonic_mem {M : ℝ} (hM : 1 ≤ M) : ((1,0) : ℝ × Deviation) ∈ phasedProfiles M := by
  have he : reconstruct 1 0 = sonic := by
    ext x
    change (1-cutoff x) • left 1 + cutoff x • right 1 + (0:Y) = left 1
    rw [right_one,add_zero,← add_smul,sub_add_cancel,one_smul]
  exact ⟨⟨le_rfl,hM⟩, he.symm ▸ sonic_profile, he.symm ▸ sonic_phase⟩

end Shock

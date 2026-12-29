import Shock.Fredholm.KernelChart

/-! Only null sets are removed from the velocity chart. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
open OAI.BoltzmannNonuniqueness.VelocityWeight (Transverse transverse split_measurePreserving split_apply)
open OAI.BoltzmannNonuniqueness.TransverseLine (quarterTurn)
open OAI.BoltzmannNonuniqueness.TransverseAverage (direction)
open scoped ENNReal
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma drift_ae : ∀ᵐ w : V, drift w ≠ 0 := by
  have hh : ∀ᵐ x : ℝ × Transverse, x.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:ℝ))
  filter_upwards [split_measurePreserving.quasiMeasurePreserving.ae hh] with w hw
  rw [split_apply] at hw
  exact div_ne_zero hw (speed_pos w).ne'

lemma normal_ae (v : V) : ∀ᵐ w : V, PlaneChart.normal v w ≠ 0 := by
  have hh : ∀ᵐ x : ℝ × Transverse, x.2 ≠ transverse v :=
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (transverse v))
  filter_upwards [split_measurePreserving.quasiMeasurePreserving.ae hh] with w hw
  rw [split_apply] at hw
  rw [PlaneChart.normal,transverse_sub]
  exact sub_ne_zero.mpr (Ne.symm hw)

lemma regular_chart (v : V) :
    ∀ᵐ p : ChartParameters, drift p.1 ≠ 0 ∧ PlaneChart.normal v p.1 ≠ 0 :=
  Measure.quasiMeasurePreserving_fst.ae ((drift_ae).and (normal_ae v))

lemma transverse_cont : Continuous transverse := by
  unfold transverse
  fun_prop

lemma quarter_cont : Continuous quarterTurn := by
  unfold quarterTurn
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma join_cont : Continuous fun x : Transverse × ℝ => join x.1 x.2 := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hi : Continuous (fun y : Transverse × ℝ =>
      Real.sqrt (‖y.1-x.1‖^2 + (y.2-x.2)^2)) := by fun_prop
  have hh := hi.tendsto x
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_zero] at hh
  refine hh.congr' (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg (join y.1 y.2 - join x.1 x.2)),
    OAI.BoltzmannNonuniqueness.VelocityWeight.norm_sq_split, transverse_sub,
    axial_sub, transverse_join, transverse_join, axial_join, axial_join]

lemma normal_cont (p : V) : Continuous (fun u => PlaneChart.normal u p) :=
  transverse_cont.comp (continuous_id.sub continuous_const)

lemma chart_cont {v : V} {p : ChartParameters} (hp : PlaneChart.normal v p.1 ≠ 0) :
    ContinuousAt (fun u => (chartChildPair u p).2) v := by
  have hn := (normal_cont p.1).continuousAt (x := v)
  have hd : ContinuousAt (fun u => direction (PlaneChart.normal u p.1)) v :=
    (hn.norm.inv₀ (norm_ne_zero_iff.mpr hp)).smul hn
  have ha : Continuous (fun u : V => axial u) := by unfold axial; fun_prop
  have hs : ContinuousAt (fun u => slope u p.1) v :=
    (ha.comp (continuous_id.sub continuous_const)).continuousAt.div hn.norm (norm_ne_zero_iff.mpr hp)
  have ho : ContinuousAt (fun u => offset u p.1) v := hd.inner transverse_cont.continuousAt
  have hm : ContinuousAt (fun u => OAI.BoltzmannNonuniqueness.TransverseLine.line
      (direction (PlaneChart.normal u p.1)) (offset u p.1 - slope u p.1 * p.2.1) p.2.2) v := by
    unfold OAI.BoltzmannNonuniqueness.TransverseLine.line
    apply ContinuousAt.add
    · exact (ho.sub (hs.mul continuousAt_const)).smul hd
    exact (show ContinuousAt (fun _ : V => p.2.2) v from continuousAt_const).smul (quarter_cont.continuousAt.comp hd)
  have hx : ContinuousAt (fun u => axial u + p.2.1) v := ha.continuousAt.add continuousAt_const
  change ContinuousAt (fun u => chart u p.1 p.2.1 p.2.2) v
  unfold chart
  have hr := (join_cont.tendsto _).comp (hm.tendsto.prodMk_nhds hx.tendsto)
  exact hr

lemma kernel_cont {v : V} {p : ChartParameters} (hp : PlaneChart.normal v p.1 ≠ 0) :
    ContinuousAt (fun u => kernel u p) v := by
  have he (u : V) : kernel u p =
      (((ENNReal.ofReal (2 * Real.pi))⁻¹ * 2).toReal * eighthProfile p.1) *
        ‖PlaneChart.normal u p.1‖⁻¹ * eighthProfile (chartChildPair u p).2 := by
    simp only [kernel,chartDensity,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (eighthProfile_bound _).1,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)),chartChildPair]
  simp only [he]
  exact (continuousAt_const.mul ((normal_cont p.1).continuousAt.norm.inv₀
    (norm_ne_zero_iff.mpr hp))).mul (eighth_cont.continuousAt.comp (chart_cont hp))

end Shock.Fredholm

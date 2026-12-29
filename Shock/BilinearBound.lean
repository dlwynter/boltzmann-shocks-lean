import Shock.FrequencyBounds

/-! Weighted estimates, including tails for pairs of tight input
families. The symmetric gain is twice the polarized gain. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

def gainCoord (g h : Y) (v : V) := W v * crossGain g h v / bracket v
def lossCoord (g h : Y) (v : V) := g.val v * frequency8 (phys h) v / bracket v
def opCost := 4*(1+gainFluxConstant)*velocityMass

theorem opCost_nn : 0 ≤ opCost := by
  have := velocityMass_nonneg
  have := gainFluxConstant_pos
  unfold opCost
  positivity

theorem eighth_rate (v) : frequency8 eighthProfile v ≤ bracket v * (2*velocityMass) := by
  have h := frequency_sixth (integrable_frequency8 eighthProfile_measurable eighthProfile_bound)
    (fun w => (eighthProfile_bound w).1) (sixth_le_eighth eighthProfile_bound) v
  linarith only [h,mul_le_mul_of_nonneg_right (show 1+‖v‖ ≤ 2*bracket v by
    linarith [one_le_bracket v,norm_le_bracket v]) velocityMass_nonneg]

theorem lossCoord_le (g h v) :
    |lossCoord g h v| ≤ |g.val v| * (2*velocityMass) * ‖h‖ := by
  rw [lossCoord,abs_div,abs_mul,abs_of_pos (bracket_pos _),div_le_iff₀ (bracket_pos _)]
  linarith only [mul_le_mul_of_nonneg_left (freq_abs h v) (abs_nonneg (g.val v))]

theorem gainCoord_le {g h : Y} {v : V} {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ p q, E v ≤ E p + E q → |g.val p| * |h.val q| ≤ D) :
    |gainCoord g h v| ≤ opCost * D := by
  have he (p q : V) (hx : E v ≤ E p + E q) :
      |phys g p| * |phys h q| ≤ D * (eighthProfile p * eighthProfile q) := by
    rw [eighthProfile,eighthProfile,← mul_inv,le_mul_inv_iff₀ (mul_pos (W_pos p) (W_pos q))]
    have hz := hp p q hx
    rw [← weighted_abs,← weighted_abs] at hz
    linarith only [hz]
  have hi := integrable_gainTerm zero_le_one eighthProfile_measurable eighthProfile_bound v
  have hh : |crossGain g h v| ≤ 2*D*GainV eighthProfile v := by
    rw [crossGain,GainV,← integral_const_mul,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    filter_upwards [] with z
    let p := (childPair v z).1
    let q := (childPair v z).2
    have hx : E v ≤ E p+E q := by
      change E v ≤ E (scatterLeft v z.1 z.2) + E (scatterRight v z.1 z.2)
      linarith only [scatter_E v z.1 z.2,E_pos z.1]
    change ‖rate v z * (phys g p * phys h q + phys h p * phys g q)‖ ≤
      2*D * (rate v z * eighthProfile p * eighthProfile q)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rate_nonneg _ _)]
    have hu := abs_add_le (phys g p * phys h q) (phys h p * phys g q)
    rw [abs_mul,abs_mul] at hu
    linarith only [mul_le_mul_of_nonneg_left hu (rate_nonneg v z),
      mul_le_mul_of_nonneg_left (he p q hx) (rate_nonneg v z),
      mul_le_mul_of_nonneg_left (he q p (by rwa [add_comm])) (rate_nonneg v z)]
  have hg := full_gain_frequency zero_le_one eighthProfile_measurable eighthProfile_bound v
  have hf := gainFluxConstant_pos
  rw [gainCoord,abs_div,abs_mul,abs_of_pos (W_pos _),abs_of_pos (bracket_pos _),
    div_le_iff₀ (bracket_pos _),opCost]
  linarith only [mul_le_mul_of_nonneg_left hh (W_pos v).le,mul_le_mul_of_nonneg_left hg hD,
    mul_le_mul_of_nonneg_left (eighth_rate v) (show 0 ≤ D*(1+gainFluxConstant) by positivity)]

theorem gainCoord_norm (g h v) : |gainCoord g h v| ≤ opCost*‖g‖*‖h‖ := by
  rw [mul_assoc]
  exact gainCoord_le (by positivity) (fun p q _ =>
    mul_le_mul (coord_le _ _) (coord_le _ _) (abs_nonneg _) (norm_nonneg _))

theorem pair_small {g h : Y} {M D R : ℝ} (hm : ‖g‖ ≤ M) (hn : ‖h‖ ≤ M) (hd : 0 ≤ D)
    (hg : ∀ p, R ≤ E p → |g.val p| ≤ D) (hh : ∀ q, R ≤ E q → |h.val q| ≤ D)
    {v} (hv : 2*R ≤ E v) : |gainCoord g h v| ≤ opCost*(D*M) := by
  have hM := (norm_nonneg _).trans hm
  apply gainCoord_le (mul_nonneg hd hM)
  intro p q hx
  rcases le_total R (E p) with he|he
  · exact mul_le_mul (hg p he) ((coord_le _ _).trans hn) (abs_nonneg _) hd
  rw [mul_comm D]
  exact mul_le_mul ((coord_le _ _).trans hm) (hh q (by linarith)) (abs_nonneg _) hM

theorem gainCoord_decay (g h) : Tendsto (gainCoord g h) (cocompact V) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt he (opCost*(‖g‖+‖h‖))
  obtain ⟨R,_,hr⟩ := uniform_tails (isCompact_singleton (x := h) |>.insert g) hδ
  filter_upwards [tendsto_E.eventually (eventually_ge_atTop (2*R))] with v hv
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (pair_small (le_add_of_nonneg_right (norm_nonneg h))
    (le_add_of_nonneg_left (norm_nonneg g)) hδ.le (hr g (by simp)) (hr h (by simp)) hv).trans_lt
    (by linarith only [hd])

theorem lossCoord_decay (g h) : Tendsto (lossCoord g h) (cocompact V) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun v => |g.val v| * (2*velocityMass) * ‖h‖) (fun _ => norm_nonneg _) (fun v => by
    rw [Real.norm_eq_abs]; exact lossCoord_le g h v) ?_
  simpa using (((zero_at_infty g.val).abs.mul_const (2*velocityMass)).mul_const ‖h‖)

end Shock

import Shock.Fields
import HardSpheres.CollisionBounds
import Shock.Flight

/-! The reference flight on the full line. Divide time by ⟨v⟩
so that the transport speed lies in [-1,1]. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

def drift (v : V) := axial v / bracket v
theorem bracket_pos (v : V) : 0 < bracket v := zero_lt_one.trans_le (one_le_bracket _)
@[fun_prop] theorem continuous_bracket : Continuous bracket := by unfold bracket E; fun_prop
@[fun_prop] theorem continuous_drift : Continuous drift :=
  (show Continuous axial by unfold axial; fun_prop).div continuous_bracket (fun _ => (bracket_pos _).ne')

theorem drift_le (v : V) : |drift v| ≤ 1 := by
  rw [drift,abs_div,abs_of_pos (bracket_pos _),div_le_iff₀ (bracket_pos _),one_mul]
  exact (abs_axial_le_norm v).trans (norm_le_bracket _)

def free (c : ℝ) (F : Path) (x : ℝ) (v : V) :=
  flight (drift v) c (fun y => evalW F y v) x

variable {c : ℝ}
theorem free_meas (c : ℝ) (F : Path) (p : ℝ × V) :
    Continuous (fun t => Real.exp (-c*t)*evalW F (p.1-drift p.2*t) p.2) :=
  (by fun_prop : Continuous (fun t => Real.exp (-c*t))).mul
    ((continuous_evalW F).comp (show Continuous (fun t : ℝ => (p.1-drift p.2*t,p.2)) by fun_prop))

theorem evalW_cont (F : Path) (v : V) : Continuous (fun x => evalW F x v) :=
  (continuous_evalW F).comp (continuous_id.prodMk continuous_const)

theorem free_int (hc : 0 < c) (F : Path) (x : ℝ) (v : V) :
    IntegrableOn (fun t => Real.exp (-c*t)*evalW F (x-drift v*t) v) (Ioi 0) :=
  flight_integrable hc (evalW_cont _ _) (fun _ => evalW_bound F _ v) _ _ _

theorem free_field (hc : 0 < c) (F : Path) : Field (free c F) := by
  let f (p : ℝ × V) (t : ℝ) := Real.exp (-c*t)*evalW F (p.1-drift p.2*t) p.2
  have hb (p t) : ‖f p t‖ ≤ Real.exp (-c*t)*‖F‖ := by
    rw [show f p t = _ from rfl,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (evalW_bound _ _ _) (Real.exp_pos _).le
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).mul_const ‖F‖
  have hm (p) : AEStronglyMeasurable (f p) (volume.restrict (Ioi 0)) :=
    (free_meas c F p).aestronglyMeasurable
  constructor
  · exact continuous_of_dominated hm (fun p => Eventually.of_forall (hb p)) hi
      (Eventually.of_forall fun t => continuous_const.mul
        ((continuous_evalW F).comp (show Continuous (fun p : ℝ × V => (p.1-drift p.2*t,p.2)) by fun_prop)))
  intro x
  have hx : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun p => f p t) (𝓝 x ×ˢ cocompact V) (𝓝 ((fun _ => (0:ℝ)) t)) := by
    filter_upwards [] with t
    have hk : ∀ᶠ p : ℝ × V in 𝓝 x ×ˢ cocompact V,
        p.1-drift p.2*t ∈ Metric.closedBall x (1+|t|) := by
      filter_upwards [tendsto_fst.eventually (Metric.closedBall_mem_nhds x one_pos)] with p hp
      simp only [Metric.mem_closedBall,Real.dist_eq] at hp ⊢
      rw [sub_right_comm]
      refine (abs_sub _ _).trans (add_le_add hp ?_)
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (drift_le _)
    have he := tail_compact F tendsto_snd (isCompact_closedBall _ _) hk
    simpa only [mul_zero] using he.const_mul (Real.exp (-c*t))
  have : (cocompact V).IsCountablyGenerated := by rw [← comap_dist_left_atTop_eq_cocompact (0:V)]; infer_instance
  have he := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm) (Eventually.of_forall fun p => Eventually.of_forall (hb p)) hi hx
  rw [integral_zero] at he
  exact he

theorem exp_mass (hc : 0 < c) (b : ℝ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-c*t)*b) = c⁻¹*b := by
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  simp

def Free (c : ℝ) (J : Op) := ‖J‖ ≤ c⁻¹ ∧ ∀ F x v, evalW (J F) x v = free c F x v

theorem free_exists (hc : 0 < c) : ∃ J, Free c J := by
  refine build_op (K := free c) (inv_pos.mpr hc).le (free_field hc) ?_ ?_
  · intro F x v
    rw [free,flight,← exp_mass hc,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi
      (neg_neg_of_pos hc) 0).mul_const _)
    filter_upwards [] with t
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (evalW_bound F _ _) (Real.exp_pos _).le
  intro s t F G x v
  unfold free flight
  simp_rw [evalW_lin,mul_add,mul_left_comm (Real.exp _) s,mul_left_comm (Real.exp _) t]
  rw [integral_add ((free_int hc F x v).const_mul s) ((free_int hc G x v).const_mul t),
    integral_const_mul,integral_const_mul]
end Shock

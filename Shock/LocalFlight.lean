import Shock.Free

/-! Finite-distance estimate for local convergence of flights. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

variable {J : Op} {c L d : ℝ}

theorem Free.localized (h : Free c J) (hc : 0 < c) (hL : 0 < L) (hd : 0 < d)
    {F : Path} {x : ℝ} (hx : ∀ y ∈ Metric.closedBall x L, ‖F y‖ ≤ d) :
    ‖J F x‖ ≤ d*L + Real.exp (-c*L) * (‖J‖*‖F‖) := by
  refine norm_of_coord (by positivity) fun v => ?_
  let a := drift v
  let f (y) := evalW F y v
  let K (t) := Real.exp (-c*t)*f (x-a*t)
  have hi (y) : IntegrableOn K (Ioi y) := flight_integrable hc (evalW_cont F v)
    (fun z => evalW_bound F z v) _ _ _
  have he : evalW (J F) x v =
      (∫ t in (0:ℝ)..L, K t) + Real.exp (-c*L)*evalW (J F) (x-a*L) v := by
    rw [h.2,h.2,← intervalIntegral.integral_Ioi_sub_Ioi' (hi 0) (hi L)]
    change flight a c f x = (_ - _) + _ * flight a c f _
    rw [flight_shift,sub_add_cancel]
    rfl
  have hh : |∫ t in (0:ℝ)..L, K t| ≤ d*L := by
    rw [← Real.norm_eq_abs]
    have hb (t) (ht : t ∈ uIoc (0:ℝ) L) : ‖K t‖ ≤ d := by
      rw [uIoc_of_le hL.le] at ht
      have ha : x-a*t ∈ Metric.closedBall x L := by
        rw [Metric.mem_closedBall,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,
          abs_mul,abs_of_pos ht.1]
        exact (mul_le_of_le_one_left ht.1.le (drift_le _)).trans ht.2
      have hu : |f (x-a*t)| ≤ d := (coord_le _ _).trans (hx _ ha)
      unfold K
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le))).trans hu
    simpa only [sub_zero,Real.norm_eq_abs,abs_of_pos hL] using
      (intervalIntegral.norm_integral_le_of_norm_le_const hb)
  change |evalW (J F) x v| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((evalW_bound _ _ _).trans (J.le_opNorm F)) (Real.exp_pos _).le

theorem Free.localOp (h : Free c J) (hc : 0 < c) : LocalOperator J := by
  intro u f B hb hl
  rw [LocalLimit,Metric.tendstoLocallyUniformly_iff]
  intro ε he x
  have hB := (norm_nonneg _).trans (hb 0)
  have ht : Tendsto (fun L : ℝ => Real.exp (-c*L) * (‖J‖*(‖f‖+B))) atTop (𝓝 0) := by
    simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_id (x := atTop)))).mul_const (‖J‖*(‖f‖+B))
  obtain ⟨L,hL,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually
    (gt_mem_nhds (half_pos he)))).exists
  obtain ⟨d,hd,hδ⟩ := exists_pos_mul_lt (half_pos he) L
  have hk := tendstoLocallyUniformly_iff_forall_isCompact.mp hl _
    (isCompact_closedBall x (L+1))
  refine ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds x one_pos,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hk d hd] with n hn y hy
  rw [dist_eq_norm,← BoundedContinuousFunction.sub_apply,← map_sub]
  have hw : ∀ z ∈ Metric.closedBall y L, ‖(f-u n) z‖ ≤ d := by
    intro z hz
    rw [BoundedContinuousFunction.sub_apply,← dist_eq_norm]
    exact (hn z ((dist_triangle z y x).trans (add_le_add hz hy))).le
  have hx := h.localized hc hL hd hw
  have hm := (norm_sub_le f (u n)).trans (add_le_add le_rfl (hb n))
  exact hx.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (norm_nonneg J)) (Real.exp_pos _).le)).trans_lt (by linarith))

/-- Operators with a uniform pointwise spatial bound preserve local convergence. -/
theorem local_of_pointwise (A : Op) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (f : Path) x, ‖A f x‖ ≤ C*‖f x‖) : LocalOperator A := by
  intro u f _ _ hl
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨d,hd,hδ⟩ := exists_pos_mul_lt he C
  have hk := tendstoLocallyUniformly_iff_forall_isCompact.mp hl _ hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hk d hd] with n hn x hx
  rw [dist_eq_norm,← BoundedContinuousFunction.sub_apply,← map_sub]
  refine (h _ _).trans_lt (lt_of_le_of_lt ?_ hδ)
  rw [BoundedContinuousFunction.sub_apply,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hn _ hx).le hc
end Shock

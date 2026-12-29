import Shock.Equation

/-! Pointwise positivity uses only the incoming end states and the exact gain. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace
namespace Shock
variable {m : ℝ} {F : Path}

theorem Profile.positive_of_axial (h : Profile m F) (x : ℝ) {v : V} (ha : axial v ≠ 0) :
    0 < phys (F x) v := by
  let B (y : ℝ) := Real.exp ((∫ t in 0..y, frequency8 (phys (F t)) v) / axial v)
  let g (y : ℝ) := B y * phys (F y) v
  have hb (y) : 0 < B y := Real.exp_pos _
  have hd (y) : HasDerivAt g (B y * GainV (phys (F y)) v / axial v) y := by
    have hc := (continuous_frequency v).comp F.continuous
    have hB : HasDerivAt B (B y * (frequency8 (phys (F y)) v / axial v)) y :=
      ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _).exp
    convert (hB.mul (h.toEquation.deriv y v ha)) using 1
    unfold velocityQ
    ring
  have hg (y : ℝ) : 0 ≤ B y * GainV (phys (F y)) v :=
    mul_nonneg (hb y).le (integral_nonneg (gainTerm_nonneg (h.nonneg y) v))
  suffices 0 < g x from pos_of_mul_pos_right this (hb x).le
  rcases ha.lt_or_gt with hn|hp
  · have hr := ((phys_continuous_left v).tendsto _).comp h.downstream
    obtain ⟨y,hy,hy'⟩ := ((eventually_ge_atTop x).and
      (hr.eventually (lt_mem_nhds (right_pos m v)))).exists
    exact (mul_pos (hb y) hy').trans_le
      (antitone_of_hasDerivAt_nonpos hd (fun t => div_nonpos_of_nonneg_of_nonpos (hg t) hn.le) hy)
  · have hl := ((phys_continuous_left v).tendsto _).comp h.upstream
    obtain ⟨y,hy,hy'⟩ := ((eventually_le_atBot x).and
      (hl.eventually (lt_mem_nhds (left_pos m v)))).exists
    exact (mul_pos (hb y) hy').trans_le
      (monotone_of_hasDerivAt_nonneg hd (fun t => div_nonneg (hg t) hp.le) hy)

private theorem transversal_pair (v : V) (hv : axial v = 0) :
    ∃ p : V × S, 0 < rate v p ∧ axial (scatterLeft v p.1 p.2) ≠ 0 ∧
      axial (scatterRight v p.1 p.2) ≠ 0 := by
  let n : V := !₂[3/5,0,4/5]
  have hn : ‖n‖ = 1 := by
    have hh : ‖n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
      norm_num [n]
    nlinarith [norm_nonneg n]
  let s : S := ⟨n,mem_sphere_zero_iff_norm.mpr hn⟩
  have ha : axial s.val = 4/5 := by norm_num [s,n,axial]
  have hq : normalComponent v (v - axis 1) s.val = 4/5 := by
    rw [normalComponent,sub_sub_cancel,real_inner_comm]
    simpa [axis,EuclideanSpace.inner_single_right,axial] using ha
  refine ⟨(v - axis 1, s), ?_, ?_, ?_⟩
  · simp only [rate,collisionKernel,hq]
    positivity
  · simp only [scatterLeft,hq,axial,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    unfold axial at hv ha
    rw [hv,ha]
    norm_num
  · have ht := axial_axis 1
    simp only [scatterRight,hq,axial,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    unfold axial at hv ha ht
    rw [hv,ha,ht]
    norm_num

theorem Profile.positive (h : Profile m F) (x : ℝ) (v : V) : 0 < phys (F x) v := by
  by_cases hv : axial v = 0
  · let : pairVol.IsOpenPosMeasure := by unfold pairVol sphereArea; infer_instance
    obtain ⟨p,hp,hl,hr⟩ := transversal_pair v hv
    have hg : 0 < GainV (phys (F x)) v := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := p) _ (gain_integrable (F x) v)
        (gainTerm_nonneg (h.nonneg x) v)
      · exact (mul_pos (mul_pos hp (h.positive_of_axial x hl)) (h.positive_of_axial x hr)).ne'
      unfold gainTerm rate collisionKernel scatterLeft scatterRight normalComponent
      fun_prop
    have he := h.grazing x v hv
    unfold velocityQ at he
    exact (h.nonneg x v).lt_of_ne (fun hz => by rw [← hz,zero_mul,sub_zero] at he; exact hg.ne' he)
  exact h.positive_of_axial x hv

def Positive (f : Y) := ∀ v, 0 < phys f v

theorem Signed.compact (h : Signed m F) :
    IsCompact (insert (left m) (insert (right m) (range F))) :=
  compact_ends F.continuous h.upstream h.downstream

theorem Profile.positive_ends (h : Profile m F) :
    ∀ f ∈ insert (left m) (insert (right m) (range F)), Positive f := by
  rintro _ (rfl|rfl|⟨x,rfl⟩)
  · exact left_pos m
  · exact right_pos m
  · exact h.positive x

theorem Profile.ball_floor (h : Profile m F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ b : ℝ, 0 < b ∧ ∀ x v, ‖v‖ ≤ R → b ≤ phys (F x) v := by
  obtain ⟨⟨f,w⟩,⟨hf,_⟩,hb⟩ := (h.toSigned.compact.prod (isCompact_closedBall (0 : V) R)).exists_isMinOn
    ⟨(left m,0), mem_insert _ _,Metric.mem_closedBall_self hR⟩ continuous_phys.continuousOn
  exact ⟨_,h.positive_ends f hf w,fun x v hv => hb (show (F x,v) ∈ _ from
    ⟨by simp,by simpa using hv⟩)⟩

end Shock

import Shock.Fredholm.AcousticFlux

/-! Continuity of the Gaussian tangent family in the weighted velocity norm. -/
noncomputable section
open HardSpheres Set Metric Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma compact_coord_limit {X : Type*} [MetricSpace X] [ProperSpace X]
    {ι : Type*} {l : Filter ι} (a : ι → X) (x : X) (ha : Tendsto a l (𝓝 x))
    (H : X × V → ℝ) (hc : Continuous H) {K : Set V} (hk : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ v ∈ K, ‖H (a i,v) - H (x,v)‖ < ε := by
  have hu := ((isCompact_closedBall x 1).prod hk).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hd,hs⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [ha (closedBall_mem_nhds x zero_lt_one),Metric.tendsto_nhds.mp ha δ hd]
    with i hi hi' v hv
  rw [← dist_eq_norm]
  apply hs (a i,v) ⟨hi,hv⟩ (x,v) ⟨mem_closedBall_self zero_le_one,hv⟩
  simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hi'

lemma weighted_limit {ι : Type*} {l : Filter ι} {f : ι → Velocity} {m : Velocity}
    {U : V → ℝ} (hu : Tendsto U (cocompact V) (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ v, ‖(f i).val v‖ ≤ U v)
    (hc : ∀ K : Set V, IsCompact K → ∀ ε > 0, ∀ᶠ i in l, ∀ v ∈ K,
      ‖(f i).val v - m.val v‖ < ε) : Tendsto f l (𝓝 m) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs : 0 < ε/4 := by positivity
  obtain ⟨K,hk,ht⟩ := mem_cocompact.mp ((hu.eventually (gt_mem_nhds hs)).and
    (Metric.tendsto_nhds.mp (zero_at_infty m.val) _ hs))
  filter_upwards [hb,hc K hk _ (half_pos he)] with i hi h
  rw [dist_eq_norm (f i) m]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply coord_norm_le (half_pos he).le
  intro v
  change ‖(f i).val v - m.val v‖ ≤ _
  by_cases hx : v ∈ K
  · exact (h v hx).le
  have hh := (ht hx).2
  rw [dist_zero_right] at hh
  exact (norm_sub_le _ _).trans (by linarith [hi v,show U v < ε/4 from (ht hx).1])

namespace Gas
variable (m : Gas)

def broader : Gas :=
  ⟨2*m.A*Real.exp (m.b/2),m.b/4,m.u,by have := m.pos; positivity,by have := m.rate_pos; positivity⟩

lemma broader_bound (g : Gas) (ha : g.A ≤ 2*m.A) (hb : m.b/2 ≤ g.b)
    (hu : dist g.center m.center ≤ 1) (v : V) : g.μ v ≤ m.broader.μ v := by
  have hd : ‖v-m.center‖ ≤ ‖v-g.center‖ + 1 := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact (dist_triangle _ g.center _).trans (by gcongr)
  have he : ‖v-m.center‖^2 ≤ 2*‖v-g.center‖^2+2 := by
    nlinarith [sq_nonneg (‖v-g.center‖-1),norm_nonneg (v-m.center)]
  change g.A * Real.exp (-g.b * ‖v-g.center‖^2) ≤
    2*m.A * Real.exp (m.b/2) * Real.exp (-(m.b/4) * ‖v-m.center‖^2)
  rw [mul_assoc,← Real.exp_add]
  have hh := m.pos
  apply mul_le_mul ha _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left he m.rate_pos.le,
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v-g.center‖)]

def size (p : Moments) := |p.1|+|p.2.1|+|p.2.2.1|+|p.2.2.2.1|+|p.2.2.2.2|

theorem tangent_limit {ι : Type*} {l : Filter ι} {g : ι → Gas} {q : ι → Moments} {p : Moments}
    (ha : Tendsto (fun i => (g i).A) l (𝓝 m.A))
    (hb : Tendsto (fun i => (g i).b) l (𝓝 m.b))
    (hu : Tendsto (fun i => (g i).u) l (𝓝 m.u))
    (hp : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => (g i).tangent (q i)) l (𝓝 (m.tangent p)) := by
  have hcenter : Tendsto (fun i => (g i).center) l (𝓝 m.center) := hu.smul_const normal
  have hs := ((show Continuous size by unfold size; fun_prop).tendsto p).comp hp
  have hU := (m.broader.tangent_tail (1,0,1,0,0)).const_mul (size p + 1)
  rw [mul_zero] at hU
  apply weighted_limit hU
  · filter_upwards [ha.eventually (gt_mem_nhds (show m.A < 2*m.A by linarith [m.pos])),
      hb.eventually (lt_mem_nhds (half_lt_self m.rate_pos)),
      hcenter (closedBall_mem_nhds _ zero_lt_one),
      hs.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂ h₃ h₄ v
    have hj := m.broader_bound (g i) h₁.le h₂.le h₃ v
    have hk := (polynomial_bound (q i) v).trans
      (mul_le_mul_of_nonneg_right (show size (q i) ≤ size p + 1 from h₄.le) (E_pos _).le)
    change ‖W v * ((g i).μ v * polynomial (q i) v)‖ ≤
      (size p + 1) * (W v * (m.broader.μ v * polynomial (1,0,1,0,0) v))
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (W_pos _),abs_of_pos ((g i).positive _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hj hk (abs_nonneg _) (m.broader.positive v).le)
      (W_pos v).le).trans_eq ?_
    simp only [size,polynomial,E]
    ring
  intro K hk ε he
  exact compact_coord_limit (fun i => ((g i).A,(g i).b,(g i).center,q i))
    (m.A,m.b,m.center,p) (ha.prodMk_nhds (hb.prodMk_nhds (hcenter.prodMk_nhds hp)))
    (fun z => W z.2 * (maxwell8 z.1.1 z.1.2.1 z.1.2.2.1 z.2 * polynomial z.1.2.2.2 z.2))
    (by unfold W E maxwell8 polynomial axial; fun_prop) hk he

lemma M_limit {ι : Type*} {l : Filter ι} {g : ι → Gas}
    (ha : Tendsto (fun i => (g i).A) l (𝓝 m.A))
    (hb : Tendsto (fun i => (g i).b) l (𝓝 m.b))
    (hu : Tendsto (fun i => (g i).u) l (𝓝 m.u)) :
    Tendsto (fun i => (g i).M) l (𝓝 m.M) :=
  m.tangent_limit ha hb hu tendsto_const_nhds

end Gas
end Shock.Fredholm

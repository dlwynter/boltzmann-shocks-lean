import Shock.Fredholm.Minimum
import Shock.Fredholm.StartingSolution

/-! Uniform isolation from signed zeros by the velocity tail estimate. -/
noncomputable section
open HardSpheres (V W W_pos E norm_le_E)
open Filter Set Topology Metric
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def StrictlyPositive (f : Velocity) := ∀ v, 0 < physical f v

lemma StrictlyPositive.active {f : Velocity} (h : StrictlyPositive f) : Active f :=
  ⟨fun v => (h v).le,0,h 0⟩

lemma Gas.strictlyPositive (m : Gas) : StrictlyPositive m.M :=
  fun v => (m.M_apply v).symm ▸ m.positive v

lemma compact_positive {K : Set Velocity} (hk : IsCompact K) (hne : K.Nonempty)
    (ha : ∀ f ∈ K, StrictlyPositive f) {R : ℝ} (hr : 0 < R) :
    ∃ d > 0, ∀ f ∈ K, ∀ v, E v ≤ R → d ≤ coord v f := by
  obtain ⟨g,hg⟩ := hne
  have hm : (g,(0:V)) ∈ K ×ˢ closedBall 0 R := ⟨hg,mem_closedBall_self hr.le⟩
  obtain ⟨⟨f,w⟩,hf,he⟩ := (hk.prod (isCompact_closedBall 0 R)).exists_isMinOn
    ⟨_,hm⟩ coord_continuous.continuousOn
  refine ⟨coord w f,?_,fun u hu v hv => he (show (u,v) ∈ K ×ˢ closedBall 0 R from ⟨hu,?_⟩)⟩
  · rw [coord_physical]
    exact mul_pos (W_pos _) (ha f hf.1 w)
  exact mem_closedBall_zero_iff.mpr ((norm_le_E _).trans hv)

theorem positivity_radius {K : Set Velocity} (hk : IsCompact K) (hne : K.Nonempty)
    (ha : ∀ f ∈ K, StrictlyPositive f) :
    ∃ δ > 0, ∀ {m : ℝ} {G : BVelocity}, signedShock m G →
      (∀ x, ∃ f ∈ K, ‖G x - f‖ ≤ δ) → ∀ x, Nonnegative (G x) := by
  have hac : ∀ f ∈ K, Active f := fun f hf => (ha _ hf).active
  obtain ⟨R,hr,ht⟩ := uniform_high_contraction hk hac
  obtain ⟨d,hd,hmin⟩ := compact_positive hk hne ha hr
  obtain ⟨c,hc,hfloor⟩ := frequency_floor hk hac
  obtain ⟨ε,he,he'⟩ := exists_pos_mul_lt (show 0 < c/32 by positivity)
    (6 * collisionConstant + collisionConstant)
  refine ⟨min d ε,lt_min hd he,?_⟩
  intro m G hG hclose
  by_contra hn
  obtain ⟨x,v,hv,hz,hw⟩ := negative_minimum hG hn
  obtain ⟨f,hf,hg⟩ := hclose x
  have hR : R ≤ E v := by
    by_contra! hl
    have hb : |coord v (G x-f)| ≤ d := (coord_le _ _).trans (hg.trans (min_le_left _ _))
    rw [map_sub (coord v)] at hb
    linarith [hmin f hf v hl.le,(abs_le.mp hb).1]
  refine contact_contradiction he hv hz hw (hac _ hf).1 (hg.trans (min_le_right _ _))
    (c := c) ?_ ?_
  · exact he'
  exact contact_dissipation hc (neg_nonneg.mpr hv.le)
    (by rw [coord_deficit,max_eq_right (neg_nonneg.mpr hv.le)])
    (deficit_norm hv hw) (hfloor f hf v) (ht v hR f hf _)

theorem sonic_positivity :
    ∃ δ > 0, ∀ {m : ℝ} {G : BVelocity}, signedShock m G →
      ‖G - fixed sonic.M‖ ≤ δ → ∀ x, Nonnegative (G x) := by
  obtain ⟨δ,hd,he⟩ := positivity_radius (isCompact_singleton (x := sonic.M))
    (singleton_nonempty _) (by simpa using sonic.strictlyPositive)
  exact ⟨δ,hd,fun {_} {G} hG hc => he hG fun x => ⟨sonic.M,mem_singleton _,
    ((G - fixed sonic.M).norm_coe_le_norm x).trans hc⟩⟩

theorem starting_shock (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m in weakMach, ∃ h : KineticDomain, ‖position h‖ ≤ A*(m-1)^2 ∧
      shock m (weakReference b m + (position h).toBCF) ∧
      graphRegular b (weakReference b m + (position h).toBCF) ∧
      boundedRegular b (weakReference b m + (position h).toBCF) := by
  obtain ⟨A,hA,hsol⟩ := signed_start b hb
  obtain ⟨δ,hd,hp⟩ := sonic_positivity
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (weakReference_close b)).add
    ((weak_parameter.pow 2).const_mul A)
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero,add_zero] at ht
  refine ⟨A,hA,?_⟩
  filter_upwards [hsol,ht.eventually (gt_mem_nhds hd)] with m hsol hsmall
  obtain ⟨h,hh,hs,hi⟩ := hsol
  refine ⟨h,hh,⟨hs,hp hs ?_⟩,hi⟩
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add_right hh _).trans hsmall.le)

end Shock.Fredholm

import Shock.Fredholm.FullLine

/-! Compactness of almost-solutions on bounded intervals.
Cut a second time, much farther out, before applying the global inverse.
Only the local source defect needs to be compact. -/
noncomputable section
open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma plateau (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ p : Window, HasCompactSupport p.f ∧ (∀ t, ‖p.d t‖ ≤ η) ∧
      ∀ x, ‖x‖ ≤ R → (∀ᶠ y in 𝓝 x, p.f y = 1) ∧ p.d x = 0 := by
  obtain ⟨r,l,p,hs,hr,hl,hp,_,_,_,_,hd⟩ := windows (R+1) hη
  refine ⟨p,hp,hd,fun x hx => ?_⟩
  have he : ∀ᶠ y in 𝓝 x, p.f y = 1 := by
    have h : ‖x‖ < R+1 := by linarith
    filter_upwards [continuous_norm.continuousAt (gt_mem_nhds h)] with y hy
    change ‖y‖ < R+1 at hy
    rw [Real.norm_eq_abs,abs_lt] at hy
    simpa [hr _ hy.2.le,hl _ hy.1.le] using hs y
  exact ⟨he,(p.deriv x).unique ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq he)⟩

lemma ultracompact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : X →L[ℝ] Y) (hk : IsCompactOperator K)
    (u : Ultrafilter X) {M : ℝ} (hm : ∀ᶠ x in (u : Filter X), ‖x‖ ≤ M) :
    ∃ y, Tendsto K u (𝓝 y) := by
  obtain ⟨C,hC,h⟩ := hk.image_closedBall_subset_compact M
  obtain ⟨y,_,hy⟩ := hC.ultrafilter_le_nhds (Ultrafilter.map K u)
    (le_principal_iff.mpr (show K ⁻¹' C ∈ (u : Filter X) from
      hm.mono fun x hx => h ⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩))
  exact ⟨y,hy⟩

lemma converge_by_approximation {X : Type*} [CompleteSpace Y] {l : Filter X} [l.NeBot]
    (F : X → Y) (h : ∀ ε > 0, ∃ G : X → Y, ∃ y, Tendsto G l (𝓝 y) ∧
      ∀ᶠ x in l, ‖F x - G x‖ ≤ ε) : ∃ y, Tendsto F l (𝓝 y) := by
  apply cauchy_iff_exists_le_nhds.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, fun ε he => ?_⟩
  obtain ⟨G,y,ht,ha⟩ := h (ε/4) (by positivity)
  have hh : ∀ᶠ z in map F l, dist z y < ε/2 := by
    rw [eventually_map]
    filter_upwards [ha,Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with x hx hy
    rw [← dist_eq_norm] at hx
    linarith [dist_triangle (F x) (G x) y]
  refine ⟨{z | dist z y < ε/2},hh, fun x hx z hz => ?_⟩
  change dist x y < ε/2 at hx
  change dist z y < ε/2 at hz
  linarith [dist_triangle_right x z y]

variable (a : Y →L[ℝ] Z) (A D : ℝ →ᵇ (Y →L[ℝ] Z))

def LocalCompact : Prop :=
  ∀ p : Window, HasCompactSupport p.f → IsCompactOperator (defect a A D p)

lemma localized_error (q : Window) (h : Domain a) {η M : ℝ} (hη : 0 < η)
    (hd : ∀ t, ‖q.d t‖ ≤ η) (hm : ‖h‖ ≤ M) :
    ‖line a D (cut a q h) - (scale q.f (line a A h) - defect a A D q h)‖ ≤
      η * (‖a‖ * M) := by
  have hM := (norm_nonneg _).trans hm
  refine sup_le (by positivity) fun t => ?_
  simp only [ZeroAtInftyContinuousMap.sub_apply,line_apply,cut_val,cut_grad,
    scale_apply,defect_apply,sub_apply,map_smul,smul_sub,smul_add]
  convert (show ‖q.d t • a (val a h t)‖ ≤ η * (‖a‖*M) from ?_) using 2
  · abel
  rw [norm_smul]
  exact mul_le_mul (hd _) ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((point_le _ _).trans ((val_le a h).trans hm)) (norm_nonneg _))) (norm_nonneg _) hη.le

variable [CompleteSpace Y] [CompleteSpace Z]

theorem compact_cut_limit (hi : (line a D).IsInvertible) (hc : LocalCompact a A D)
    (u : Ultrafilter (Domain a)) {M : ℝ} (hm : ∀ᶠ h in (u : Filter (Domain a)), ‖h‖ ≤ M)
    (hz : Tendsto (line a A) u (𝓝 0)) (p : Window) (hp : HasCompactSupport p.f) :
    ∃ g, Tendsto (cut a p) u (𝓝 g) := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport p.f) from hp).exists_bound_of_continuousOn (f := id) continuousOn_id
  let P := (cut a p).comp (line a D).inverse
  apply converge_by_approximation
  intro ε he
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt he (‖P‖ * (‖a‖*M))
  obtain ⟨q,hq,hd,h⟩ := plateau R hη
  have heq (g : Domain a) : cut a p g = P (line a D (cut a q g)) := by
    change _ = cut a p ((line a D).inverse _)
    rw [hi.inverse_apply_self]
    apply val_injective
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [cut_val,cut_val,cut_val]
    by_cases hv : p.f x = 0
    · rw [hv,zero_smul,zero_smul]
    have hx := (h x (hR x (subset_tsupport p.f hv))).1.self_of_nhds
    rw [hx,one_smul]
  obtain ⟨k,hk⟩ := ultracompact _ (hc q hq) u hm
  refine ⟨fun g => P (scale q.f (line a A g) - defect a A D q g),_,
    P.continuous.continuousAt.tendsto.comp
      (((scale q.f).continuous.continuousAt.tendsto.comp hz).sub hk),?_⟩
  filter_upwards [hm] with g hg
  rw [heq,← map_sub]
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (localized_error a A D q g hη hd hg) (norm_nonneg _)).trans (by linarith only [hsmall]))

end Shock.Fredholm

import Shock.Fredholm.Gluing
import Shock.Fredholm.Windows
import Shock.Fredholm.Obstruction

/-! Full-line gluing with a compact interior defect. The constant end
operators need no compactness hypotheses in this construction. -/
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (a : Y →L[ℝ] Z) (A D : ℝ →ᵇ (Y →L[ℝ] Z))

def defect (p : Window) : Domain a →L[ℝ] C₀(ℝ,Z) :=
  (scale p.f).comp (line a A - line a D)

theorem defect_apply (p : Window) (h : Domain a) (t : ℝ) :
    defect a A D p h t = p.f t • (A t - D t) (val a h t) := by
  change p.f t • (line a A h t - line a D h t) = _
  rw [line_apply, line_apply, add_sub_add_left_eq_sub, sub_apply]

theorem line_piece (p : Window) {η ε : ℝ} (hη : 0 < η)
    (hε : (1+‖a‖)*η ≤ ε) (hd : ∀ t, ‖p.d t‖ ≤ η)
    (hK : Near η (defect a A D p)) :
    Piece (line a A) (line a D) (cut a p) (scale p.f) ε := by
  let J := (scale p.d).comp ((mult (BoundedContinuousFunction.const ℝ a)).comp (val a))
  have hj : ‖J‖ ≤ ‖a‖*η := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    refine sup_le (by positivity) fun t => ?_
    change ‖p.d t • a (val a h t)‖ ≤ _
    rw [norm_smul, mul_comm ‖a‖ η, mul_assoc]
    exact mul_le_mul (hd _) ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((point_le _ _).trans (val_le a h)) (norm_nonneg _))) (norm_nonneg _) hη.le
  have hb : η + ‖a‖*η ≤ ε := by simpa [add_mul] using hε
  constructor
  · have he : (scale p.f).comp (line a A) - (line a D).comp (cut a p) =
        defect a A D p + -J := by
      apply ContinuousLinearMap.ext
      intro h
      apply ZeroAtInftyContinuousMap.ext
      intro t
      change p.f t • line a A h t - line a D (cut a p h) t =
        p.f t • (line a A h t - line a D h t) + -(p.d t • a (val a h t))
      rw [line_apply, line_apply, line_apply, cut_grad, cut_val, map_smul]
      simp only [smul_sub, smul_add]
      abel
    rw [he]
    exact (hK.add (Near.of_bound (by rw [norm_neg]; exact hj))).imp
      (fun _ h => ⟨h.1,h.2.trans hb⟩)
  · have he : (line a A).comp (cut a p) - (scale p.f).comp (line a D) =
        defect a A D p + J := by
      apply ContinuousLinearMap.ext
      intro h
      apply ZeroAtInftyContinuousMap.ext
      intro t
      change line a A (cut a p h) t - p.f t • line a D h t =
        p.f t • (line a A h t - line a D h t) + p.d t • a (val a h t)
      rw [line_apply, line_apply, line_apply, cut_grad, cut_val, map_smul]
      simp only [smul_sub, smul_add]
      abel
    rw [he]
    exact (hK.add (Near.of_bound hj)).imp (fun _ h => ⟨h.1,h.2.trans hb⟩)

theorem end_defect (p : Window) {η : ℝ} (hη : 0 < η) (hp : ∀ t, ‖p.f t‖ ≤ 1)
    (he : ∀ t, p.f t = 0 ∨ ‖A t - D t‖ ≤ η) : Near η (defect a A D p) := by
  apply Near.of_bound
  apply ContinuousLinearMap.opNorm_le_bound _ hη.le
  intro h
  refine sup_le (by positivity) fun t => ?_
  rw [defect_apply]
  rcases he t with hz | ht
  · rw [hz, zero_smul, norm_zero]
    positivity
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp t)).trans
    (((A t-D t).le_of_opNorm_le ht _).trans (mul_le_mul_of_nonneg_left
      ((point_le _ _).trans (val_le a h)) hη.le))

abbrev frozen (M : Y →L[ℝ] Z) := BoundedContinuousFunction.const ℝ M

variable [CompleteSpace Y] [CompleteSpace Z]

/-- Sufficiency by gluing the two end inverses and a comparison operator
with locally compact difference. -/
theorem fredholm_of_end_inverses {L R : Y →L[ℝ] Z}
    (hm : Tendsto A atBot (𝓝 L)) (hp : Tendsto A atTop (𝓝 R))
    (hL : (line a (frozen L)).IsInvertible) (hR : (line a (frozen R)).IsInvertible)
    (hD : (line a D).IsInvertible)
    (hc : ∀ p : Window, HasCompactSupport p.f → IsCompactOperator (defect a A D p)) :
    (line a A).IsFredholm := by
  apply glue_three _ _ _ _ hR hL hD
  intro ε hε
  obtain ⟨η,hη,he⟩ := exists_pos_mul_lt hε (1+‖a‖)
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((hp.sub_const R).norm.eventually
    (gt_mem_nhds (show ‖R-R‖ < η by simpa using hη)))
  obtain ⟨l,hl⟩ := eventually_atBot.1 ((hm.sub_const L).norm.eventually
    (gt_mem_nhds (show ‖L-L‖ < η by simpa using hη)))
  obtain ⟨p,m,z,hs,hp0,hm0,hz,hpf,hmf,hpd,hmd,hzd⟩ := windows (max r (-l)) hη
  refine ⟨cut a p, cut a m, cut a z, scale p.f, scale m.f, scale z.f, ?_, ?_,
    line_piece _ _ _ _ hη he.le hpd (end_defect _ _ _ _ hη hpf ?_),
    line_piece _ _ _ _ hη he.le hmd (end_defect _ _ _ _ hη hmf ?_),
    line_piece _ _ _ _ hη he.le hzd ⟨_,hc z hz,by rw [sub_self,norm_zero]; exact hη.le⟩⟩
  · apply ContinuousLinearMap.ext
    intro h
    apply val_injective a
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change val a (cut a p h + cut a m h + cut a z h) t = val a h t
    simp only [map_add,ZeroAtInftyContinuousMap.add_apply, cut_val, ← add_smul,hs,one_smul]
  · apply ContinuousLinearMap.ext
    intro h
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change p.f t • h t + m.f t • h t + z.f t • h t = h t
    rw [← add_smul, ← add_smul, hs, one_smul]
  · intro t
    rcases le_or_gt t (max r (-l)) with ht|ht
    · exact Or.inl (hp0 t ht)
    exact Or.inr (hr t ((le_max_left _ _).trans ht.le)).le
  · intro t
    rcases le_or_gt (-(max r (-l))) t with ht|ht
    · exact Or.inl (hm0 t ht)
    exact Or.inr (hl t (by linarith [le_max_right r (-l)])).le

end Shock.Fredholm

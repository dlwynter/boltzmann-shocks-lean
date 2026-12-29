import Shock.GainGap

/-! Openness is proved without assuming compactness of the profile family.
A negative global minimum of the weighted signed solution must be stationary. -/
noncomputable section
open Filter Topology Set HardSpheres
namespace Shock
variable {m : ℝ} {F : Path}

theorem Signed.negative_min (h : Signed m F) (hn : ¬ Nonnegative F) :
    ∃ x v, (F x).val v < 0 ∧ ∀ y w, (F x).val v ≤ (F y).val w := by
  unfold Nonnegative at hn
  push Not at hn
  obtain ⟨y,w,hw⟩ := hn
  have hw' : (F y).val w < 0 := by rw [← weighted_phys]; exact mul_neg_of_pos_of_neg (W_pos _) hw
  let K := insert (left m) (insert (right m) (range F))
  have hk (x : ℝ) : F x ∈ K := by simp [K]
  obtain ⟨R,_,ht⟩ := uniform_tails h.compact (neg_pos.mpr hw')
  let r := max R ‖w‖
  have hw'' : w ∈ Metric.closedBall (0 : V) r := by
    rw [Metric.mem_closedBall,dist_zero_right]; exact le_max_right _ _
  obtain ⟨⟨f,v⟩,⟨hf,_⟩,hmin⟩ := (h.compact.prod (isCompact_closedBall (0 : V) r)).exists_isMinOn
    ⟨(F y,w),hk y,hw''⟩ continuous_weighted.continuousOn
  have hle : f.val v ≤ (F y).val w := hmin (show (F y,w) ∈ _ from ⟨hk y,hw''⟩)
  have hf' : f.val v < 0 := hle.trans_lt hw'
  have hpos (g : Y) (hg : Positive g) : 0 < g.val v := by
    rw [← weighted_phys]; exact mul_pos (W_pos _) (hg _)
  rcases hf with rfl | rfl | ⟨x,rfl⟩
  · exact absurd (hpos _ (left_pos m)) (not_lt.mpr hf'.le)
  · exact absurd (hpos _ (right_pos m)) (not_lt.mpr hf'.le)
  refine ⟨x,v,hf',?_⟩
  intro a b
  rcases le_total ‖b‖ r with hb|hb
  · exact hmin (show (F a,b) ∈ _ from ⟨hk a,by simpa using hb⟩)
  have ht' := ht _ (hk a) b ((le_max_left _ _).trans (hb.trans (norm_le_E _)))
  exact hle.trans (by simpa using (abs_le.mp ht').1)

theorem Signed.nonnegative_of_noNegativeMin (h : Signed m F) (hs : ∀ x, NoNegativeMin (F x)) :
    Nonnegative F := by
  by_contra hn
  obtain ⟨x,v,hv,hm⟩ := h.negative_min hn
  apply hs x v hv (hm x)
  exact h.toEquation.at_min (fun y => div_le_div_of_nonneg_right (hm y v) (W_pos _).le)

def positiveRegion : Set Path := interior {G | ∀ x, NoNegativeMin (G x)}

theorem Profile.mem_positiveRegion (h : Profile m F) : F ∈ positiveRegion := by
  obtain ⟨δ,hδ,hU⟩ := h.toSigned.compact.exists_thickening_subset_open
    (isOpen_interior (s := {g | NoNegativeMin g})) (fun g hg => (h.positive_ends g hg).interior)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨δ,hδ,?_⟩
  intro G hG x
  exact interior_subset (hU (Metric.mem_thickening_iff.mpr ⟨F x,by simp,
    (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (Metric.mem_ball.mp hG)⟩))

theorem Signed.profile_iff (h : Signed m F) : Profile m F ↔ F ∈ positiveRegion :=
  ⟨Profile.mem_positiveRegion, fun hf => ⟨h,h.nonnegative_of_noNegativeMin (interior_subset hf)⟩⟩

theorem signed_isolation (M : ℝ) : SignedIsolation M := by
  refine ⟨(fun p : ℝ × Deviation => reconstruct p.1 p.2) ⁻¹' positiveRegion,
    isOpen_interior.preimage continuous_reconstruct,?_⟩
  ext p
  exact ⟨fun ⟨⟨hm,hf,hp⟩,hu⟩ => ⟨hm,hf.profile_iff.mpr hu,hp⟩,
    fun ⟨hm,hf,hp⟩ => ⟨⟨hm,hf.toSigned,hp⟩,hf.mem_positiveRegion⟩⟩

end Shock

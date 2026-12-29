import Shock.Fredholm.Streaming

/-! A negative value on a compact family implies attainment of the
minimum over the family and the full velocity space. -/
noncomputable section
open HardSpheres (V W W_pos)
open Set Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma coord_continuous : Continuous (fun p : Velocity × V => coord p.2 p.1) :=
  eval_cont (Weighted.continuous_val.comp continuous_fst) continuous_snd

theorem compact_minimum {K : Set Velocity} (hk : IsCompact K) {g : Velocity} (hg : g ∈ K)
    {v : V} (hn : coord v g < 0) :
    ∃ f ∈ K, ∃ w : V, coord w f < 0 ∧ ∀ u ∈ K, ∀ z, coord w f ≤ coord z u := by
  have ht := uniform_tail (hk.image Weighted.continuous_val) (neg_pos.mpr hn)
  obtain ⟨S,hs,hout⟩ := mem_cocompact.mp ht
  have ho (u : Velocity) (hu : u ∈ K) (z : V) (hz : z ∉ S) : coord v g < coord z u := by
    have he : |coord z u| < -coord v g := hout hz _ ⟨u,hu,rfl⟩
    linarith [neg_le_abs (coord z u)]
  have hv : v ∈ S := by_contra fun h => (lt_irrefl _ (ho g hg v h))
  have hm : (g,v) ∈ K ×ˢ S := ⟨hg,hv⟩
  obtain ⟨⟨f,w⟩,hf,he⟩ := (hk.prod hs).exists_isMinOn ⟨_,hm⟩ coord_continuous.continuousOn
  have hw : coord w f ≤ coord v g := he hm
  refine ⟨f,hf.1,w,hw.trans_lt hn,fun u hu z => ?_⟩
  by_cases hz : z ∈ S
  · exact he (show (u,z) ∈ K ×ˢ S from ⟨hu,hz⟩)
  exact hw.trans (ho u hu z hz).le

end Shock.Fredholm

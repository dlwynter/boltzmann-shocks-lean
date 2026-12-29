import Shock.Fredholm.Positivity
import Shock.Fredholm.SonicUniqueness

/-! Only the sonic convergence statement is used in the exhaustive
weak-shock theorem. It is an explicit hypothesis at the application. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

theorem exhaustive_weak (hc : SonicLimit) (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∀ᶠ m in weakMach, ∃ F : BVelocity, shock m F ∧ graphRegular b F ∧ boundedRegular b F ∧
      ∀ G : BVelocity, shock m G → G = F := by
  obtain ⟨r,hr,hu⟩ := fixed_neighborhood_unique
  obtain ⟨_,_,hs⟩ := starting_shock b hb
  filter_upwards [hc r hr,hs] with m hh h
  obtain ⟨u,_,hf,hg,hi⟩ := h
  exact ⟨_,hf,hg,hi,fun G hG => hu _ _ _ hG.1 hf.1 (hh G hG) (hh _ hf)⟩

theorem starting_below (hc : SonicLimit) (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {n : ℝ} (hn : 1 < n) :
    ∃ m ∈ Set.Ioo (1:ℝ) n, ∃ F : BVelocity, shock m F ∧ graphRegular b F ∧ boundedRegular b F ∧
      ∀ G : BVelocity, shock m G → G = F := by
  have hs : ∀ᶠ m in weakMach, m ∈ Set.Ioo (1:ℝ) n :=
    (show ∀ᶠ m in weakMach, 1 < m from self_mem_nhdsWithin).and
      (Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hn))
  exact (hs.and (exhaustive_weak hc b hb)).exists

end Shock.Fredholm

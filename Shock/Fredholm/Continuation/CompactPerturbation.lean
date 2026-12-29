-- Adapted from the supplied BGK/CompactPerturbation.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.CompactReducedNeighborhood

/-! # Compact trapping of small perturbations of the level equation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Set Filter Metric
open scoped Topology

theorem exists_small_perturbations_trapped {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {f : X → Y} {C U : Set X}
    (hC : IsCompact C) (hf : ContinuousOn f C) (hU : IsOpen U)
    (hzero : ∀ x ∈ C, f x = 0 → x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ‖f x‖ < ε → x ∈ U := by
  have himage : IsCompact (f '' (C \ U)) :=
    (hC.diff hU).image_of_continuousOn (hf.mono diff_subset)
  have hnot : (0 : Y) ∉ f '' (C \ U) := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (hzero x hx.1 he)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (himage.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨ε, hε, fun x hx hfx => ?_⟩
  by_contra hxU
  exact hεsub (by simpa using hfx) ⟨x, ⟨hx, hxU⟩, rfl⟩

end Shock.Fredholm.Continuation

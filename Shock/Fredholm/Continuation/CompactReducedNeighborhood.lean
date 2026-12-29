-- Adapted from the supplied BGK/CompactReducedNeighborhood.lean for Lean 4.34.1.
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Shock.Fredholm.Continuation.FredholmLevelChart

/-! # Relatively compact neighborhoods in the reduced level -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Set Filter Metric
open scoped Topology


variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- Finite-dimensional level coordinates give a compact local patch inside
any prescribed open neighborhood. Compactness of the ambient Banach ball
is neither asserted nor used. -/
theorem exists_compact_level_neighborhood (f : E → F) {a : E}
    (e : OpenPartialHomeomorph E (F × K)) (ha : a ∈ e.source)
    (hea : e a = (f a, 0)) (hfst : ∀ x, (e x).1 = f x)
    {N : Set E} (ho : IsOpen N) (haN : a ∈ N) :
    ∃ U C : Set E, IsOpen U ∧ a ∈ U ∧ IsCompact C ∧
      C ⊆ N ∩ {x | f x = f a} ∧ U ∩ {x | f x = f a} ⊆ C := by
  have hat : (f a, (0 : K)) ∈ e.target := hea ▸ e.map_source ha
  have hinv : e.symm (f a, (0 : K)) = a := hea ▸ e.left_inv ha
  have hnb : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (f a, (0 : K)) :=
    inter_mem (e.open_target.mem_nhds hat)
      ((e.continuousAt_symm hat).preimage_mem_nhds (by simpa [hinv] using ho.mem_nhds haN))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnb
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hre : r < ε := half_lt_self hε
  have hmap (k : K) (hk : k ∈ closedBall 0 r) :
      (f a, k) ∈ e.target ∩ e.symm ⁻¹' N := by
    apply hεsub
    apply closedBall_subset_ball hre
    simpa using hk
  let C : Set E := (fun k : K => e.symm (f a, k)) '' closedBall 0 r
  have hC : IsCompact C := (isCompact_closedBall (0 : K) r).image_of_continuousOn
    (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun k hk => (hmap k hk).1))
  have hCN : C ⊆ N ∩ {x | f x = f a} := by
    rintro x ⟨k, hk, rfl⟩
    refine ⟨(hmap k hk).2, ?_⟩
    change f (e.symm (f a, k)) = f a
    rw [← hfst, e.right_inv (hmap k hk).1]
  have hu : {x : E | x ∈ e.source ∧ (e x).2 ∈ ball (0 : K) r} ∈ 𝓝 a := by
    have hb : ball (0 : K) r ∈ 𝓝 (e a).2 := by simpa [hea] using ball_mem_nhds (0 : K) hr
    exact inter_mem (e.open_source.mem_nhds ha) ((e.continuousAt ha).snd.preimage_mem_nhds hb)
  obtain ⟨U, hU, hUo, haU⟩ := _root_.mem_nhds_iff.mp hu
  refine ⟨U, C, hUo, haU, hC, hCN, ?_⟩
  rintro x ⟨hxU, hx⟩
  refine ⟨(e x).2, ball_subset_closedBall (hU hxU).2, ?_⟩
  have hfx : f x = f a := hx
  simpa only [← hfx, ← hfst x, Prod.mk.eta] using e.left_inv (hU hxU).1

end Shock.Fredholm.Continuation

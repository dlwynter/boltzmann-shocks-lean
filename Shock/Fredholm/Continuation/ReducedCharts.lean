-- Adapted from the supplied BGK/ReducedCharts.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.RegularValueTransfer

/-! # Finite-dimensional C2 charts covering the reduced level -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Set Filter
open scoped Topology

section LocalParameterization
variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem exists_smooth_level_parameterization (f : E → F) {a : E}
    (e : OpenPartialHomeomorph E (F × K)) (ha : a ∈ e.source)
    (hea : e a = (f a, 0)) (hfst : ∀ x, (e x).1 = f x)
    (hc : ContDiffAt ℝ 2 e.symm (f a, 0))
    {N : Set E} (hN : IsOpen N) (haN : a ∈ N) :
    ∃ D : Set K, ∃ U : Set E, IsOpen D ∧ (0 : K) ∈ D ∧ IsOpen U ∧ a ∈ U ∧
      ContDiffOn ℝ 2 (fun k => e.symm (f a, k)) D ∧
      (∀ k ∈ D, e.symm (f a, k) ∈ N ∧ f (e.symm (f a, k)) = f a) ∧
      U ∩ {x | f x = f a} ⊆ (fun k => e.symm (f a, k)) '' D := by
  obtain ⟨S, hS, hcS⟩ := hc.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOS, hO, haO⟩ := mem_nhds_iff.mp hS
  let W : Set (F × K) := O ∩ (e.target ∩ e.symm ⁻¹' N)
  have hWo : IsOpen W := hO.inter (e.isOpen_inter_preimage_symm hN)
  have hWa : (f a, (0 : K)) ∈ W := by
    refine ⟨haO, hea ▸ e.map_source ha, ?_⟩
    change e.symm (f a, 0) ∈ N
    rw [← hea, e.left_inv ha]
    exact haN
  let D : Set K := (fun k => (f a, k)) ⁻¹' W
  let U : Set E := e.source ∩ e ⁻¹' W
  refine ⟨D, U, hWo.preimage (continuous_const.prodMk continuous_id), hWa,
    e.isOpen_inter_preimage hWo, ⟨ha, by change e a ∈ W; rw [hea]; exact hWa⟩, ?_, ?_, ?_⟩
  · exact hcS.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun k hk => hOS hk.1)
  · intro k hk
    refine ⟨hk.2.2, ?_⟩
    rw [← hfst, e.right_inv hk.2.1]
  · rintro x ⟨hx, hfx⟩
    have hx' : e x = (f a, (e x).2) := Prod.ext ((hfst x).trans hfx) rfl
    refine ⟨(e x).2, ?_, ?_⟩
    · change (f a, (e x).2) ∈ W
      rw [← hx']
      exact hx.2
    · change e.symm (f a, (e x).2) = x
      rw [← hx', e.left_inv hx.1]

end LocalParameterization
end Shock.Fredholm.Continuation

-- Adapted from the supplied BGK/FredholmQuotientReduction.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.CompactFredholmReduction

/-! # Surjective finite-codimensional reductions and their dimensions -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem quotient_comp_surjective_of_range_sup (T : E →L[ℝ] F) (V : Submodule ℝ F)
    (h : T.range ⊔ V = ⊤) : Function.Surjective (V.mkQL.comp T) := by
  intro q
  obtain ⟨y, rfl⟩ := V.mkQ_surjective q
  have hy : y ∈ T.range ⊔ V := h.symm ▸ Submodule.mem_top
  obtain ⟨u, ⟨x, hx⟩, v, hv, he⟩ := Submodule.mem_sup.mp hy
  refine ⟨x, ?_⟩
  change V.mkQ (T x) = V.mkQ y
  have hv0 : V.mkQ v = 0 := by
    change v ∈ V.mkQ.ker
    rw [V.ker_mkQ]
    exact hv
  rw [← he, ← hx, map_add, hv0, add_zero]
  rfl

theorem quotient_reduction_fredholm_dimension (T : E →L[ℝ] F) (hT : T.IsFredholm)
    (hindex : T.index = 0) (V : Submodule ℝ F) [FiniteDimensional ℝ V]
    (h : T.range ⊔ V = ⊤) :
    (V.mkQL.comp T).IsFredholm ∧ Function.Surjective (V.mkQL.comp T) ∧
      Module.finrank ℝ (V.mkQL.comp T).ker = Module.finrank ℝ V := by
  letI : IsClosed (V : Set F) := V.closed_of_finiteDimensional
  have hV := V.isFredholm_mkQL (Submodule.ClosedComplemented.of_finiteDimensional V)
  have hs := quotient_comp_surjective_of_range_sup T V h
  refine ⟨hV.comp hT, hs, ?_⟩
  have he := hV.index_comp hT
  rw [hindex, add_zero, Submodule.toLinearMap_mkQL, LinearMap.index_mkQ,
    LinearMap.index_of_surjective hs] at he
  exact_mod_cast he

end Shock.Fredholm.Continuation

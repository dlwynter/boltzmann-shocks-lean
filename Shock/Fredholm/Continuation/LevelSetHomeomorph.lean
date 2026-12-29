-- Adapted from the supplied BGK/LevelSetHomeomorph.lean for Lean 4.34.1.
import Shock.Fredholm.Continuation.FredholmLevelChart

/-! # Topological charts for regular level sets -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Shock.Fredholm.Continuation
open Set

variable {E F K : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace K]

/-- Restrict an implicit-function chart to one exact level. The chart is a
homeomorphism in the relative topologies, not merely a parametrization. -/
def levelSetLocalHomeomorph (f : E → F) (c : F)
    (e : OpenPartialHomeomorph E (F × K)) (hfst : ∀ x, (e x).1 = f x) :
    {x : E // x ∈ e.source ∧ f x = c} ≃ₜ {k : K // (c, k) ∈ e.target} where
  toFun x := ⟨(e x).2, by
    have he : e x = (c, (e x).2) := Prod.ext ((hfst x).trans x.property.2) rfl
    rw [← he]
    exact e.map_source x.property.1⟩
  invFun k := ⟨e.symm (c, k), e.map_target k.property, by
    rw [← hfst, e.right_inv k.property]⟩
  left_inv x := by
    apply Subtype.ext
    change e.symm (c, (e x).2) = x
    have he : e x = (c, (e x).2) := Prod.ext ((hfst x).trans x.property.2) rfl
    rw [← he, e.left_inv x.property.1]
  right_inv k := by
    apply Subtype.ext
    change (e (e.symm (c, k))).2 = k
    rw [e.right_inv k.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (e.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.1)).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun k => k.property)

theorem isOpen_level_chart_target (c : F) (e : OpenPartialHomeomorph E (F × K)) :
    IsOpen {k : K | (c, k) ∈ e.target} :=
  e.open_target.preimage (continuous_const.prodMk continuous_id)

end Shock.Fredholm.Continuation

import Shock.Fredholm.Slice
import Shock.Fredholm.PhysicalCriterion

/-! Homotopy invariance, the index-zero velocity comparison and its alternative. -/
noncomputable section
open ContinuousLinearMap Filter Set Topology
namespace Shock.Fredholm
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem constant_index {I : Type*} [TopologicalSpace I] {S : Set I}
    (hs : IsPreconnected S) (A : I → X →L[ℝ] Y) (ha : ContinuousOn A S)
    (hf : ∀ t ∈ S, (A t).IsFredholm) {s t : I} (hh : s ∈ S) (ht : t ∈ S) :
    (A s).index = (A t).index := by
  have hc : ContinuousOn (fun r => (A r).index) S :=
    fun x hx => (hf x hx).index_continuousAt.comp_continuousWithinAt (ha x hx)
  exact hs.constant hc hh ht

lemma index_zero_compact (P K : X →L[ℝ] Y) (hi : P.IsInvertible) (hk : IsCompactOperator K) :
    (P + K).IsFredholm ∧ (P + K).index = 0 := by
  let A (t : ℝ) := P + t • K
  have hc : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have hf (t : ℝ) : (A t).IsFredholm := by
    have ht : IsCompactOperator (t • K) := hk.smul t
    apply isFredholm_of_compact_parametrix _ P.inverse
    · have he : P.inverse.comp P = ContinuousLinearMap.id ℝ X := by
        ext x
        exact hi.inverse_apply_self x
      unfold A
      rw [comp_add,he,sub_add_cancel_left]
      exact (ht.clm_comp P.inverse).neg
    · unfold A
      rw [add_comp,hi.self_comp_inverse,sub_add_cancel_left]
      exact (ht.comp_clm P.inverse).neg
  have hx := constant_index isPreconnected_univ A hc.continuousOn
    (fun t _ => hf t) (mem_univ 1) (mem_univ 0)
  have h₁ := hf 1
  simp only [A,one_smul,zero_smul,add_zero] at hx h₁
  exact ⟨h₁,hx.trans (LinearMap.index_of_bijective (f := P.toLinearMap) hi.bijective)⟩

theorem compact_comparison (P A : X →L[ℝ] Y) (hi : P.IsInvertible)
    (hk : IsCompactOperator (A - P)) :
    A.IsFredholm ∧ A.index = 0 ∧ ((∀ h, A h = 0 → h = 0) → A.IsInvertible) := by
  have ht := index_zero_compact P (A-P) hi hk
  have hu := compact_alternative P (A-P) hi hk
  rw [add_sub_cancel] at ht hu
  exact ⟨ht.1,ht.2,fun h => clm_invertible A ((injective_iff_map_eq_zero A).mpr h) (hu h)⟩

omit [CompleteSpace X] [CompleteSpace Y] in
lemma compact_sum (A B : X →L[ℝ] Y) (ha : IsCompactOperator A) (hb : IsCompactOperator B) :
    IsCompactOperator (A + B) := ha.add hb

set_option backward.isDefEq.respectTransparency false
private def velocitySpecial := @compact_comparison Velocity Velocity _ _ _ _ _ _

theorem velocity_alternative {f : Velocity} (hf : Active f) (A : VelocityOp)
    (hk : IsCompactOperator (A + L f)) :
    A.IsFredholm ∧ A.index = 0 ∧ ((∀ h, A h = 0 → h = 0) → A.IsInvertible) := by
  obtain ⟨R,_,hi⟩ := truncatedLoss_inverse hf
  have hc : IsCompactOperator ((A + L f) + ((-L f : VelocityOp) - truncatedLoss R f)) :=
    compact_sum (X := Velocity) (Y := Velocity) _ _ hk (velocity_compact R f)
  rw [show A + L f + (-L f - truncatedLoss R f) = A - truncatedLoss R f by abel] at hc
  exact velocitySpecial (truncatedLoss R f) A hi hc

theorem velocity_fredholm {f : Velocity} (hf : Active f) (b : Lifting) :
    (coefficient b f).IsFredholm ∧ (coefficient b f).index = 0 := by
  have ht : IsCompactOperator (coefficient b f + L f) := by
    unfold coefficient
    rw [sub_add_cancel]
    exact compact_via_moments (Y := Velocity) b flux
  have h := velocity_alternative hf _ ht
  exact ⟨h.1,h.2.1⟩

end Shock.Fredholm

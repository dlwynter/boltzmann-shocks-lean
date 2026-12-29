import Shock.Fredholm.VariableCorrection

/-! The full-line criterion with compact velocity corrections, including varying rank-one fields. -/
noncomputable section
open Set Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def correctedEnd (f : Velocity) (U : VelocityOp) : VelocityOp := afterA U - L f

lemma corrected_limit {F : BVelocity} {C : KineticField} {l : Filter ℝ}
    {f : Velocity} {U : VelocityOp} (hf : Tendsto F l (𝓝 f)) (hc : Tendsto C l (𝓝 U)) :
    Tendsto (correctedField F C) l (𝓝 (correctedEnd f U)) :=
  ((afterA.continuous.tendsto U).comp hc).sub ((L.continuous.tendsto f).comp hf)

private def velocityEnvelope := correction_envelope (X := Velocity) transport
private def constantOnVelocity := constant_test (X := Velocity) transport
private def twoEndVelocity := field_test (X := Velocity) transport

lemma corrected_comparison {F : BVelocity} {f g : Velocity}
    (hf : Active f) (hg : Active g) (hm : Tendsto F atBot (𝓝 f)) (hp : Tendsto F atTop (𝓝 g))
    (ha : ∀ t, Active (F t)) {C : KineticField} {U V : VelocityOp}
    (hl : Tendsto C atBot (𝓝 U)) (hr : Tendsto C atTop (𝓝 V))
    (hu : IsCompactOperator U) (hv : IsCompactOperator V) (hc : ∀ t, IsCompactOperator (C t)) :
    ∃ R > 0, (kinetic (correctedHigh R F C)).IsInvertible := by
  obtain ⟨K,hk,hK,_,_,hs⟩ := compact_ends hm hp hf hg ha
  obtain ⟨H,hh,ho⟩ := velocityEnvelope C hl hr hu hv hc
  obtain ⟨R,hR,hi⟩ := comparison_inverse hk hK hh
  exact ⟨R,hR,hi F hs (correctionField C) ho⟩

lemma corrected_end_comparison {f : Velocity} (hf : Active f) {U : VelocityOp}
    (hu : IsCompactOperator U) :
    EndComparison (Y := Velocity) (Z := Velocity) transport (correctedEnd f U) := by
  obtain ⟨R,_,hi⟩ := corrected_comparison (F := fixed f) (C := frozenOp U) hf hf
    tendsto_const_nhds tendsto_const_nhds (fun _ => hf)
    tendsto_const_nhds tendsto_const_nhds hu hu (fun _ => hu)
  have he : correctedHigh R (fixed f) (frozenOp U) =
      frozenOp (correctedHigh R (fixed f) (frozenOp U) 0) :=
    BoundedContinuousFunction.ext fun _ => rfl
  have hs : correctedField (fixed f) (frozenOp U) = frozenOp (correctedEnd f U) :=
    BoundedContinuousFunction.ext fun _ => rfl
  have hc := correction_local_compact R (fixed f) (frozenOp U) (fun _ => hu)
  rw [he] at hi hc
  rw [hs] at hc
  exact ⟨_,hi,hc⟩

theorem corrected_constant_iff {f : Velocity} (hf : Active f) {U : VelocityOp}
    (hu : IsCompactOperator U) :
    endInvertible (correctedEnd f U) ↔ regular (correctedEnd f U) :=
  constantOnVelocity _ (corrected_end_comparison hf hu)

theorem corrected_criterion {F : BVelocity} {f g : Velocity}
    (hf : Active f) (hg : Active g) (hF : Admissible F f g)
    {C : KineticField} {U V : VelocityOp}
    (hl : Tendsto C atBot (𝓝 U)) (hr : Tendsto C atTop (𝓝 V))
    (hu : IsCompactOperator U) (hv : IsCompactOperator V) (hc : ∀ t, IsCompactOperator (C t)) :
    lineFredholm (correctedField F C) ↔ regular (correctedEnd f U) ∧ regular (correctedEnd g V) := by
  obtain ⟨hm,hp,ha⟩ := hF
  obtain ⟨R,_,hi⟩ := corrected_comparison hf hg hm hp
    (fun x => active_of_density (ha x).1 (ha x).2) hl hr hu hv hc
  exact twoEndVelocity (correctedField F C) (corrected_limit hm hl) (corrected_limit hp hr)
    ⟨correctedHigh R F C,hi,correction_local_compact R F C hc⟩
    (corrected_end_comparison hf hu) (corrected_end_comparison hg hv)

section Rank
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]

def ranks (d : ι → X) (ℓ : ι → Functional X) : Endomorphism X :=
  ∑ i, (ℓ i).smulRight (d i)

lemma rank_action (d : ι → X) (ℓ : ι → Functional X) (x : X) :
    ranks d ℓ x = ∑ i, ℓ i x • d i := by
  simp [ranks]

lemma ranks_compact (d : ι → X) (ℓ : ι → Functional X) : IsCompactOperator (ranks d ℓ) := by
  classical
  unfold ranks
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert a s h ih =>
    rw [Finset.sum_insert h]
    exact compact_sum _ _ (compact_rank_one (ℓ a) (d a)) ih

lemma ranks_limit {α : Type*} {l : Filter α} {d : α → ι → X} {ℓ : α → ι → Functional X}
    {D : ι → X} {L : ι → Functional X}
    (hd : ∀ i, Tendsto (fun t => d t i) l (𝓝 (D i)))
    (hl : ∀ i, Tendsto (fun t => ℓ t i) l (𝓝 (L i))) :
    Tendsto (fun t => ranks (d t) (ℓ t)) l (𝓝 (ranks D L)) := by
  apply tendsto_finsetSum
  intro i _
  have hh : Continuous (fun x : Functional X × X => ContinuousLinearMap.smulRightL ℝ X X x.1 x.2) := by fun_prop
  exact (hh.tendsto (L i,D i)).comp ((hl i).prodMk_nhds (hd i))
end Rank

end Shock.Fredholm

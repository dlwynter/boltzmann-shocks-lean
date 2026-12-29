import Shock.Fredholm.LocalKinetic
import Shock.Fredholm.Ends

/-! Full-line kinetic criterion and the physical, nonsonic shock ends. -/
noncomputable section
open Filter Set Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false


abbrev Admissible (F : BVelocity) (f g : Velocity) : Prop :=
  Tendsto F atBot (𝓝 f) ∧ Tendsto F atTop (𝓝 g) ∧ ∀ x, Nonnegative (F x) ∧ 0 < density (F x)

lemma compare_exists (b : Lifting) {K : Set Velocity} (hk : IsCompact K)
    (ha : ∀ f ∈ K, Active f) (F : BVelocity) (hf : ∀ x, F x ∈ K) :
    ∃ R > 0, (kinetic (highField R b F)).IsInvertible := by
  obtain ⟨H,hh,ho⟩ := correction_compact b
  obtain ⟨R,hr,hi⟩ := comparison_inverse hk ha hh
  exact ⟨R,hr,hi F hf (frozenOp (restoreFlux b)) (fun _ => ho)⟩

lemma end_comparison (b : Lifting) {f : Velocity} (hf : Active f) :
    EndComparison (Y := Velocity) (Z := Velocity) transport (coefficient b f) := by
  obtain ⟨R,_,hi⟩ := compare_exists b (isCompact_singleton (x := f))
    (by simpa using hf) (fixed f) (fun _ => mem_singleton _)
  have he : highField R b (fixed f) = frozenOp (highField R b (fixed f) 0) :=
    BoundedContinuousFunction.ext (fun _ => rfl)
  have hd : shockField b (fixed f) = frozenOp (coefficient b f) :=
    BoundedContinuousFunction.ext (fun _ => rfl)
  have hc := kinetic_local_compact R b (fixed f)
  rw [he] at hi hc
  rw [hd] at hc
  exact ⟨_,hi,hc⟩

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] (a : X →L[ℝ] X)
def RegularEnd (B : X →L[ℝ] X) : Prop := ∀ h : BPath X, Entire a B h → h = 0
def FredholmLine (A : Field X) : Prop := (line a A).IsFredholm
def InvertibleEnd (B : X →L[ℝ] X) : Prop := (line a (frozen B)).IsInvertible

lemma constant_test (B : X →L[ℝ] X) (hc : EndComparison a B) :
    InvertibleEnd a B ↔ RegularEnd a B := by
  obtain ⟨D,hi,hk⟩ := hc
  exact constant_inverse_iff a B D hi hk

lemma field_test (A : Field X) {B C : X →L[ℝ] X}
    (hm : Tendsto A atBot (𝓝 B)) (hp : Tendsto A atTop (𝓝 C))
    (hA : Comparison a A) (hB : EndComparison a B) (hC : EndComparison a C) :
    FredholmLine a A ↔ RegularEnd a B ∧ RegularEnd a C :=
  two_end_criterion a A hm hp hA hB hC
end

abbrev regular := RegularEnd (X := Velocity) transport
abbrev lineFredholm := FredholmLine (X := Velocity) transport
abbrev endInvertible := InvertibleEnd (X := Velocity) transport

-- Keep the inferred types of these two specializations. Reconstructing all
-- normed-space instances under the binders is very expensive for the kernel.
private def constantSpecial := constant_test (X := Velocity) transport
private def fieldSpecial := field_test (X := Velocity) transport

theorem kinetic_constant_iff (b : Lifting) {f : Velocity} (hf : Active f) :
    endInvertible (coefficient b f) ↔ regular (coefficient b f) :=
  constantSpecial (coefficient b f) (end_comparison b hf)

theorem kinetic_criterion (b : Lifting) {F : BVelocity} {f g : Velocity}
    (hf : Active f) (hg : Active g) (hF : Admissible F f g) :
    lineFredholm (shockField b F) ↔ regular (coefficient b f) ∧ regular (coefficient b g) := by
  obtain ⟨hl,hr,ha⟩ := hF
  obtain ⟨K,hk,hK,_,_,hp⟩ := compact_ends hl hr hf hg
    (fun x => active_of_density (ha x).1 (ha x).2)
  obtain ⟨R,_,hi⟩ := compare_exists b hk hK F hp
  exact fieldSpecial (shockField b F)
    (shockField_limit b hl) (shockField_limit b hr)
    ⟨highField R b F,hi,kinetic_local_compact R b F⟩ (end_comparison b hf) (end_comparison b hg)

theorem full_line_fredholm (m : ℝ) (hm : 1 < m) (b : Lifting) (hb : ∀ p, moments (b p) = p)
    (F : BVelocity) (hF : Admissible F (upstream m).M (downstream m hm.le).M) :
    (kinetic (shockField b F)).IsFredholm :=
  (kinetic_criterion b (upstream m).active (downstream m hm.le).active hF).mpr
    (end_kernels m hm b hb)

theorem physical_fredholm (m : ℝ) (hm : 1 < m) (b : Lifting) (hb : ∀ p, moments (b p) = p)
    (F : BVelocity) (hF : Admissible F (upstream m).M (downstream m hm.le).M) :
    (kinetic (shockField b F)).IsFredholm ∧
    (boundedOperator (shockField b F)).IsFredholm ∧
    (boundedOperator (shockField b F)).index = (kinetic (shockField b F)).index ∧
    ((kinetic (shockField b F)).prod phaseOnGraph).IsFredholm ∧
    ((boundedOperator (shockField b F)).prod phase).IsFredholm ∧
    ((boundedOperator (shockField b F)).prod phase).index = (kinetic (shockField b F)).index - 1 ∧
    ((kinetic (shockField b F)).prod phaseOnGraph).index = (kinetic (shockField b F)).index - 1 := by
  have ht := full_line_fredholm m hm b hb F hF
  exact ⟨ht,graph_to_bounded _ ht⟩

end Shock.Fredholm

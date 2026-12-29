import Shock.Fredholm.Transfer
import Shock.Fredholm.Moments

/-! Transfer from the kinetic graph to the bounded residual. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X Z G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (F : G →L[ℝ] Z) (V : G →L[ℝ] X) (C : X →L[ℝ] Z)

lemma residual_graph (hi : F.IsInvertible) :
    residual C (V.comp F.inverse) = (F + C.comp V).comp F.inverse := by
  rw [ContinuousLinearMap.add_comp,hi.self_comp_inverse,ContinuousLinearMap.comp_assoc]
  rfl

theorem residual_ker (hi : F.IsInvertible) (x : X) :
    residual (V.comp F.inverse) C x = 0 ↔ ∃ h, V h = x ∧ (F+C.comp V) h = 0 := by
  change x + V (F.inverse (C x)) = 0 ↔ _
  constructor
  · intro hx
    refine ⟨-F.inverse (C x),by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hx).symm,?_⟩
    change F (-F.inverse (C x)) + C (V (-F.inverse (C x))) = 0
    rw [map_neg F, hi.self_apply_inverse, map_neg V,← eq_neg_of_add_eq_zero_left hx,neg_add_cancel]
  · rintro ⟨h,rfl,he⟩
    have hh : C (V h) = -F h := eq_neg_of_add_eq_zero_right he
    rw [hh,map_neg,hi.inverse_apply_self,map_neg,add_neg_cancel]

variable [CompleteSpace X] [CompleteSpace Z] [CompleteSpace G]

theorem residual_transfer (hi : F.IsInvertible) (hb : (F + C.comp V).IsFredholm) :
    (residual (V.comp F.inverse) C).IsFredholm ∧
    (residual (V.comp F.inverse) C).index = (F + C.comp V).index := by
  have hi' : F.inverse.IsInvertible :=
    .of_inverse hi.inverse_comp_self hi.self_comp_inverse
  constructor
  · apply swap_fredholm
    rw [residual_graph F V C hi]
    exact hb.comp hi'.isFredholm
  · rw [swap_index,residual_graph F V C hi,hb.index_comp hi'.isFredholm]
    have hz : F.inverse.index = 0 := LinearMap.index_of_bijective
      ⟨Function.LeftInverse.injective (show Function.LeftInverse F F.inverse from hi.self_apply_inverse),
       Function.RightInverse.surjective (show Function.RightInverse F F.inverse from hi.inverse_apply_self)⟩
    rw [hz,add_zero]

theorem residual_border_inverse (hi : F.IsInvertible) (p : X →L[ℝ] ℝ)
    (hb : ((F+C.comp V).prod (p.comp V)).IsInvertible) :
    ((residual (V.comp F.inverse) C).prod p).IsInvertible := by
  let B := (F+C.comp V).prod (p.comp V)
  let D := residual (V.comp F.inverse) C
  apply clm_invertible
  · intro x y he
    have hz : D (x-y) = 0 ∧ p (x-y) = 0 := by
      rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero]
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    obtain ⟨h,hh,heh⟩ := (residual_ker F V C hi _).mp hz.1
    have hB : B h = 0 := Prod.ext heh (show p (V h) = 0 by rw [hh,hz.2])
    have h0 : h = 0 := (hb.inverse_apply_self h).symm.trans
      ((congrArg B.inverse hB).trans (map_zero B.inverse))
    exact sub_eq_zero.mp (hh.symm.trans (by rw [h0,map_zero]))
  · rintro ⟨x,r⟩
    let h := B.inverse (-C x, r-p x)
    have hy : B h = (-C x,r-p x) := hb.self_apply_inverse _
    have hf : F h + C (V h) = -C x := congrArg Prod.fst hy
    have hp : p (V h) = r - p x := congrArg Prod.snd hy
    refine ⟨x + V h, Prod.ext ?_ ?_⟩
    · change x + V h + V (F.inverse (C (x + V h))) = x
      have hc : C (x + V h) = -F h := by rw [map_add]; rw [← neg_eq_iff_eq_neg.mpr hf]; abel
      rw [hc,map_neg,hi.inverse_apply_self,map_neg,add_neg_cancel_right]
    · change p (x+V h) = r
      rw [map_add,hp,add_sub_cancel]
end

def freeGraph := derivative + position
def correction (A : KineticField) : KineticPath →L[ℝ] KineticPath :=
  mult (Y := Velocity) (Z := Velocity) A - ContinuousLinearMap.id ℝ KineticPath
def boundedOperator (A : KineticField) :=
  residual (position.comp freeGraph.inverse) (correction A)
def phaseOnGraph := phase.comp position

lemma kinetic_split (A : KineticField) :
    kinetic A = freeGraph + (correction A).comp position := by
  unfold freeGraph correction
  rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp]
  change derivative + ((mult (Y := Velocity) (Z := Velocity) A).comp position) = _
  abel

theorem bounded_kernel (A : KineticField) (h : KineticPath) :
    boundedOperator A h = 0 ↔ ∃ k, position k = h ∧ kinetic A k = 0 := by
  rw [kinetic_split]
  exact residual_ker freeGraph position (correction A) free_inverse h

theorem graph_to_bounded (A : KineticField) (h : (kinetic A).IsFredholm) :
    (boundedOperator A).IsFredholm ∧ (boundedOperator A).index = (kinetic A).index ∧
    ((kinetic A).prod phaseOnGraph).IsFredholm ∧
    ((boundedOperator A).prod phase).IsFredholm ∧
    ((boundedOperator A).prod phase).index = (kinetic A).index - 1 ∧
    ((kinetic A).prod phaseOnGraph).index = (kinetic A).index - 1 := by
  have ht := residual_transfer freeGraph position (correction A) free_inverse
    (by rw [← kinetic_split]; exact h)
  rw [← kinetic_split] at ht
  exact ⟨ht.1,ht.2,(border_iff _ _).mpr h,(border_iff _ _).mpr ht.1,
    (border_index _ phase ht.1).trans (by rw [ht.2]),border_index _ _ h⟩

theorem graph_to_bounded_inverse (A : KineticField)
    (h : ((kinetic A).prod phaseOnGraph).IsInvertible) :
    ((boundedOperator A).prod phase).IsInvertible := by
  rw [kinetic_split] at h
  exact residual_border_inverse freeGraph position (correction A) free_inverse phase h

theorem bad_end_with_phase {A : KineticField} {D : VelocityOp} {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) (hA : Tendsto A l (𝓝 D))
    {u : BoundedContinuousFunction ℝ Velocity} (hu : Entire (Y := Velocity) (Z := Velocity)
      transport D u) (hne : u ≠ 0) :
    ¬ ((kinetic A).prod phaseOnGraph).IsFredholm := by
  intro hh
  exact hne (entire_eq_zero_of_fredholm (Y := Velocity) (Z := Velocity)
    hl hA ((border_iff _ _).mp hh) hu)

end Shock.Fredholm

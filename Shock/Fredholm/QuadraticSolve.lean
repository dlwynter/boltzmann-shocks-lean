import Shock.Fredholm.SmallPerturbation

/-! A quadratic equation on the path space with a stronger graph domain.
The same contraction estimate proves regularity of the resulting zero. -/
noncomputable section
open Metric
namespace Shock.Fredholm

variable {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] in
lemma half_contraction (T : X → X) {r : ℝ} (hr : 0 ≤ r)
    (h₀ : ‖T 0‖ ≤ r/2)
    (ht : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x - T y‖ ≤ 1/2*‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ T x = x := by
  have hT (x : X) (hx : ‖x‖ ≤ r) : ‖T x‖ ≤ r := by
    have h := ht x 0 hx (by simpa using hr)
    rw [sub_zero] at h
    linarith only [h,hx,h₀,norm_le_norm_sub_add (T x) (T 0)]
  let S := closedBall (0 : X) r
  have : Nonempty S := ⟨⟨0,mem_closedBall_self hr⟩⟩
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let F : S → S := fun x => ⟨T x,(mem_closedBall_zero_iff).mpr
    (hT x (mem_closedBall_zero_iff.mp x.property))⟩
  have hc : ContractingWith ⟨1/2,by norm_num⟩ F := by
    refine ⟨show (1/2:ℝ) < 1 by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x) (T y) ≤ (1/2:ℝ)*dist (x:X) (y:X)
    rw [dist_eq_norm,dist_eq_norm]
    exact ht _ _ (mem_closedBall_zero_iff.mp x.property) (mem_closedBall_zero_iff.mp y.property)
  let x := ContractingWith.fixedPoint F hc
  exact ⟨x,mem_closedBall_zero_iff.mp x.property,congrArg Subtype.val
    (show F x = x from hc.fixedPoint_isFixedPt)⟩

def halfSquare (B : X →L[ℝ] Endomorphism X) (x : X) := (1/2:ℝ) • B x x

omit [CompleteSpace X] in
lemma halfSquare_sub (B : X →L[ℝ] Endomorphism X) (hs : ∀ x y, B x y = B y x) (x y : X) :
    halfSquare B x - halfSquare B y = B ((1/2:ℝ) • (x+y)) (x-y) := by
  unfold halfSquare
  rw [map_smul B,smul_apply,map_add B,add_apply, map_sub (B x),map_sub (B y),hs y x]
  module

omit [CompleteSpace X] in
lemma halfSquare_lip (B : X →L[ℝ] Endomorphism X) (hs : ∀ x y, B x y = B y x)
    {r : ℝ} {x y : X} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖halfSquare B x - halfSquare B y‖ ≤ ‖B‖*r*‖x-y‖ := by
  rw [halfSquare_sub B hs]
  refine (B.le_opNorm₂ _ _).trans ?_
  have h : ‖(1/2:ℝ) • (x+y)‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le x y]
  gcongr

theorem quadratic_solve (V D : G →L[ℝ] X) (p : G →L[ℝ] ℝ)
    (B : X →L[ℝ] Endomorphism X) (hs : ∀ x y, B x y = B y x) (E : X)
    (hi : Function.Injective V) (hd : (D.prod p).IsInvertible)
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hsmall : M*(‖B‖*r) ≤ 1/2)
    (h₀ : ∀ h, D h = -E → p h = 0 → ‖V h‖ ≤ r/2)
    (hb : ∀ h, p h = 0 → ‖V h‖ ≤ M*‖D h‖) :
    ∃ h : G, ‖V h‖ ≤ r ∧ D h = halfSquare B (V h) - E ∧ p h = 0 ∧
      ((D - (B (V h)).comp V).prod p).IsInvertible := by
  let solve (x : X) := (D.prod p).inverse (halfSquare B x - E,0)
  have eqn (x : X) : D (solve x) = halfSquare B x - E ∧ p (solve x) = 0 := by
    have he : D.prod p (solve x) = (halfSquare B x - E,0) := hd.self_apply_inverse _
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  have ht (x y : X) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖V (solve x) - V (solve y)‖ ≤ 1/2 * ‖x-y‖ := by
    rw [← map_sub V]
    have hp : p (solve x - solve y) = 0 := by rw [map_sub,(eqn x).2,(eqn y).2,sub_zero]
    refine (hb _ hp).trans ?_
    rw [map_sub D,(eqn x).1,(eqn y).1,sub_sub_sub_cancel_right]
    refine (mul_le_mul_of_nonneg_left (halfSquare_lip B hs hx hy) hM).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have he : D (solve 0) = -E := by simp [(eqn 0).1,halfSquare]
  obtain ⟨x,hx,hv⟩ := half_contraction (fun x => V (solve x)) hr
    (h₀ _ he (eqn 0).2) ht
  change V (solve x) = x at hv
  refine ⟨solve x,by rwa [hv],by rw [hv]; exact (eqn x).1,(eqn x).2,?_⟩
  rw [hv]
  refine small_border V hi p _ D (B x) (fun _ => rfl) ?_ ?_
  · intro f c
    obtain ⟨h,hh⟩ := hd.bijective.2 (f,c)
    exact ⟨h,congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · intro h v hh hp
    refine (hb _ hp).trans ?_
    rw [hh]
    refine (mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) hM).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by gcongr : M*(‖B‖*‖x‖) ≤ M*(‖B‖*r)).trans hsmall)
      (norm_nonneg _)

end Shock.Fredholm

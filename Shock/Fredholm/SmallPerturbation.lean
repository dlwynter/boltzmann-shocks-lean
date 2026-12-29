import Shock.Fredholm.Inverse

/-! Perturb an onto problem by contraction in a weaker path norm. -/
noncomputable section
namespace Shock.Fredholm

theorem small_perturbation {G X Z : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (D : G →L[ℝ] Z) (V : G →L[ℝ] X) (C : X →L[ℝ] Z)
    (hs : Function.Surjective D) (hi : Function.Injective V)
    (hsmall : ∀ h v, D h = C v → ‖V h‖ ≤ 1/2*‖v‖) : (D - C.comp V).IsInvertible := by
  apply clm_invertible
  · intro h g he
    have hz : D (h-g) = C (V (h-g)) := by
      have hh : (D-C.comp V) (h-g) = 0 := by rw [map_sub,he,sub_self]
      exact sub_eq_zero.mp hh
    have hb := hsmall _ _ hz
    apply hi
    rw [map_sub V] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hb]))
  intro f
  choose solve hsolve using hs
  let T (v : X) := V (solve (f+C v))
  have ht : ContractingWith ⟨1/2, by norm_num⟩ T := by
    refine ⟨show (1/2:ℝ) < 1 by norm_num,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    change ‖V _ - V _‖ ≤ (1/2:ℝ)*‖v-w‖
    rw [← map_sub V]
    exact hsmall _ _ (by rw [map_sub D,hsolve,hsolve,map_sub C,add_sub_add_left_eq_sub])
  let v := ContractingWith.fixedPoint T ht
  have hv : V (solve (f+C v)) = v := ht.fixedPoint_isFixedPt
  exact ⟨solve (f+C v),by change D _ - C (V _) = f; rw [hsolve,hv,add_sub_cancel_right]⟩

theorem small_border {G X : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (V : G →L[ℝ] X) (hi : Function.Injective V)
    (p : G →L[ℝ] ℝ) (B D : G →L[ℝ] X) (C : X →L[ℝ] X)
    (he : ∀ h, D h - C (V h) = B h)
    (hs : ∀ f c, ∃ h, D h = f ∧ p h = c)
    (hsmall : ∀ h v, D h = C v → p h = 0 → ‖V h‖ ≤ 1/2*‖v‖) :
    (B.prod p).IsInvertible := by
  let U := C.prod (0 : X →L[ℝ] ℝ)
  have heq : B.prod p = D.prod p - U.comp V := by
    apply ContinuousLinearMap.ext
    intro h
    exact Prod.ext (he h).symm (sub_zero (p h)).symm
  rw [heq]
  refine small_perturbation _ _ _ ?_ hi ?_
  · rintro ⟨f,c⟩
    obtain ⟨h,h₁,h₂⟩ := hs f c
    exact ⟨h,Prod.ext h₁ h₂⟩
  · intro h v hv
    exact hsmall _ _ (congrArg Prod.fst hv) (congrArg Prod.snd hv)

end Shock.Fredholm

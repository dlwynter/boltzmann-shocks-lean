import Shock.Fredholm.FoldEquation

/-! Uniform invertibility of the auxiliary equation for slow cutoffs. -/
noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma compact_alternative [CompleteSpace Z] (P K : Y →L[ℝ] Z) (hi : P.IsInvertible)
    (hc : IsCompactOperator K) (hn : ∀ x, (P+K) x = 0 → x = 0) :
    Function.Surjective (P+K) := by
  let S := -(K.comp P.inverse)
  have hs : IsCompactOperator S := (hc.comp_clm P.inverse).neg
  have he (z : Z) : (P+K) (P.inverse z) = (1 - S) z := by
    change P (P.inverse z) + K (P.inverse z) = z - -(K (P.inverse z))
    rw [hi.self_apply_inverse,sub_neg_eq_add]
  rcases hs.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with hh|hh
  · obtain ⟨z,hz⟩ := hh.exists_hasEigenvector
    have hk : S z = z := (hz.apply_eq_smul).trans (one_smul ℝ z)
    have h0 := hn (P.inverse z) (by rw [he]; exact sub_eq_zero.mpr hk.symm)
    have h1 := hi.self_apply_inverse z
    rw [h0,map_zero] at h1
    exact (hz.2 h1.symm).elim
  rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at hh
  intro w
  obtain ⟨z,hz⟩ := hh.2 w
  exact ⟨P.inverse z,(he z).trans hz⟩

namespace Fold
variable {η R : ℝ} (q : Fold η R) (a B D : Y →L[ℝ] Z)

lemma comparison_bound (hi : (line a (frozen D)).IsInvertible) (h : Domain a) :
    ‖h‖ ≤ ‖(line a (frozen D)).inverse‖ *
       (‖q.aux a B D h‖ + ‖B-D‖ * ‖q.output a h‖) := by
  have he : ‖line a (frozen D) h‖ ≤ ‖q.aux a B D h‖ + ‖B-D‖ * ‖q.output a h‖ := by
    refine sup_le (by positivity) fun t => ?_
    have hh : line a (frozen D) h t = q.aux a B D h t - (B-D) (val a (q.output a h) t) := by
      rw [aux_apply,add_sub_cancel_right]
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add (point_le _ _)
      (((B-D).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((point_le _ _).trans (val_le _ _)) (norm_nonneg _))))
  exact (congrArg norm (hi.inverse_apply_self h)).symm.le.trans
    (((line a (frozen D)).inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))

lemma absorption {x y z p k c a η : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hk : 0 ≤ k)
    (hsmall : p*k*c*(12*a)*η ≤ 1/2)
    (h₁ : x ≤ p*(y+k*z)) (h₂ : z ≤ c*(12*y+12*a*η*x)) :
    x ≤ (2*p*(1+12*k*c))*y := by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hk),
    mul_le_mul_of_nonneg_right hsmall hx]

variable [CompleteSpace Y] [CompleteSpace Z]

theorem solve (hi : (line a (frozen D)).IsInvertible)
    (hc : LocalCompact a (frozen B) (frozen D))
    {C : ℝ} (hC : 0 < C) (hl : ∀ g, ‖g‖ ≤ C*‖line a (frozen B) g‖) :
    ∃ M ≥ 0, ∃ δ > 0, ∀ {s r : ℝ}, 0 < s → s ≤ δ → ∀ (w : Fold s r) (g : C₀(ℝ,Z)),
      ∃ h, w.aux a B D h = g ∧ ‖h‖ ≤ M*‖g‖ := by
  let p := ‖(line a (frozen D)).inverse‖
  let k := ‖B-D‖
  have hp : 0 ≤ p := norm_nonneg (line a (frozen D)).inverse
  have hk : 0 ≤ k := norm_nonneg _
  obtain ⟨δ,hδ,he⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/2) (p*k*C*(12*‖a‖))
  refine ⟨2*p*(1+12*k*C),by positivity,δ,hδ,?_⟩
  intro s r hs hsd w g
  have hb (h : Domain a) : ‖h‖ ≤ 2*p*(1+12*k*C)*‖w.aux a B D h‖ :=
    absorption (norm_nonneg _) hp hk
      ((mul_le_mul_of_nonneg_left hsd (by positivity : 0 ≤ p*k*C*(12*‖a‖))).trans he.le)
      (w.comparison_bound a B D hi h)
      ((hl _).trans (mul_le_mul_of_nonneg_left (w.output_bound a B D hs h) hC.le))
  have hm : Function.Surjective (w.aux a B D) := by
    apply compact_alternative _ _ hi ((hc w.inner w.supp).comp_clm (w.repeatGraph a))
    intro x hx
    apply norm_le_zero_iff.mp
    have h := hb x
    change w.aux a B D x = 0 at hx
    rwa [hx,norm_zero,mul_zero] at h
  obtain ⟨h,hh⟩ := hm g
  exact ⟨h,hh,by rw [← hh]; exact hb h⟩

end Fold
end Shock.Fredholm

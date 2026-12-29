import Shock.Fredholm.Auxiliary

/-! Whole-line constant inverse theorem and the two-end Fredholm criterion.
No periodic Banach spaces are required. -/
noncomputable section
open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma spatial_tail (g : C₀(ℝ,Z)) {ε : ℝ} (he : 0 < ε) :
    ∃ R, ∀ x, R ≤ |x| → ‖g x‖ ≤ ε := by
  have h := tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty g)
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp (h (gt_mem_nhds he))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨C+1,fun x hx => (show ‖g x‖ < ε from hout ?_).le⟩
  intro hh
  have hb : ‖x‖ ≤ C := hC x hh
  rw [Real.norm_eq_abs] at hb
  linarith

lemma Fold.source_error {η R : ℝ} (q : Fold η R) (g : C₀(ℝ,Z)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, R ≤ |x| → ‖g x‖ ≤ b) (t : ℝ) :
    ‖q.inner.f t • q.repeatSource g t - g t‖ ≤ 13*b := by
  have hr := q.pos
  rcases le_or_gt |t| (5*R) with ht|ht
  · have hx (x : ℝ) (hx : R ≤ |x|) : ‖q.outer.f x • g x‖ ≤ 2*b :=
      (norm_smul_le _ _).trans (mul_le_mul (q.out_le x) (h x hx) (norm_nonneg _) (by norm_num))
    have hu := abs_le.mp ht
    have h₁ := hx (t+8*R) (by linarith [le_abs_self (t+8*R)])
    have h₂ := hx (t+ -(8*R)) (by linarith [neg_le_abs (t+ -(8*R))])
    rcases le_total |t| (2*R) with hw|hw
    · rw [q.in_one _ hw,one_smul,repeatSource,q.out_one _ ht,one_smul,add_assoc,
        add_sub_cancel_left]
      exact (norm_add_le _ _).trans (by linarith)
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    have hv : R ≤ |t| := by linarith
    have hn : ‖q.repeatSource g t‖ ≤ 3*(2*b) := triple_norm (hx t hv) h₁ h₂
    linarith only [mul_le_mul (q.in_le t) hn (norm_nonneg _) (by norm_num),h t hv]
  rw [q.in_zero _ ht.le,zero_smul,zero_sub,norm_neg]
  linarith [h t (by linarith)]

variable [CompleteSpace Y] [CompleteSpace Z]
variable (a B D : Y →L[ℝ] Z)

theorem dense_line (hi : (line a (frozen D)).IsInvertible)
    (hc : LocalCompact a (frozen B) (frozen D))
    {C : ℝ} (hC : 0 < C) (hl : ∀ g, ‖g‖ ≤ C*‖line a (frozen B) g‖) :
    DenseRange (line a (frozen B)) := by
  obtain ⟨M,hM,δ,hδ,hs⟩ := Fold.solve a B D hi hc hC hl
  intro g
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨r,hr⟩ := spatial_tail g (show 0 < ε/52 by positivity)
  obtain ⟨d,hd,hsmall⟩ := exists_pos_mul_lt (half_pos he) (12*‖a‖*M*‖g‖)
  let s := min d δ
  have hs0 : 0 < s := lt_min hd hδ
  obtain ⟨R,hR,⟨q⟩⟩ := exists_fold hs0 r
  obtain ⟨h,hh,hb⟩ := hs hs0 (min_le_right _ _) q g
  refine ⟨_,⟨q.output a h,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (sup_le (show 0 ≤ 3*ε/4 by positivity) ?_) (by linarith)
  intro t
  rw [ZeroAtInftyContinuousMap.sub_apply,q.output_eq a B D,hh,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  have h₁ := q.source_error g (by positivity : 0 ≤ ε/52) (fun x hx => hr x (hR.trans hx)) t
  have h₂ := (q.error_bound a hs0 h t).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left (min_le_left d δ) (by positivity : 0 ≤ 12*‖a‖*M*‖g‖)
  unfold s at h₂
  linarith only [h₁,h₂,h₃,hsmall]

theorem constant_inverse_iff (hi : (line a (frozen D)).IsInvertible)
    (hc : LocalCompact a (frozen B) (frozen D)) :
    (line a (frozen B)).IsInvertible ↔ ∀ f : ℝ →ᵇ Y, Entire a B f → f = 0 := by
  constructor
  · exact fun h f hf => entire_eq_zero_of_fredholm (Or.inl rfl) tendsto_const_nhds h.isFredholm hf
  intro hk
  obtain ⟨C,hC,hl⟩ := line_bound a B _ hi hc hk
  obtain ⟨hinj,hclosed⟩ := line_closed a B _ hi hc hk
  have hd := dense_line a B D hi hc hC hl
  have hsurj : Function.Surjective (line a (frozen B)) :=
    fun g => by simpa [hclosed.closure_eq] using hd g
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj),rfl⟩

def Comparison (a : Y →L[ℝ] Z) (A : ℝ →ᵇ (Y →L[ℝ] Z)) : Prop :=
  ∃ D : ℝ →ᵇ (Y →L[ℝ] Z), (line a D).IsInvertible ∧ LocalCompact a A D

def EndComparison (a B : Y →L[ℝ] Z) : Prop :=
  ∃ D : Y →L[ℝ] Z, (line a (frozen D)).IsInvertible ∧ LocalCompact a (frozen B) (frozen D)

theorem two_end_criterion (A : ℝ →ᵇ (Y →L[ℝ] Z)) {L R : Y →L[ℝ] Z}
    (hm : Tendsto A atBot (𝓝 L)) (hp : Tendsto A atTop (𝓝 R))
    (hA : Comparison a A) (hL : EndComparison a L) (hR : EndComparison a R) :
    (line a A).IsFredholm ↔
      (∀ f : ℝ →ᵇ Y, Entire a L f → f = 0) ∧ (∀ f : ℝ →ᵇ Y, Entire a R f → f = 0) := by
  constructor
  · exact fun h => ⟨fun _ => entire_eq_zero_of_fredholm (Or.inr rfl) hm h,
      fun _ => entire_eq_zero_of_fredholm (Or.inl rfl) hp h⟩
  rintro ⟨hl,hr⟩
  obtain ⟨D,hi,hc⟩ := hA
  obtain ⟨l,il,cl⟩ := hL
  obtain ⟨r,ir,cr⟩ := hR
  exact fredholm_of_end_inverses a A D hm hp
    ((constant_inverse_iff a L l il cl).mpr hl) ((constant_inverse_iff a R r ir cr).mpr hr) hi hc

end Shock.Fredholm

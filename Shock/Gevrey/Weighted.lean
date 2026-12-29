import Shock.Localization

/-!
# Exponential bounds for the normalized linearized equation

A translated logistic multiplier stays bounded on the whole line and
equals one half at the point where the estimate is sought. Consequently
the weighted estimate needs no a priori uniform bound on higher derivatives.
-/

noncomputable section
open Filter Topology Set Real
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
open _root_.Shock.Fredholm.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Smaller rates on the wrong side of the profile use the global size
bound, since simply decreasing an oriented rate there would cost a factor. -/
private lemma reduce_rate {A C d δ ε r t : ℝ} (ha : 0 < A) (hc : 0 < C)
    (he : 0 < ε) (hδ : 0 < δ) (hle : δ ≤ d)
    (h : r ≤ A*ε) (ht : r ≤ C*ε*exp (-(d*ε*t))) :
    r ≤ (A+C)*ε*exp (-(δ*ε*t)) := by
  rcases le_total 0 t with h₀|h₀
  · exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) he.le)
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle he.le) h₀))) (exp_pos _).le (by positivity))
  have h₁ := Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hδ.le he.le) h₀))
  exact (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) he.le)).trans
    (le_mul_of_one_le_right (by positivity) h₁)

/-- Move the entire oriented exponential bound to the centre X. -/
private lemma window_bound {k s X x C r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ C * exp (-(k*(s*x)))) :
    window k s X x * r ≤ C * exp (-(k*(s*X))) := by
  refine (mul_le_mul (step_exp k (s*(x-X))) h hr (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,show k*(s*(x-X)) + -(k*(s*x)) = -(k*(s*X)) by ring]

private lemma window_test {k s : ℝ} (hk : 0 < k) (hs : s = -1 ∨ s = 1) (X : ℝ)
    (z : KineticDomain) :
    ∃ w : KineticDomain, (∀ x, position w x = window k s X x • position z x) ∧
      ∀ x, derivative w x = window k s X x • derivative z x +
        driftWeight k s X x • transport (position w x) := by
  have h₁ := zero_at_infty (position z)
  have h₂ := zero_at_infty (derivative z)
  exact windowGraph (Y := Velocity) transport hk X (position z).toBCF (derivative z).toBCF
    (h₁.mono_left atBot_le_cocompact) (h₁.mono_left atTop_le_cocompact)
    (hs.imp (fun h => ⟨h,rfl⟩) (fun h => ⟨h,rfl⟩))
    (h₂.mono_left atBot_le_cocompact) (h₂.mono_left atTop_le_cocompact)
    (graph_deriv (Y := Velocity) (Z := Velocity) transport z)

/-- Product rule and change of coefficient from the profile to the chosen end. -/
private lemma window_identity (b : Lifting) (F : BVelocity) (f : Velocity)
    (z w : KineticDomain) (x p d : ℝ)
    (hw : position w x = p • position z x)
    (hg : derivative w x = p • derivative z x + d • transport (position w x)) :
    endLine b f w x = p • (kinetic (shockField b F) z x +
      L (F x - f) (position z x)) + d • transport (position w x) := by
  change derivative w x + (b (flux (position w x)) - L f (position w x)) = _
  rw [hg,hw,map_smul flux,map_smul b,map_smul (L f),kinetic_apply,map_sub L,sub_apply,
    smul_add,smul_add,smul_sub,smul_sub]
  abel

private lemma end_source (b : Lifting) (F : BVelocity) (f : Velocity)
    (z w : KineticDomain) {k s X ε U C : ℝ} (hk : 0 < k) (hs : |s| = 1)
    (he : 0 < ε) (hU : 0 ≤ U) (hc : 0 < C)
    (hd : ∀ x, ‖F x - f‖ ≤ C*ε*exp (-(k*(s*x))))
    (hb : ∀ x, ‖kinetic (shockField b F) z x‖ ≤ ε*U*exp (-(k*(s*x))))
    (hw : ∀ x, position w x = window k s X x • position z x)
    (hg : ∀ x, derivative w x = window k s X x • derivative z x +
        driftWeight k s X x • transport (position w x)) :
    ‖endLine b f w‖ ≤ ε * ((U + ‖L‖ * C * ‖position z‖) * exp (-(k*(s*X)))) +
      k * ‖position w‖ := by
  refine sup_le (by positivity) fun x => ?_
  have hp := (window_pos k s X x).le
  rw [window_identity b F f z w x _ _ (hw x) (hg x)]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hp,norm_smul]
  refine add_le_add ?_ (mul_le_mul (Localization.drift_bound hk hs X x)
    ((transport_norm _).trans (point_le _ _)) (norm_nonneg _) hk.le)
  have h₁ := window_bound (X := X) (norm_nonneg _) (hb x)
  have h₂ := window_bound (X := X) (norm_nonneg _) (hd x)
  have h₃ := mul_le_mul h₂ (point_le (position z) x) (norm_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (norm_nonneg L)
  have hq := (norm_add_le (kinetic (shockField b F) z x) (L (F x - f) (position z x))).trans
    (add_le_add le_rfl (L.le_opNorm₂ _ _))
  linarith only [mul_le_mul_of_nonneg_left hq hp,h₁,h₄]

private lemma absorb {K ε δ N D H : ℝ} (he : 0 < ε) (hn : 0 ≤ N)
    (hs : K*δ ≤ 1/2) (h : N ≤ K/ε * (ε*D + δ*ε*N)) (hv : H/2 ≤ N) :
    H ≤ 4*K*D := by
  rw [show K/ε * (ε*D + δ*ε*N) = K*D + K*δ*N by field_simp] at h
  linarith only [h,hv,mul_le_mul_of_nonneg_right hs hn]


/-- Weighted end estimate (10) for an arbitrary graph element with a
localized source. The cost K/ε of the frozen line inverse is cancelled
by the ε on the source and on the distance from the end state. -/
theorem weighted_end (b : Lifting) (hb : ∀ p, moments (b p) = p) {M : ℝ} (hM : 1 < M) :
    ∃ δ > (0:ℝ), ∃ H > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : BVelocity, shock m F →
    ∀ z : KineticDomain, ∀ U : ℝ, 0 ≤ U →
      (∀ x, ‖kinetic (shockField b F) z x‖ ≤ (m-1)*U*exp (-(δ*(m-1)*|x|))) →
      ∀ X : ℝ, ‖position z X‖ ≤ H * (‖position z‖ + U) * exp (-(δ*(m-1)*|X|)) := by
  obtain ⟨K,hK,hend⟩ := endControl b hb M hM
  obtain ⟨C,hC,d,hd,hor⟩ := oriented hM
  obtain ⟨A,hA,_,_,hentry⟩ := uniformEntry one_pos hM
  let δ := min d (1/(2*K))
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hsmall : K*δ ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (min_le_right d (1/(2*K))) hK.le).trans_eq
    field_simp
  refine ⟨δ,hδ,4*K*(1+‖L‖*(A+C)),by positivity,?_⟩
  intro m hm F hF z U hU hsrc X
  have he := sub_pos.mpr hm.1
  have hk := mul_pos hδ he
  obtain ⟨s,f,hface,hX⟩ : ∃ s f, Facing m s f ∧ s*X = |X| := by
    rcases le_total 0 X with h|h
    · exact ⟨1,_,.inr ⟨rfl,rfl⟩,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,_,.inl ⟨rfl,rfl⟩,by rw [neg_one_mul,abs_of_nonpos h]⟩
  have hsign : s = -1 ∨ s = 1 := hface.imp And.left And.left
  have hdiff (x : ℝ) : ‖F x - f‖ ≤ (A+C)*(m-1)*exp (-(δ*(m-1)*(s*x))) :=
    reduce_rate hA hC he hδ (min_le_left _ _) (hentry m hm F hF s f hface x).1
      (hor m hm F hF s f hface x)
  have hb' (x : ℝ) : ‖kinetic (shockField b F) z x‖ ≤
      (m-1)*U*exp (-(δ*(m-1)*(s*x))) := by
    have hle : s*x ≤ |x| := by
      rcases hsign with rfl|rfl
      · rw [neg_one_mul]; exact neg_le_abs _
      rw [one_mul]; exact le_abs_self _
    exact (hsrc x).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hle hk.le))) (by positivity))
  obtain ⟨w,hw,hg⟩ := window_test hk hsign X z
  have hline := end_source b F f z w hk hface.sign he hU (add_pos hA hC) hdiff hb' hw hg
  rw [hX] at hline
  have hv : ‖position z X‖/2 ≤ ‖position w‖ := by
    have h := point_le (position w) X
    rw [hw,window_center,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
    linarith only [h]
  refine (absorb he (norm_nonneg _) hsmall
    ((hend m hm f hface.mem w).trans (mul_le_mul_of_nonneg_left hline (by positivity))) hv).trans ?_
  rw [← mul_assoc, mul_assoc (4*K) (1+_)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (exp_pos _).le
  linarith only [norm_nonneg (position z),show 0 ≤ ‖L‖*(A+C)*U by positivity]

end Shock.Fredholm.Gevrey

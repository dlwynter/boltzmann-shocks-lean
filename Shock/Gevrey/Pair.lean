import Shock.Gevrey.Derivatives

/-!
# Recovery at one fixed profile

The split left inverse yields constants for this one profile. The transport
bound from the previous order and the source norm are the only data needed.
-/

noncomputable section
open Set SpatialRegularity
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma pair_bound (B A : X →L[ℝ] Y)
    (hf : B.IsFredholm) (ha : Function.Injective A) :
    ∃ C > (0:ℝ), ∀ z, ‖z‖ ≤ C * (‖B z‖ + ‖A z‖) := by
  obtain ⟨H,K,h⟩ := SpatialRegularity.split B A hf ha
  refine ⟨‖H‖+‖K‖+1,by positivity,fun z => ?_⟩
  have hh := (norm_add_le (H (B z)) (K (A z))).trans
    (add_le_add (H.le_opNorm _) (K.le_opNorm _))
  rw [h] at hh
  refine hh.trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg K]) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg H]) (norm_nonneg _))

end

lemma base_stream {m a C : ℝ} (ha : 1 < a) (hm : a ≤ m)
    {F : BVelocity} (hF : shock m F) (hs : ContDiff ℝ ∞ F) (hC : ‖F‖ ≤ C) (x : ℝ) :
    ‖transport (u (m-1) F 1 x)‖ ≤ (C * (collisionConstant * C)) / (a-1)^2 := by
  have he := sub_pos.mpr (ha.trans_le hm)
  have hc := collisionConstant_nn
  have hfx := (F.norm_coe_le_norm x).trans hC
  have hc' := (norm_nonneg (F x)).trans hfx
  have hq : ‖collision (F x)‖ ≤ C * (collisionConstant * C) :=
    (collision_bound _).trans (mul_le_mul hfx (mul_le_mul_of_nonneg_left hfx hc)
      (by positivity) hc')
  rw [u,map_smul transport,transport_iter hs hF.1.2.2.1 0,iteratedDeriv_zero,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr (denom_pos he 1)).le,inv_mul_eq_div]
  have hd : denom (m-1) 1 = (m-1)^2 := by simp [denom]
  rw [hd]
  exact div_le_div₀ (by positivity) hq (pow_pos (sub_pos.mpr ha) 2)
    (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_right hm 1) 2)

lemma next_stream {m a d : ℝ} (ha : 1 < a) (hm : a ≤ m)
    {F : BVelocity} (hs : ContDiff ℝ ∞ F) {n : ℕ} {z : KineticDomain}
    (hz : ∀ x, position z x = u (m-1) F n x) (hd : ‖z‖ ≤ d) (x : ℝ) :
    ‖transport (u (m-1) F (n+1) x)‖ ≤ d/(a-1) := by
  have he := sub_pos.mpr (ha.trans_le hm)
  have h : ‖derivative z x‖ ≤ d := (point_le _ _).trans
    ((grad_le (Y := Velocity) (Z := Velocity) transport z).trans hd)
  rw [graph_next he hs hz,norm_smul,Real.norm_of_nonneg (by positivity)] at h
  refine (le_div_iff₀ (sub_pos.mpr ha)).mpr ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ((sub_le_sub_right hm 1).trans
    (le_mul_of_one_le_right he.le (Nat.one_le_cast.mpr (Nat.succ_pos n)))) (norm_nonneg _)).trans h


/-- Interface for the factorial induction. P n d records the information
of size d retained from order n. The graph element tested at each step
is the derivative of order n+1. -/
def Recovers (b : Lifting) (m : ℝ) (F : BVelocity) (d₀ K : ℝ) : Prop :=
  ∃ P : ℕ → ℝ → Prop,
    (∀ n d d', P n d → d ≤ d' → P n d') ∧ P 0 d₀ ∧
    ∀ (n : ℕ) (d U : ℝ), 0 ≤ d → 0 ≤ U → P n d →
    ∀ z : KineticDomain, (∀ x, position z x = u (m-1) F (n+1) x) →
      ‖kinetic (shockField b F) z‖ ≤ (m-1)*U →
      ‖position z‖ ≤ K*(d+U) ∧ P (n+1) (K*(d+U))

/-- Per-profile recovery. This uses only the split inverse for this
particular B and A. No uniform lower bound as m tends to one is required. -/
theorem fixed_recovery (b : Lifting) (hb : ∀ p, moments (b p) = p) {m : ℝ}
    (hm : 1 < m) {F : BVelocity} (hF : shock m F) (hs : ContDiff ℝ ∞ F) :
    ∃ d₀ > (0:ℝ), ∃ K > (0:ℝ), Recovers b m F d₀ K := by
  obtain ⟨C,hC,h⟩ := pair_bound (X := KineticDomain) (Y := KineticPath)
    (kinetic (shockField b F)) Akin (full_line_fredholm m hm b hb F (shock.admissible hm hF))
    Akin_injective
  have he := sub_pos.mpr hm
  have hm' := lt_trans zero_lt_one hm
  have hq := collisionConstant_nn
  let d₀ := ‖F‖ * (collisionConstant * ‖F‖) / (m-1)^2 + 1
  let K := max (C*m) (C*m/(m-1))
  have hk : 0 < K := (mul_pos hC hm').trans_le (le_max_left _ _)
  refine ⟨d₀,by unfold d₀; positivity,K,hk,
    fun n d => ∀ x, ‖transport (u (m-1) F (n+1) x)‖ ≤ d,?_,?_,?_⟩
  · exact fun n d d' hd hle x => (hd x).trans hle
  · exact fun x => (base_stream hm le_rfl hF hs le_rfl x).trans
      (le_add_of_nonneg_right zero_le_one)
  intro n d U hd hU hprev z hz hsrc
  have htr : ‖Akin z‖ ≤ d := by
    refine sup_le hd fun x => ?_
    change ‖transport (position z x)‖ ≤ d
    rw [hz]
    exact hprev x
  have hg : ‖z‖ ≤ C*m*(d+U) := by
    apply (h z).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((add_le_add hsrc htr).trans
      (by linarith only [le_mul_of_one_le_left hd hm.le,hU])) hC.le
  refine ⟨(val_le (Y := Velocity) (Z := Velocity) transport z).trans
    (hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),fun x => ?_⟩
  apply (next_stream hm le_rfl hs hz hg x).trans
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Shock.Fredholm.Gevrey

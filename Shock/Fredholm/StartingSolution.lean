import Shock.Fredholm.PathEquation

/-! The small signed shock with its actual invertible linearization. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma derivative_shift (b : Lifting) (F : BVelocity) (v : KineticPath) :
    kinetic (shockField b (F + v.toBCF)) =
      kinetic (shockField b F) - (pathB v).comp position := by
  rw [kinetic_variation,kinetic_variation]
  have hv : variation (F + v.toBCF) = variation F + pathB v := by
    unfold variation
    rw [add_sub_right_comm,map_add pathL]
    rfl
  rw [hv,ContinuousLinearMap.add_comp]
  exact sub_add_eq_sub_sub (sonicLine b : GraphMap) ((variation F).comp position : GraphMap) ((pathB v).comp position : GraphMap)

lemma dataSize_bound (b : Lifting) {k : ℝ} (hk : 0 < k) (f : KineticPath) :
    dataSize b k f 0 ≤ (1 + ‖ac b‖/k)*‖f‖ := by
  unfold dataSize
  rw [abs_zero,zero_add,add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add_right (div_le_div_of_nonneg_right ((ac b).le_opNorm _) hk.le) _

lemma quadratic_small (b : Lifting) (hb : ∀ q, moments (b q) = q) (C A : ℝ) :
    ∀ᶠ m in weakMach, C*(1+‖ac b‖/slowRate b m) * (‖pathB‖ * (A*(m-1)^2)) ≤ 1/2 := by
  have hu := weak_parameter.div (rateFactor_limit b hb) (mul_pos sonicSpeed_pos sigmaStar_pos).ne'
  rw [zero_div] at hu
  have ht := (((weak_parameter.pow 2).add (hu.const_mul ‖ac b‖)).const_mul (C*‖pathB‖*A))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at ht
  filter_upwards [self_mem_nhdsWithin,crossing_positive b hb,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm hpos h
  have hn : 0 < m-1 := sub_pos.mpr hm
  have hf : 0 < rateFactor b m := pos_of_mul_pos_right hpos.2 hn.le
  refine le_trans (le_of_eq ?_) h.le
  simp only [Pi.div_apply,slowRate]
  field_simp

private def graphSolve := quadratic_solve (G := KineticDomain) (X := KineticPath) position

abbrev graphRegular (b : Lifting) (F : BVelocity) :=
  ((kinetic (shockField b F)).prod phaseOnGraph).IsInvertible
abbrev boundedRegular (b : Lifting) (F : BVelocity) :=
  ((boundedOperator (shockField b F)).prod phase).IsInvertible

theorem signed_start (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m in weakMach, ∃ h : KineticDomain, ‖position h‖ ≤ A*(m-1)^2 ∧
      signedShock m (weakReference b m + (position h).toBCF) ∧
      graphRegular b (weakReference b m + (position h).toBCF) ∧
      boundedRegular b (weakReference b m + (position h).toBCF) := by
  obtain ⟨C,hC,hsol⟩ := reference_inverse b hb
  obtain ⟨D,hD,herr⟩ := joiningError_bound b hb
  let A := 2*C*D
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin,hsol,herr,crossing_positive b hb,
    quadratic_small b hb C A] with m hm hh he hp hsmall
  obtain ⟨hk,hi,ht⟩ := hh
  let E := joiningError (slowRate b m) m hk
  have hae : ac b E = 0 := joiningError_cancel b hb hm hp.1 hk
  have h₀ (h : KineticDomain) (hd : referenceLine b m h = -E) (hp : phaseOnGraph h = 0) :
      ‖position h‖ ≤ A*(m-1)^2/2 := by
    have hx := ht h
    rw [hd,hp,dataSize,abs_zero,zero_add,map_neg (ac b),hae,neg_zero,norm_zero,zero_div,
      add_zero,norm_neg] at hx
    have hy : ‖E‖ ≤ D*(m-1)^2 := he hk
    refine hx.trans ((mul_le_mul_of_nonneg_left hy hC.le).trans_eq ?_)
    unfold A
    ring
  have hu (h : KineticDomain) (hp : phaseOnGraph h = 0) :
      ‖position h‖ ≤ C*(1+‖ac b‖/slowRate b m)*‖referenceLine b m h‖ := by
    have hx := ht h
    rw [hp] at hx
    rw [mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left (dataSize_bound b hk _) hC.le)
  obtain ⟨h,hv,hd,hp',hi'⟩ := graphSolve (referenceLine b m) phaseOnGraph pathB pathB_symm E
    position_injective hi (by positivity) (by positivity) hsmall h₀ hu
  have hr : graphRegular b (weakReference b m + (position h).toBCF) := by
    unfold graphRegular
    rw [derivative_shift]
    exact hi'
  exact ⟨h,hv,perturb_signed b hb hk hm h hd hp',hr,graph_to_bounded_inverse _ hr⟩

end Shock.Fredholm

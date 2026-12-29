import Shock.Fredholm.PathVariation
import Shock.Fredholm.BorderEstimate

/-! Verification of the two uniform smallness conditions, with the
physical rate prescribed by the exact chord. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def leftError (b : Lifting) (m : ℝ) := projected b (scaled upstream m) rStar - rateFactor b m
def rightError (b : Lifting) (m : ℝ) := projected b (scaled rightGas m) rStar + rateFactor b m
def totalError (b : Lifting) (m : ℝ) := |leftError b m| + |rightError b m|
def weakReference (b : Lifting) (m : ℝ) := reference (slowRate b m) m

lemma projected_add (b : Lifting) (f g h : Velocity) :
    projected b (f+g) h = projected b f h + projected b g h := by
  rw [projected,projected,projected,L_symm (f+g),L_symm f,L_symm g,map_add (L h),map_add (acoustic b)]

lemma reference_error_eq (b : Lifting) {m : ℝ} (hm : 1 < m) (x : ℝ) :
    projected b (weakReference b m x - sonic.M) rStar - slowDrift (slowRate b m) x =
      (m-1)*((1-step (slowRate b m) x)*leftError b m + step (slowRate b m) x*rightError b m) := by
  rw [weakReference,reference_diff _ _ _ hm,projected_scale,projected_add,
    projected_scale,projected_scale]
  unfold leftError rightError slowDrift slowRate
  ring

lemma discrepancy_value (b : Lifting) (F : BVelocity) (k : ℝ) (y : ScalarPath) (x : ℝ) :
    discrepancy b k (variation F) y x =
      (projected b (F x - sonic.M) rStar - slowDrift k x) * y x := by
  change projected b (F x - sonic.M) (y x • rStar) - slowDrift k x * y x = _
  rw [projected_smul]
  ring

theorem discrepancy_reference (b : Lifting) {m : ℝ} (hm : 1 < m) :
    ‖discrepancy b (slowRate b m) (variation (weakReference b m))‖ ≤ (m-1)*totalError b m := by
  have h₁ := sub_pos.mpr hm
  have h₂ : 0 ≤ totalError b m := by unfold totalError; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  refine sup_le (by positivity) fun x => ?_
  rw [discrepancy_value,reference_error_eq b hm,norm_mul,norm_mul,Real.norm_of_nonneg h₁.le]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ h₁.le) (point_le _ _) (norm_nonneg _)
    (mul_nonneg h₁.le h₂)
  exact weighted_norm (step_pos _ x).le (step_lt _ x).le (leftError b m) (rightError b m)

lemma totalError_limit (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    Tendsto (totalError b) weakMach (𝓝 0) := by
  have ht := rateFactor_limit b hb
  have hl : Tendsto (leftError b) weakMach (𝓝 0) := by
    have h := (projected_limit b scaled_left (tendsto_const_nhds (x := rStar))).sub ht
    change Tendsto (leftError b) weakMach (𝓝 (projected b leftVector rStar - _)) at h
    rwa [crossing_left b hb,sub_self] at h
  have hr : Tendsto (rightError b) weakMach (𝓝 0) := by
    have h := (projected_limit b scaled_right (tendsto_const_nhds (x := rStar))).add ht
    change Tendsto (rightError b) weakMach (𝓝 (projected b rightVector rStar + _)) at h
    rwa [crossing_right b hb,neg_add_cancel] at h
  simpa only [abs_zero,zero_add] using! hl.abs.add hr.abs

lemma weak_parameter : Tendsto (fun m => m-1) weakMach (𝓝 0) := by
  have ht : Tendsto (fun m : ℝ => m) weakMach (𝓝 1) := nhdsWithin_le_nhds
  simpa only [sub_self] using ht.sub_const 1

lemma slowRate_limit (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    Tendsto (slowRate b) weakMach (𝓝 0) := by
  simpa only [zero_mul] using! weak_parameter.mul (rateFactor_limit b hb)

lemma lim_norm {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {x : X}
    (h : Tendsto f weakMach (𝓝 x)) : Tendsto (fun m => ‖f m‖) weakMach (𝓝 ‖x‖) := h.norm

lemma reference_ratio (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ m in weakMach, ‖variation (weakReference b m)‖ ≤ H * slowRate b m := by
  have hu : Tendsto referenceSize weakMach (𝓝 (‖pathL‖ * (‖leftVector‖ + ‖rightVector‖))) :=
    ((lim_norm (X := Velocity) scaled_left).add (lim_norm (X := Velocity) scaled_right)).const_mul ‖pathL‖
  have hp := mul_pos sonicSpeed_pos sigmaStar_pos
  have ht := hu.div (rateFactor_limit b hb) hp.ne'
  let a := ‖pathL‖ * (‖leftVector‖ + ‖rightVector‖) / (sonicSpeed * sigmaStar)
  have ha : 0 ≤ a := div_nonneg (by positivity) hp.le
  refine ⟨a+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (show a < a+1 by linarith)),
    (rateFactor_limit b hb).eventually (lt_mem_nhds hp)] with m hm h hpos
  have hm' : 1 < m := hm
  have h₁ : referenceSize m ≤ (a+1)*rateFactor b m := (div_le_iff₀ hpos).mp h.le
  refine (reference_small (slowRate b m) m hm').trans ?_
  rw [slowRate,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hm').le

end Shock.Fredholm

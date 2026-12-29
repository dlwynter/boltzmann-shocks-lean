import Shock.Fredholm.Flight

/-! The transition and its integrating factor. -/
noncomputable section
open Filter Set Real Topology
namespace Shock.Fredholm

def step (k x : ℝ) := (1 + exp (-(k*x)))⁻¹
def slowDrift (k x : ℝ) := k * (1-2*step k x)
def factor (k x : ℝ) := (2 + exp (k*x) + exp (-(k*x))) / 4

lemma step_pos (k x : ℝ) : 0 < step k x := by unfold step; positivity
lemma step_lt (k x : ℝ) : step k x < 1 := by
  unfold step
  exact inv_lt_one_of_one_lt₀ (by linarith [exp_pos (-(k*x))])
lemma step_zero (k : ℝ) : step k 0 = 1/2 := by norm_num [step]
lemma step_cont (k : ℝ) : Continuous (step k) := by
  unfold step
  fun_prop (disch := intros; positivity)

lemma step_deriv (k x : ℝ) :
    HasDerivAt (step k) (k * step k x * (1 - step k x)) x := by
  have hd := (((((hasDerivAt_id' x).const_mul k).neg.exp).const_add 1).inv
    (show 1 + exp (-(k*x)) ≠ 0 by positivity))
  unfold step
  convert hd using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma step_left {k : ℝ} (hk : 0 < k) : Tendsto (step k) atBot (𝓝 0) := by
  have ht := tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hk))
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun x => le_add_of_nonneg_left
    (show (0:ℝ) ≤ 1 by norm_num)) ht)
lemma step_right {k : ℝ} (hk : 0 < k) : Tendsto (step k) atTop (𝓝 1) := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
  simpa only [add_zero,inv_one] using! (ht.const_add 1).inv₀ (by norm_num)

lemma slowDrift_cont (k : ℝ) : Continuous (slowDrift k) :=
  continuous_const.mul (continuous_const.sub (continuous_const.mul (step_cont k)))
lemma slowDrift_bound {k : ℝ} (hk : 0 < k) (x : ℝ) : |slowDrift k x| ≤ k := by
  unfold slowDrift
  rw [abs_mul,abs_of_pos hk]
  exact mul_le_of_le_one_right hk.le (abs_le.mpr (by constructor <;>
    linarith [(step_lt k x), (step_pos k x)]))

lemma factor_one (k x : ℝ) : 1 ≤ factor k x := by
  unfold factor
  linarith [add_one_le_exp (k*x),add_one_le_exp (-(k*x))]
lemma factor_pos (k x : ℝ) : 0 < factor k x := lt_of_lt_of_le zero_lt_one (factor_one k x)
lemma factor_zero (k : ℝ) : factor k 0 = 1 := by norm_num [factor]
lemma factor_cont (k : ℝ) : Continuous (factor k) := by unfold factor; fun_prop

lemma factor_deriv (k x : ℝ) :
    HasDerivAt (factor k) (-(slowDrift k x * factor k x)) x := by
  have h := (hasDerivAt_id' x).const_mul k
  have hd := ((h.exp.const_add 2).add h.neg.exp).div_const 4
  unfold factor slowDrift step
  convert hd using 1
  simp only [Pi.neg_apply]
  simp only [exp_neg]
  field_simp
  ring

lemma factor_limit {k : ℝ} (hk : 0 < k) : Tendsto (factor k) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  constructor
  · have ht := tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hk))
    refine tendsto_atTop_mono ?_ (ht.atTop_div_const (by norm_num : (0:ℝ)<4))
    intro x
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by norm_num)
  · have ht := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)
    refine tendsto_atTop_mono ?_ (ht.atTop_div_const (by norm_num : (0:ℝ)<4))
    intro x
    unfold factor
    simp only [Function.comp_apply,id_eq]
    linarith [exp_pos (-(k*x))]

lemma factor_le {t k : ℝ} (ht : 0 ≤ k*t) : factor k t ≤ exp (k*t) := by
  have hu : exp (-(k*t)) ≤ exp (k*t) := exp_le_exp.mpr (by linarith)
  unfold factor
  linarith [add_one_le_exp (k*t)]

lemma factor_le_neg {t k : ℝ} (ht : k*t ≤ 0) : factor k t ≤ exp (-(k*t)) := by
  have hu : exp (k*t) ≤ exp (-(k*t)) := exp_le_exp.mpr (by linarith)
  unfold factor
  linarith [add_one_le_exp (-(k*t))]

end Shock.Fredholm

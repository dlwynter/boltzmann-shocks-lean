import Shock.Fredholm.Logistic

/-! A two-sided estimate for the scalar evolution, including restart at any
point of either outgoing half-line. -/
noncomputable section
open Filter Set Real Topology MeasureTheory
namespace Shock.Fredholm

def ScalarODE (k : ℝ) (f y : ℝ → ℝ) : Prop :=
  ∀ x, HasDerivAt y (slowDrift k x * y x + f x) x

variable {k a x M : ℝ} {f y : ℝ → ℝ}

lemma ScalarODE.integrate (h : ScalarODE k f y) (hc : Continuous f) (a x : ℝ) :
    factor k x * y x - factor k a * y a = ∫ t in a..x, factor k t * f t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => factor k t * y t) (fun t _ => ?_)
    (((factor_cont k).mul hc).intervalIntegrable _ _)).symm
  simp only [Pi.mul_apply]
  convert (factor_deriv k t).mul (h t) using 1
  ring

lemma outward_integral (hk : 0 < k) (hm : 0 ≤ M)
    (ha : (0 ≤ a ∧ a ≤ x) ∨ (x ≤ a ∧ a ≤ 0))
    (hf : ∀ t ∈ uIcc a x, |f t| ≤ M) :
    ‖∫ t in a..x, factor k t * f t‖ ≤ 4 * M / k * factor k x := by
  rcases ha with ⟨ha,hx⟩|⟨hx,ha⟩
  · rw [uIcc_of_le hx] at hf
    have hu : Continuous (fun t => exp (k*t) * M) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le hx
      (Eventually.of_forall fun t ht => ?_) (hu.intervalIntegrable a x)).trans ?_
    · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (factor_pos _ _)]
      exact mul_le_mul (factor_le (mul_nonneg hk.le (ha.trans ht.1.le)))
        (hf t ⟨ht.1.le,ht.2⟩) (abs_nonneg _) (exp_pos _).le
    have hd (t : ℝ) : HasDerivAt (fun s => exp (k*s) * M / k) (exp (k*t) * M) t := by
      convert ((((hasDerivAt_id' t).const_mul k).exp).mul_const M).div_const k using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hu.intervalIntegrable a x)]
    unfold factor
    field_simp
    nlinarith [mul_nonneg (exp_pos (k*a)).le hm, mul_nonneg (exp_pos (-(k*x))).le hm]
  · rw [uIcc_of_ge hx] at hf
    rw [intervalIntegral.integral_symm,norm_neg]
    have hu : Continuous (fun t => exp (-(k*t)) * M) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le hx
      (Eventually.of_forall fun t ht => ?_) (hu.intervalIntegrable x a)).trans ?_
    · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (factor_pos _ _)]
      exact mul_le_mul (factor_le_neg (mul_nonpos_of_nonneg_of_nonpos hk.le (ht.2.trans ha)))
        (hf t ⟨ht.1.le,ht.2⟩) (abs_nonneg _) (exp_pos _).le
    have hd (t : ℝ) : HasDerivAt (fun s => -(exp (-(k*s)) * M / k)) (exp (-(k*t)) * M) t := by
      convert (((((hasDerivAt_id' t).const_mul k).neg.exp).mul_const M).div_const k).neg using 1
      simp only [Pi.neg_apply]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hu.intervalIntegrable x a)]
    unfold factor
    field_simp
    nlinarith [mul_nonneg (exp_pos (-(k*a))).le hm, mul_nonneg (exp_pos (k*x)).le hm]

theorem ScalarODE.restart (h : ScalarODE k f y) (hk : 0 < k) (hc : Continuous f) (hm : 0 ≤ M)
    (ha : (0 ≤ a ∧ a ≤ x) ∨ (x ≤ a ∧ a ≤ 0))
    (hf : ∀ t ∈ uIcc a x, |f t| ≤ M) :
    |y x| ≤ factor k a * |y a| / factor k x + 4 * M / k := by
  have hd := outward_integral hk hm ha hf
  rw [← h.integrate hc] at hd
  have ht := (norm_le_norm_sub_add (factor k x * y x) (factor k a * y a)).trans
    (add_le_add_left hd _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (factor_pos k x),
    abs_of_pos (factor_pos k a)] at ht
  rw [← mul_le_mul_iff_right₀ (factor_pos k x),mul_add,mul_div_cancel₀ _ (factor_pos k x).ne']
  linarith

lemma ScalarODE.bound (h : ScalarODE k f y) (hk : 0 < k) (hc : Continuous f) (hm : 0 ≤ M)
    (hf : ∀ t, |f t| ≤ M) (x : ℝ) : |y x| ≤ |y 0| + 4 * M / k := by
  have hh := h.restart (x := x) (a := 0) hk hc hm (by simp only [le_refl,true_and,and_true]; exact le_total _ _)
    (fun t _ => hf t)
  rw [factor_zero,one_mul] at hh
  exact hh.trans (add_le_add_left (div_le_self (abs_nonneg _) (factor_one k x)) _)

lemma ScalarODE.decay (h : ScalarODE k f y) (hk : 0 < k) (hc : Continuous f)
    (hf : Tendsto f (cocompact ℝ) (𝓝 0)) : Tendsto y (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε*k/8
  have hd : 0 < δ := by unfold δ; positivity
  have heq : 4*δ/k = ε/2 := by unfold δ; field_simp; norm_num
  have he' (a : ℝ) := ((factor_limit hk).const_div_atTop (factor k a * |y a|)).eventually
    (gt_mem_nhds (half_pos he))
  have hs := Metric.tendsto_nhds.mp hf _ hd
  rw [cocompact_eq_atBot_atTop,eventually_sup] at hs ⊢
  constructor
  · obtain ⟨a,ha⟩ := eventually_atBot.1 (hs.1.and (eventually_le_atBot 0))
    filter_upwards [(he' a).filter_mono atBot_le_cocompact,eventually_le_atBot a] with x hx hxa
    have hy := h.restart hk hc hd.le (.inr ⟨hxa,(ha a le_rfl).2⟩) (by
      rw [uIcc_of_ge hxa]
      intro t ht
      simpa [Real.dist_eq] using (ha t ht.2).1.le)
    rw [Real.dist_eq,sub_zero]
    rw [heq] at hy
    linarith
  · obtain ⟨a,ha⟩ := eventually_atTop.1 (hs.2.and (eventually_ge_atTop 0))
    filter_upwards [(he' a).filter_mono atTop_le_cocompact,eventually_ge_atTop a] with x hx hxa
    have hy := h.restart hk hc hd.le (.inl ⟨(ha a le_rfl).2,hxa⟩) (by
      rw [uIcc_of_le hxa]
      intro t ht
      simpa [Real.dist_eq] using (ha t ht.1).1.le)
    rw [Real.dist_eq,sub_zero]
    rw [heq] at hy
    linarith

end Shock.Fredholm

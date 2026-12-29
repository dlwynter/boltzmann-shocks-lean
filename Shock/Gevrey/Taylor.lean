import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analyticity of a Banach-valued curve from factorial bounds

Use the integral Taylor remainder in both directions from the centre.
For distance h the bound C (n+1) (A h)ⁿ⁺¹ tends to zero throughout
the open ball of radius 1/A. No bound on the zeroth derivative is used.
-/

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Shock.Fredholm.Gevrey
set_option maxHeartbeats 600000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : ℝ → X} {C A : ℝ}

private theorem taylor_error (hs : ContDiff ℝ ∞ f) (hC : 0 < C) (hA : 0 < A)
    (h : ∀ n : ℕ, 0 < n → ∀ x, ‖iteratedDeriv n f x‖ ≤ C * n.factorial * A^n)
    (x₀ x : ℝ) (n : ℕ) :
    ‖f x - taylorWithinEval f n univ x₀ x‖ ≤
      C * (((n+1 : ℕ) : ℝ) * (A * |x-x₀|)^(n+1)) := by
  rcases eq_or_ne x₀ x with rfl|hne
  · simp
  have hu := uniqueDiffOn_uIcc hne
  have he : taylorWithinEval f n univ x₀ x = taylorWithinEval f n (uIcc x₀ x) x₀ x := by
    rw [taylor_within_apply,taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_univ,iteratedDerivWithin_eq_iteratedDeriv hu
      (contDiffAt_infty.mp hs.contDiffAt j) left_mem_uIcc]
  rw [he,taylor_integral_remainder (contDiff_infty.mp hs (n+1)).contDiffOn]
  have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (|x-x₀|^n / n.factorial) * (C * (n+1).factorial * A^(n+1))) ?_).trans_eq ?_
  · intro t ht
    have ht' := uIoc_subset_uIcc ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (contDiffAt_infty.mp hs.contDiffAt (n+1)) ht',
      norm_smul,Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_right_of_mem_uIcc ht') n) hp.le)
      (h _ n.succ_pos t) (norm_nonneg _) (by positivity)
  rw [Nat.factorial_succ,Nat.cast_mul,mul_pow,pow_succ |x-x₀|]
  field_simp

/-- Explicit convergence of the Banach-valued Taylor series throughout
the ball A |x - x₀| < 1. -/
theorem taylor_series (hs : ContDiff ℝ ∞ f) (hC : 0 < C) (hA : 0 < A)
    (h : ∀ n : ℕ, 0 < n → ∀ x, ‖iteratedDeriv n f x‖ ≤ C * n.factorial * A^n)
    (x₀ x : ℝ) (hx : A * |x-x₀| < 1) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * (x-x₀)^n) • iteratedDeriv n f x₀) (f x) := by
  have hr : 0 ≤ A * |x-x₀| := by positivity
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
  · apply Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one hr hx).mul_left C)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [Real.norm_of_nonneg (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,
      Nat.abs_cast,abs_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left (h n hn x₀) (by positivity)).trans_eq (by field_simp)
  rw [← tendsto_add_atTop_iff_nat 1,tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hr hx).comp
    (tendsto_add_atTop_nat 1)).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have herr := taylor_error hs hC hA h x₀ x n
  rw [norm_sub_rev,taylor_within_apply] at herr
  simp only [iteratedDerivWithin_univ] at herr
  exact herr

/-- The spatial power series uses the actual iterated Fréchet derivatives.
The coefficient on the real line is the corresponding divided derivative. -/
theorem analytic_of_factorial (hs : ContDiff ℝ ∞ f) (hC : 0 < C) (hA : 0 < A)
    (h : ∀ n : ℕ, 0 < n → ∀ x, ‖iteratedDeriv n f x‖ ≤ C * n.factorial * A^n) :
    AnalyticOnNhd ℝ f univ := by
  intro x₀ _
  let p : FormalMultilinearSeries ℝ ℝ X :=
    fun n => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀
  have hc (n : ℕ) : p.coeff n = (n.factorial : ℝ)⁻¹ • iteratedDeriv n f x₀ := rfl
  refine ⟨p,hasFPowerSeriesAt_iff'.mpr ?_⟩
  have ht : Continuous (fun x : ℝ => A * |x-x₀|) := by fun_prop
  filter_upwards [(ht.tendsto x₀).eventually (gt_mem_nhds (by simp :
    A * |x₀-x₀| < 1))] with x hx
  simp_rw [hc,smul_smul,mul_comm ((x-x₀)^_)]
  exact taylor_series hs hC hA h x₀ x hx

end Shock.Fredholm.Gevrey

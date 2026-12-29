import Shock.Fredholm.Cutoff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A bounded entire solution obeys the sharp source-to-loss estimate.
This proof works at zero normal speed and needs no regularity of the
damping beyond the differential identity. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm

lemma abs_peak_deriv {v : ℝ → ℝ} {d x : ℝ} (h : ∀ y, |v y| ≤ |v x|)
    (hd : HasDerivAt v d x) : d = 0 := by
  rcases le_total 0 (v x) with hx | hx
  · have hm : IsLocalMax v x :=
      Eventually.of_forall fun y => (le_abs_self _).trans ((h y).trans_eq (abs_of_nonneg hx))
    exact hm.hasDerivAt_eq_zero hd
  · have hm : IsLocalMin v x := Eventually.of_forall fun y => by
      have hy := (neg_le_abs (v y)).trans ((h y).trans_eq (abs_of_nonpos hx))
      exact neg_le_neg_iff.mp hy
    exact hm.hasDerivAt_eq_zero hd

theorem maximum_principle {a B M c : ℝ} {u g ν : ℝ → ℝ}
    (hc : 0 < c) (hν : ∀ t, c ≤ ν t) (hB : 0 ≤ B) (hu : Continuous u)
    (hm : ∀ t, |u t| ≤ M)
    (he : ∀ t, HasDerivAt (fun s => a * u s) (g t - ν t * u t) t)
    (hg : ∀ t, |g t| ≤ ν t * B) (x : ℝ) : |u x| ≤ B := by
  have hpos (t : ℝ) := hc.trans_le (hν t)
  by_contra! hx
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt
    (mul_pos hc (sub_pos.mpr hx)) (|a| * M)
  obtain ⟨R,_,hw⟩ := exists_slow_cutoff hε
  obtain ⟨f,hf,hfx,hf1,hfd,hs⟩ := hw x
  obtain ⟨t,ht⟩ := (hf.continuous.mul hu).abs.exists_forall_ge' x (by
    filter_upwards [(isCompact_closedBall x R).compl_mem_cocompact] with y hy
    have hy' : R < |y-x| := lt_of_not_ge fun h => hy (by rwa [Metric.mem_closedBall,Real.dist_eq])
    simp only [Pi.mul_apply,hs _ hy',zero_mul,abs_zero]
    exact abs_nonneg _)
  have hp : |u x| ≤ |f t * u t| := by simpa [hfx] using ht x
  have heq := abs_peak_deriv (v := fun s => f s * (a * u s)) (x := t) (by
    intro y
    rw [mul_left_comm, mul_left_comm (f t),abs_mul,abs_mul a]
    exact mul_le_mul_of_nonneg_left (ht y) (abs_nonneg _))
    (((hf.differentiable (by simp) t).hasDerivAt).mul (he t))
  have hi : ν t * |f t * u t| ≤ ν t * B + |a| * M * ε := by
    calc
      _ = |f t * g t + deriv f t * (a * u t)| := by
        rw [show f t * g t + deriv f t * (a * u t) = ν t * (f t * u t) by
          linarith only [heq],abs_mul (ν t),abs_of_pos (hpos t)]
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_mul a, mul_comm |deriv f t|]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
          (show |f t| ≤ 1 from hf1 t)).trans (hg t))
          (mul_le_mul (mul_le_mul_of_nonneg_left (hm t) (abs_nonneg _))
            (show |deriv f t| ≤ ε from hfd t) (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hm t))))
  linarith only [hi, hsmall, mul_le_mul_of_nonneg_left hp (hpos t).le,
    mul_le_mul_of_nonneg_right (hν t) (sub_pos.mpr hx).le]

end Shock.Fredholm

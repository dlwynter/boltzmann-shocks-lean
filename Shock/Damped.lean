import Shock.Equation
import Shock.Flight

/-! A characteristic comparison estimate for both signs of the transport
speed. The coefficient is allowed to depend on the entire flight. -/
noncomputable section
open MeasureTheory Filter Set Topology HardSpheres
namespace Shock

theorem damped_comparison {z r k : ℝ → ℝ} {c D K : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hK : 0 ≤ K) (hu : ∀ t, z t ≤ K)
    (hr : Continuous r) (hl : ∀ t, c ≤ r t)
    (hk : ∀ t, 0 ≤ t → k t ≤ D * (1+t))
    (hd : ∀ t, HasDerivAt z (r t * z t - k t) t) :
    z 0 ≤ D / c * (1 + 1/c) := by
  let A (t : ℝ) := D / c * (1 + t + 1/c)
  let M (t : ℝ) := Real.exp (-(∫ s in (0:ℝ)..t, r s))
  let f (t) := M t * (z t - A t)
  have ha (t) (ht : 0 ≤ t) : 0 ≤ A t := by unfold A; positivity
  have hm (t) : HasDerivAt M (M t * -r t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 t)
      hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt).neg.exp
  have hd' (t) : HasDerivAt f (M t * (r t * A t - D/c - k t)) t := by
    have hA : HasDerivAt A (D/c) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_add 1).add_const (1/c)).const_mul (D/c)
    convert (hm t).mul ((hd t).sub hA) using 1
    simp only [Pi.sub_apply]
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hd' t).continuousAt).continuousOn
      (fun x _ => (hd' x).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have he : c*A t = D*(1+t) + D/c := by unfold A; field_simp
    exact mul_nonneg (Real.exp_pos _).le (by
      linarith only [mul_le_mul_of_nonneg_right (hl t) (ha t ht'),he,hk t ht'])
  have he : Tendsto (fun t => Real.exp (-(c*t)) * K) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_id (x := atTop)))).mul_const K
  have h0 : f 0 ≤ 0 := by
    apply ge_of_tendsto he
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hm' : M t ≤ Real.exp (-(c*t)) := by
      have h := intervalIntegral.integral_mono_on ht
        (continuous_const.intervalIntegrable (μ := volume) 0 t) (hr.intervalIntegrable 0 t)
        (fun x _ => hl x)
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at h
      exact Real.exp_le_exp.mpr (neg_le_neg h)
    exact (hmono (mem_Ici.mpr le_rfl) ht ht).trans ((mul_le_mul_of_nonneg_left
      ((sub_le_self _ (ha t ht)).trans (hu t)) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hm' hK))
  simpa [f,M,A,sub_nonpos] using h0

theorem Equation.along {F : Path} (h : Equation F) (x t : ℝ) (v : V) :
    HasDerivAt (fun s => phys (F (x-axial v*s)) v)
      (frequency8 (phys (F (x-axial v*t))) v * phys (F (x-axial v*t)) v -
        GainV (phys (F (x-axial v*t))) v) t := by
  by_cases ha : axial v = 0
  · have hz := sub_eq_zero.mp (h.grazing x v ha)
    simp only [ha,zero_mul,sub_zero]
    rw [hz,mul_comm,sub_self]
    exact hasDerivAt_const _ _
  have hd := (h.deriv (x-axial v*t) v ha).comp t (((hasDerivAt_id' t).const_mul (axial v)).const_sub x)
  convert hd using 1
  · rfl
  unfold velocityQ
  field_simp
  ring

end Shock

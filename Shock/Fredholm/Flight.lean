import Shock.Fredholm.Maximum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Scalar exponential transport resolvent. Negative flight time avoids
a sign convention in the primitive. The formula is continuous through
zero normal speed. -/
noncomputable section
open MeasureTheory Filter Set Topology Real
namespace Shock.Fredholm

section Integral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {M : ℝ}

theorem past_integrable (hc : Continuous f) (hm : ∀ t, ‖f t‖ ≤ M) (r : ℝ) :
    IntegrableOn (fun t => exp t • f t) (Iic r) := by
  apply ((integrableOn_exp_Iic r).mul_const M).mono'
    (continuous_exp.smul hc).aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    change ‖exp t • f t‖ ≤ exp t * M
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hm t) (exp_pos _).le

theorem past_bound (hm : ∀ t, ‖f t‖ ≤ M) :
    ‖∫ t in Iic (0 : ℝ), exp t • f t‖ ≤ M := by
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_Iic 0).mul_const M)
    (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hm t) (exp_pos _).le
  · rw [integral_mul_const,integral_exp_Iic_zero,one_mul]

end Integral

def flight (d : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Iic (0:ℝ), exp t * g (x + d*t)

theorem flight_zero (g : ℝ → ℝ) (x : ℝ) : flight 0 g x = g x := by
  simp only [flight, zero_mul, add_zero, integral_mul_const, integral_exp_Iic_zero,one_mul]

variable {g : ℝ → ℝ} {M : ℝ} (hc : Continuous g) (hm : ∀ t, ‖g t‖ ≤ M)

include hc hm in
theorem flight_shift (d x r : ℝ) :
    exp r * flight d g (x + d*r) = ∫ t in Iic r, exp t * g (x+d*t) := by
  let F (y t : ℝ) := exp t * g (y+d*t)
  have hi (y b : ℝ) : IntegrableOn (F y) (Iic b) :=
    past_integrable (f := fun t => g (y+d*t)) (by fun_prop) (fun t => hm _) b
  apply tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Iic 0
    (hi (x+d*r) 0) (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)).const_mul (exp r))
  refine (intervalIntegral_tendsto_integral_Iic r (hi x r)
    (tendsto_atBot_add_const_right atBot r tendsto_id)).congr ?_
  intro a
  have he : (∫ t in a+r..r, F x t) = ∫ s in a..(0:ℝ), F x (s+r) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
  change (∫ t in a+r..r, F x t) = exp r * ∫ s in a..(0:ℝ), F (x+d*r) s
  rw [he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [F,exp_add]
  rw [show x + d*(s+r) = x+d*r + d*s by ring]
  ring

include hc hm in
theorem flight_deriv (d x : ℝ) :
    HasDerivAt (fun y => d * flight d g y) (g x - flight d g x) x := by
  by_cases hd : d = 0
  · simp only [hd,flight_zero,zero_mul,sub_self]
    exact hasDerivAt_const _ _
  let F (t : ℝ) := exp t * g (x+d*t)
  have hF : Continuous F := by unfold F; fun_prop
  have hi (r : ℝ) : IntegrableOn F (Iic r) :=
    past_integrable (f := fun t => g (x+d*t)) (by fun_prop) (fun t => hm _) r
  let H (r : ℝ) := ∫ t in Iic r, F t
  have hH : HasDerivAt H (g x) 0 := by
    have he : H = fun r => (∫ t in (0:ℝ)..r, F t) + H 0 := by
      funext r
      rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi r)]
      exact (sub_add_cancel _ _).symm
    rw [he]
    have h0 : F 0 = g x := by simp [F]
    exact h0 ▸ (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 0)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).add_const _
  have he : (fun r => exp (-r) * H r) = fun r => flight d g (x+d*r) := by
    funext r
    rw [show H r = _ from (flight_shift hc hm d x r).symm,← mul_assoc,
      ← exp_add, neg_add_cancel, exp_zero,one_mul]
  have ht : HasDerivAt (fun r => flight d g (x+d*r)) (g x - flight d g x) 0 := by
    rw [← he]
    have hs := ((hasDerivAt_id' (0:ℝ)).neg.exp).mul hH
    simp only [Pi.neg_apply, neg_zero,exp_zero,one_mul,one_mul,neg_one_mul,neg_add_eq_sub] at hs
    exact hs
  let k := fun y => (y-x)/d
  have hk : HasDerivAt k (1/d) x := ((hasDerivAt_id' x).sub_const x).div_const d
  have ht' : HasDerivAt (fun r => flight d g (x+d*r)) (g x - flight d g x) (k x) :=
    by simpa [k] using ht
  have hh := (ht'.comp x hk).const_mul d
  have hf : (fun r => flight d g (x+d*r)) ∘ k = flight d g := by
    funext y
    simp only [Function.comp_apply,k,mul_div_cancel₀ _ hd,add_sub_cancel]
  rw [hf, show d * ((g x - flight d g x) * (1/d)) = g x - flight d g x by field_simp] at hh
  exact hh

end Shock.Fredholm

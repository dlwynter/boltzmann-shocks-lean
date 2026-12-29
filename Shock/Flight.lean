import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The scalar resolvent with the fixed reference damping. A single derivative
along flight time works for both signs of the speed and for zero speed. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace Shock

def flight (a c : ℝ) (s : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Ioi (0:ℝ), Real.exp (-c*t) * s (x-a*t)

theorem flight_integrable {s : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : Continuous s) {B : ℝ} (hb : ∀ x, |s x| ≤ B) (a x u : ℝ) :
    IntegrableOn (fun t => Real.exp (-c*t) * s (x-a*t)) (Ioi u) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) u).mul_const B).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

theorem flight_shift (s : ℝ → ℝ) (a c x u : ℝ) :
    Real.exp (-c*u) * flight a c s (x-a*u) =
      ∫ t in Ioi u, Real.exp (-c*t) * s (x-a*t) := by
  rw [flight,← integral_const_mul,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi u).indicator (fun t => Real.exp (-c*t) * s (x-a*t))) u]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
      indicator_of_mem (show u+t ∈ Ioi u from lt_add_of_pos_right _ ht),mul_add,Real.exp_add,
      show x-a*(u+t) = x-a*u-a*t by ring,mul_assoc]
  rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),
    indicator_of_notMem (show u+t ∉ Ioi u from by simp [ht])]

theorem flight_deriv {s : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : Continuous s) {B : ℝ} (hb : ∀ x, |s x| ≤ B) (a x : ℝ) :
    HasDerivAt (fun t => flight a c s (x-a*t)) (c * flight a c s x - s x) 0 := by
  let H (t : ℝ) := Real.exp (-c*t) * s (x-a*t)
  have hH : Continuous H := by unfold H; fun_prop
  have hshift (u : ℝ) : flight a c s (x-a*u) =
      Real.exp (c*u) * (flight a c s x - ∫ t in (0:ℝ)..u, H t) := by
    have hi (y) : IntegrableOn H (Ioi y) := flight_integrable hc hs hb a x y
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi 0) (hi u)]
    change flight a c s (x-a*u) = Real.exp (c*u) *
      (flight a c s x - (flight a c s x - ∫ t in Ioi u, H t))
    rw [sub_sub_cancel,show (∫ t in Ioi u, H t) = _ from (flight_shift s a c x u).symm,
      ← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]
  simp_rw [hshift]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hH.intervalIntegrable 0 0) hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  convert (((hasDerivAt_id' (0:ℝ)).const_mul c).exp.mul
    (hd.const_sub (flight a c s x))) using 1
  simp [H,sub_eq_add_neg]

def AlongFlight (a : ℝ) (f r : ℝ → ℝ) :=
  ∀ x, HasDerivAt (fun t => f (x-a*t)) (-r x) 0

theorem fixed_flight_iff {f r : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hf : Continuous f) (hr : Continuous r) {B D : ℝ}
    (hb : ∀ x, |f x| ≤ B) (hd : ∀ x, |r x| ≤ D) :
    (∀ x, f x = flight a c (fun z => c*f z + r z) x) ↔ AlongFlight a f r := by
  let s (z : ℝ) := c*f z + r z
  have hs : Continuous s := by unfold s; fun_prop
  have hu (z) : |s z| ≤ c*B+D := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hd z))
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hb z) hc.le
  constructor
  · intro he x
    have h := flight_deriv hc hs hu a x
    change ∀ y, f y = flight a c s y at he
    simp_rw [← he] at h
    unfold s at h
    simpa using h
  intro h x
  have h' (u : ℝ) : HasDerivAt (fun t => f (x-a*t)) (-r (x-a*u)) u := by
    have hh₀ : HasDerivAt (fun t => f (x-a*u-a*t)) (-r (x-a*u)) (u-u) := by
      rw [sub_self]; exact h _
    have hh := hh₀.comp (h := fun t => t-u) u ((hasDerivAt_id' u).sub_const u)
    simpa only [Function.comp_def,sub_self,mul_one,
      show ∀ t, x-a*u-a*(t-u) = x-a*t by intro; ring] using hh
  let G (t : ℝ) := Real.exp (-c*t) * f (x-a*t)
  have hg (t : ℝ) : HasDerivAt G (-(Real.exp (-c*t) * s (x-a*t))) t := by
    convert (((hasDerivAt_id' t).const_mul (-c)).exp.mul (h' t)) using 1
    unfold s
    ring
  have hl : Tendsto G atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_id (x := atTop)))
    have ht' : Tendsto (fun t => Real.exp (-c*t) * B) atTop (𝓝 0) := by
      simpa [Function.comp_def,neg_mul] using ht.mul_const B
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht'
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hg t)
    (flight_integrable hc hs hu a x 0).neg hl
  rw [integral_neg] at he
  simpa only [G,mul_zero,Real.exp_zero,one_mul,sub_zero,zero_sub,neg_inj] using! he.symm

theorem along_iff_balance {a : ℝ} {f r : ℝ → ℝ} (hr : Continuous r) :
    AlongFlight a f r ↔
      (∀ x y, x < y → a * (f y - f x) = ∫ z in x..y, r z) ∧
      (a = 0 → ∀ x, r x = 0) := by
  by_cases ha : a = 0
  · subst a
    simp only [AlongFlight,zero_mul,sub_zero]
    constructor
    · intro h
      have hz (x) : r x = 0 := neg_eq_zero.mp ((h x).unique (hasDerivAt_const _ _))
      exact ⟨fun x y _ => by simp [hz],fun _ => hz⟩
    · intro h x
      rw [h.2 trivial,neg_zero]
      exact hasDerivAt_const _ _
  constructor
  · intro h
    have hd (x) : HasDerivAt (fun t => a * f t) (r x) x := by
      have hh : HasDerivAt (fun t => f (x-a*t)) (-r x) ((x-x)/a) := by
        rw [sub_self,zero_div]; exact h x
      have ht := (hh.comp x (((hasDerivAt_id' x).const_sub x).div_const a)).const_mul a
      simpa only [Function.comp_def, mul_div_cancel₀ _ ha,sub_sub_cancel,
        show a * (-r x * (-1 / a)) = r x by field_simp] using ht
    refine ⟨fun x y _ => ?_,fun he => (ha he).elim⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hr.intervalIntegrable x y),mul_sub]
  · rintro ⟨h,_⟩ x
    have hd := intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable (x-1) x)
      hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
    have hf : HasDerivAt f (r x / a) x := by
      refine ((hd.div_const a).add_const (f (x-1))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show x-1 < x by linarith)] with y hy
      rw [← h _ _ hy,mul_div_cancel_left₀ _ ha,sub_add_cancel]
    have hf' : HasDerivAt f (r x / a) (x-a*0) := by simpa
    convert hf'.comp 0 (((hasDerivAt_id' (0:ℝ)).const_mul a).const_sub x) using 1
    · rfl
    · field_simp

end Shock

import Shock.Modulation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Filter Set Topology HardSpheres
namespace Shock

def halfKernel (r A D t : ℝ) :=
  (Ioc 0 r).indicator (fun x : ℝ => x ^ (-(1/2:ℝ)) * A) t + tailKernel r D t

theorem half_int {r : ℝ} (hr : 0 < r) (A D : ℝ) :
    Integrable (halfKernel r A D) ∧
    (∫ t, halfKernel r A D t) = 2*Real.sqrt r*A + 2/Real.sqrt r*D := by
  have h : IntegrableOn (fun t => t ^ (-(1/2:ℝ))) (Ioc 0 r) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2:ℝ))
      (a := 0) (b := r)).1
  have hi := (integrable_indicator_iff measurableSet_Ioc).mpr (h.mul_const A)
  have hj : Integrable (tailKernel r D) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hr).mul_const D)
  refine ⟨hi.add hj,?_⟩
  unfold halfKernel
  rw [integral_add hi hj,integral_indicator measurableSet_Ioc,integral_mul_const,
    ← intervalIntegral.integral_of_le hr.le,integral_rpow (Or.inl (by norm_num)),
    tailKernel,integral_indicator measurableSet_Ioi,integral_mul_const,
    integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hr,
    show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num,show -(1/2:ℝ)+1 = 1/2 by norm_num,
    Real.zero_rpow (by norm_num),Real.rpow_neg hr.le,Real.sqrt_eq_rpow]
  ring

theorem half_cut {d A D : ℝ} (hd : 0 < d) {p : ℝ → ℂ}
    (hl : ∀ t, t ≠ 0 → ‖p t‖ ≤ |t| ^ (-(1/2:ℝ)) * (A*d))
    (hh : ∀ t, t ≠ 0 → ‖p t‖ ≤ |t| ^ (-(3/2:ℝ)) * D) :
    ‖∫ t, p t‖ ≤ 4 * (A+D) * Real.sqrt d := by
  let k := halfKernel d⁻¹ (A*d) D
  obtain ⟨hi,he⟩ := half_int (inv_pos.mpr hd) (A*d) D
  have hb (t) (ht : t ≠ 0) : ‖p t‖ ≤ k |t| := by
    have hp := abs_pos.mpr ht
    by_cases h : |t| ≤ d⁻¹
    · simpa [k,halfKernel,tailKernel,indicator,h,hp,h.not_gt] using hl t ht
    simpa [k,halfKernel,tailKernel,indicator,h,lt_of_not_ge h] using hh t ht
  have h0 (t) (ht : t ≤ 0) : k t = 0 := by
    simp [k,halfKernel,tailKernel,indicator,ht.not_gt,not_lt.mpr (ht.trans (inv_pos.mpr hd).le)]
  have ht : Integrable (fun t => k t + k (-t)) := hi.add hi.comp_neg
  refine (norm_integral_le_of_norm_le ht ?_).trans_eq ?_
  · filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
    rcases ht.lt_or_gt with ha|ha
    · simpa only [h0 t ha.le,zero_add,abs_of_neg ha] using hb t ht
    simpa only [h0 (-t) (neg_nonpos.mpr ha.le),add_zero,abs_of_pos ha] using hb t ht
  unfold k
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,he,Real.sqrt_inv]
  have hx := Real.sqrt_pos.mpr hd
  field_simp
  linear_combination (4*A) * (Real.sq_sqrt hd.le).symm

def avg (g h : Y) (v w : V) := ∫ t, mixed g h v w t
def gainFactor (R : ℝ) := 4 * (2*Real.pi*(1+R)+2)

theorem avg_swap (g h v w) : avg g h v w = avg h g w v :=
  integral_congr_ae (Eventually.of_forall (mixed_swap g h v w))

theorem avg_velocity (g h : Y) (v u w : V) {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖avg g h v w - avg g h u w‖ ≤
      gainFactor R * (size g * size h) * Real.sqrt ‖v-u‖ := by
  by_cases he : v = u
  · simp [he]
  have hp := norm_sub_pos_iff.mpr he
  unfold avg
  rw [← integral_sub (mixed_cut _ _ _ _).1 (mixed_cut _ _ _ _).1]
  refine le_trans (half_cut (A := 2*Real.pi*(1+R)*size g*size h)
    (D := 2*(size g*size h)) hp ?_ ?_) (by unfold gainFactor; exact le_of_eq (by ring))
  · intro t ht
    exact (mixed_low g h v u w ht hw).trans_eq (by ring)
  intro t ht
  refine (norm_sub_le _ _).trans ((add_le_add (mixed_high _ _ _ _ ht)
    (mixed_high _ _ _ _ ht)).trans_eq ?_)
  ring

theorem avg_input (g u h : Y) (v w : V) :
    ‖avg g h v w - avg u h v w‖ ≤ (2*velocityMass+4) * size (g-u) * size h := by
  unfold avg
  rw [← integral_sub (mixed_cut _ _ _ _).1 (mixed_cut _ _ _ _).1]
  simp_rw [mixed_sub]
  exact (norm_integral_le_integral_norm _).trans (mixed_cut _ _ _ _).2

end Shock

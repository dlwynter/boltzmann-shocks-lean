import Shock.HalfPower

noncomputable section
open MeasureTheory Filter Set Topology HardSpheres
namespace Shock

variable {g h : Y} {R B : ℝ} {v w : V}

theorem gain_scaled (hn : ∀ v, 0 ≤ phys g v) (hm : ∀ v, 0 ≤ phys h v) :
    |GainV (phys g) v - GainV (phys h) w| ≤ ‖avg g g v v - avg h h w w‖ := by
  have h₁ : avg g g v v = (↑(Real.pi * GainV (phys g) v) : ℂ) := (fourier_gain hn v).2
  have h₂ : avg h h w w = (↑(Real.pi * GainV (phys h) w) : ℂ) := (fourier_gain hm w).2
  rw [h₁,h₂,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,
    abs_mul,abs_of_pos Real.pi_pos]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem gain_input (hn : ∀ v, 0 ≤ phys g v) (hm : ∀ v, 0 ≤ phys h v) (v) :
    |GainV (phys g) v - GainV (phys h) v| ≤
      (2*velocityMass+4) * size (g-h) * (size g + size h) := by
  refine (gain_scaled hn hm).trans ((norm_sub_le_norm_sub_add_norm_sub _ (avg h g v v) _).trans ?_)
  rw [avg_swap h g v v,mul_add]
  exact add_le_add (by rw [avg_swap g h v v]; exact avg_input _ _ _ _ _) (avg_input _ _ _ _ _)

theorem gain_velocity (hn : ∀ v, 0 ≤ phys g v) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |GainV (phys g) v - GainV (phys g) w| ≤
      2 * gainFactor R * size g^2 * Real.sqrt ‖v-w‖ := by
  refine (gain_scaled hn hn).trans ((norm_sub_le_norm_sub_add_norm_sub _ (avg g g w v) _).trans ?_)
  have ht := avg_velocity g g v w v hv
  refine (add_le_add ht ?_).trans_eq (b := gainFactor R * (size g * size g) * Real.sqrt ‖v-w‖ +
    gainFactor R * (size g * size g) * Real.sqrt ‖v-w‖) (by ring)
  rw [avg_swap g g w v]
  exact avg_velocity g g v w w hw

theorem freq_input (g h : Y) (hv : ‖v‖ ≤ R) :
    |frequency8 (phys g) v - frequency8 (phys h) v| ≤
      (1+R) * (Real.sqrt velocityMass * size (g-h)) := by
  have ht : 0 ≤ R := (norm_nonneg _).trans hv
  have hi : Integrable (fun p => E p * |phys (g-h) p|) := by
    have hh := test_integrable (φ := E) (C := 1) (by unfold E; fun_prop) (fun p => by
      rw [abs_of_pos (E_pos _),one_mul,sq]
      exact le_mul_of_one_le_right (E_pos _).le (one_le_E _)) (g-h)
    simpa only [abs_mul,abs_of_pos (E_pos _)] using hh.abs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_L1 (g-h)) (by positivity : 0 ≤ 1+R))
  rw [frequency8,frequency8,← integral_sub (frequency_integrable _ _) (frequency_integrable _ _),
    ← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [] with p
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (norm_nonneg _),phys_sub,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le v p,norm_le_E p, mul_le_mul_of_nonneg_left (one_le_E p) ht]) (abs_nonneg _)

theorem freq_velocity (hn : ∀ v, 0 ≤ phys g v) (v w) :
    |frequency8 (phys g) v - frequency8 (phys g) w| ≤ ‖v-w‖ * density g := by
  rw [frequency8,frequency8,← integral_sub (frequency_integrable _ _) (frequency_integrable _ _),
    density,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((mass_integrable _).const_mul _)
  filter_upwards [] with p
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _)]
  apply mul_le_mul_of_nonneg_right _ (hn p)
  simpa using abs_norm_sub_norm_le (v-p) (w-p)

def incrementCost (B R : ℝ) :=
  (2*velocityMass+4)*timeCost B*(2*(B*Real.sqrt velocityMass)) +
    2*gainFactor R*(B*Real.sqrt velocityMass)^2 +
    (1+R)*(Real.sqrt velocityMass * timeCost B) +
    Real.sqrt (2*R) * (B*velocityMass)

theorem incrementCost_nn (hb : 0 ≤ B) (hr : 0 ≤ R) : 0 ≤ incrementCost B R := by
  have := velocityMass_nonneg
  unfold incrementCost timeCost gainFactor
  positivity

theorem Profile.source_increment {F : Path} {m : ℝ} (hf : Profile m F)
    (hb : ‖F‖ ≤ B) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (x y : ℝ) :
    |GainV (phys (F x)) v - GainV (phys (F y)) w| +
      |frequency8 (phys (F x)) v - frequency8 (phys (F y)) w| ≤
        incrementCost B R * Real.sqrt (|x-y| + ‖v-w‖) := by
  have hr := (norm_nonneg _).trans hv
  have hB := (norm_nonneg _).trans hb
  have hm := velocityMass_nonneg
  have ht : 0 ≤ timeCost B := Real.sqrt_nonneg _
  have hq : 0 ≤ gainFactor R := by unfold gainFactor; positivity
  let d := Real.sqrt (|x-y|+‖v-w‖)
  have hx : Real.sqrt |x-y| ≤ d := Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg _))
  have hw' : Real.sqrt ‖v-w‖ ≤ d := Real.sqrt_le_sqrt (le_add_of_nonneg_left (abs_nonneg _))
  have hh : ‖v-w‖ ≤ Real.sqrt (2*R) * d := by
    rw [← Real.mul_self_sqrt (norm_nonneg (v-w))]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith [norm_sub_le v w])) hw'
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hg (z) := (size_bound (F z)).trans (mul_le_mul_of_nonneg_right
    ((F.norm_coe_le_norm z).trans hb) (Real.sqrt_nonneg _))
  have hi := (hf.toEquation.increment_size hb x y).trans (mul_le_mul_of_nonneg_left hx ht)
  have hd : density (F y) ≤ B*velocityMass := by
    simpa only [moment,pow_zero,one_mul,density] using
      (hf.moment_le 0 (by decide) y).trans (mul_le_mul_of_nonneg_right hb hm)
  have h₁ := (gain_input (hf.nonneg x) (hf.nonneg y) v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*velocityMass+4))
      (add_le_add (hg x) (hg y)) (add_nonneg (size_nn _) (size_nn _))
      (by unfold d; positivity))
  have h₂ := (gain_velocity (hf.nonneg y) hv hw).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nn _) (hg y) 2)
      (by positivity : 0 ≤ 2*gainFactor R)) hw' (Real.sqrt_nonneg _) (by positivity))
  have h₃ := (freq_input (F x) (F y) hv).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)) (by positivity))
  have h₄ := (freq_velocity (hf.nonneg y) v w).trans
    (mul_le_mul hh hd (integral_nonneg (hf.nonneg y)) (by unfold d; positivity))
  unfold incrementCost
  unfold d at *
  linarith only [h₁,h₂,h₃,h₄,abs_sub_le (GainV (phys (F x)) v) (GainV (phys (F y)) v)
    (GainV (phys (F y)) w),abs_sub_le (frequency8 (phys (F x)) v) (frequency8 (phys (F y)) v)
      (frequency8 (phys (F y)) w)]

end Shock

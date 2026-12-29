import Shock.Flux

/-! Uniform lower moment estimates prior to any family bound. -/
noncomputable section
open MeasureTheory Filter Set HardSpheres
namespace Shock

variable {m : ℝ} {g : Y}

theorem Profile.lower_bounds {F : Path} (h : Profile m F) (x : ℝ) :
    5/8 ≤ density (F x) ∧ 1 ≤ moment 1 (F x) ∧ 20 ≤ moment 4 (F x) := by
  have hf := h.toSigned.fluxes x
  refine ⟨hf.density_floor (h.nonneg x),?_,?_⟩
  · refine (speed_lower m).trans ?_
    rw [← hf.mass]
    apply integral_mono (axial_integrable _) (moment_integrable 1 (by decide) _)
    intro v
    simp only [pow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_axial_le_norm v)) (h.nonneg x v)
  · apply le_of_mul_le_mul_left _ (pressure_pos m)
    refine le_trans ?_ (hf.fourth_bound (h.nonneg x))
    unfold pressure heat
    have hs : 5/3 ≤ speed m ^ 2 := by nlinarith [speed_sq m, le_max_left (1:ℝ) m]
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/3+5) (add_le_add_left hs 5) 2)
      (sq_nonneg (speed m))
    nlinarith only [hb,hs]

theorem Profile.moment_le {F : Path} (h : Profile m F) (k : ℕ) (hk : k ≤ 4) (x : ℝ) :
    moment k (F x) ≤ ‖F‖ * velocityMass := by
  rw [moment,velocityMass,← integral_const_mul]
  apply integral_mono (moment_integrable k hk _) ((integrable_inv_E_pow 2 le_rfl).const_mul _)
  intro v
  have hn : ‖v‖^k ≤ E v^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) k).trans ?_
    simpa only [show 4 = 2*2 from rfl,pow_mul,bracket_sq] using pow_le_pow_right₀ (one_le_bracket v) hk
  apply (le_mul_inv_iff₀ (pow_pos (E_pos _) _)).mpr
  have hw := (phys_bound (F x) v).trans (F.norm_coe_le_norm x)
  rw [abs_of_nonneg (h.nonneg x v),W] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hn
    (mul_nonneg (h.nonneg x v) (sq_nonneg (E v)))]

end Shock

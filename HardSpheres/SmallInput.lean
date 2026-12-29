import HardSpheres.ChartIntegral
import HardSpheres.CollisionBounds
import HardSpheres.CarlemanBridge

/-! Geometry of the region where one child has a small Japanese bracket. -/
noncomputable section
open MeasureTheory
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
open scoped RealInnerProductSpace

namespace HardSpheres

def smallPlaneCoefficient : ℝ := (255 / 256 : ℝ) * (127 / 128 : ℝ) ^ 2

theorem small_input_norm (v p : V) (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v) :
    ‖p‖ ≤ Real.sqrt (E v) / 256 := by
  have hs := Real.sq_sqrt (E_pos v).le
  have hn := Real.sqrt_nonneg (E v)
  change 1 + ‖p‖ ^ 2 ≤ (1 / 256 : ℝ) ^ 2 * E v at hp
  nlinarith [norm_nonneg p]

theorem small_input_distance (v p : V) (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v) :
    (127 / 128 : ℝ) * Real.sqrt (E v) ≤ ‖v - p‖ := by
  have hs := Real.sq_sqrt (E_pos v).le
  have hn := Real.sqrt_nonneg (E v)
  have hpn := small_input_norm v p hp
  have hv : (255 / 256 : ℝ) * Real.sqrt (E v) ≤ ‖v‖ := by
    change 1 + ‖p‖ ^ 2 ≤ (1 / 256 : ℝ) ^ 2 * E v at hp
    have hev : E v = 1 + ‖v‖ ^ 2 := rfl
    nlinarith [norm_nonneg v, sq_nonneg ‖p‖]
  have ht : ‖v‖ ≤ ‖v - p‖ + ‖p‖ := by
    convert norm_add_le (v - p) p using 1
    rw [sub_add_cancel]
  linarith

theorem plane_energy_identity (v p ξ : V) (hplane : inner ℝ (v - p) (ξ - v) = 0) :
    E ξ = E v + ‖ξ - v‖ ^ 2 + 2 * inner ℝ p (ξ - v) := by
  have h := norm_add_sq_real v (ξ - v)
  rw [add_sub_cancel] at h
  rw [inner_sub_left] at hplane
  unfold E
  linarith

theorem small_input_plane_energy (v p ξ : V)
    (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v)
    (hplane : inner ℝ (v - p) (ξ - v) = 0) :
    (255 / 256 : ℝ) * (E v + ‖ξ - v‖ ^ 2) ≤ E ξ := by
  have hs := Real.sq_sqrt (E_pos v).le
  have hpn := small_input_norm v p hp
  have hc : 2 * Real.sqrt (E v) * ‖ξ - v‖ ≤ E v + ‖ξ - v‖ ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (E v) - ‖ξ - v‖)]
  have hc' := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (1 / 256 : ℝ))
  have hp' := mul_le_mul_of_nonneg_right hpn (norm_nonneg (ξ - v))
  have hi := (abs_le.mp (abs_real_inner_le_norm p (ξ - v))).1
  have he := plane_energy_identity v p ξ hplane
  linarith

theorem small_input_plane_energy_scaled (v p ξ : V)
    (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v)
    (hplane : inner ℝ (v - p) (ξ - v) = 0) :
    smallPlaneCoefficient * E v * (1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2) ≤ E ξ := by
  have hdist := small_input_distance v p hp
  have hroot := Real.sqrt_pos.mpr (E_pos v)
  have hs : 0 < ‖v - p‖ := lt_of_lt_of_le (by positivity) hdist
  have hsq : (127 / 128 : ℝ) ^ 2 * E v ≤ ‖v - p‖ ^ 2 := by
    nlinarith [Real.sq_sqrt (E_pos v).le]
  have he := small_input_plane_energy v p ξ hp hplane
  have hpoly : (127 / 128 : ℝ) ^ 2 * E v *
      (1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2) ≤ E v + ‖ξ - v‖ ^ 2 := by
    apply (le_of_mul_le_mul_right ?_ (pow_pos hs 2))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg ‖ξ - v‖) (sub_nonneg.mpr hsq),
      mul_nonneg (E_pos v).le (sq_nonneg ‖v - p‖)]
  have h := mul_le_mul_of_nonneg_left hpoly (by norm_num : 0 ≤ (255 / 256 : ℝ))
  unfold smallPlaneCoefficient
  linarith

/-- The two symmetric small-child regions leave a strict margin below `15/16`. -/
theorem small_input_coefficient_strict :
    (2 / 3 : ℝ) / smallPlaneCoefficient ^ 4 < 15 / 16 := by
  norm_num [smallPlaneCoefficient]

theorem small_input_weight_bound {M : ℝ} {g : V → ℝ}
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v p ξ : V)
    (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v)
    (hplane : inner ℝ (v - p) (ξ - v) = 0) :
    W v * g ξ ≤ (M / smallPlaneCoefficient ^ 4) *
      ((1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4)⁻¹ := by
  have hC : 0 < smallPlaneCoefficient := by norm_num [smallPlaneCoefficient]
  have hD : 0 < 1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2 := by positivity
  have hE := small_input_plane_energy_scaled v p ξ hp hplane
  have hW : smallPlaneCoefficient ^ 4 * W v *
      (1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4 ≤ W ξ := by
    unfold W
    simpa only [mul_pow] using pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hC.le (E_pos v).le) hD.le) hE 4
  have hb : W v * g ξ ≤ M /
      (smallPlaneCoefficient ^ 4 * (1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4) := by
    apply (le_div_iff₀ (mul_pos (pow_pos hC 4) (pow_pos hD 4))).mpr
    calc
      _ = (smallPlaneCoefficient ^ 4 * W v *
          (1 + ‖ξ - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4) * g ξ := by ring
      _ ≤ W ξ * g ξ := mul_le_mul_of_nonneg_right hW (hg ξ).1
      _ ≤ M := (hg ξ).2
  simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using hb

theorem small_input_plane_integrable {M : ℝ} (_hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v p : V)
    (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v) (hn : normal v p ≠ 0) :
    Integrable (fun ab : ℝ × ℝ => W v * g (chart v p ab.1 ab.2))
      ((volume : Measure ℝ).prod volume) := by
  have hchart : Measurable (fun ab : ℝ × ℝ => chart v p ab.1 ab.2) := by
    have hslice := (ChartKernel.measurable_point v).comp (measurable_prodMk_left (x := p) (β := ℝ × ℝ))
    exact hslice
  apply ((chart_relative_weight_integrable v p hn).const_mul
    (M / smallPlaneCoefficient ^ 4)).mono' (measurable_const.mul (hm.comp hchart)).aestronglyMeasurable
  filter_upwards [] with ab
  change ‖W v * g (chart v p ab.1 ab.2)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (W_pos v).le (hg _).1)]
  exact small_input_weight_bound hg v p _ hp (chart_on_plane v p ab.1 ab.2 hn)

theorem small_input_plane_integral_le {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v p : V)
    (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v) (hn : normal v p ≠ 0) :
    ‖normal v p‖⁻¹ *
      (∫ ab : ℝ × ℝ, W v * g (chart v p ab.1 ab.2)
        ∂((volume : Measure ℝ).prod volume)) ≤
      (M / smallPlaneCoefficient ^ 4) * (Real.pi * ‖v - p‖ / 3) := by
  have h := integral_mono (small_input_plane_integrable hM hm hg v p hp hn)
    ((chart_relative_weight_integrable v p hn).const_mul (M / smallPlaneCoefficient ^ 4))
    (fun ab => small_input_weight_bound hg v p _ hp (chart_on_plane v p ab.1 ab.2 hn))
  rw [integral_const_mul (M / smallPlaneCoefficient ^ 4)] at h
  have hc := chart_relative_weight_integral v p hn
  rw [← integral_prod _ (chart_relative_weight_integrable v p hn)] at hc
  calc
    _ ≤ ‖normal v p‖⁻¹ * ((M / smallPlaneCoefficient ^ 4) *
        ∫ ab : ℝ × ℝ, ((1 + ‖chart v p ab.1 ab.2 - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4)⁻¹
          ∂((volume : Measure ℝ).prod volume)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
    _ = (M / smallPlaneCoefficient ^ 4) *
        (‖normal v p‖⁻¹ * ∫ ab : ℝ × ℝ,
          ((1 + ‖chart v p ab.1 ab.2 - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4)⁻¹
            ∂((volume : Measure ℝ).prod volume)) := by ring
    _ = _ := by rw [hc]

end HardSpheres

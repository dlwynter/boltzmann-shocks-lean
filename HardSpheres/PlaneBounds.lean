import HardSpheres.ChartMeasure
import HardSpheres.GainRegion

/-! Bounds for the actual restricted chart law, including the zero-normal case. -/
noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.PlaneChart
open scoped ENNReal

namespace HardSpheres

theorem planeCost_small {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v p : V) (A : Set (V × V))
    (hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v) (hn : normal v p ≠ 0) :
    planeCost g v A p ≤ ENNReal.ofReal
      ((M / smallPlaneCoefficient ^ 4) * (Real.pi * ‖v - p‖ / 3)) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (small_input_plane_integral_le hM hm hg v p hp hn))
  rw [planeCost, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal (small_input_plane_integrable hM hm hg v p hp hn)
      (Filter.Eventually.of_forall (fun ab => mul_nonneg (W_pos v).le (hg _).1))]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ab
  dsimp only
  rw [ENNReal.ofReal_mul (W_pos v).le, mul_comm (ENNReal.ofReal (W v))]
  apply mul_le_mul_right
  simp only [Set.indicator]
  split <;> simp

theorem rectangle_area {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (t : ℝ) :
    ((volume : Measure ℝ).prod volume) (Icc (-a) a ×ˢ Icc (t - b) (t + b)) =
      ENNReal.ofReal (4 * a * b) := by
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem planeCost_rectangle {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ}
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v p : V)
    (hp : ¬ E p ≤ (1 / 256 : ℝ) ^ 2 * E v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrect : ∀ α β, gainScore v (chart v p α β) ≤ gainScore v p →
      |α| ≤ a ∧ |β - tangentOrigin v p| ≤ b) :
    planeCost g v (gainRegion v) p ≤ ENNReal.ofReal
      (‖normal v p‖⁻¹ * (M * 256 ^ 8 * (4 * a * b))) := by
  rw [planeCost, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ M * 256 ^ 8),
    ← rectangle_area ha hb (tangentOrigin v p),
    ← lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc)]
  apply mul_le_mul_right
  apply lintegral_mono
  rintro ⟨α,β⟩
  dsimp only
  by_cases h : (p, chart v p α β) ∈ gainRegion v
  · obtain ⟨hξ,hs⟩ := Or.resolve_left h hp
    obtain ⟨hα,hβ⟩ := hrect α β hs
    have hr : (α,β) ∈ Icc (-a) a ×ˢ Icc (tangentOrigin v p - b) (tangentOrigin v p + b) := by
      rw [abs_le] at hβ
      exact ⟨abs_le.mp hα, by change _ ≤ β ∧ β ≤ _; constructor <;> linarith⟩
    rw [indicator_of_mem h, indicator_of_mem hr, mul_comm, ← ENNReal.ofReal_mul (W_pos v).le]
    exact ENNReal.ofReal_le_ofReal (large_input_weight_bound hg v _ hξ)
  · rw [indicator_of_notMem h, mul_zero]
    exact bot_le

def gainFluxConstant : ℝ := 8 * 256 ^ 8 * gainScale ^ 3

theorem gainFluxConstant_pos : 0 < gainFluxConstant := by
  have := gainScale_pos
  unfold gainFluxConstant
  positivity

theorem small_cost_arithmetic {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) :
    2 / Real.pi * ((M / smallPlaneCoefficient ^ 4) * (Real.pi * s / 3)) ≤
      M * (15 / 16 * s) := by
  calc
    _ = M * ((2 / 3) / smallPlaneCoefficient ^ 4 * s) := by
      have h := Real.pi_pos
      have hc : 0 < smallPlaneCoefficient := by norm_num [smallPlaneCoefficient]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right small_input_coefficient_strict.le hs) hM

theorem thin_cost_arithmetic {M s b : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hb : 0 < b) (ht : s ≤ 2 * b) :
    2 / Real.pi * (b⁻¹ * (M * 256 ^ 8 * (4 * (s / gainScale) * s))) ≤
      M * (15 / 16 * s) := by
  have hπ : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hd := gainScale_pos
  refine (mul_le_of_le_one_left (by positivity) hπ).trans ?_
  rw [inv_mul_le_iff₀ hb]
  unfold gainScale
  nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hM hs), mul_nonneg (mul_nonneg hM hs) hb.le]

theorem wide_cost_arithmetic {M s b l : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hb : 0 < b) (ht : s ≤ gainScale * l) :
    2 / Real.pi * (b⁻¹ * (M * 256 ^ 8 * (4 * (b * gainScale) * (s * gainScale)))) ≤
      M * (gainFluxConstant * l) := by
  have hπ : 2 / Real.pi ≤ 2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  have hd := gainScale_pos
  refine (mul_le_mul_of_nonneg_right hπ (by positivity)).trans ?_
  calc
    _ = M * (8 * 256 ^ 8 * gainScale ^ 2 * s) := by field_simp; ring
    _ ≤ M * (8 * 256 ^ 8 * gainScale ^ 2 * (gainScale * l)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hM
    _ = _ := by unfold gainFluxConstant; ring

def fluxSpeed (v p : V) : ℝ :=
  if (1 / 256 : ℝ) ^ 2 * E v ≤ E p then axialDist v p else 0

theorem fluxSpeed_nonneg (v p : V) : 0 ≤ fluxSpeed v p := by
  unfold fluxSpeed axialDist
  split <;> positivity

theorem normalized_planeCost_le {M : ℝ} (hM : 0 ≤ M) {g : V → ℝ} (hm : Measurable g)
    (hg : ∀ w, 0 ≤ g w ∧ W w * g w ≤ M) (v p : V) :
    ENNReal.ofReal (2 / Real.pi) * planeCost g v (gainRegion v) p ≤
      ENNReal.ofReal (M * (15 / 16 * ‖v - p‖ + gainFluxConstant * fluxSpeed v p)) := by
  by_cases hn : normal v p = 0
  · simp [planeCost, hn]
  have hbound {r : ℝ} (hr : planeCost g v (gainRegion v) p ≤ ENNReal.ofReal r)
      (h : 2 / Real.pi * r ≤ M * (15 / 16 * ‖v - p‖ + gainFluxConstant * fluxSpeed v p)) :
      ENNReal.ofReal (2 / Real.pi) * planeCost g v (gainRegion v) p ≤
        ENNReal.ofReal (M * (15 / 16 * ‖v - p‖ + gainFluxConstant * fluxSpeed v p)) := by
    refine (mul_le_mul_right hr _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Real.pi)]
    exact ENNReal.ofReal_le_ofReal h
  have hfreq : M * (15 / 16 * ‖v - p‖) ≤
      M * (15 / 16 * ‖v - p‖ + gainFluxConstant * fluxSpeed v p) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg gainFluxConstant_pos.le (fluxSpeed_nonneg v p))) hM
  by_cases hp : E p ≤ (1 / 256 : ℝ) ^ 2 * E v
  · exact hbound (planeCost_small hM hm hg v p _ hp hn)
      ((small_cost_arithmetic hM (norm_nonneg _)).trans hfreq)
  have hd := gainScale_pos
  have hb := norm_pos_iff.mpr hn
  rcases le_total (gainScale * axialDist v p) ‖v - p‖ with ht|ht
  · exact hbound (planeCost_rectangle hM hg v p hp (by positivity) (norm_nonneg _)
      (fun α β => thin_rectangle v p α β hn ht))
      ((thin_cost_arithmetic hM (norm_nonneg _) hb (transverse_lower v p ht)).trans hfreq)
  · apply hbound (planeCost_rectangle hM hg v p hp (by positivity) (by positivity)
      (fun α β => wide_rectangle v p α β hn))
    refine (wide_cost_arithmetic hM (norm_nonneg _) hb ht).trans ?_
    rw [fluxSpeed, ite_eq_left (le_of_not_ge hp)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM

end HardSpheres

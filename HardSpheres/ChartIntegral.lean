import HardSpheres.PlaneIntegral
import HardSpheres.PlaneGeometry
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Exact plane weight in the actual two coordinates of the Carleman chart. -/
noncomputable section
open MeasureTheory
open OAI.BoltzmannNonuniqueness.PlaneChart

namespace HardSpheres

def planeCoords : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem planeCoords_norm_sq (p : ℝ × ℝ) : ‖planeCoords p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp [planeCoords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem planeCoords_measurePreserving :
    MeasurePreserving planeCoords ((volume : Measure ℝ).prod volume) (volume : Measure Plane) := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

theorem integrable_cartesian_plane_weight {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ => ((1 + (p.1 ^ 2 + p.2 ^ 2) / s ^ 2) ^ 4)⁻¹)
      ((volume : Measure ℝ).prod volume) := by
  have hi := (planeCoords_measurePreserving.integrable_comp_emb planeCoords.measurableEmbedding).mpr
    (integrable_plane_weight_scaled hs)
  simpa only [Function.comp_def, planeCoords_norm_sq] using hi

theorem integral_cartesian_plane_weight {s : ℝ} (hs : 0 < s) :
    (∫ p : ℝ × ℝ, ((1 + (p.1 ^ 2 + p.2 ^ 2) / s ^ 2) ^ 4)⁻¹
      ∂((volume : Measure ℝ).prod volume)) = Real.pi * s ^ 2 / 3 := by
  have hi := planeCoords_measurePreserving.integral_comp planeCoords.measurableEmbedding
    (fun u : Plane => ((1 + ‖u‖ ^ 2 / s ^ 2) ^ 4)⁻¹)
  simpa only [planeCoords_norm_sq, integral_plane_weight_scaled hs] using hi

theorem integral_cartesian_plane_weight_iterated {s : ℝ} (hs : 0 < s) :
    (∫ α : ℝ, ∫ β : ℝ, ((1 + (α ^ 2 + β ^ 2) / s ^ 2) ^ 4)⁻¹) =
      Real.pi * s ^ 2 / 3 := by
  rw [← integral_prod _ (integrable_cartesian_plane_weight hs)]
  exact integral_cartesian_plane_weight hs

theorem integrable_anisotropic_plane_weight {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (β₀ : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      ((1 + ((s / b * p.1) ^ 2 + (p.2 - β₀) ^ 2) / s ^ 2) ^ 4)⁻¹)
      ((volume : Measure ℝ).prod volume) := by
  have hc : s / b ≠ 0 := (div_pos hs hb).ne'
  have hi := integrable_cartesian_plane_weight hs
  apply (integrable_prod_iff (by fun_prop)).mpr
  constructor
  · have hae := ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae
      hi.prod_right_ae)
    filter_upwards [hae] with α hα
    exact hα.comp_sub_right β₀
  · have ho := hi.integral_prod_left.comp_mul_left' hc
    apply ho.congr
    filter_upwards [] with α
    have hn (β : ℝ) :
        ‖((1 + ((s / b * α) ^ 2 + (β - β₀) ^ 2) / s ^ 2) ^ 4)⁻¹‖ =
          ((1 + ((s / b * α) ^ 2 + (β - β₀) ^ 2) / s ^ 2) ^ 4)⁻¹ :=
      Real.norm_of_nonneg (by positivity)
    simp_rw [hn]
    exact (integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun β : ℝ => ((1 + ((s / b * α) ^ 2 + β ^ 2) / s ^ 2) ^ 4)⁻¹) β₀).symm

theorem integral_anisotropic_plane_weight {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (β₀ : ℝ) :
    (∫ α : ℝ, ∫ β : ℝ,
      ((1 + ((s / b * α) ^ 2 + (β - β₀) ^ 2) / s ^ 2) ^ 4)⁻¹) =
        Real.pi * b * s / 3 := by
  have ht (α : ℝ) :
      (∫ β : ℝ, ((1 + ((s / b * α) ^ 2 + (β - β₀) ^ 2) / s ^ 2) ^ 4)⁻¹) =
        ∫ β : ℝ, ((1 + ((s / b * α) ^ 2 + β ^ 2) / s ^ 2) ^ 4)⁻¹ :=
    integral_sub_right_eq_self
      (fun β : ℝ => ((1 + ((s / b * α) ^ 2 + β ^ 2) / s ^ 2) ^ 4)⁻¹) β₀
  simp_rw [ht]
  rw [Measure.integral_comp_mul_left
    (fun α : ℝ => ∫ β : ℝ, ((1 + (α ^ 2 + β ^ 2) / s ^ 2) ^ 4)⁻¹) (s / b)]
  rw [integral_cartesian_plane_weight_iterated hs, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (div_pos hs hb))]
  field_simp

/-- The graph Jacobian exactly cancels the small transverse normal.
The resulting coefficient is uniform as long as the normal is nonzero. -/
theorem chart_relative_weight_integral (v p : V) (hn : normal v p ≠ 0) :
    ‖normal v p‖⁻¹ *
      (∫ α : ℝ, ∫ β : ℝ,
        ((1 + ‖chart v p α β - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4)⁻¹) =
          Real.pi * ‖v - p‖ / 3 := by
  have hb : 0 < ‖normal v p‖ := norm_pos_iff.mpr hn
  have hs : 0 < ‖v - p‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hn
    rw [normal, h]
    rfl
  simp_rw [chart_displacement_scaled v p _ _ hn]
  rw [integral_anisotropic_plane_weight hs hb]
  field_simp

theorem chart_relative_weight_integrable (v p : V) (hn : normal v p ≠ 0) :
    Integrable (fun ab : ℝ × ℝ =>
      ((1 + ‖chart v p ab.1 ab.2 - v‖ ^ 2 / ‖v - p‖ ^ 2) ^ 4)⁻¹)
      ((volume : Measure ℝ).prod volume) := by
  have hb : 0 < ‖normal v p‖ := norm_pos_iff.mpr hn
  have hs : 0 < ‖v - p‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hn
    rw [normal, h]
    rfl
  simpa only [chart_displacement_scaled v p _ _ hn] using
    integrable_anisotropic_plane_weight hs hb (tangentOrigin v p)

end HardSpheres

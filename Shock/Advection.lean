import Shock.Bilinear

/-! Multiplication by the normal velocity and control of grazing increments. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


theorem drift_control (g : Y) (v) : |drift v*g.val v| ≤ |g.val v| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (drift_le v)

def advect : Y →L[ℝ] Shock.Z := by
  let a (g : Y) : Shock.Z := ⟨⟨fun v => drift v * g.val v,
    continuous_drift.mul (map_continuous _)⟩,by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty g.val))
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact drift_control g v⟩
  let L : Y →ₗ[ℝ] Shock.Z := {
    toFun := a
    map_add' := fun g h => weighted_ext fun v => mul_add _ _ _
    map_smul' := fun s g => weighted_ext fun v => mul_left_comm (drift v) s (g.val v) }
  exact L.mkContinuous 1 (fun g => by
    rw [one_mul]
    exact norm_of_coord (g := normalize (a g)) (norm_nonneg _)
      (fun v => (drift_control g v).trans (coord_le _ _)))

theorem advect_coord (g : Y) (v) : (advect g).val v = drift v * g.val v := rfl
theorem advect_source (g : Y) (v) : source (advect g) v = axial v * phys g v := by
  rw [source,advect_coord,drift,phys]; have := bracket_pos v; field_simp
theorem advect_bound (g : Y) : ‖advect g‖ ≤ ‖g‖ :=
  norm_of_coord (g := normalize (advect g)) (norm_nonneg _)
    (fun v => (drift_control g v).trans (coord_le _ _))

theorem advect_point (g : Y) (v) : E v^3 * |axial v * phys g v| ≤ ‖advect g‖ := by
  refine le_trans ?_ (coord_le (advect g) v)
  rw [advect_coord,← weighted_phys,drift,div_mul_eq_mul_div,abs_div,abs_of_pos (bracket_pos v),
    mul_left_comm (axial v),abs_mul (W v),abs_of_pos (W_pos v),le_div_iff₀ (bracket_pos v)]
  have ht : bracket v ≤ E v := by nlinarith [bracket_sq v,one_le_bracket v]
  unfold W
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ E v^3 * |axial v * phys g v| by
    have := E_pos v; positivity)]

theorem advect_size {F : Path} {B D : ℝ} (hb : ‖F‖ ≤ B)
    (hD : ∀ x y, ‖advect (F x - F y)‖ ≤ D*|x-y|) (x y : ℝ) :
    size (F x - F y) ≤ Real.sqrt (((2*B)^2+D^2)*Real.pi^3) * Real.sqrt |x-y| := by
  have h₁ (v) : E v^3 * |phys (F x - F y) v| ≤ 2*B := by
    have h := (phys_bound (F x - F y) v).trans (norm_sub_le _ _)
    refine le_trans ?_ (h.trans ?_)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_E v) (by decide : 3 ≤ 4)) (abs_nonneg _)
    linarith [F.norm_coe_le_norm x,F.norm_coe_le_norm y]
  by_cases he : x = y
  · subst y
    unfold size sizeFn
    simp_rw [phys_sub,sub_self]
    simp
  obtain ⟨hi,hu⟩ := grazing_integral (abs_pos.mpr (sub_ne_zero.mpr he))
  have ht := integral_mono (size_int (F x - F y)) (hi.const_mul ((2*B)^2+D^2))
    (fun v => grazing_majorant (abs_pos.mpr (sub_ne_zero.mpr he)) v (h₁ v)
      ((advect_point _ _).trans (hD x y)))
  rw [integral_const_mul,hu,← mul_assoc] at ht
  exact (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_mul (by positivity) _)
end Shock


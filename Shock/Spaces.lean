import HardSpheres.Moments
import Shock.Weighted

/-! Weighted velocity coordinates for stationary plane waves. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open scoped ZeroAtInfty
namespace Shock

abbrev Y := Weighted
abbrev Z := Weighted
abbrev Path := BoundedContinuousFunction ℝ Y
abbrev Deviation := C₀(ℝ, Y)

theorem continuous_coord : Continuous (fun p : C₀(V, ℝ) × V => p.1 p.2) :=
  (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_fst).eval continuous_snd

def phys (g : Y) (v : V) := g.val v / W v
def bracket (v : V) := Real.sqrt (E v)
def source (g : Z) (v : V) := g.val v * bracket v / W v

@[simp] theorem weighted_phys (g : Y) (v : V) : W v * phys g v = g.val v :=
  mul_div_cancel₀ _ (W_pos v).ne'

@[simp] theorem phys_sub (f g : Y) (v : V) : phys (f - g) v = phys f v - phys g v :=
  sub_div _ _ _

theorem coord_le (g : Weighted) (v : V) : |g.val v| ≤ ‖g‖ := by
  rw [← Real.norm_eq_abs]
  exact g.val.toBCF.norm_coe_le_norm v

theorem weighted_abs (g : Y) (v : V) : W v * |phys g v| = |g.val v| := by
  rw [← weighted_phys g v, abs_mul, abs_of_pos (W_pos v)]

theorem phys_bound (g : Y) (v : V) : W v * |phys g v| ≤ ‖g‖ :=
  (weighted_abs g v).trans_le (coord_le _ _)

theorem coord_dist (f g : Weighted) (v : V) :
    |f.val v - g.val v| ≤ dist f g := by
  rw [dist_eq_norm f g]
  exact coord_le (f - g) v

theorem dist_le_coord {f g : Weighted} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, |f.val v - g.val v| ≤ b) : dist f g ≤ b := by
  rw [dist_eq_norm f g]
  change ‖(f - g).val.toBCF‖ ≤ b
  exact (BoundedContinuousFunction.norm_le hb).mpr fun v => by
    rw [Real.norm_eq_abs]
    exact h v

theorem continuous_weighted :
    Continuous (fun p : Weighted × V => p.1.val p.2) :=
  continuous_coord

theorem continuous_phys : Continuous (fun p : Y × V => phys p.1 p.2) :=
  continuous_weighted.div (by unfold W E; fun_prop) (fun _ => (W_pos _).ne')

@[fun_prop] theorem phys_continuous (f : Y) : Continuous (phys f) :=
  continuous_phys.comp (continuous_const.prodMk continuous_id)

@[fun_prop] theorem phys_continuous_left (v : V) : Continuous (fun f : Y => phys f v) :=
  continuous_phys.comp (continuous_id.prodMk continuous_const)

/-- In particular no integrability of the fourth moment needs to be postulated. -/
theorem test_bound {φ : V → ℝ} {C : ℝ} (h : ∀ v, |φ v| ≤ C * E v ^ 2)
    (g : Y) (v : V) : ‖φ v * phys g v‖ ≤ C * ‖g‖ * (E v ^ 2)⁻¹ := by
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h v)) (pow_pos (E_pos v) _)
  rw [Real.norm_eq_abs, abs_mul, le_mul_inv_iff₀ (pow_pos (E_pos _) _)]
  have ha := mul_le_mul_of_nonneg_right (h v) (abs_nonneg (phys g v))
  have hb := mul_le_mul_of_nonneg_left (phys_bound g v) hc
  unfold W at hb
  linarith only [hb, mul_le_mul_of_nonneg_right ha (sq_nonneg (E v))]

theorem test_integrable {φ : V → ℝ} {C : ℝ} (hm : Measurable φ)
    (h : ∀ v, |φ v| ≤ C * E v ^ 2) (g : Y) : Integrable (fun v => φ v * phys g v) := by
  exact ((integrable_inv_E_pow 2 le_rfl).const_mul (C * ‖g‖)).mono'
    (hm.mul (phys_continuous g).measurable).aestronglyMeasurable
    (Eventually.of_forall (test_bound h g))

/-- Linear observables, including the flux and the phase, are continuous in the
weighted norm on signed perturbations. -/
def testCLM (φ : V → ℝ) {C : ℝ} (hm : Measurable φ) (h : ∀ v, |φ v| ≤ C * E v ^ 2) :
    Y →L[ℝ] ℝ := by
  let L : Y →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ v, φ v * phys f v
    map_add' := by
      intro f g
      have ha (v : V) : phys (f+g) v = phys f v + phys g v := add_div _ _ _
      simp only [ha, mul_add, integral_add (test_integrable hm h f) (test_integrable hm h g)]
    map_smul' := by
      intro c f
      have ha (v : V) : φ v * phys (c • f) v = c * (φ v * phys f v) := by
        change φ v * (c * f.val v / W v) = _
        unfold phys
        ring
      simp only [ha, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Y) (F := ℝ) L (C * ∫ v : V, (E v ^ 2)⁻¹) ?_
  intro g
  have ht := norm_integral_le_of_norm_le
    ((integrable_inv_E_pow 2 le_rfl).const_mul (C * ‖g‖)) (Eventually.of_forall (test_bound h g))
  rw [integral_const_mul, mul_right_comm] at ht
  exact ht

end Shock

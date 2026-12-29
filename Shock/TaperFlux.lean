import Shock.Centered

/-! Estimate the signed flux of the tapered test by subtracting the mass
and energy invariants before taking absolute values. -/
noncomputable section
open MeasureTheory Set HardSpheres
namespace Shock

private lemma taper_remainder_scalar {a b z r X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : |z| ≤ a) (hr : |a-b| ≤ r)
    (h₁ : 2*a^3 - 262144*|z| *a^2 ≤ X) (h₂ : X ≤ 2*a^3) :
    |z*X - 3*b*(z*a^2) + b^3*z| ≤ 5000000*(r^4 + b^2*(z*z)) := by
  have h0 : 0 ≤ r := (abs_nonneg _).trans hr
  have hu : a^2*z^2 ≤ 16*r^4 + 4*b^2*z^2 := by
    rcases le_total a (2*b) with h|h
    · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (sq_nonneg z),
        pow_nonneg h0 4]
    have h3 : a ≤ 2*r := by linarith [le_abs_self (a-b)]
    have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hz'
    linarith only [mul_le_mul_of_nonneg_left hz' (sq_nonneg a),pow_le_pow_left₀ ha h3 4,
      mul_nonneg (sq_nonneg b) (sq_nonneg z)]
  have hd := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hd
  have hy : |X-3*b*a^2+b^3| ≤ r^2*(2*a+b)+262144*|z| *a^2 := by
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*a+b by positivity),
      mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ 2*a+b by positivity),
      mul_nonneg (abs_nonneg z) (sq_nonneg a),mul_nonneg (sq_nonneg r) (show 0 ≤ 2*a+b by positivity)]
  rw [show z*X - 3*b*(z*a^2) + b^3*z = z*(X-3*b*a^2+b^3) by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ?_
  have h₃ : |z| *r^2*(2*a+b) ≤ 4*a^2*z^2 + b^2*z^2 + r^4 := by
    have h := sq_nonneg (r^2 - |z| *(2*a+b))
    linarith only [h,sq_nonneg (z*(2*a-b)),pow_nonneg h0 4,
      congrArg (fun x => x * (2*a+b)^2) (sq_abs z)]
  linarith only [h₃,hu,pow_nonneg h0 4,mul_nonneg (sq_nonneg b) (sq_nonneg z),
    congrArg (fun x => x * a^2) (sq_abs z)]

lemma taper_remainder (v w : V) :
    |axial w * taper w - 3*‖v‖*(axial w * ‖w‖^2) + ‖v‖^3 * axial w| ≤
      5000000 * (‖v-w‖^4 + ‖v‖^2*(axial w * axial w)) :=
  taper_remainder_scalar (norm_nonneg _) (norm_nonneg _) (abs_axial_le_norm _)
    ((abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)) (taper_ge _) (taper_le _)

variable {m : ℝ} {g : Y}

lemma Fluxes.remainder_bound (h : Fluxes m g) (hn : ∀ v, 0 ≤ phys g v) (v : V) :
    |flux taper g - 3*‖v‖*heat m + ‖v‖^3 * speed m| ≤
      5000000*(around g v + ‖v‖^2 * pressure m) := by
  have hi := taper_cubic.flux_integrable g
  have hj := (cubic_energy.flux_integrable g).const_mul (3*‖v‖)
  have hk := (axial_integrable g).const_mul (‖v‖^3)
  have hh := around_integrable v g
  have hp := (normal_pressure_integrable g).const_mul (‖v‖^2)
  have he : heat m = flux (fun w => ‖w‖^2) g := h.2.2.symm
  have hl : Integrable (fun w => axial w * taper w * phys g w -
      3*‖v‖*(axial w * ‖w‖^2 * phys g w)) := hi.sub hj
  have hu : Integrable (fun w => ‖v-w‖^4 * phys g w +
      ‖v‖^2 * (axial w * axial w * phys g w)) := hh.add hp
  rw [he,flux,flux,← h.mass,← h.normal,around,← integral_const_mul,← integral_const_mul,
    ← integral_sub hi hj,← integral_add hl hk,← integral_const_mul,← integral_add hh hp,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hl.add hk).abs (hu.const_mul _) ?_)
  intro w
  simp only [← mul_assoc,← sub_mul,← add_mul,abs_mul,abs_of_nonneg (hn w)]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (taper_remainder v w) (hn w)

end Shock

import Shock.Frequency

/-! An integrable replacement for the squared grazing minimum.
The Cauchy factors separate in the three Euclidean coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

def grazingKernel (h : ℝ) (v : V) := (1+(v 0)^2)⁻¹ * (1+(v 1)^2)⁻¹ *
  (1+(axial v / h)^2)⁻¹

theorem grazing_integral {h : ℝ} (hh : 0 < h) :
    Integrable (grazingKernel h) ∧ (∫ v, grazingKernel h v) = Real.pi^3 * h := by
  let k (x : ℝ) := (1+x^2)⁻¹
  have h₁ : (∫ x, k x) = Real.pi := integral_univ_inv_one_add_sq
  have h₂ : (∫ x, k (x/h)) = h*Real.pi := by
    refine Eq.trans (b := ∫ x : ℝ, k (h⁻¹ * x)) (integral_congr_ae (Eventually.of_forall fun x => ?_)) ?_
    · ring
    simpa [smul_eq_mul,h₁] using
      Measure.integral_comp_inv_smul_of_nonneg volume k hh.le
  have he : (∫ v, grazingKernel h v) = Real.pi^3*h := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    have hi := integral_fintype_prod_volume_eq_prod
      (E := fun _ : Fin 3 => ℝ) ![k,k,fun x => k (x/h)]
    simp [Fin.prod_univ_three,h₁,h₂] at hi
    exact hi.trans (by ring)
  refine ⟨?_,he⟩
  by_contra hi
  rw [integral_undef hi] at he
  exact (show 0 < Real.pi^3*h by positivity).ne he

theorem grazing_majorant {h B D d : ℝ} (hh : 0 < h) (v : V)
    (h₁ : E v ^ 3 * |d| ≤ B) (h₂ : E v ^ 3 * |axial v * d| ≤ D*h) :
    (E v ^ 2 * |d|)^2 ≤ (B^2+D^2) * grazingKernel h v := by
  have hp := E_pos v
  have he (i : Fin 3) : 1+(v i)^2 ≤ E v := by
    have ht := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs] at ht
    unfold E
    linarith only [sq_abs (v i),pow_le_pow_left₀ (abs_nonneg _) ht 2]
  have hs := mul_le_mul (he 0) (he 1) (by positivity) hp.le
  have hu : (E v^3 * |d|)^2 * (1+(axial v / h)^2) ≤ B^2+D^2 := by
    rw [abs_mul] at h₂
    have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
    simp only [mul_pow,sq_abs] at h₃
    rw [div_pow,mul_add,mul_one,mul_div_assoc',← mul_div_cancel_right₀ (D^2) (pow_ne_zero 2 hh.ne')]
    apply add_le_add (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [mul_pow,sq_abs]
    exact div_le_div_of_nonneg_right (by linarith only [h₃]) (sq_nonneg _)
  unfold grazingKernel
  rw [← mul_inv,← mul_inv,le_mul_inv_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (E v^2 * |d|)^2 * (1+(axial v/h)^2) by positivity)]

theorem Equation.increment {F : Path} (hf : Equation F) {B : ℝ} (hb : ‖F‖ ≤ B)
    (x y : ℝ) (v : V) :
    E v ^ 3 * |axial v * (phys (F x) v - phys (F y) v)| ≤ (2*qBound B) * |x-y| := by
  have hQ (z) : ‖E v ^ 3 * velocityQ (phys (F z)) v‖ ≤ 2 * qBound B := by
    have ht := Q_bound B (F z) (fun w => (phys_bound _ w).trans
      ((F.norm_coe_le_norm _).trans hb)) v
    have he := E_pos v
    have hB := (norm_nonneg _).trans hb
    have hq : 0 ≤ qBound B := by
      have := gainFluxConstant_pos
      have := velocityMass_nonneg
      unfold qBound; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
    apply le_of_mul_le_mul_left _ he
    unfold W at ht
    linarith only [ht,mul_le_mul_of_nonneg_left
      (show 1+‖v‖ ≤ 2*E v by linarith [norm_le_E v,one_le_E v]) hq]
  have he : axial v * (phys (F x) v - phys (F y) v) =
      ∫ z in y..x, velocityQ (phys (F z)) v := by
    rcases lt_trichotomy x y with hx|rfl|hx
    · rw [intervalIntegral.integral_symm,← hf.balance _ _ hx]; ring
    · simp
    exact hf.balance y x hx v
  have hp := E_pos v
  rw [he,← abs_of_pos (pow_pos hp 3),← abs_mul,← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => hQ z

end Shock

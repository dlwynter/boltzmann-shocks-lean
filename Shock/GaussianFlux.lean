import Shock.Observables

/-! Raw Maxwellian fluxes. Separate the three coordinates only after establishing
the necessary absolute moment bounds. -/
noncomputable section
open Filter Topology Set MeasureTheory HardSpheres
namespace Shock

def line (T u x : ℝ) := Real.exp (-(1/(2*T)) * (x-u)^2)
def J (T : ℝ) := ∫ x, line T 0 x

theorem line_zero (T u : ℝ) : (∫ x, line T u x) = J T := by
  simpa [line,J] using integral_sub_right_eq_self (line T 0) u (μ := volume)

variable {T : ℝ}

theorem line_integrable (hT : 0 < T) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * line T 0 x) := by
  simpa only [line,sub_zero,Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1/(2*T))
      (show (-1:ℝ) < (n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem line_variance (hT : 0 < T) : (∫ x, x ^ 2 * line T 0 x) = T * J T := by
  have hi := line_integrable hT 2
  have hj : Integrable (line T 0) := by simpa only [pow_zero,one_mul] using line_integrable hT 0
  have hk : Integrable (fun x => x * line T 0 x) := by simpa using line_integrable hT 1
  have hd (x : ℝ) : HasDerivAt (fun t => T * (t * line T 0 t))
      (T * line T 0 x - x ^ 2 * line T 0 x) x := by
    simp only [line,sub_zero]
    convert (((hasDerivAt_id' x).mul
      ((((hasDerivAt_id' x).pow 2).const_mul (-(1/(2*T)))).exp)).const_mul T) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((hj.const_mul T).sub hi) (hk.const_mul T)
  rw [integral_sub (hj.const_mul T) hi,integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

private theorem line_odd (T : ℝ) (f : ℝ → ℝ) (h : ∀ x, f (-x) = -f x) :
    (∫ x, f x * line T 0 x) = 0 := by
  have hk := integral_neg_eq_self (fun x => f x * line T 0 x) volume
  have he (x : ℝ) : line T 0 (-x) = line T 0 x := by simp [line]
  simp only [h,he,neg_mul,integral_neg] at hk
  linarith

theorem line_raw (hT : 0 < T) (u a b c : ℝ) :
    (∫ x, (a * x + b * x^2 + c * x^3) * line T u x) =
      (a * u + b * (u^2 + T) + c * (u^3 + 3*u*T)) * J T := by
  let p := a*u+b*u^2+c*u^3
  let q := a+2*b*u+3*c*u^2
  let r := b+3*c*u
  have hi : Integrable (line T 0) := by simpa only [pow_zero,one_mul] using line_integrable hT 0
  have h₁ : Integrable (fun x => x * line T 0 x) := by simpa using line_integrable hT 1
  have h₂ := line_integrable hT 2
  have h₃ := line_integrable hT 3
  have he (x) : (a * (x+u) + b * (x+u)^2 + c * (x+u)^3) * line T u (x+u) =
      p * line T 0 x + q * (x * line T 0 x) + r * (x^2 * line T 0 x) +
      c * (x^3 * line T 0 x) := by
    simp only [line,add_sub_cancel_right,sub_zero,p,q,r]
    ring
  rw [← integral_add_right_eq_self (fun x => (a*x+b*x^2+c*x^3)*line T u x) u]
  simp_rw [he]
  have hj : Integrable (fun x => p * line T 0 x + q * (x * line T 0 x)) :=
    (hi.const_mul p).add (h₁.const_mul q)
  have hh : Integrable (fun x => p * line T 0 x + q * (x * line T 0 x) +
      r * (x^2 * line T 0 x)) := hj.add (h₂.const_mul r)
  rw [integral_add hh (h₃.const_mul c),
    integral_add hj (h₂.const_mul r),integral_add (hi.const_mul p) (h₁.const_mul q)]
  simp only [integral_const_mul,line_variance hT,line_odd T (fun x => x) (by simp),
    line_odd T (fun x => x^3) (by intro x; ring)]
  unfold p q r J
  ring

theorem line_first (hT : 0 < T) (u : ℝ) :
    (∫ x, x * line T u x) = u * J T := by simpa using line_raw hT u 1 0 0
theorem line_second (hT : 0 < T) (u : ℝ) :
    (∫ x, x^2 * line T u x) = (u^2 + T) * J T := by simpa using line_raw hT u 0 1 0
theorem line_third (hT : 0 < T) (u : ℝ) :
    (∫ x, x^3 * line T u x) = (u^3 + 3*u*T) * J T := by simpa using line_raw hT u 0 0 1

private theorem integral_three (a b c : ℝ → ℝ) :
    (∫ v : V, a (v 0) * b (v 1) * c (v 2)) = (∫ x, a x) * (∫ x, b x) * ∫ x, c x := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simpa [Fin.prod_univ_three] using integral_fintype_prod_volume_eq_prod
    (E := fun _ : Fin 3 => ℝ) ![a,b,c]

theorem maxwell_tensor (ρ u : ℝ) (hT : 0 < T) (a b c : ℝ → ℝ) :
    (∫ v : V, a (v 0) * b (v 1) * c (v 2) * phys (maxwell ρ u T hT) v) =
    amplitude ρ T * ((∫ x, a x * line T 0 x) * (∫ x, b x * line T 0 x) *
      ∫ x, c x * line T u x) := by
  rw [← integral_three (fun x => a x * line T 0 x) (fun x => b x * line T 0 x)
    (fun x => c x * line T u x),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  have hn : ‖v - axis u‖^2 = (v 0)^2 + (v 1)^2 + (v 2-u)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,axis]
  rw [maxwell,phys_gaussian,hn,mul_add,mul_add,Real.exp_add,Real.exp_add]
  simp only [line,sub_zero]
  ring

theorem amplitude_J (ρ : ℝ) (hT : 0 < T) : amplitude ρ T * (J T * J T * J T) = ρ := by
  have h := maxwell_tensor ρ 0 hT (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at h
  exact h.symm.trans (density_maxwell ..)

end Shock

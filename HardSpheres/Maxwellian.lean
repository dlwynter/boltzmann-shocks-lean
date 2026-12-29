import HardSpheres.WeakForm

/-! Maxwellian moments and detailed balance. -/

noncomputable section
open MeasureTheory Set Filter Topology
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace HardSpheres

def equilibrium8 (A b : ℝ) (u : V) : Slice :=
  fun z => A * Real.exp (-b * ‖z.2 - u‖ ^ 2)

theorem equilibrium8_measurable (A b : ℝ) (u : V) : Measurable (equilibrium8 A b u) := by
  unfold equilibrium8
  fun_prop

theorem equilibrium8_polynomial {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (u : V) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, 0 ≤ equilibrium8 A b u z ∧
      E z.2 ^ n * equilibrium8 A b u z ≤ B := by
  let C := 1 + 2 * ‖u‖^2 + 2 / b
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C^n * A * (n.factorial * Real.exp 1),by positivity,?_⟩
  intro z
  refine ⟨mul_nonneg hA (Real.exp_pos _).le,?_⟩
  let s := b * ‖z.2-u‖^2
  have hs : 0 ≤ s := by unfold s; positivity
  have he : E z.2 ≤ C * (1+s) := by
    have hv : ‖z.2‖ ≤ ‖z.2-u‖ + ‖u‖ := by
      simpa using (norm_add_le (z.2-u) u)
    have hx : ‖z.2‖^2 ≤ 2 * ‖z.2-u‖^2 + 2 * ‖u‖^2 := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,sq_nonneg (‖z.2-u‖-‖u‖)]
    have h₁ : 2 / b ≤ C := by unfold C; nlinarith
    have h₂ : 2 / b * s = 2 * ‖z.2-u‖^2 := by unfold s; field_simp
    have h₃ : 1 + 2 * ‖u‖ ^ 2 ≤ C := le_add_of_nonneg_right (by positivity)
    unfold E
    linarith only [hx,h₂,h₃,mul_le_mul_of_nonneg_right h₁ hs]
  have ht := Real.pow_div_factorial_le_exp (1+s) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at ht
  have hx := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-s)).le
  rw [mul_right_comm (Real.exp _),← Real.exp_add,add_neg_cancel_right] at hx
  unfold equilibrium8
  rw [neg_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (E_pos _).le he n)
    (mul_nonneg hA (Real.exp_pos _).le)).trans ?_
  rw [mul_pow]
  change C^n * (1+s)^n * (A * Real.exp (-s)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C^n * A)]

theorem equilibrium8_balance (A b : ℝ) (u : V) (z : Z) (p : V × S) :
    inGain (equilibrium8 A b u) z p = inLoss (equilibrium8 A b u) z p := by
  unfold inGain inLoss gainTerm lossTerm
  rw [mul_assoc,mul_assoc]
  exact congrArg (rate z.2 p * ·) (gaussian_detailed_balance A b u z.2 p.1 p.2
    (mem_sphere_zero_iff_norm.mp p.2.property))

theorem equilibrium8_collision (A b : ℝ) (u : V) (z : Z) :
    fullQ (equilibrium8 A b u) z = 0 := by
  apply sub_eq_zero.mpr
  exact integral_congr_ae (Eventually.of_forall (equilibrium8_balance A b u z))

end HardSpheres

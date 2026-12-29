import Shock.Fredholm.Conservation

/-! Arbitrary axial Maxwellians and their five tangent functions
in the same velocity space as the collision operator. -/
noncomputable section
open HardSpheres Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

@[fun_prop] lemma polynomial_cont (p : Moments) : Continuous (polynomial p) := by
  unfold polynomial axial
  fun_prop

lemma polynomial_bound (p : Moments) (v : V) :
    |polynomial p v| ≤ (|p.1|+|p.2.1|+|p.2.2.1|+|p.2.2.2.1|+|p.2.2.2.2|)*E v := by
  have hc (a : ℝ) (i : Fin 3) : |a * v i| ≤ |a| * E v := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((coord_bound8 _ _).trans (norm_le_E v)) (abs_nonneg _)
  unfold polynomial
  simp only [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hc _ 1))
  refine (abs_add_le _ _).trans (add_le_add ?_ (hc _ 0))
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans (add_le_add
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_E _)) (hc _ (Fin.last 2)))
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
  exact mul_le_mul_of_nonneg_left (by unfold E; linarith) (abs_nonneg _)

lemma polynomial_faithful_on_ball {p : Moments}
    (h : ∀ v : V, ‖v‖ ≤ 1 → polynomial p v = 0) : p = 0 := by
  have h0 := h 0 (by simp)
  have hp := h normal norm_normal.le
  have hm := h (-normal) (by rw [norm_neg,norm_normal])
  have h₀ := h (axis8 0) (axis8_norm _).le
  have h₁ := h (axis8 1) (axis8_norm _).le
  simp only [polynomial,norm_neg,norm_zero,norm_normal,axis8_norm] at h0 hp hm h₀ h₁
  simp [normal,axial,axis8,Fin.last] at h0 hp hm h₀ h₁
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith

theorem polynomial_faithful {p : Moments} (h : ∀ v, polynomial p v = 0) : p = 0 :=
  polynomial_faithful_on_ball (fun v _ => h v)

structure Gas where
  A : ℝ
  b : ℝ
  u : ℝ
  pos : 0 < A
  rate_pos : 0 < b

namespace Gas
variable (m : Gas)
def center := m.u • normal
def μ := maxwell8 m.A m.b m.center
@[fun_prop] lemma continuous : Continuous m.μ := maxwell8_continuous _ _ _
lemma positive (v : V) : 0 < m.μ v := maxwell8_pos m.pos _ _ _

lemma tangent_tail (p : Moments) :
    Tendsto (fun v => W v * (m.μ v * polynomial p v)) (cocompact V) (𝓝 0) := by
  obtain ⟨B,hB,hu⟩ := equilibrium8_polynomial m.pos.le m.rate_pos m.center 6
  let C := |p.1|+|p.2.1|+|p.2.2.1|+|p.2.2.2.1|+|p.2.2.2.2|
  have hc : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto E (cocompact V) atTop :=
    tendsto_atTop_mono norm_le_E tendsto_norm_cocompact_atTop
  apply squeeze_zero_norm (a := fun v => B*C*(E v)⁻¹) _
    (by simpa using ht.inv_tendsto_atTop.const_mul (B*C))
  intro v
  have hh : E v ^ 6 * m.μ v ≤ B := (hu (0,v)).2
  have hμ := m.positive v
  have hw := W_pos v
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hw,abs_of_pos hμ,le_mul_inv_iff₀ (E_pos _)]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (polynomial_bound p v) hμ.le) hw.le) (E_pos v).le
  refine he.trans ?_
  change W v * (m.μ v * (C * E v)) * E v ≤ B*C
  rw [W]
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ E v ^ 6 * m.μ v * C)
    (mul_le_mul_of_nonneg_right hh hc)

def tangent (p : Moments) : Velocity :=
  ⟨⟨fun v => W v * (m.μ v * polynomial p v),
    (show Continuous W by unfold W E; fun_prop).mul (m.continuous.mul (polynomial_cont p))⟩,
    m.tangent_tail p⟩

lemma tangent_apply (p : Moments) (v : V) :
    physical (m.tangent p) v = m.μ v * polynomial p v := mul_div_cancel_left₀ _ (W_pos v).ne'

def M := m.tangent (1,0,0,0,0)
lemma M_apply (v : V) : physical m.M v = m.μ v := by simp [M,tangent_apply,polynomial]
lemma active : Active m.M := ⟨fun v => by rw [M_apply]; exact (m.positive v).le,
  0, by rw [M_apply]; exact m.positive _⟩

theorem equilibrium : collision m.M = 0 := by
  apply source_ext
  intro v
  rw [source_collision,funext m.M_apply]
  change velocityQ (maxwell8 m.A m.b m.center) v = 0 / load v
  rw [maxwell8_velocityQ m.pos.le m.rate_pos,zero_div]

end Gas
end Shock.Fredholm

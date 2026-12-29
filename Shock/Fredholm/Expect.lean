import Shock.Fredholm.Liouville
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Centered Maxwellian moments by directional Gaussian integration by parts. -/
noncomputable section
open MeasureTheory HardSpheres Filter
open scoped RealInnerProductSpace
namespace Shock.Fredholm.Gas

variable (m : Gas)

def T := (2*m.b)⁻¹
lemma T_pos : 0 < m.T := inv_pos.mpr (mul_pos (by norm_num) m.rate_pos)
def base (v : V) := m.A * Real.exp (-m.b * ‖v‖^2)
def mass := ∫ v, m.base v

@[fun_prop] lemma base_cont : Continuous m.base := by unfold base; fun_prop
lemma base_pos (v : V) : 0 < m.base v := mul_pos m.pos (Real.exp_pos _)
lemma base_even (v : V) : m.base (-v) = m.base v := by rw [base,base,norm_neg]

def Integrates (p : V → ℝ) := Integrable (fun v => p v * m.base v)

structure Average (p : V → ℝ) (a : ℝ) : Prop where
  int : m.Integrates p
  eq : (∫ v, p v * m.base v) = a * m.mass

lemma monomial_int (i : Fin 3) (k j : ℕ) :
    m.Integrates (fun v => (v i)^k * (‖v‖^2)^j) := by
  obtain ⟨B,hB,h⟩ := equilibrium8_polynomial m.pos.le m.rate_pos 0 (k+j+2)
  apply ((integrable_inv_E_pow 2 le_rfl).const_mul B).mono'
    (show Continuous (fun v : V => v i ^ k * (‖v‖^2)^j * m.base v) by fun_prop).aestronglyMeasurable
  filter_upwards [] with v
  change ‖v i ^ k * (‖v‖^2)^j * m.base v‖ ≤ B * (E v^2)⁻¹
  have hb : E v ^ (k+j+2) * m.base v ≤ B := by
    simpa [equilibrium8,base] using (h (0,v)).2
  have he : |v i| ≤ E v := (coord_bound8 v i).trans (norm_le_E v)
  have hj : ‖v‖^2 ≤ E v := by unfold E; linarith
  have hp := m.base_pos v
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (sq_nonneg ‖v‖),
    abs_of_pos hp,le_mul_inv_iff₀ (pow_pos (E_pos v) _)]
  refine le_trans ?_ hb
  rw [pow_add,pow_add,mul_right_comm _ (E v^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he _) (pow_le_pow_left₀ (sq_nonneg _) hj _)
      (by positivity) (by have := E_pos v; positivity)) hp.le) (sq_nonneg _)

lemma one_avg : m.Average (fun _ => 1) 1 := by
  refine ⟨?_,by simp [mass]⟩
  simpa [Integrates] using m.monomial_int 0 0 0

lemma mass_pos : 0 < m.mass :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) m.base_cont
    (by simpa [Integrates] using m.one_avg.int)
    (fun v => (m.base_pos v).le) (m.base_pos 0).ne'

lemma base_line (v : V) (i : Fin 3) :
    HasLineDerivAt ℝ m.base (-2*m.b*(v i) * m.base v) v (axis8 i) := by
  have ht : HasDerivAt (fun t : ℝ => v + t • axis8 i) (axis8 i) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (axis8 i)).const_add v)
  have hd := ((ht.norm_sq.const_mul (-m.b)).exp).const_mul m.A
  simp only [zero_smul,add_zero,real_inner_comm (axis8 i),axis8_inner] at hd
  unfold HasLineDerivAt base
  convert hd using 1
  ring

lemma coord_line (v : V) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (v + t • axis8 i) i) 1 0 := by
  simpa [axis8] using! ((hasDerivAt_id' (0:ℝ)).const_add (v i))

lemma gaussian_ibp {p d : V → ℝ} (i : Fin 3)
    (hp : m.Integrates p) (hd : m.Integrates d)
    (hk : m.Integrates (fun v => v i * p v))
    (h : ∀ v, HasDerivAt (fun t : ℝ => p (v + t • axis8 i)) (d v) 0) :
    (∫ v, v i * p v * m.base v) = m.T * ∫ v, d v * m.base v := by
  have he (v : V) : p v * (-2*m.b*v i * m.base v) = (-2*m.b) * (v i * p v * m.base v) := by ring
  have hi : Integrable (fun v => p v * (-2*m.b*v i * m.base v)) := by
    simp_rw [he]
    exact Integrable.const_mul hk _
  have hj := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := p) (f' := d)
    (g := m.base) (g' := fun v => -2*m.b*v i*m.base v) (μ := volume)
    (v := axis8 i) hd hi hp (fun v _ => h v) (fun v _ => m.base_line v i)
  change (∫ v, p v * (-2*m.b*v i*m.base v)) = -∫ v, d v * m.base v at hj
  simp_rw [he,integral_const_mul (-2*m.b)] at hj
  rw [T,inv_mul_eq_div,eq_div_iff (by have := m.rate_pos; positivity : 2*m.b ≠ 0)]
  linarith only [hj]

variable {m} {p r : V → ℝ} {a b : ℝ}

lemma Average.congr (h : m.Average p a) (he : ∀ v, p v = r v) (hv : a = b) :
    m.Average r b := by rwa [← funext he,← hv]

lemma Average.add (h : m.Average p a) (k : m.Average r b) :
    m.Average (fun v => p v + r v) (a+b) := by
  constructor
  · simp only [Integrates,add_mul]
    exact Integrable.add h.int k.int
  simp only [add_mul,integral_add h.int k.int,h.eq,k.eq]

lemma Average.scale (h : m.Average p a) (c : ℝ) :
    m.Average (fun v => c * p v) (c*a) := by
  constructor
  · simp only [Integrates,mul_assoc]
    exact Integrable.const_mul h.int c
  simp only [mul_assoc,integral_const_mul c,h.eq]

lemma odd_avg (hi : m.Integrates p) (ho : ∀ v, p (-v) = -p v) : m.Average p 0 := by
  refine ⟨hi,?_⟩
  have he := integral_neg_eq_self (fun v => p v * m.base v) volume
  simp_rw [ho,m.base_even,neg_mul,integral_neg] at he
  linarith only [he]

end Shock.Fredholm.Gas

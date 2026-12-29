import Shock.Fredholm.Exchange
import Shock.Fredholm.Gaussian

/-! Gaussian factors for the linearized Dirichlet form. -/
noncomputable section
open HardSpheres MeasureTheory Filter
open OAI.BoltzmannNonuniqueness (sphereArea gaussian_detailed_balance)
namespace Shock.Fredholm.Gas
set_option backward.isDefEq.respectTransparency false
variable (m : Gas)

def q := maxwell8 1 (m.b / 4) m.center
def row (v : V) := (1+‖v‖) * m.q v ^ 2
def pair (z : Event) := m.q z.1.1 * m.q z.1.2
def weight (z : Event) := impact z * (m.A * m.pair z)^2
def ratio (f : Velocity) (v : V) := physical f v / m.μ v
def test (f : Velocity) (z : Event) := m.pair z * m.ratio f z.1.1
def Controlled (C : ℝ) (f : Velocity) := ∀ v, |m.q v * m.ratio f v| ≤ C

@[fun_prop] lemma q_cont : Continuous m.q := maxwell8_continuous _ _ _
@[fun_prop] lemma pair_cont : Continuous m.pair := by unfold pair; fun_prop
@[fun_prop] lemma weight_cont : Continuous m.weight := by unfold weight; fun_prop
@[fun_prop] lemma ratio_cont (f : Velocity) : Continuous (m.ratio f) :=
  (physical_cont _).div m.continuous (fun v => (m.positive v).ne')
@[fun_prop] lemma test_cont (f : Velocity) : Continuous (m.test f) := by unfold test; fun_prop

lemma q_pos (v : V) : 0 < m.q v := maxwell8_pos zero_lt_one _ _ _
lemma q_le (v : V) : m.q v ≤ 1 := by
  rw [q,maxwell8,one_mul,Real.exp_le_one_iff]
  have := m.rate_pos
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

lemma q_pow (v : V) (n : ℕ) : m.q v ^ n = maxwell8 1 (n * (m.b/4)) m.center v := by
  rw [q,maxwell8,maxwell8,one_mul,one_mul,← Real.exp_nat_mul]
  congr 1
  ring
lemma μ_q (v : V) : m.μ v = m.A * m.q v ^ 4 := by
  rw [q_pow,μ,maxwell8,maxwell8,one_mul]
  norm_num
  exact Or.inl (Or.inl (by ring))
lemma warm_q (v : V) : warm8 m.b m.center v = m.q v ^ 3 := by
  rw [q_pow,warm8]
  norm_num
  ring_nf
lemma pair_rev (z : Event) : m.pair (rev z) = m.pair z :=
  gaussian_detailed_balance 1 (m.b/4) m.center _ _ _ (mem_sphere_zero_iff_norm.mp z.2.property)
lemma pair_swap (z : Event) : m.pair (swap z) = m.pair z := mul_comm _ _
lemma pair_pos (z : Event) : 0 < m.pair z := mul_pos (m.q_pos _) (m.q_pos _)
lemma weight_rev (z : Event) : m.weight (rev z) = m.weight z := by
  rw [weight,weight,impact_rev,pair_rev]
lemma weight_swap (z : Event) : m.weight (swap z) = m.weight z := by
  rw [weight,weight,impact_swap,pair_swap]
lemma weight_nn (z : Event) : 0 ≤ m.weight z := mul_nonneg (impact_nn _) (sq_nonneg _)

lemma ratio_apply (f : Velocity) (v : V) : m.μ v * m.ratio f v = physical f v :=
  mul_div_cancel₀ _ (m.positive v).ne'

lemma controlled_of_warm (f : Velocity) {B : ℝ}
    (h : ∀ v, |physical f v| ≤ B * warm8 m.b m.center v) :
    m.Controlled (B/m.A) f := by
  intro v
  have hp := m.q_pos v
  have hA := m.pos
  rw [ratio,μ_q,abs_mul,abs_div,abs_of_pos hp,abs_of_pos (by positivity : 0 < m.A*m.q v^4)]
  have hh := h v
  rw [warm_q] at hh
  field_simp
  simpa only [mul_comm B] using hh

theorem row_integrable : Integrable m.row := by
  have hb := m.rate_pos
  obtain ⟨B,hB,h⟩ := maxwell8_bound zero_le_one (by positivity : 0 < (2:ℕ) * (m.b/4)) m.center
  unfold row
  simp_rw [q_pow]
  exact integrable_one_add_norm (maxwell8_continuous _ _ _).measurable h

lemma row_nn (v : V) : 0 ≤ m.row v := by unfold row; positivity
lemma weight_bound (z : Event) :
    m.weight z ≤ m.A^2 * (m.row z.1.1 * m.row z.1.2) := by
  have hi : impact z ≤ (1+‖z.1.1‖) * (1+‖z.1.2‖) :=
    (rate_le_speed z.1.1 (z.1.2,z.2)).trans
      (by nlinarith [norm_nonneg z.1.1,norm_nonneg z.1.2])
  refine (mul_le_mul_of_nonneg_right hi (sq_nonneg (m.A * m.pair z))).trans_eq ?_
  unfold row pair
  ring

theorem weight_integrable : Integrable m.weight eventVol := by
  have hi := ((m.row_integrable.mul_prod m.row_integrable).const_mul (m.A^2)).comp_fst sphereArea
  exact hi.mono' m.weight_cont.aestronglyMeasurable (Eventually.of_forall fun z =>
    (Real.norm_of_nonneg (m.weight_nn z)).le.trans (m.weight_bound z))

variable {m} {C B : ℝ} {f k : Velocity}

lemma Controlled.nn (h : m.Controlled C f) : 0 ≤ C := (abs_nonneg _).trans (h 0)

lemma Controlled.test_bound (h : m.Controlled C f) (z : Event) : |m.test f z| ≤ C := by
  rw [test,pair,mul_right_comm,abs_mul,abs_of_pos (m.q_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (m.q_le _)).trans (h _)

lemma Controlled.jump_bound (h : m.Controlled C f) (z : Event) :
    |jump (m.test f) z| ≤ 4*C := by
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  have hi := abs_add_le (m.test f (rev z)) (m.test f (swap (rev z)))
  linarith only [hi,h.test_bound z,h.test_bound (swap z),h.test_bound (rev z),
    h.test_bound (swap (rev z))]

lemma Controlled.cross_bound (h : m.Controlled C f) (g : m.Controlled B k) (z : Event) :
    ‖m.weight z * jump (m.test f) z * m.test k z‖ ≤
    4*C*B * (m.A^2 * (m.row z.1.1 * m.row z.1.2)) := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (m.weight_nn _),mul_assoc,
    mul_comm (4*C*B)]
  exact mul_le_mul (m.weight_bound z)
    (mul_le_mul (h.jump_bound z) (g.test_bound z) (abs_nonneg _) (by have := h.nn; positivity))
    (by positivity) ((m.weight_nn z).trans (m.weight_bound z))

lemma Controlled.cross_integrable (h : m.Controlled C f) (g : m.Controlled B k) :
    Integrable (fun z => m.weight z * jump (m.test f) z * m.test k z) eventVol := by
  apply ((((m.row_integrable.mul_prod m.row_integrable).const_mul (m.A^2)).comp_fst
    sphereArea).const_mul (4*C*B)).mono'
  · exact (show Continuous (fun z => m.weight z * jump (m.test f) z * m.test k z)
      by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (h.cross_bound g)

end Shock.Fredholm.Gas

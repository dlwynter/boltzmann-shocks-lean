import Shock.Fredholm.Weights

/-! The physical linearization integrated in the impact-normal parametrization. -/
noncomputable section
open HardSpheres MeasureTheory Filter
open OAI.BoltzmannNonuniqueness (sphereArea scatterLeft scatterRight)
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def lossPair (f g : Velocity) (v : V) (p : V × S) := rate v p * physical f v * physical g p.1

lemma lossPair_integrable (f g : Velocity) (v : V) : Integrable (lossPair f g v) pairVol := by
  have hg (w : V) : 0 ≤ |physical g w| ∧ W w * |physical g w| ≤ ‖g‖ :=
    ⟨abs_nonneg _,physical_bound _ _⟩
  have hi := integrable_velocity_envelope (physical_cont g).measurable.abs hg
  have hj := integrable_velocity_first_moment (physical_cont g).measurable.abs hg
  apply ((((hi.const_mul ‖v‖).add hj).const_mul |physical f v|).comp_fst sphereArea).mono'
  · unfold lossPair rate OAI.BoltzmannNonuniqueness.collisionKernel
      OAI.BoltzmannNonuniqueness.normalComponent
    exact (show Continuous (fun p : V × S => _)
      from Continuous.mul (by fun_prop) ((physical_cont g).comp continuous_fst)).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  change ‖rate v p * physical f v * physical g p.1‖ ≤
    |physical f v| * (‖v‖ * |physical g p.1| + ‖p.1‖ * |physical g p.1|)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (rate_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rate_le_speed _ _)
    (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
  ring

lemma lossPair_integral (f g : Velocity) (v : V) :
    (∫ p, lossPair f g v p ∂pairVol) = physical f v * frequency8 (physical g) v := by
  rw [pairVol,integral_prod _ (lossPair_integrable f g v),frequency8,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [lossPair,integral_mul_const,integral_rate_sphere]
  ring

namespace Gas
variable (m : Gas)

def lossAt (f : Velocity) (z : Event) := m.weight z * m.pair z * m.test f z

lemma lossAt_eq (f : Velocity) (z : Event) :
    m.lossAt f z = impact z * physical f z.1.1 * m.μ z.1.2 := by
  unfold lossAt weight test pair
  rw [← m.ratio_apply f z.1.1,m.μ_q,m.μ_q]
  ring

lemma gain_identity (f : Velocity) (v : V) (p : V × S) :
    m.weight ((v,p.1),p.2) * jump (m.test f) ((v,p.1),p.2) * m.pair ((v,p.1),p.2) =
    linearGainTerm (physical m.M) (physical f) v p - lossPair f m.M v p - lossPair m.M f v p := by
  let z : Event := ((v,p.1),p.2)
  have he : m.weight z * jump (m.test f) z * m.pair z =
      m.lossAt f (rev z) + m.lossAt f (swap (rev z)) - m.lossAt f z - m.lossAt f (swap z) := by
    simp only [jump,lossAt,weight_rev,weight_swap,pair_rev,pair_swap]
    ring
  rw [he,lossAt_eq,lossAt_eq,lossAt_eq,lossAt_eq,impact_swap,impact_swap,impact_rev]
  simp only [linearGainTerm,lossPair,M_apply,rev,swap,z,impact,childPair,
    OAI.BoltzmannNonuniqueness.scatterPair,Prod.fst_swap,Prod.snd_swap]
  ring

theorem L_integral (f : Velocity) (v : V) :
    source (L m.M f) v = ∫ p : V × S, m.weight ((v,p.1),p.2) *
      jump (m.test f) ((v,p.1),p.2) * m.pair ((v,p.1),p.2) ∂pairVol := by
  have hi := integrable_linearGainTerm (physical_cont m.M).measurable
    (physical_cont f).measurable (physical_bound m.M) (physical_bound f) v
  have hj := lossPair_integrable f m.M v
  have hk := lossPair_integrable m.M f v
  rw [source_L,linearPart]
  simp_rw [gain_identity]
  refine Eq.trans ?_ (integral_sub (hi.sub hj) hk).symm
  rw [integral_sub' hi hj,lossPair_integral,lossPair_integral]
  ring

def probe (f k : Velocity) (v : V) := source (L m.M f) v * m.ratio k v
def cross (f k : Velocity) (z : Event) := m.weight z * jump (m.test f) z * m.test k z
def D (f k : Velocity) := -(∫ v, m.probe f k v)

lemma probe_integral (f k : Velocity) (v : V) :
    m.probe f k v = ∫ p : V × S, m.cross f k ((v,p.1),p.2) ∂pairVol := by
  rw [probe,L_integral,← integral_mul_const]
  simp only [cross,test,mul_assoc]

variable {m} {C B : ℝ} {f k : Velocity}

theorem Controlled.probe_integrable (h : m.Controlled C f) (g : m.Controlled B k) :
    Integrable (m.probe f k) := by
  have hm := (measurePreserving_prodAssoc (volume : Measure V) (volume : Measure V) sphereArea).symm
  rw [funext (m.probe_integral f k)]
  exact (hm.integrable_comp_of_integrable (h.cross_integrable g)).integral_prod_left

theorem Controlled.dissipation (h : m.Controlled C f) (g : m.Controlled B k) :
    Integrable (fun z => m.weight z * jump (m.test f) z * jump (m.test k) z) eventVol ∧
    (∫ z, m.weight z * jump (m.test f) z * jump (m.test k) z ∂eventVol) = 4 * m.D f k := by
  have he := exchange_integral (fun z => m.weight z * jump (m.test f) z) (m.test k)
    (fun z => by rw [m.weight_rev,jump_rev,mul_neg])
    (fun z => by rw [m.weight_swap,jump_swap]) (h.cross_integrable g)
  refine ⟨he.1,he.2.trans ?_⟩
  change -4 * (∫ z, m.cross f k z ∂eventVol) = _
  rw [event_fubini (m.cross f k) (h.cross_integrable g),D,funext (m.probe_integral f k)]
  ring

lemma Controlled.symmetric (h : m.Controlled C f) (g : m.Controlled B k) :
    m.D f k = m.D k f := by
  have he (z : Event) : m.weight z * jump (m.test f) z * jump (m.test k) z =
      m.weight z * jump (m.test k) z * jump (m.test f) z := mul_right_comm _ _ _
  have hi := (h.dissipation g).2
  simp_rw [he] at hi
  linarith only [hi,(g.dissipation h).2]

lemma Controlled.nonneg (h : m.Controlled C f) : 0 ≤ m.D f f := by
  have hi := (h.dissipation h).2
  have hn (z : Event) : 0 ≤ m.weight z * jump (m.test f) z * jump (m.test f) z := by
    rw [mul_assoc,← sq]
    exact mul_nonneg (m.weight_nn z) (sq_nonneg _)
  linarith only [hi, integral_nonneg (μ := eventVol) (f := fun z => m.weight z * jump (m.test f) z * jump (m.test f) z) hn]

lemma Controlled.polar (h : m.Controlled C f) (g : m.Controlled B k) :
    2 * m.D f k ≤ m.D f f + m.D k k := by
  obtain ⟨h₁,e₁⟩ := h.dissipation h
  obtain ⟨h₂,e₂⟩ := g.dissipation g
  obtain ⟨h₃,e₃⟩ := h.dissipation g
  have he := integral_mono (h₃.const_mul 2) (h₁.add h₂) (fun z => by
    change 2 * (m.weight z * jump (m.test f) z * jump (m.test k) z) ≤ _ + _
    linarith only [mul_nonneg (m.weight_nn z)
      (sq_nonneg (jump (m.test f) z - jump (m.test k) z))])
  rw [integral_const_mul,integral_add' h₁ h₂] at he
  linarith only [e₁,e₂,e₃,he]

end Gas
end Shock.Fredholm
